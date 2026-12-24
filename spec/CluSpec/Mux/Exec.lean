import CluSpec.Prelude.Bytes

/-!
# The exec op: one command, run to its end

Executable spec of `clud_session_pty::exec::ExecMachine`, the pure core of the
exec op: run one command, stream what it prints, and end with exactly one
outcome.

`exec(Req) → Chunk* · Outcome`, with
`Outcome ∈ {Exited c, Signaled s, TimedOut, Cancelled, SpawnFailed e}`.

The driver (`clud_session_pty::exec::exec`) spawns the child, reads its output, reaps
it, and keeps the clock; it feeds each thing it observes to the machine as an
`Event` stamped with the time, and does what the machine's `Effect`s say:
deliver a chunk of output at its offset, signal the command's process tree,
or deliver the end. The machine decides everything else: which outcome, when
the tree is killed, when to stop waiting for output.

**The contract** (invariants I1–I8):

* I1, one ending: exactly one `finish`, and nothing after it (`ExecProofs`:
  `shaped_run`, `run_ended_stable`, `ends_at_endBy`).
* I2, contiguous offsets: the n-th chunk starts where the ones before it end,
  from 0 (`contig_run`).
* I3, exit fidelity: the outcome is the first decisive event of the trace, as
  `scanStep` defines it (`firstCause`, `finish_outcome`); it is `Exited c`
  exactly when the running child was reaped with status `c` before the
  deadline and before any cancel (`exited_exact`).
* I4, completeness after the reap: the stream is every byte the child wrote
  (up to the cap), cut only by the drain bound, a timeout or a cancel;
  `complete` says whether the output reached EOF, or was drained after the reap
  (`output_exact_open`, `natural_incomplete_due`).
* I5, bounded completion: the end comes by `min (reap + drainGrace)
  (deadline + killGrace)`, and by `cancel + killGrace` after a cancel, however
  the command behaves — and a spawn that never comes back holds it no longer
  (`spawnBound`) (`endBy_le_deadline`, `endBy_le_reap`,
  `endBy_le_cancel`, `ends_at_endBy`, `nextWake_le_endBy`).
* I6, tree kill: `TimedOut` and `Cancelled` are preceded by the soft kill and
  then the hard kill of the command's process tree; no other outcome is
  (`shaped_run`, `stop_outcome_killed`, `natural_outcome_unkilled`).
* I7, isolation: an exec is never listed as a session; it is visible as an
  exec. The effect alphabet names no session, and the op lives below the session registry (clud-session-pty does
  not depend on clud-mux), so it cannot register one; sessiond runs it in a
  registry of its own and lists it only in EXEC_LIST
  (`Clu.Mux.Proto.exec_never_a_session`).
* I8, no sentinels: the outcome, the kills and when they happen never depend
  on the bytes of the output (`control_ignores_output`,
  `firstCause_ignores_output`).

**Events.** `timer` is every timer: the driver arms one for `nextWake` (the
deadline, the kill grace's end, the drain grace's end) and the machine reads
which is due from the time. A timer that fires early does nothing; one that
fires late does everything due by then, in order. `drained` is the driver's
report, after it saw the reap, that the output had nothing pending: every
byte the child wrote before it exited has been read (a pipe holds all of them
at the reap; Linux's PTY poll waits for its flush work). Before the reap it
means nothing and is ignored.

**Kills.** `kill false` is the polite stop (a PTY: SIGHUP and SIGCONT to the
terminal's job-control set, as `tmux kill-session`; a pipe: SIGTERM and
SIGCONT to the command's process group), `kill true` the SIGKILL. On Windows
both terminate the command's Job Object.

**Numbers** are `Nat`: times in milliseconds since the request, offsets and the
cap in bytes. Rust's `u64` `saturating_add` is `satAdd`.
-/

namespace Clu.Mux.Exec

open Clu

/-- `u64::MAX`, where Rust's `saturating_add` stops. -/
def u64Max : Nat := 18446744073709551615

/-- `u64::saturating_add`. -/
def satAdd (a b : Nat) : Nat := min (a + b) u64Max

/-! ## The request -/

/-- `ExecCfg`: the request's clock and limits. -/
structure Cfg where
  /-- When the command is stopped, in ms since the request: its timeout. -/
  deadline : Nat
  /-- How long the soft kill has before the hard kill, in ms. -/
  killGrace : Nat
  /-- How long output is still awaited after the reap, in ms. -/
  drainGrace : Nat
  /-- At most this many bytes of output are delivered. -/
  cap : Nat
  deriving DecidableEq, Repr

/-! ## What happens -/

/-- How the child ended, as `waitpid` reports it (Windows: always `exited`,
with the process's exit code). -/
inductive Status where
  | exited (code : Nat)
  | signaled (signal : Nat)
  deriving DecidableEq, Repr

/-- `ExecOutcome`. -/
inductive Outcome where
  | exited (code : Nat)
  | signaled (signal : Nat)
  | timedOut
  | cancelled
  | spawnFailed (error : Bytes)
  deriving DecidableEq, Repr

/-- The outcome a reap before the deadline ends in. -/
def Status.outcome : Status → Outcome
  | .exited c => .exited c
  | .signaled s => .signaled s

/-- Why the machine is stopping the command. -/
inductive Why where
  | deadline
  | cancel
  deriving DecidableEq, Repr

def Why.outcome : Why → Outcome
  | .deadline => .timedOut
  | .cancel => .cancelled

/-- A timeout or a cancel: the outcomes that kill the tree. -/
def Outcome.isStop : Outcome → Bool
  | .timedOut | .cancelled => true
  | _ => false

/-- `ExecEnd`: the outcome, and what the stream holds. -/
structure End where
  outcome : Outcome
  /-- Bytes delivered: the stream's length. -/
  total : Nat
  /-- Output past the cap was read and dropped. -/
  truncated : Bool
  /-- The output reached EOF, or was drained after the reap: the stream holds
  every byte the child wrote (up to the cap). -/
  complete : Bool
  deriving DecidableEq, Repr

/-- `ExecEvent`: what the driver observed. -/
inductive Event where
  /-- The child is running. -/
  | spawned
  /-- The child could not be started. -/
  | spawnFailed (error : Bytes)
  /-- Bytes read from the output. -/
  | chunk (bytes : Bytes)
  /-- The output reached EOF (on a PTY: EOF or EIO): no writer is left. -/
  | eof
  /-- After the reap, the output had nothing pending (see the module doc). -/
  | drained
  /-- The child was reaped. -/
  | exited (status : Status)
  /-- The caller cancelled. -/
  | cancel
  /-- A timer fired. -/
  | timer
  deriving DecidableEq, Repr

/-- `ExecEffect`: what the driver does. -/
inductive Effect where
  /-- Deliver `bytes` at offset `off` of the stream. -/
  | emit (off : Nat) (bytes : Bytes)
  /-- Signal the command's process tree: the soft kill, or the hard kill. -/
  | kill (hard : Bool)
  /-- Deliver the end. Nothing follows it. -/
  | finish (e : End)
  deriving DecidableEq, Repr

/-! ## The machine -/

/-- Where the exec is. -/
inductive Phase where
  /-- No child yet. A cancel that arrives meanwhile is kept, with its time. -/
  | spawning (cancelAt : Option Nat)
  /-- The child runs, or was reaped before the deadline and its output is
  being drained. -/
  | running
  /-- The tree got the soft kill because of `why`, decided at `since`. -/
  | stopping (why : Why) (since : Nat)
  /-- Finished with `outcome`. -/
  | ended (outcome : Outcome)
  deriving DecidableEq, Repr

/-- `ExecMachine`, field for field (the config aside). -/
structure St where
  phase : Phase
  /-- The child's status and when it was reaped. -/
  reaped : Option (Status × Nat)
  /-- The output is done: EOF, or drained after the reap. -/
  outDone : Bool
  /-- Bytes delivered so far: the next chunk's offset. -/
  off : Nat
  /-- Output past the cap was dropped. -/
  truncated : Bool
  deriving DecidableEq, Repr

/-- A request's machine, before the spawn. -/
def St.start : St := ⟨.spawning none, none, false, 0, false⟩

def isEnded : Phase → Bool
  | .ended _ => true
  | _ => false

/-- Output read from the child: what fits under the cap is delivered at the
current offset (nothing, for an empty chunk); the rest is dropped and marks
the stream truncated. -/
def output (cfg : Cfg) (s : St) (b : Bytes) : St × List Effect :=
  let kept := b.take (cfg.cap - s.off)
  ({ s with off := s.off + kept.length, truncated := s.truncated || decide (kept.length < b.length) },
    if kept = [] then [] else [.emit s.off kept])

/-- End with `o`. -/
def close (s : St) (o : Outcome) : St × List Effect :=
  ({ s with phase := .ended o }, [.finish ⟨o, s.off, s.truncated, s.outDone⟩])

/-- Until when output is still awaited after a reap at `r` before the
deadline: the drain grace, and never past the deadline's kill grace (I5). -/
def drainEnd (cfg : Cfg) (r : Nat) : Nat :=
  min (satAdd r cfg.drainGrace) (satAdd cfg.deadline cfg.killGrace)

/-- When a stop decided at `since` ends at the latest: the kill grace, or the
drain grace after the reap if that comes first. -/
def stopEnd (cfg : Cfg) (s : St) (since : Nat) : Nat :=
  match s.reaped with
  | some (_, r) => min (satAdd since cfg.killGrace) (satAdd r cfg.drainGrace)
  | none => satAdd since cfg.killGrace

/-- A stopping exec ends now: its time is up, or the child is reaped and its
output done. -/
def stopDue (cfg : Cfg) (s : St) (since now : Nat) : Bool :=
  decide (stopEnd cfg s since ≤ now) || (s.reaped.isSome && s.outDone)

/-- A stopping exec's due step: when it ends, the hard kill, then the end. -/
def advanceStop (cfg : Cfg) (s : St) (why : Why) (since now : Nat) : St × List Effect :=
  if stopDue cfg s since now then
    let c := close s why.outcome
    (c.1, .kill true :: c.2)
  else (s, [])

/-- Stop the command for `why`, decided at `since`: the soft kill now, and the
end too if it is already due. -/
def stop (cfg : Cfg) (s : St) (why : Why) (since now : Nat) : St × List Effect :=
  let a := advanceStop cfg { s with phase := .stopping why since } why since now
  (a.1, .kill false :: a.2)

/-- Whatever time alone has made due at `now`: the deadline (while the child
is unreaped), the end of the drain, the end of a stop. -/
def advance (cfg : Cfg) (s : St) (now : Nat) : St × List Effect :=
  match s.phase with
  | .running =>
    match s.reaped with
    | some (st, r) =>
      if s.outDone || decide (drainEnd cfg r ≤ now) then close s st.outcome else (s, [])
    | none => if cfg.deadline ≤ now then stop cfg s .deadline cfg.deadline now else (s, [])
  | .stopping why since => advanceStop cfg s why since now
  | _ => (s, [])

/-- An event's own effect on a spawned exec (after `advance`). A cancel stops
a running child; after the reap it only ends the wait for output; while
stopping it changes nothing. A second reap is ignored, and so is `drained`
before the reap. -/
def handle (cfg : Cfg) (s : St) (e : Event) (now : Nat) : St × List Effect :=
  match e with
  | .chunk b => output cfg s b
  | .eof => ({ s with outDone := true }, [])
  | .drained => (if s.reaped.isSome then { s with outDone := true } else s, [])
  | .exited st => (if s.reaped.isSome then s else { s with reaped := some (st, now) }, [])
  | .cancel =>
    match s.phase, s.reaped with
    | .running, none => stop cfg s .cancel now now
    | .running, some (st, _) => close s st.outcome
    | _, _ => (s, [])
  | _ => (s, [])

/-- A spawned exec's step: what is due by `now` first (so a late event can
never beat the deadline), then the event, then what it made due. -/
def live (cfg : Cfg) (s : St) (e : Event) (now : Nat) : St × List Effect :=
  let a := advance cfg s now
  if isEnded a.1.phase then a
  else
    let b := handle cfg a.1 e now
    let c := advance cfg b.1 now
    (c.1, a.2 ++ b.2 ++ c.2)

/-- The spawn went through: stop at once if a cancel came first (its time
decides which stop it is) or the deadline has passed, else run. -/
def begin (cfg : Cfg) (s : St) (cancelAt : Option Nat) (now : Nat) : St × List Effect :=
  match cancelAt with
  | some c =>
    if c < cfg.deadline then stop cfg s .cancel c now else stop cfg s .deadline cfg.deadline now
  | none =>
    if cfg.deadline ≤ now then stop cfg s .deadline cfg.deadline now
    else ({ s with phase := .running }, [])

/-- While the spawn is pending, the stop the exec would make: for a cancel
that came before the deadline, at the cancel's time; else for the deadline. -/
def spawnStop (cfg : Cfg) : Option Nat → Why × Nat
  | some c => if c < cfg.deadline then (.cancel, c) else (.deadline, cfg.deadline)
  | none => (.deadline, cfg.deadline)

/-- When a pending spawn is given up: that stop's kill grace after it. A
spawn that never comes back cannot hold the exec past it (I5). -/
def spawnBound (cfg : Cfg) (c : Option Nat) : Nat := satAdd (spawnStop cfg c).2 cfg.killGrace

/-- A pending spawn given up: its stop, already due, so the end comes at once
(no child is known yet; the driver kills one that turns up later). -/
def giveUp (cfg : Cfg) (s : St) (c : Option Nat) (now : Nat) : St × List Effect :=
  stop cfg s (spawnStop cfg c).1 (spawnStop cfg c).2 now

/-- `ExecMachine::step`. While the spawn is pending, the bound is looked at
first (a late event never beats it), then the event. -/
def step (cfg : Cfg) (s : St) (e : Event) (now : Nat) : St × List Effect :=
  match s.phase with
  | .ended _ => (s, [])
  | .spawning c =>
    if spawnBound cfg c ≤ now then giveUp cfg s c now
    else match e with
    | .spawnFailed err => close { s with outDone := true } (.spawnFailed err)
    | .spawned => begin cfg s c now
    | .cancel =>
      if spawnBound cfg (some (c.getD now)) ≤ now then giveUp cfg s (some (c.getD now)) now
      else ({ s with phase := .spawning (some (c.getD now)) }, [])
    | _ => (s, [])
  | _ => live cfg s e now

/-- `ExecMachine::next_wake`: when the timer must fire next. -/
def nextWake (cfg : Cfg) (s : St) : Option Nat :=
  match s.phase with
  | .running =>
    match s.reaped with
    | some (_, r) => some (drainEnd cfg r)
    | none => some cfg.deadline
  | .stopping _ since => some (stopEnd cfg s since)
  | .spawning c => some (spawnBound cfg c)
  | .ended _ => none

/-- `ExecMachine::end_by`: the latest the exec can end, whatever the command
does, once the driver fires the timer at each `nextWake` (I5). -/
def endBy (cfg : Cfg) (s : St) : Option Nat :=
  match s.phase with
  | .running =>
    match s.reaped with
    | some (_, r) => some (drainEnd cfg r)
    | none => some (satAdd cfg.deadline cfg.killGrace)
  | .stopping _ since => some (stopEnd cfg s since)
  | .spawning c => some (spawnBound cfg c)
  | .ended _ => none

/-- The state and every effect after a list of timed events. -/
def run (cfg : Cfg) : St → List (Event × Nat) → St × List Effect
  | s, [] => (s, [])
  | s, (e, t) :: es =>
    let a := step cfg s e t
    let b := run cfg a.1 es
    (b.1, a.2 ++ b.2)

/-- Every step's state, effects and next wake. -/
def trace (cfg : Cfg) : St → List (Event × Nat) → List (St × List Effect × Option Nat)
  | _, [] => []
  | s, (e, t) :: es =>
    let a := step cfg s e t
    (a.1, a.2, nextWake cfg a.1) :: trace cfg a.1 es

/-! ## The contract's outcome (I3), stated as a scan of the trace

It shares only the spawn bound (`spawnBound`, `spawnStop`) with the machine. -/

/-- How far a scan of the trace has got: before the spawn (with the first
cancel's time), watching the child, or decided. -/
inductive Scan where
  | before (cancelAt : Option Nat)
  | watching
  | decided (o : Outcome)
  deriving DecidableEq, Repr

/-- One event of the scan. Before the spawn: the spawn's bound passing decides
(for a cancel that came before the deadline, cancelled; else timed out); then
a spawn failure decides; the spawn decides on a cancel that came first (by its
time, the same way) or a passed deadline. After it: the first of the child's
reap, a cancel, and the deadline decides, the deadline counting as first for
any event at or past it. -/
def scanStep (cfg : Cfg) : Scan → Event × Nat → Scan
  | .decided o, _ => .decided o
  | .before c, (e, t) =>
    if spawnBound cfg c ≤ t then .decided (spawnStop cfg c).1.outcome
    else match e with
    | .spawnFailed err => .decided (.spawnFailed err)
    | .spawned =>
      match c with
      | some c => .decided (if c < cfg.deadline then .cancelled else .timedOut)
      | none => if cfg.deadline ≤ t then .decided .timedOut else .watching
    | .cancel =>
      if spawnBound cfg (some (c.getD t)) ≤ t then .decided (spawnStop cfg (some (c.getD t))).1.outcome
      else .before (some (c.getD t))
    | _ => .before c
  | .watching, (e, t) =>
    if cfg.deadline ≤ t then .decided .timedOut
    else match e with
      | .exited st => .decided st.outcome
      | .cancel => .decided .cancelled
      | _ => .watching

/-- The outcome the contract gives a trace: the first decisive event's. -/
def firstCause (cfg : Cfg) (es : List (Event × Nat)) : Option Outcome :=
  match es.foldl (scanStep cfg) (.before none) with
  | .decided o => some o
  | _ => none

/-! ## The REMOTE_EXEC mapping -/

/-- `RemoteExecState` (clud-remote-exec-fsm), the cross-device task FSM. -/
inductive RState where
  | created
  | sent
  | ack
  | wilco
  | executing
  | doneOk
  | doneNotOk
  | cancelRequested
  | cancelled
  | versionRejected
  deriving DecidableEq, Repr

def RState.all : List RState :=
  [.created, .sent, .ack, .wilco, .executing, .doneOk, .doneNotOk, .cancelRequested, .cancelled,
    .versionRejected]

/-- `RemoteExecState::is_terminal`. -/
def RState.terminal : RState → Bool
  | .doneOk | .doneNotOk | .cancelled | .versionRejected => true
  | _ => false

/-- `is_valid_transition`: the FSM's table. CANCEL_REQUESTED → DONE_OK is a
cancel that lost the race to the child's own `exit 0` (the outcome is the
exit). -/
def fsmValid (a b : RState) : Bool :=
  if a.terminal then false
  else if b = .doneNotOk then true
  else if b = .cancelRequested then true
  else if b = .cancelled then decide (a = .cancelRequested)
  else match a, b with
    | .created, .sent | .sent, .ack | .ack, .wilco | .wilco, .executing | .executing, .doneOk => true
    | .cancelRequested, .doneOk => true
    | _, _ => false

/-- The terminal REMOTE_EXEC frame an exec's outcome becomes: its state and
`exitCode`. A death by signal is `128 + signal`, the shell's `$?`. -/
def remoteExec : Outcome → RState × Nat
  | .exited 0 => (.doneOk, 0)
  | .exited c => (.doneNotOk, c)
  | .signaled s => (.doneNotOk, 128 + s)
  | .timedOut => (.doneNotOk, 124)
  | .cancelled => (.cancelled, 130)
  | .spawnFailed _ => (.doneNotOk, 1)

end Clu.Mux.Exec
