/-!
# The input-stall signal ("not responding")

Executable spec of `clud_mux::stall::InputStall::observe`: one terminal's
stall state, fed one look at its input queue per LIST probe, and the time it
reports — how long typed input has waited while the terminal is in raw mode
and the program read none of it. sessiond sends that time in LIST's v9 stall
block (`CluSpec.Mux.Proto`); the dashboard calls the program "not responding"
from 5 s.

A look is what `clud_session_pty::SessionPty::input_queue` reads (`Queue`):
whether canonical mode is off (`raw`), how many typed bytes wait unread, how
many sessiond has written to the terminal so far, and whether the queue is
saturated past what the kernel shows (Linux: n_tty's 4095-byte buffer full,
more possibly waiting in the flip buffer) — or `none` when the OS would not
say. Reading those from the kernel is not covered here (surface
`transport.sessiond-foreground-probe`, excluded). Progress is bytes consumed,
`written - unread`: it grows exactly when the program reads, whatever is typed
meanwhile (`consumed_typing`). Time is the daemon's monotonic clock in ms (Rust
`Instant`); a look older than the stall's start reads 0, as Rust's
`saturating_duration_since` does and `Nat` subtraction here does.

**The contract** (`StallProofs`):

* canonical mode, an empty queue or no look is never a stall, and clears the
  state (`observe_none`, `observe_not_raw`, `observe_empty`);
* the first look at waiting input starts a stall at 0 (`observe_first`), and so
  does a look at which the program has consumed more than at the one before,
  or whose queue is saturated (`observe_progress`);
* otherwise the stall runs on from its start, its mark unlowered
  (`observe_keeps`), and only then is what is reported not 0 (`observe_pos`);
* over a trace: a program that never reads — however much more is typed at it
  — reports, at every look, the time since the input was first seen
  (`run_stuck`); one that reads — whenever input waits, it consumed some since
  the look before — reports 0 throughout (`run_reading`); and a terminal in
  canonical mode, or with nothing waiting, reports 0 throughout (`run_quiet`).
-/

namespace Clu.Mux.Stall

/-- `clud_session_pty::InputQueue`: canonical mode off, the bytes waiting, the
bytes written so far, and whether more may wait unseen. -/
structure Queue where
  raw : Bool
  unread : Nat
  written : Nat
  saturated : Bool
  deriving DecidableEq, Repr

/-- `stall::consumed`: what the program has read of what was written. -/
def Queue.consumed (q : Queue) : Nat := q.written - q.unread

/-- `InputStall`: what the program had consumed at the last look, and when
the stall began (`none`: no stall). -/
structure State where
  lastConsumed : Nat
  since : Option Nat
  deriving DecidableEq, Repr

/-- `InputStall::default()`: no stall. -/
def State.clear : State := ⟨0, none⟩

/-- `InputStall::stalled`. -/
def State.stalled (s : State) : Bool := s.since.isSome

/-- Input is waiting for a raw-mode reader. -/
def Queue.waiting (q : Queue) : Bool := q.raw && 0 < q.unread

/-- The program shows no sign of reading since a look at which it had consumed
`last`: no more consumed, and nothing hidden. -/
def Queue.idleSince (q : Queue) (last : Nat) : Bool := q.consumed ≤ last && !q.saturated

/-- `InputStall::observe`: the next state, and the stall reported at `now`.
An idle look never lowers a running stall's mark (`lastConsumed`): a look that
undercounts what was consumed (a byte the kernel took a moment before the
writer counted it) must not make the next, true look read as a read. -/
def observe (s : State) (q : Option Queue) (now : Nat) : State × Nat :=
  match q with
  | some q =>
    if q.waiting then
      let (since, last) := match s.since with
        | some t => if q.idleSince s.lastConsumed then (t, s.lastConsumed) else (now, q.consumed)
        | none => (now, q.consumed)
      (⟨last, some since⟩, now - since)
    else (State.clear, 0)
  | none => (State.clear, 0)

/-- The stalls a sequence of looks reports, in order. -/
def run : State → List (Option Queue × Nat) → List Nat
  | _, [] => []
  | s, (q, t) :: obs => (observe s q t).2 :: run (observe s q t).1 obs

/-- Whether a stall is running after each look of a sequence. -/
def stalledAfter : State → List (Option Queue × Nat) → List Bool
  | _, [] => []
  | s, (q, t) :: obs => (observe s q t).1.stalled :: stalledAfter (observe s q t).1 obs

end Clu.Mux.Stall
