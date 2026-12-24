import CluSpec.Mux.Arbiter

/-!
# sessiond viewer slot: the per-session state machine

Executable spec of `clud_mux::mux::SlotArbiter::step` and `next_wake`, the
state machine the registry (`registry.rs` `NativeSessionMux`) drives for each
session: viewers attach, detach, type and resize; the arbiter decides the
grid, resizes the PTY and echoes the size to every viewer.

`step s e now` is the new state and its effects: at most one PTY resize and at
most one SIZE echo `(cols, rows, viewers)`. The registry performs the effects
and nothing else; the ring and the input queue are outside this machine.

**Convergence.** `gridSize` changes with time alone when a
follower's join grace ends, and a resize suppressed inside the lease stores
its size without recomputing. Either would leave the PTY at a stale size until
some unrelated event. So the registry arms a timer for `nextWake`, and the
timer's `settle` event recomputes: every follower's grace expiry, and the
lease's expiry after a suppressed resize (`deferred`).

**The empty id.** `[]` means "unattributed" on the wire (a WRITE with no
viewer behind it) and "no owner" in the slot, so it is never a viewer: ATTACH
refuses it, and an unattributed WRITE changes nothing
(`reachable_no_empty_viewer`, `unattributed_write_inert`).
-/

namespace Clu.Mux.Slot

open Clu Clu.Mux.Arbiter

/-- `SlotArbiter`, field for field. -/
structure Slot where
  viewers : Viewers
  /-- The owner: exempt from grace, seeds the MIN, holds the lease. `[]`
  when there are no viewers. -/
  owner : Bytes
  leaseUntil : Nat
  /-- The last grid the PTY was resized to (`none`: never). -/
  lastApplied : Option (Nat × Nat)
  /-- The viewer count of the last echo (`none`: never). -/
  lastEchoed : Option Nat
  /-- The PTY's size: its spawn size, then every grid applied. Kept when the
  viewers leave; it is what a size-less viewer is told. -/
  ptySize : Nat × Nat
  /-- A suppressed resize stored a size the grid has not been recomputed
  with; the lease's expiry recomputes it. -/
  deferred : Bool
  deriving DecidableEq, Repr

/-- A new session's slot, at its spawn size (floored, as the PTY is). -/
def Slot.fresh (pty : Nat × Nat) : Slot := ⟨[], [], 0, none, none, clampGrid pty, false⟩

/-- What the registry does after a step. -/
structure Effects where
  /-- Resize the PTY and the reattach grid to `(cols, rows)`. -/
  resize : Option (Nat × Nat) := none
  /-- Tell every viewer the grid: `(cols, rows, viewers)`. -/
  echo : Option (Nat × Nat × Nat) := none
  deriving DecidableEq, Repr

/-- Nothing to do. -/
def none' : Effects := {}

/-- The owner is a viewer with a size. -/
def ownerBinds (s : Slot) : Bool :=
  match lookup s.owner s.viewers with
  | some o => o.binding
  | none => false

/-- The owner is size-less only while every viewer is (I5): when the owner
has no size and some viewer has one, the grid goes to the viewer that
outranks the rest (`largestViewer`: binding first), with a cold lease. A
size-less owner would otherwise hold the grid (`gridSize` → `none`) against a
viewer that has a size — one that got it by RESIZE, after attaching
size-less, never took it. -/
def normalize (s : Slot) : Slot :=
  if ownerBinds s = false ∧ s.viewers.any (·.2.binding) = true then
    { s with owner := largestViewer s.viewers, leaseUntil := 0 }
  else s

/-- Recompute the grid at `now`, resize the PTY if the grid changed, and echo
if the grid or the viewer count changed. A slot without viewers is left
alone. -/
def recompute (s : Slot) (now : Nat) : Slot × Effects :=
  if s.viewers = [] then (s, none')
  else
    match gridSize s.viewers s.owner now with
    | none =>
      ({ s with deferred := false, lastEchoed := some s.viewers.length },
        if s.lastEchoed = some s.viewers.length then none'
        else { echo := some (s.ptySize.1, s.ptySize.2, s.viewers.length) })
    | some g =>
      ({ s with deferred := false, lastApplied := some g,
                ptySize := if s.lastApplied = some g then s.ptySize else g,
                lastEchoed := some s.viewers.length },
        { resize := if s.lastApplied = some g then none else some g,
          echo := if s.lastApplied = some g ∧ s.lastEchoed = some s.viewers.length then none
                  else some (g.1, g.2, s.viewers.length) })

/-- `apply_owner_size_locked`: settle the owner (`normalize`), then recompute. -/
def apply (s : Slot) (now : Nat) : Slot × Effects := recompute (normalize s) now

/-- `reset_viewing_state`: no viewers, no owner, no lease, nothing applied or
echoed. The PTY keeps its size. -/
def reset (s : Slot) : Slot :=
  { s with viewers := [], owner := [], leaseUntil := 0, lastApplied := none, lastEchoed := none,
           deferred := false }

/-- The event the registry feeds `SlotArbiter::step`. -/
inductive Event
  /-- ATTACH: a viewer joins (or re-joins) at a size. The empty id is
  refused. -/
  | attach (conn : Bytes) (cols rows : Nat) (binding : Bool)
  /-- DETACH_VIEWER: one viewer leaves. -/
  | detachViewer (conn : Bytes)
  /-- DETACH: every viewer leaves. -/
  | detach
  /-- WRITE: input attributed to `conn` (`[]` when unattributed). -/
  | write (conn : Bytes)
  /-- RESIZE: a viewer reports a new size. -/
  | resize (conn : Bytes) (cols rows : Nat)
  /-- The settle timer, armed for `nextWake`. -/
  | settle
  deriving DecidableEq, Repr

/-- The (re)joining viewer's entry: its size and binding as reported, a fresh
join grace, and its typist standing kept (a page refresh must not hand the
grid to an idle co-viewer). -/
def joiner (s : Slot) (conn : Bytes) (cols rows : Nat) (binding : Bool) (now : Nat) : Viewer :=
  ⟨cols, rows, now, binding, ((lookup conn s.viewers).map (·.lastInput)).getD 0⟩

/-- ATTACH renews the lease: the owner re-attaching at a new size. -/
def renewsLease (s : Slot) (conn : Bytes) (cols rows : Nat) : Bool :=
  decide (s.owner = conn) && match lookup conn s.viewers with
    | none => true
    | some p => !(decide (p.cols = cols) && decide (p.rows = rows))

/-- ATTACH: record the viewer; the first one owns the grid, and the owner
re-attaching at a new size renews the lease; recompute. (A sized viewer
joining while the owner is size-less takes the grid in `normalize`.) -/
def attach (s : Slot) (conn : Bytes) (cols rows : Nat) (binding : Bool) (now : Nat) :
    Slot × Effects :=
  let vs := upsert conn (joiner s conn cols rows binding now) s.viewers
  apply
    (if s.viewers = [] then { s with viewers := vs, owner := conn, leaseUntil := 0 }
     else if renewsLease s conn cols rows then { s with viewers := vs, leaseUntil := satAdd now leaseMs }
     else { s with viewers := vs }) now

/-- DETACH_VIEWER. The last viewer leaving resets the slot; the owner leaving
hands the grid to the entry that outranks the rest, with a cold lease. -/
def detachViewer (s : Slot) (conn : Bytes) (now : Nat) : Slot × Effects :=
  let vs := erase conn s.viewers
  if vs = [] then (reset s, none')
  else if s.owner = conn then
    apply { s with viewers := vs, owner := largestViewer vs, leaseUntil := 0 } now
  else apply { s with viewers := vs } now

/-- WRITE. The writer's keystroke is recorded (never as `0`, which means
"never typed"). The grid is recomputed unless the writer was the last typist
and still is: that is every keystroke of the person working, and the grid is
their size either way. -/
def write (s : Slot) (conn : Bytes) (now : Nat) : Slot × Effects :=
  match lookup conn s.viewers with
  | none => (s, none')
  | some v =>
    let vs := upsert conn { v with lastInput := max now 1 } s.viewers
    let s1 := { s with viewers := vs }
    if decide (activeViewer s.viewers = some conn) && decide (activeViewer vs = some conn) then
      (s1, none')
    else apply s1 now

/-- A size with a zero on either axis is no size opinion (the daemon's CREATE
rule): ATTACH at such a size is size-less, and RESIZE to one is ignored. -/
def hasSize (cols rows : Nat) : Bool := decide (0 < cols) && decide (0 < rows)

/-- The slot after RESIZE has stored `p`'s new size, before the lease decides:
the viewer is binding now, and the owner is settled (`normalize`) — so a
viewer whose first size arrives by RESIZE under a size-less owner owns the
grid and claims. -/
def resized (s : Slot) (conn : Bytes) (p : Viewer) (cols rows : Nat) : Slot :=
  normalize { s with viewers := upsert conn { p with cols := cols, rows := rows, binding := true } s.viewers }

/-- RESIZE. Only an attached viewer can resize, a size with a zero is no size
opinion, and a sized viewer re-sending its size is a no-op. Any other size is
stored and makes the viewer binding, and that includes a size-less viewer
reporting the very size it was attached with, which until then was only a
default; the lease decides whether the grid is recomputed now. -/
def resize (s : Slot) (conn : Bytes) (cols rows : Nat) (now : Nat) : Slot × Effects :=
  match lookup conn s.viewers with
  | none => (s, none')
  | some p =>
    if !hasSize cols rows || (p.binding && (decide (p.cols = cols) && decide (p.rows = rows))) then (s, none')
    else
      let s1 := resized s conn p cols rows
      match classifyResize (decide (s1.owner = conn)) now p.joinedAt s1.leaseUntil with
      | .grace => apply s1 now
      | .claim => apply { s1 with owner := conn, leaseUntil := satAdd now leaseMs } now
      | .suppress => ({ s1 with deferred := true }, none')

/-- `SlotArbiter::step`. ATTACH with the empty id changes nothing: it
means "unattributed", so admitting it would make an unattributed WRITE its
keystroke. -/
def step (s : Slot) : Event → Nat → Slot × Effects
  | .attach c w h b, now => if c = [] then (s, none') else attach s c w h (b && hasSize w h) now
  | .detachViewer c, now => detachViewer s c now
  | .detach, _ => (reset s, none')
  | .write c, now => write s c now
  | .resize c w h, now => resize s c w h now
  | .settle, now => apply s now

/-- The smallest of a list. -/
def minOf : List Nat → Option Nat
  | [] => none
  | x :: xs => some (xs.foldl min x)

/-- `SlotArbiter::next_wake`: when the settle timer must fire next. The
earliest future grace expiry of a binding follower, and, after a suppressed
resize, the lease's expiry. `none`: nothing can change without an event. -/
def nextWake (s : Slot) (now : Nat) : Option Nat :=
  minOf ((graceDeadlines s.owner s.viewers).filter (fun d => decide (now < d)) ++
    (if s.deferred then [s.leaseUntil] else []))

/-- The state after a list of timed events. -/
def run (s : Slot) (es : List (Event × Nat)) : Slot := es.foldl (fun s e => (step s e.1 e.2).1) s

/-- Every step's state, effects and next wake, from `s`. -/
def trace (s : Slot) : List (Event × Nat) → List (Slot × Effects × Option Nat)
  | [] => []
  | (e, now) :: es =>
    let r := step s e now
    (r.1, r.2, nextWake r.1 now) :: trace r.1 es

end Clu.Mux.Slot
