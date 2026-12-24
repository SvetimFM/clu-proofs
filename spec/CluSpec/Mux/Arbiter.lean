import CluSpec.Prelude.Bytes

/-!
# sessiond grid arbiter

Executable spec of the pure core that decides a shared session's terminal
size in `clud_mux` (`agent-rs/crates/clud-mux/src/mux.rs`): the resize lease
(`classify_resize`), the keyboard rule (`active_viewer`), the grid
(`grid_size`, with its 2×2 floor `clamp_grid`), the next owner when the owner
leaves (`largest_viewer`), and the capacity rule (`admits_create`).

**The contract:**

* *Someone has typed* → the grid is the last typist's size (tmux
  `window-size latest`). A typist is a binding viewer with a keystroke on
  record; the latest keystroke wins, ties on the larger id, so no map order
  can pick the grid.
* *Nobody has typed* → the per-axis MIN over the owner and every binding
  follower past its join grace. A size-less (non-binding) viewer never
  constrains the grid; a follower inside its grace does not yet.
* No grid is under `minGridDim` on either axis: vt100 0.15.2 panics when a
  line wraps on a 1-row grid.
* The lease rate-limits *when* a non-owner's resize recomputes, never *which*
  size wins.
* The next owner is the binding viewer with the largest area, ties on the
  larger id: no map order decides it.

**The map.** A Rust `HashMap<String, ViewerSize>` is a list of
`(id, viewer)` entries with no repeated id, in any order. Every function here
is invariant under reordering it (`ArbiterProofs`), so the order the list
happens to have loses nothing. Ids are the UTF-8 bytes of the Rust `String`,
ordered as Rust orders `str`: bytewise, a proper prefix first (`bytesLt`).

**Numbers** are `Nat`. Rust's `u64` `saturating_add` is `satAdd`, its
`saturating_sub` is `Nat` subtraction, and sizes are `u16`.
-/

namespace Clu.Mux.Arbiter

open Clu

/-! ## Constants -/

/-- `RESIZE_OWNER_LEASE_MS`. -/
def leaseMs : Nat := 400

/-- `VIEWER_JOIN_GRACE_MS`. -/
def graceMs : Nat := 800

/-- `MIN_GRID_DIM`: the smallest grid on either axis. -/
def minGridDim : Nat := 2

/-- `MAX_CONCURRENT`: the most shells the registry holds. -/
def maxConcurrent : Nat := 64

/-- `u64::MAX`, where Rust's `saturating_add` stops. -/
def u64Max : Nat := 18446744073709551615

/-- `u64::saturating_add`. -/
def satAdd (a b : Nat) : Nat := min (a + b) u64Max

/-! ## Ids -/

/-- Rust's order on `str`: bytewise lexicographic, a proper prefix first. -/
def bytesLt : Bytes → Bytes → Bool
  | [], [] => false
  | [], _ :: _ => true
  | _ :: _, [] => false
  | a :: as, b :: bs => decide (a.toNat < b.toNat) || (decide (a.toNat = b.toNat) && bytesLt as bs)

/-! ## Viewers -/

/-- `ViewerSize`, field for field. -/
structure Viewer where
  cols : Nat
  rows : Nat
  /-- When the viewer (re)attached, in ms on the registry's monotonic clock;
  starts its join grace. -/
  joinedAt : Nat
  /-- `false`: attached without a size (a peek). It never constrains the
  grid, never owns it by size, and never takes it by typing. -/
  binding : Bool
  /-- When it last typed, in ms on the same clock; `0` = never typed. -/
  lastInput : Nat
  deriving DecidableEq, Repr

abbrev Entry := Bytes × Viewer

/-- A viewer map: at most one entry per id (`(keys m).Nodup`), in any order. -/
abbrev Viewers := List Entry

def keys (m : Viewers) : List Bytes := m.map (·.1)

/-- `HashMap::get`. -/
def lookup (k : Bytes) : Viewers → Option Viewer
  | [] => none
  | e :: m => if e.1 = k then some e.2 else lookup k m

/-- `HashMap::remove`. -/
def erase (k : Bytes) (m : Viewers) : Viewers := m.filter (fun e => e.1 != k)

/-- `HashMap::insert`: the entry for `k` is `v` afterwards; where it sits in
the list is immaterial. -/
def upsert (k : Bytes) (v : Viewer) (m : Viewers) : Viewers := (k, v) :: erase k m

/-! ## Lease -/

/-- `ResizeOutcome`. -/
inductive Outcome
  /-- Recompute and apply; the resizer takes the grid and a fresh lease. -/
  | claim
  /-- A non-owner inside its join grace: recompute, but it takes nothing. -/
  | grace
  /-- A non-owner past its grace while the lease is warm: no recompute now. -/
  | suppress
  deriving DecidableEq, Repr

/-- Inside the join grace (`now.saturating_sub(joined) < VIEWER_JOIN_GRACE_MS`). -/
def inGrace (now joinedAt : Nat) : Bool := decide (now - joinedAt < graceMs)

/-- `classify_resize`. -/
def classifyResize (isOwner : Bool) (now joinedAt leaseUntil : Nat) : Outcome :=
  if !isOwner && inGrace now joinedAt then .grace
  else if isOwner || decide (leaseUntil ≤ now) then .claim
  else .suppress

/-! ## Maximum by a strict order -/

/-- The element no other beats, scanning left to right (`Iterator::max_by`
with a strict comparison: an element replaces the best only if it beats it). -/
def argmax {α : Type} (beats : α → α → Bool) : List α → Option α
  | [] => none
  | x :: xs => some (xs.foldl (fun b y => if beats y b then y else b) x)

/-! ## The keyboard -/

/-- A typist: a binding viewer with a keystroke on record. -/
def typist (e : Entry) : Bool := e.2.binding && decide (0 < e.2.lastInput)

/-- `a` typed after `b`: a later keystroke, or the same instant and the
larger id. -/
def typedAfter (a b : Entry) : Bool :=
  decide (b.2.lastInput < a.2.lastInput) ||
    (decide (a.2.lastInput = b.2.lastInput) && bytesLt b.1 a.1)

/-- The entry of `active_viewer`. -/
def activeEntry (m : Viewers) : Option Entry := argmax typedAfter (m.filter typist)

/-- `active_viewer`: the id of the viewer that typed last, if any has. -/
def activeViewer (m : Viewers) : Option Bytes := (activeEntry m).map (·.1)

/-! ## The grid -/

/-- `clamp_grid`: each axis raised to `minGridDim`. -/
def clampGrid (g : Nat × Nat) : Nat × Nat := (max g.1 minGridDim, max g.2 minGridDim)

/-- A follower that constrains the MIN at `now`: not the owner, binding, and
past its join grace. -/
def binds (owner : Bytes) (now : Nat) (e : Entry) : Bool :=
  e.1 != owner && e.2.binding && !inGrace now e.2.joinedAt

/-- One step of the per-axis MIN. -/
def minGrid (g : Nat × Nat) (e : Entry) : Nat × Nat := (min g.1 e.2.cols, min g.2 e.2.rows)

/-- The grid before the floor. -/
def rawGrid (m : Viewers) (owner : Bytes) (now : Nat) : Option (Nat × Nat) :=
  match activeEntry m with
  | some a => some (a.2.cols, a.2.rows)
  | none =>
    match lookup owner m with
    | none => none
    | some o =>
      if o.binding then some ((m.filter (binds owner now)).foldl minGrid (o.cols, o.rows))
      else none

/-- `grid_size`: `none` when nobody has typed and the owner is absent or
size-less (the caller then echoes the PTY's size and resizes nothing). -/
def gridSize (m : Viewers) (owner : Bytes) (now : Nat) : Option (Nat × Nat) :=
  (rawGrid m owner now).map clampGrid

/-- The instants at which `gridSize` can change with no event: each binding
follower's grace expiry (`joined_at.saturating_add(VIEWER_JOIN_GRACE_MS)`). -/
def graceDeadlines (owner : Bytes) (m : Viewers) : List Nat :=
  (m.filter (fun e => e.1 != owner && e.2.binding)).map (fun e => satAdd e.2.joinedAt graceMs)

/-! ## The next owner -/

def area (v : Viewer) : Nat := v.cols * v.rows

/-- `a` outranks `b` as the next owner: binding first, then the larger area,
then the larger id. -/
def outranks (a b : Entry) : Bool :=
  (a.2.binding && !b.2.binding) ||
    (a.2.binding == b.2.binding &&
      (decide (area b.2 < area a.2) || (decide (area a.2 = area b.2) && bytesLt b.1 a.1)))

def largestEntry (m : Viewers) : Option Entry := argmax outranks m

/-- `largest_viewer`: the id of the entry that outranks every other; the empty
id for an empty map. -/
def largestViewer (m : Viewers) : Bytes := ((largestEntry m).map (·.1)).getD []

/-! ## Capacity -/

/-- `admits_create`: a create for a name not yet live is admitted iff the live
sessions plus the creates in flight stay below the cap. It never evicts. -/
def admitsCreate (live inFlight cap : Nat) : Bool := decide (live + inFlight < cap)

end Clu.Mux.Arbiter
