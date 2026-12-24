import CluSpec.Mux.Stall

/-!
# The input-stall signal: properties

Stated from the contract (clud-mux `stall.rs`): a stall is typed input left
waiting for a raw-mode reader that consumes none of it, measured from when it
was first seen; canonical mode, an empty queue, a saturated one and a program
that reads are never one.
-/

namespace Clu.Mux.Stall

/-! ## One look -/

theorem observe_none (s : State) (now : Nat) : observe s none now = (State.clear, 0) := rfl

/-- Nothing waiting for a raw-mode reader clears the state and reports 0. -/
theorem observe_idle (s : State) (q : Queue) (now : Nat) (h : q.waiting = false) :
    observe s (some q) now = (State.clear, 0) := by
  simp [observe, h]

/-- Canonical mode never counts: typing ahead while `make` runs is normal. -/
theorem observe_not_raw (s : State) (q : Queue) (now : Nat) (h : q.raw = false) :
    observe s (some q) now = (State.clear, 0) :=
  observe_idle s q now (by simp [Queue.waiting, h])

/-- A drained queue clears the state. -/
theorem observe_empty (s : State) (q : Queue) (now : Nat) (h : q.unread = 0) :
    observe s (some q) now = (State.clear, 0) :=
  observe_idle s q now (by simp [Queue.waiting, h])

/-- The first look at waiting input starts a stall, and reports 0. -/
theorem observe_first (s : State) (q : Queue) (now : Nat) (hs : s.since = none)
    (hw : q.waiting = true) : observe s (some q) now = (⟨q.consumed, some now⟩, 0) := by
  simp [observe, hw, hs]

/-- Progress — more consumed than at the look before, or a saturated queue
that may hide a read — starts the stall over, and reports 0. -/
theorem observe_progress (s : State) (q : Queue) (now t : Nat) (hs : s.since = some t)
    (hw : q.waiting = true) (hp : s.lastConsumed < q.consumed ∨ q.saturated = true) :
    observe s (some q) now = (⟨q.consumed, some now⟩, 0) := by
  have hi : q.idleSince s.lastConsumed = false := by
    rcases hp with hp | hp
    · have : ¬ q.consumed ≤ s.lastConsumed := by omega
      simp [Queue.idleSince, this]
    · simp [Queue.idleSince, hp]
  simp [observe, hw, hs, hi]

/-- Nothing more consumed, and nothing hidden, at a running stall: it runs on
from its start, and its mark stays where it was — an undercounting look never
lowers it. -/
theorem observe_keeps (s : State) (q : Queue) (now t : Nat) (hs : s.since = some t)
    (hw : q.waiting = true) (hk : q.consumed ≤ s.lastConsumed) (hsat : q.saturated = false) :
    observe s (some q) now = (⟨s.lastConsumed, some t⟩, now - t) := by
  have hi : q.idleSince s.lastConsumed = true := by simp [Queue.idleSince, hk, hsat]
  simp [observe, hw, hs, hi]

/-- Typing more at a program consumes nothing: written and unread grow by the
same bytes. -/
theorem consumed_typing (r sat : Bool) (u w k : Nat) :
    (Queue.mk r (u + k) (w + k) sat).consumed = (Queue.mk r u w sat).consumed := by
  simp only [Queue.consumed]
  omega

/-- Only a running stall, seen again with nothing more consumed and nothing
hidden, reports a time, and that time is since the stall's start: a first
look, progress, a saturated queue, canonical mode and no look all report 0. -/
theorem observe_pos (s : State) (q : Option Queue) (now : Nat)
    (h : 0 < (observe s q now).2) :
    ∃ t q', s.since = some t ∧ q = some q' ∧ q'.waiting = true ∧
      q'.consumed ≤ s.lastConsumed ∧ q'.saturated = false ∧
      t < now ∧ (observe s q now).2 = now - t := by
  cases q with
  | none => simp [observe] at h
  | some q' =>
    cases hw : q'.waiting with
    | false => rw [observe_idle s q' now hw] at h; simp at h
    | true =>
      cases hs : s.since with
      | none => rw [observe_first s q' now hs hw] at h; simp at h
      | some t =>
        by_cases hk : q'.consumed ≤ s.lastConsumed ∧ q'.saturated = false
        · rw [observe_keeps s q' now t hs hw hk.1 hk.2] at h ⊢
          exact ⟨t, q', rfl, rfl, hw, hk.1, hk.2, by simp at h; omega, rfl⟩
        · have hp : s.lastConsumed < q'.consumed ∨ q'.saturated = true := by
            by_cases hc : q'.consumed ≤ s.lastConsumed
            · right; cases hsat : q'.saturated <;> simp_all
            · left; omega
          rw [observe_progress s q' now t hs hw hp] at h; simp at h

/-- After a look, a stall is running exactly when input is waiting for a
raw-mode reader. -/
theorem observe_stalled (s : State) (q : Option Queue) (now : Nat) :
    (observe s q now).1.stalled = (q.map Queue.waiting).getD false := by
  cases q with
  | none => rfl
  | some q =>
    cases hw : q.waiting with
    | false => rw [observe_idle s q now hw]; simp [State.stalled, State.clear, hw]
    | true => simp [observe, hw, State.stalled]

/-! ## Traces -/

/-- A program that never reads: every look finds input waiting for a raw-mode
reader, nothing hidden, and no more consumed than at the look before (typing
more is not reading: `consumed_typing`). -/
def Stuck : Nat → List (Option Queue × Nat) → Prop
  | _, [] => True
  | c, (some q, _) :: obs =>
    q.waiting = true ∧ q.consumed ≤ c ∧ q.saturated = false ∧ Stuck c obs
  | _, (none, _) :: _ => False

theorem run_stuck_from (c t0 : Nat) (obs : List (Option Queue × Nat)) (h : Stuck c obs) :
    run ⟨c, some t0⟩ obs = obs.map (fun o => o.2 - t0) := by
  induction obs generalizing c with
  | nil => rfl
  | cons o obs ih =>
    obtain ⟨q, t⟩ := o
    cases q with
    | none => exact h.elim
    | some q =>
      obtain ⟨hw, hk, hsat, hr⟩ := h
      simp only [run, List.map_cons]
      rw [observe_keeps ⟨c, some t0⟩ q t t0 rfl hw hk hsat, ih c hr]

/-- Input first seen at `t0` and never read. Every later look reports the time
since `t0`, however much more is typed. -/
theorem run_stuck (q : Queue) (t0 : Nat) (obs : List (Option Queue × Nat))
    (hw : q.waiting = true) (h : Stuck q.consumed obs) :
    run State.clear ((some q, t0) :: obs) = 0 :: obs.map (fun o => o.2 - t0) := by
  simp only [run]
  rw [observe_first State.clear q t0 rfl hw, run_stuck_from q.consumed t0 obs h]

/-- A program that reads: whenever input is waiting at a look, the look before
found none, or the program has consumed more since (or the queue is saturated,
and may hide that). `p` is what it had consumed at the look before, `none`
when nothing was waiting then. -/
def Reading : Option Nat → List (Option Queue × Nat) → Prop
  | _, [] => True
  | p, (some q, _) :: obs =>
    (q.waiting = true → ∀ c, p = some c → c < q.consumed ∨ q.saturated = true) ∧
      Reading (if q.waiting then some q.consumed else none) obs
  | _, (none, _) :: obs => Reading none obs

theorem run_reading_from (s : State) (p : Option Nat) (obs : List (Option Queue × Nat))
    (hs : (p = none ∧ s.since = none) ∨ ∃ u t, p = some u ∧ s = ⟨u, some t⟩)
    (h : Reading p obs) : run s obs = obs.map (fun _ => 0) := by
  induction obs generalizing s p with
  | nil => rfl
  | cons o obs ih =>
    obtain ⟨q, t⟩ := o
    cases q with
    | none =>
      simp only [run, List.map_cons, observe_none]
      rw [ih State.clear none (Or.inl ⟨rfl, rfl⟩) h]
    | some q =>
      obtain ⟨hlt, hr⟩ := h
      cases hw : q.waiting with
      | false =>
        simp only [hw, Bool.false_eq_true, ite_false] at hr
        simp only [run, List.map_cons, observe_idle s q t hw]
        rw [ih State.clear none (Or.inl ⟨rfl, rfl⟩) hr]
      | true =>
        simp only [hw, ite_true] at hr
        have ho : observe s (some q) t = (⟨q.consumed, some t⟩, 0) := by
          rcases hs with ⟨-, hs⟩ | ⟨c, t', rfl, rfl⟩
          · exact observe_first s q t hs hw
          · exact observe_progress ⟨c, some t'⟩ q t t' rfl hw (hlt hw c rfl)
        simp only [run, List.map_cons, ho]
        rw [ih ⟨q.consumed, some t⟩ (some q.consumed) (Or.inr ⟨q.consumed, t, rfl, rfl⟩) hr]

/-- A program that reads what is typed at it never reports a stall. -/
theorem run_reading (obs : List (Option Queue × Nat)) (h : Reading none obs) :
    run State.clear obs = obs.map (fun _ => 0) :=
  run_reading_from State.clear none obs (Or.inl ⟨rfl, rfl⟩) h

/-- A terminal in canonical mode, or with nothing waiting, never reports a
stall, whatever the state before. -/
theorem run_quiet (s : State) (obs : List (Option Queue × Nat))
    (h : ∀ o ∈ obs, ∀ q, o.1 = some q → q.waiting = false) :
    run s obs = obs.map (fun _ => 0) := by
  induction obs generalizing s with
  | nil => rfl
  | cons o obs ih =>
    obtain ⟨q, t⟩ := o
    have hrest : ∀ o ∈ obs, ∀ q, o.1 = some q → q.waiting = false :=
      fun o ho => h o (List.mem_cons_of_mem _ ho)
    cases q with
    | none =>
      simp only [run, List.map_cons, observe_none]
      rw [ih State.clear hrest]
    | some q =>
      have hw := h (some q, t) List.mem_cons_self q rfl
      simp only [run, List.map_cons, observe_idle s q t hw]
      rw [ih State.clear hrest]

end Clu.Mux.Stall
