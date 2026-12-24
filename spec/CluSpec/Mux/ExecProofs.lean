import CluSpec.Mux.Exec

/-!
# The exec op: properties

Stated from the contract (invariants I1–I8 and the REMOTE_EXEC mapping), not
read off the implementation. Over every trace, from `St.start`:

* I1, one ending: `shaped_run`, `finish_last`, `run_ended_stable`.
* I2, contiguous offsets: `contig_run`, `finish_records`.
* I3, exit fidelity: `finish_outcome` (the outcome is the contract's
  `firstCause`), `exited_exact` (what an exit code means).
* I4, completeness: `output_exact_open`, `output_exact`,
  `ending_step_emits_nothing`, `natural_incomplete_due`, `outDone_step`.
* I5, bounded completion: `endBy_le_deadline`, `endBy_le_reap`,
  `endBy_le_cancel`, `ends_at_endBy`, `ends_after_deadline`,
  `late_spawn_ends` (a spawn that never comes back), `nextWake_le_endBy`,
  `timer_early_idle`.
* I6, tree kill: `stop_outcome_killed`, `natural_outcome_unkilled`,
  `kill_soft_when`, `kill_hard_due`.
* I8, no sentinels: `control_ignores_output`, `firstCause_ignores_output`.
* The REMOTE_EXEC mapping: `remoteExec_terminal`, `remoteExec_doneOk_iff`,
  `remoteExec_cancelled_iff`, `remoteExec_code`, `remoteExec_valid`,
  `remoteExec_after_cancel_request` and `remoteExec_cancel_race_lost` (a cancel
  that loses the race to the exit ends DONE_OK); and what it cannot say,
  `remoteExec_code_collides`.

I7 (an exec is never listed as a session; it is visible as an exec) is structural
here, and its wire half is `Clu.Mux.Proto.exec_never_a_session`: see
`CluSpec.Mux.Exec`.
-/

namespace Clu.Mux.Exec

open Clu

/-! ## Helpers, field by field -/

theorem output_fields (cfg : Cfg) (s : St) (b : Bytes) :
    (output cfg s b).1.phase = s.phase ∧ (output cfg s b).1.reaped = s.reaped ∧
      (output cfg s b).1.outDone = s.outDone := ⟨rfl, rfl, rfl⟩

theorem advanceStop_cases (cfg : Cfg) (s : St) (why : Why) (since now : Nat) :
    (stopDue cfg s since now = false ∧ advanceStop cfg s why since now = (s, [])) ∨
    (stopDue cfg s since now = true ∧ advanceStop cfg s why since now =
      ({ s with phase := .ended why.outcome },
        [.kill true, .finish ⟨why.outcome, s.off, s.truncated, s.outDone⟩])) := by
  unfold advanceStop close
  cases h : stopDue cfg s since now
  · left; simp
  · right; simp

/-- Where a state's outcome is already fixed: reaped before the deadline,
stopping, or ended. -/
def Committed (s : St) (o : Outcome) : Prop :=
  (s.phase = .running ∧ ∃ st r, s.reaped = some (st, r) ∧ st.outcome = o) ∨
    (∃ why since, s.phase = .stopping why since ∧ why.outcome = o) ∨ s.phase = .ended o

theorem advanceStop_committed {cfg : Cfg} {s : St} {why : Why} {since now : Nat}
    (h : s.phase = .stopping why since) : Committed (advanceStop cfg s why since now).1 why.outcome := by
  rcases advanceStop_cases cfg s why since now with ⟨_, e⟩ | ⟨_, e⟩ <;> rw [e]
  · exact Or.inr (Or.inl ⟨why, since, h, rfl⟩)
  · exact Or.inr (Or.inr rfl)

theorem stop_committed (cfg : Cfg) (s : St) (why : Why) (since now : Nat) :
    Committed (stop cfg s why since now).1 why.outcome := by
  unfold stop
  exact advanceStop_committed rfl

theorem close_committed (s : St) (o : Outcome) : Committed (close s o).1 o := Or.inr (Or.inr rfl)

theorem advance_committed {cfg : Cfg} {s : St} {o : Outcome} (h : Committed s o) (now : Nat) :
    Committed (advance cfg s now).1 o := by
  rcases h with ⟨hp, st, r, hr, ho⟩ | ⟨why, since, hp, ho⟩ | hp
  · unfold advance; rw [hp, hr]
    simp only
    split
    · rw [← ho]; exact close_committed _ _
    · exact Or.inl ⟨hp, st, r, hr, ho⟩
  · unfold advance; rw [hp]
    simp only
    rw [← ho]; exact advanceStop_committed hp
  · unfold advance; rw [hp]
    exact Or.inr (Or.inr hp)

theorem handle_committed {cfg : Cfg} {s : St} {o : Outcome} (h : Committed s o) (e : Event) (now : Nat) :
    Committed (handle cfg s e now).1 o := by
  have keep : ∀ s' : St, s'.phase = s.phase → (s.reaped.isSome → s'.reaped = s.reaped) →
      Committed s' o := by
    intro s' hp hr
    rcases h with ⟨hp0, st, r, hr0, ho⟩ | ⟨why, since, hp0, ho⟩ | hp0
    · exact Or.inl ⟨hp.trans hp0, st, r, by rw [hr (by simp [hr0]), hr0], ho⟩
    · exact Or.inr (Or.inl ⟨why, since, hp.trans hp0, ho⟩)
    · exact Or.inr (Or.inr (hp.trans hp0))
  cases e with
  | chunk b => exact keep _ rfl (fun _ => rfl)
  | eof => exact keep _ rfl (fun _ => rfl)
  | drained => simp only [handle]; split <;> exact keep _ rfl (fun _ => rfl)
  | exited st =>
    simp only [handle]
    split
    · exact keep _ rfl (fun _ => rfl)
    · rename_i hn
      exact keep _ rfl (fun hs => absurd hs hn)
  | cancel =>
    simp only [handle]
    rcases h with ⟨hp0, st, r, hr0, ho⟩ | ⟨why, since, hp0, ho⟩ | hp0
    · rw [hp0, hr0]; simp only; rw [← ho]; exact close_committed _ _
    · rw [hp0]; exact Or.inr (Or.inl ⟨why, since, hp0, ho⟩)
    · rw [hp0]; exact Or.inr (Or.inr hp0)
  | spawned => exact keep _ rfl (fun _ => rfl)
  | spawnFailed _ => exact keep _ rfl (fun _ => rfl)
  | timer => exact keep _ rfl (fun _ => rfl)

theorem live_committed {cfg : Cfg} {s : St} {o : Outcome} (h : Committed s o) (e : Event) (now : Nat) :
    Committed (live cfg s e now).1 o := by
  unfold live
  have ha := advance_committed (cfg := cfg) h now
  dsimp only
  split
  · exact ha
  · exact advance_committed (handle_committed ha e now) now

theorem step_committed {cfg : Cfg} {s : St} {o : Outcome} (h : Committed s o) (e : Event) (now : Nat) :
    Committed (step cfg s e now).1 o := by
  rcases h with ⟨hp, _⟩ | ⟨why, since, hp, _⟩ | hp
  · unfold step; rw [hp]; exact live_committed (Or.inl ⟨hp, by assumption⟩) e now
  · unfold step; rw [hp]; simp only; exact live_committed (Or.inr (Or.inl ⟨why, since, hp, by assumption⟩)) e now
  · unfold step; rw [hp]; exact Or.inr (Or.inr hp)


/-! ## The invariant -/

structure Inv (cfg : Cfg) (s : St) : Prop where
  spawning : ∀ c, s.phase = .spawning c →
    s.reaped = none ∧ s.outDone = false ∧ s.off = 0 ∧ s.truncated = false
  running : s.phase = .running → ∀ st r, s.reaped = some (st, r) → r < cfg.deadline ∧ s.outDone = false
  stopping : ∀ why since, s.phase = .stopping why since →
    ((why = .deadline ∧ since = cfg.deadline) ∨ (why = .cancel ∧ since < cfg.deadline)) ∧
      ¬ (s.reaped.isSome = true ∧ s.outDone = true)
  off_le : s.off ≤ cfg.cap

structure Loose (cfg : Cfg) (s : St) : Prop where
  spawning : ∀ c, s.phase = .spawning c →
    s.reaped = none ∧ s.outDone = false ∧ s.off = 0 ∧ s.truncated = false
  running : s.phase = .running → ∀ st r, s.reaped = some (st, r) → r < cfg.deadline
  stopping : ∀ why since, s.phase = .stopping why since →
    (why = .deadline ∧ since = cfg.deadline) ∨ (why = .cancel ∧ since < cfg.deadline)
  off_le : s.off ≤ cfg.cap

theorem Inv.loose {cfg : Cfg} {s : St} (h : Inv cfg s) : Loose cfg s :=
  ⟨h.spawning, fun hp st r hr => (h.running hp st r hr).1, fun why since hp => (h.stopping why since hp).1,
    h.off_le⟩

theorem start_inv (cfg : Cfg) : Inv cfg St.start :=
  ⟨fun c h => (by simp [St.start]), fun h => (by simp [St.start] at h), fun _ _ h => (by simp [St.start] at h),
    (by simp [St.start])⟩

theorem inv_ended {cfg : Cfg} {s : St} {o : Outcome} (hp : s.phase = .ended o) (hoff : s.off ≤ cfg.cap) :
    Inv cfg s :=
  ⟨fun c h => (by rw [hp] at h; cases h), fun h => (by rw [hp] at h; cases h),
    fun _ _ h => (by rw [hp] at h; cases h), hoff⟩

theorem stop_cases (cfg : Cfg) (s : St) (why : Why) (since now : Nat) :
    stop cfg s why since now = ({ s with phase := .stopping why since }, [.kill false]) ∨
      stop cfg s why since now = ({ s with phase := .ended why.outcome },
        [.kill false, .kill true, .finish ⟨why.outcome, s.off, s.truncated, s.outDone⟩]) := by
  unfold stop
  rcases advanceStop_cases cfg { s with phase := .stopping why since } why since now with ⟨_, e⟩ | ⟨_, e⟩ <;>
    rw [e]
  · left; rfl
  · right; rfl

theorem inv_stop {cfg : Cfg} {s : St} {why : Why} {since : Nat} (now : Nat) (hr : s.reaped = none)
    (hoff : s.off ≤ cfg.cap)
    (hw : (why = .deadline ∧ since = cfg.deadline) ∨ (why = .cancel ∧ since < cfg.deadline)) :
    Inv cfg (stop cfg s why since now).1 := by
  rcases stop_cases cfg s why since now with e | e <;> rw [e]
  · refine ⟨fun c h => (by cases h), fun h => (by cases h), ?_, hoff⟩
    intro w' s' h
    simp only [Phase.stopping.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    exact ⟨hw, by simp [hr]⟩
  · exact inv_ended rfl hoff

theorem inv_close {cfg : Cfg} {s : St} (o : Outcome) (hoff : s.off ≤ cfg.cap) : Inv cfg (close s o).1 :=
  inv_ended rfl hoff

/-! ### The pending spawn's bound -/

/-- A pending spawn's stop is one `Inv` allows: for the deadline at the
deadline, or for a cancel before it. -/
theorem spawnStop_ok (cfg : Cfg) (c : Option Nat) :
    ((spawnStop cfg c).1 = .deadline ∧ (spawnStop cfg c).2 = cfg.deadline) ∨
      ((spawnStop cfg c).1 = .cancel ∧ (spawnStop cfg c).2 < cfg.deadline) := by
  cases c with
  | none => exact Or.inl ⟨rfl, rfl⟩
  | some c =>
    simp only [spawnStop]
    by_cases h : c < cfg.deadline
    · simp [h]
    · simp [h]

theorem spawnStop_le (cfg : Cfg) (c : Option Nat) : (spawnStop cfg c).2 ≤ cfg.deadline := by
  rcases spawnStop_ok cfg c with ⟨_, h⟩ | ⟨_, h⟩ <;> omega

/-- Giving a pending spawn up ends the exec at once: the soft kill, the hard
kill, and the stop's outcome. -/
theorem giveUp_eq {cfg : Cfg} {s : St} {c : Option Nat} {now : Nat} (hr : s.reaped = none)
    (hb : spawnBound cfg c ≤ now) :
    giveUp cfg s c now = ({ s with phase := .ended (spawnStop cfg c).1.outcome },
      [.kill false, .kill true,
        .finish ⟨(spawnStop cfg c).1.outcome, s.off, s.truncated, s.outDone⟩]) := by
  unfold giveUp stop advanceStop
  have hd : stopDue cfg { s with phase := .stopping (spawnStop cfg c).1 (spawnStop cfg c).2 }
      (spawnStop cfg c).2 now = true := by
    simp only [stopDue, stopEnd, hr, Bool.or_eq_true, decide_eq_true_eq]
    exact Or.inl hb
  simp only [hd, ↓reduceIte, close]

theorem giveUp_committed (cfg : Cfg) (s : St) (c : Option Nat) (now : Nat) :
    Committed (giveUp cfg s c now).1 (spawnStop cfg c).1.outcome :=
  stop_committed _ _ _ _ _

theorem inv_giveUp {cfg : Cfg} {s : St} (c : Option Nat) (now : Nat) (hr : s.reaped = none)
    (hoff : s.off ≤ cfg.cap) : Inv cfg (giveUp cfg s c now).1 :=
  inv_stop now hr hoff (spawnStop_ok cfg c)

theorem inv_advance {cfg : Cfg} {s : St} (h : Loose cfg s) (now : Nat) : Inv cfg (advance cfg s now).1 := by
  obtain ⟨phase, reaped, outDone, off, trunc⟩ := s
  cases phase with
  | spawning c =>
    simp only [advance]
    exact ⟨h.spawning, fun h => (by cases h), fun _ _ h => (by cases h), h.off_le⟩
  | ended o => exact inv_ended rfl h.off_le
  | running =>
    cases reaped with
    | none =>
      simp only [advance]
      split
      · exact inv_stop now rfl h.off_le (Or.inl ⟨rfl, rfl⟩)
      · exact ⟨fun c h => (by cases h), fun _ st r hr => (by cases hr), fun _ _ h => (by cases h), h.off_le⟩
    | some p =>
      obtain ⟨st, r⟩ := p
      simp only [advance]
      split
      · exact inv_close _ h.off_le
      · rename_i hn
        refine ⟨fun c h => (by cases h), ?_, fun _ _ h => (by cases h), h.off_le⟩
        intro _ st' r' hr
        simp only [Option.some.injEq, Prod.mk.injEq] at hr
        obtain ⟨rfl, rfl⟩ := hr
        refine ⟨h.running rfl _ _ rfl, ?_⟩
        cases outDone <;> simp_all
  | stopping why since =>
    simp only [advance]
    rcases advanceStop_cases cfg ⟨.stopping why since, reaped, outDone, off, trunc⟩ why since now with
      ⟨hd, e⟩ | ⟨_, e⟩ <;> rw [e]
    · refine ⟨fun c h => (by cases h), fun h => (by cases h), ?_, h.off_le⟩
      intro w' s' hp
      refine ⟨h.stopping w' s' hp, ?_⟩
      intro ⟨h1, h2⟩
      simp only at h1 h2
      cases reaped <;> simp_all [stopDue]
    · exact inv_close _ h.off_le


theorem stop_only_phase (cfg : Cfg) (s : St) (why : Why) (since now : Nat) :
    (stop cfg s why since now).1 = { s with phase := (stop cfg s why since now).1.phase } := by
  rcases stop_cases cfg s why since now with e | e <;> rw [e]

theorem close_only_phase (s : St) (o : Outcome) : (close s o).1 = { s with phase := .ended o } := rfl

theorem advanceStop_only_phase (cfg : Cfg) (s : St) (why : Why) (since now : Nat) :
    (advanceStop cfg s why since now).1 = { s with phase := (advanceStop cfg s why since now).1.phase } := by
  rcases advanceStop_cases cfg s why since now with ⟨_, e⟩ | ⟨_, e⟩ <;> rw [e]

/-- Time alone changes only where the exec is. -/
theorem advance_only_phase (cfg : Cfg) (s : St) (now : Nat) :
    (advance cfg s now).1 = { s with phase := (advance cfg s now).1.phase } := by
  unfold advance
  split
  · split
    · split
      · exact close_only_phase _ _
      · rfl
    · split
      · exact stop_only_phase _ _ _ _ _
      · rfl
  · exact advanceStop_only_phase _ _ _ _ _
  · rfl

theorem stop_not_running (cfg : Cfg) (s : St) (why : Why) (since now : Nat) :
    (stop cfg s why since now).1.phase ≠ .running := by
  rcases stop_cases cfg s why since now with e | e <;> rw [e] <;> simp

/-- A spawned exec's clock never takes it back to the spawn. -/
theorem advance_not_spawning {cfg : Cfg} {s : St} (h : ∀ c, s.phase ≠ .spawning c) (now : Nat) :
    ∀ c, (advance cfg s now).1.phase ≠ .spawning c := by
  intro c
  obtain ⟨phase, reaped, outDone, off, trunc⟩ := s
  cases phase with
  | spawning c' => exact absurd rfl (h c')
  | ended o => simp [advance]
  | running =>
    cases reaped with
    | none =>
      simp only [advance]
      split
      · rcases stop_cases cfg ⟨.running, none, outDone, off, trunc⟩ .deadline cfg.deadline now with e | e <;>
          rw [e] <;> simp
      · simp
    | some p =>
      obtain ⟨st, r⟩ := p
      simp only [advance]
      split <;> simp [close]
  | stopping why since =>
    simp only [advance]
    rcases advanceStop_cases cfg ⟨.stopping why since, reaped, outDone, off, trunc⟩ why since now with
      ⟨_, e⟩ | ⟨_, e⟩ <;> rw [e] <;> simp

/-- After the clock has run, a child still running unreaped is inside its
deadline. -/
theorem advance_running_lt {cfg : Cfg} {s : St} {now : Nat}
    (hp : (advance cfg s now).1.phase = .running) (hr : (advance cfg s now).1.reaped = none) :
    now < cfg.deadline := by
  obtain ⟨phase, reaped, outDone, off, trunc⟩ := s
  cases phase with
  | spawning c' => simp [advance] at hp
  | ended o => simp [advance] at hp
  | running =>
    cases reaped with
    | none =>
      simp only [advance] at hp
      split at hp
      · exact absurd hp (stop_not_running _ _ _ _ _)
      · omega
    | some p =>
      obtain ⟨st, r⟩ := p
      simp only [advance] at hr
      split at hr <;> simp [close] at hr
  | stopping why since =>
    simp only [advance] at hp
    rcases advanceStop_cases cfg ⟨.stopping why since, reaped, outDone, off, trunc⟩ why since now with
      ⟨_, e⟩ | ⟨_, e⟩ <;> rw [e] at hp <;> simp at hp

theorem loose_handle {cfg : Cfg} {s : St} (h : Inv cfg s) (hsp : ∀ c, s.phase ≠ .spawning c)
    (e : Event) {now : Nat} (hlt : s.phase = .running → s.reaped = none → now < cfg.deadline) :
    Loose cfg (handle cfg s e now).1 := by
  -- a state with s's phase, a cap-respecting offset and every reap inside the deadline
  have same : ∀ s' : St, s'.phase = s.phase → s'.off ≤ cfg.cap →
      (s'.phase = .running → ∀ st r, s'.reaped = some (st, r) → r < cfg.deadline) → Loose cfg s' := by
    intro s' hp hoff hrun
    refine ⟨fun c hc => absurd (hp ▸ hc) (hsp c), hrun, ?_, hoff⟩
    intro why since hs
    exact (h.stopping why since (hp ▸ hs)).1
  cases e with
  | chunk b =>
    refine same _ rfl ?_ (fun hp st r hr => (h.running hp st r hr).1)
    simp only [handle, output]
    have := h.off_le
    have : (b.take (cfg.cap - s.off)).length ≤ cfg.cap - s.off := by
      simp only [List.length_take]; exact Nat.min_le_left _ _
    omega
  | eof => exact same _ rfl h.off_le (fun hp st r hr => (h.running hp st r hr).1)
  | drained =>
    simp only [handle]
    split <;> exact same _ rfl h.off_le (fun hp st r hr => (h.running hp st r hr).1)
  | exited st =>
    simp only [handle]
    split
    · exact same _ rfl h.off_le (fun hp st r hr => (h.running hp st r hr).1)
    · rename_i hn
      refine same _ rfl h.off_le ?_
      intro hp st' r hr
      simp only [Option.some.injEq, Prod.mk.injEq] at hr
      obtain ⟨_, rfl⟩ := hr
      simp only [Option.isSome, Bool.not_eq_true] at hn
      cases hre : s.reaped with
      | none => exact hlt hp hre
      | some _ => rw [hre] at hn; simp at hn
  | cancel =>
    simp only [handle]
    split
    · rename_i hp hre
      exact (inv_stop now hre h.off_le (Or.inr ⟨rfl, hlt hp hre⟩)).loose
    · exact (inv_close _ h.off_le).loose
    · exact h.loose
  | spawned => exact h.loose
  | spawnFailed _ => exact h.loose
  | timer => exact h.loose

theorem inv_live {cfg : Cfg} {s : St} (h : Inv cfg s) (hsp : ∀ c, s.phase ≠ .spawning c) (e : Event)
    (now : Nat) : Inv cfg (live cfg s e now).1 := by
  unfold live
  have ha := inv_advance (cfg := cfg) h.loose now
  dsimp only
  split
  · exact ha
  · exact inv_advance (loose_handle ha (advance_not_spawning hsp now) e
      (fun hp hr => advance_running_lt hp hr)) now

/-- Every step keeps the invariant. -/
theorem inv_step {cfg : Cfg} {s : St} (h : Inv cfg s) (e : Event) (now : Nat) : Inv cfg (step cfg s e now).1 := by
  obtain ⟨phase, reaped, outDone, off, trunc⟩ := s
  cases phase with
  | ended o => exact h
  | running => exact inv_live h (fun c hc => by cases hc) e now
  | stopping why since => exact inv_live h (fun c hc => by cases hc) e now
  | spawning c =>
    obtain ⟨hr, _, ho, _⟩ := h.spawning c rfl
    simp only at hr ho
    subst hr ho
    simp only [step]
    split
    · exact inv_giveUp c now rfl (Nat.zero_le _)
    cases e <;> simp only
    case spawnFailed err => exact inv_close _ (Nat.zero_le _)
    case spawned =>
      simp only [begin]
      cases c with
      | some c =>
        simp only
        split
        · rename_i hc; exact inv_stop now rfl (Nat.zero_le _) (Or.inr ⟨rfl, hc⟩)
        · exact inv_stop now rfl (Nat.zero_le _) (Or.inl ⟨rfl, rfl⟩)
      | none =>
        simp only
        split
        · exact inv_stop now rfl (Nat.zero_le _) (Or.inl ⟨rfl, rfl⟩)
        · refine ⟨fun c hc => (by cases hc), ?_, fun _ _ hc => (by cases hc), Nat.zero_le _⟩
          intro _ st r hr; cases hr
    case cancel =>
      split
      · exact inv_giveUp _ now rfl (Nat.zero_le _)
      · exact ⟨fun c' _ => ⟨rfl, (h.spawning c rfl).2.1, rfl, (h.spawning c rfl).2.2.2⟩,
          fun hc => (by cases hc), fun _ _ hc => (by cases hc), Nat.zero_le _⟩
    all_goals exact h

/-- Every reachable state keeps the invariant. -/
theorem inv_run {cfg : Cfg} {s : St} (h : Inv cfg s) (es : List (Event × Nat)) : Inv cfg (run cfg s es).1 := by
  induction es generalizing s with
  | nil => exact h
  | cons e es ih => exact ih (inv_step h e.1 e.2)


/-! ## I3: the outcome is the contract's -/

/-- Where the scan of the trace so far stands, read off the machine. -/
def cause (s : St) : Scan :=
  match s.phase, s.reaped with
  | .spawning c, _ => .before c
  | .running, none => .watching
  | .running, some (st, _) => .decided st.outcome
  | .stopping why _, _ => .decided why.outcome
  | .ended o, _ => .decided o

theorem cause_of_committed {s : St} {o : Outcome} (h : Committed s o) : cause s = .decided o := by
  rcases h with ⟨hp, st, r, hr, ho⟩ | ⟨why, since, hp, ho⟩ | hp <;> unfold cause <;> rw [hp]
  · rw [hr]; simp [ho]
  · simp [ho]

theorem live_committed_of_advance {cfg : Cfg} {s : St} {o : Outcome} (e : Event) {now : Nat}
    (h : Committed (advance cfg s now).1 o) : Committed (live cfg s e now).1 o := by
  unfold live
  dsimp only
  split
  · exact h
  · exact advance_committed (handle_committed h e now) now

theorem advance_running_idle {cfg : Cfg} {s : St} {now : Nat} (hp : s.phase = .running) (hr : s.reaped = none)
    (hlt : now < cfg.deadline) : advance cfg s now = (s, []) := by
  unfold advance
  rw [hp]; simp only; rw [hr]; simp only
  simp only [show ¬ cfg.deadline ≤ now from by omega, ↓reduceIte]

theorem scanStep_cause {cfg : Cfg} {s : St} (h : Inv cfg s) (e : Event) (t : Nat) :
    scanStep cfg (cause s) (e, t) = cause (step cfg s e t).1 := by
  obtain ⟨phase, reaped, outDone, off, trunc⟩ := s
  cases phase with
  | ended o => simp [cause, step, scanStep]
  | stopping why since =>
    have hc : Committed ⟨.stopping why since, reaped, outDone, off, trunc⟩ why.outcome :=
      Or.inr (Or.inl ⟨why, since, rfl, rfl⟩)
    rw [cause_of_committed hc, cause_of_committed (step_committed hc e t)]
    rfl
  | spawning c =>
    have hr := (h.spawning c rfl).1
    simp only at hr
    subst hr
    have hb : cause ⟨.spawning c, none, outDone, off, trunc⟩ = .before c := rfl
    rw [hb]
    by_cases hdue : spawnBound cfg c ≤ t
    · have hc : Committed (step cfg ⟨.spawning c, none, outDone, off, trunc⟩ e t).1
          (spawnStop cfg c).1.outcome := by
        simp only [step, hdue, ↓reduceIte]; exact giveUp_committed _ _ _ _
      rw [cause_of_committed hc]
      simp [scanStep, hdue]
    cases e with
    | spawned =>
      cases c with
      | none =>
        by_cases hd : cfg.deadline ≤ t
        · have hc : Committed (step cfg ⟨.spawning none, none, outDone, off, trunc⟩ .spawned t).1 .timedOut := by
            simp only [step, hdue, begin, hd, ↓reduceIte]; exact stop_committed _ _ _ _ _
          rw [cause_of_committed hc]
          simp [scanStep, hd, hdue]
        · simp [step, begin, hd, hdue, scanStep, cause]
      | some c =>
        by_cases hc : c < cfg.deadline
        · have hs : Committed (step cfg ⟨.spawning (some c), none, outDone, off, trunc⟩ .spawned t).1
              .cancelled := by
            simp only [step, hdue, begin, hc, ↓reduceIte]; exact stop_committed _ _ _ _ _
          rw [cause_of_committed hs]
          simp [scanStep, hc, hdue]
        · have hs : Committed (step cfg ⟨.spawning (some c), none, outDone, off, trunc⟩ .spawned t).1
              .timedOut := by
            simp only [step, hdue, begin, hc, ↓reduceIte]; exact stop_committed _ _ _ _ _
          rw [cause_of_committed hs]
          simp [scanStep, hc, hdue]
    | spawnFailed err => simp [step, scanStep, close, cause, hdue]
    | cancel =>
      by_cases hd2 : spawnBound cfg (some (c.getD t)) ≤ t
      · have hc : Committed (step cfg ⟨.spawning c, none, outDone, off, trunc⟩ .cancel t).1
            (spawnStop cfg (some (c.getD t))).1.outcome := by
          simp only [step, hdue, hd2, ↓reduceIte]; exact giveUp_committed _ _ _ _
        rw [cause_of_committed hc]
        simp [scanStep, hdue, hd2]
      · simp [step, scanStep, cause, hdue, hd2]
    | chunk b => simp [step, scanStep, cause, hdue]
    | eof => simp [step, scanStep, cause, hdue]
    | drained => simp [step, scanStep, cause, hdue]
    | exited st => simp [step, scanStep, cause, hdue]
    | timer => simp [step, scanStep, cause, hdue]
  | running =>
    cases reaped with
    | some p =>
      obtain ⟨st, r⟩ := p
      have hc : Committed ⟨.running, some (st, r), outDone, off, trunc⟩ st.outcome :=
        Or.inl ⟨rfl, st, r, rfl, rfl⟩
      rw [cause_of_committed hc, cause_of_committed (step_committed hc e t)]
      rfl
    | none =>
      have hw : cause ⟨.running, none, outDone, off, trunc⟩ = .watching := rfl
      rw [hw]
      by_cases hd : cfg.deadline ≤ t
      · have hc : Committed (advance cfg ⟨.running, none, outDone, off, trunc⟩ t).1 .timedOut := by
          simp only [advance, hd, ↓reduceIte]; exact stop_committed _ _ _ _ _
        simp only [step]
        rw [cause_of_committed (live_committed_of_advance e hc)]
        simp [scanStep, hd]
      · have hlt : t < cfg.deadline := by omega
        have ha := advance_running_idle (s := ⟨.running, none, outDone, off, trunc⟩) rfl rfl hlt
        simp only [step]
        unfold live
        rw [ha]
        simp only [isEnded, Bool.false_eq_true, ↓reduceIte, List.nil_append]
        cases e with
        | exited st =>
          have hc : Committed (handle cfg ⟨.running, none, outDone, off, trunc⟩ (.exited st) t).1 st.outcome :=
            Or.inl ⟨rfl, st, t, rfl, rfl⟩
          rw [cause_of_committed (advance_committed hc t)]
          simp [scanStep, hd]
        | cancel =>
          have hc : Committed (handle cfg ⟨.running, none, outDone, off, trunc⟩ .cancel t).1 .cancelled :=
            stop_committed _ _ _ _ _
          rw [cause_of_committed (advance_committed hc t)]
          simp [scanStep, hd]
        | chunk b =>
          rw [advance_running_idle rfl rfl hlt]
          simp [scanStep, hd, handle, output, cause]
        | eof =>
          rw [advance_running_idle rfl rfl hlt]
          simp [scanStep, hd, handle, cause]
        | drained =>
          rw [advance_running_idle rfl rfl hlt]
          simp [scanStep, hd, handle, cause]
        | spawned =>
          rw [advance_running_idle rfl rfl hlt]
          simp [scanStep, hd, handle, cause]
        | spawnFailed err =>
          rw [advance_running_idle rfl rfl hlt]
          simp [scanStep, hd, handle, cause]
        | timer =>
          rw [advance_running_idle rfl rfl hlt]
          simp [scanStep, hd, handle, cause]

theorem cause_run {cfg : Cfg} {s : St} (h : Inv cfg s) (es : List (Event × Nat)) :
    cause (run cfg s es).1 = es.foldl (scanStep cfg) (cause s) := by
  induction es generalizing s with
  | nil => rfl
  | cons e es ih =>
    obtain ⟨e, t⟩ := e
    simp only [run, List.foldl_cons]
    rw [ih (inv_step h e t), scanStep_cause h e t]


/-! ## I1 and I6: the shape of the effects -/

def Effect.isEmit : Effect → Bool
  | .emit _ _ => true
  | _ => false

/-- Only output. -/
def Emits (fx : List Effect) : Prop := ∀ x ∈ fx, x.isEmit = true

/-- The effects of an exec so far, by where it is: nothing before the spawn;
only output while it runs; the soft kill once, amid output, while it stops;
and at the end, `finish` last and once — after the soft kill, output, and the
hard kill for a stop (I6), and after output alone otherwise. -/
def Shaped : Phase → List Effect → Prop
  | .spawning _, fx => fx = []
  | .running, fx => Emits fx
  | .stopping _ _, fx => ∃ a b, fx = a ++ .kill false :: b ∧ Emits a ∧ Emits b
  | .ended o, fx =>
    (o.isStop = false ∧ ∃ a f, fx = a ++ [.finish f] ∧ Emits a ∧ f.outcome = o) ∨
    (o.isStop = true ∧ ∃ a b f, fx = a ++ .kill false :: b ++ [.kill true, .finish f] ∧ Emits a ∧
      Emits b ∧ f.outcome = o)

theorem emits_nil : Emits [] := fun _ h => by cases h

theorem emits_append {a b : List Effect} : Emits (a ++ b) ↔ Emits a ∧ Emits b := by
  simp only [Emits, List.mem_append]
  exact ⟨fun h => ⟨fun x hx => h x (Or.inl hx), fun x hx => h x (Or.inr hx)⟩,
    fun ⟨ha, hb⟩ x hx => hx.elim (ha x) (hb x)⟩

theorem emits_output (cfg : Cfg) (s : St) (b : Bytes) : Emits (output cfg s b).2 := by
  simp only [output]
  split
  · exact emits_nil
  · intro x hx; simp only [List.mem_singleton] at hx; subst hx; rfl

theorem Status.outcome_isStop (st : Status) : st.outcome.isStop = false := by
  cases st <;> rfl

theorem Why.outcome_isStop (w : Why) : w.outcome.isStop = true := by
  cases w <;> rfl

theorem shaped_emits {p : Phase} {fx ys : List Effect} (h : Shaped p fx)
    (hp : p = .running ∨ ∃ w t, p = .stopping w t) (hy : Emits ys) : Shaped p (fx ++ ys) := by
  rcases hp with rfl | ⟨w, t, rfl⟩
  · exact emits_append.mpr ⟨h, hy⟩
  · obtain ⟨a, b, rfl, ha, hb⟩ := h
    exact ⟨a, b ++ ys, by simp, ha, emits_append.mpr ⟨hb, hy⟩⟩

/-- Stopping from where only output came before: the soft kill, and the end
too if it is due. -/
theorem shaped_stop (cfg : Cfg) (s : St) (why : Why) (since now : Nat) {fx : List Effect} (h : Emits fx) :
    Shaped (stop cfg s why since now).1.phase (fx ++ (stop cfg s why since now).2) := by
  rcases stop_cases cfg s why since now with e | e <;> rw [e]
  · exact ⟨fx, [], rfl, h, emits_nil⟩
  · exact Or.inr ⟨Why.outcome_isStop why, fx, [], ⟨why.outcome, s.off, s.truncated, s.outDone⟩, by simp, h,
      emits_nil, rfl⟩

theorem shaped_close_natural {fx : List Effect} (s : St) {o : Outcome} (ho : o.isStop = false) (h : Emits fx) :
    Shaped (close s o).1.phase (fx ++ (close s o).2) :=
  Or.inl ⟨ho, fx, _, rfl, h, rfl⟩

theorem shaped_advanceStop (cfg : Cfg) {s : St} {why : Why} {since : Nat} (now : Nat)
    (hp : s.phase = .stopping why since) {fx : List Effect} (h : Shaped s.phase fx) :
    Shaped (advanceStop cfg s why since now).1.phase (fx ++ (advanceStop cfg s why since now).2) := by
  rcases advanceStop_cases cfg s why since now with ⟨_, e⟩ | ⟨_, e⟩ <;> rw [e]
  · simpa using h
  · rw [hp] at h
    obtain ⟨a, b, rfl, ha, hb⟩ := h
    exact Or.inr ⟨Why.outcome_isStop why, a, b, ⟨why.outcome, s.off, s.truncated, s.outDone⟩, by simp, ha, hb,
      rfl⟩

theorem shaped_advance (cfg : Cfg) {s : St} (now : Nat) {fx : List Effect} (h : Shaped s.phase fx) :
    Shaped (advance cfg s now).1.phase (fx ++ (advance cfg s now).2) := by
  obtain ⟨phase, reaped, outDone, off, trunc⟩ := s
  cases phase with
  | spawning c => simpa [advance] using h
  | ended o => simpa [advance] using h
  | stopping why since => exact shaped_advanceStop cfg now rfl h
  | running =>
    cases reaped with
    | none =>
      simp only [advance]
      split
      · exact shaped_stop cfg _ _ _ _ h
      · simpa using h
    | some p =>
      obtain ⟨st, r⟩ := p
      simp only [advance]
      split
      · exact shaped_close_natural _ (Status.outcome_isStop st) h
      · simpa using h

theorem shaped_handle (cfg : Cfg) {s : St} (e : Event) (now : Nat)
    (hp : s.phase = .running ∨ ∃ w t, s.phase = .stopping w t) {fx : List Effect} (h : Shaped s.phase fx) :
    Shaped (handle cfg s e now).1.phase (fx ++ (handle cfg s e now).2) := by
  cases e with
  | chunk b => exact shaped_emits h hp (emits_output cfg s b)
  | eof => simpa [handle] using h
  | drained => simp only [handle]; split <;> simpa using h
  | exited st => simp only [handle]; split <;> simpa using h
  | cancel =>
    obtain ⟨phase, reaped, outDone, off, trunc⟩ := s
    cases phase with
    | running =>
      cases reaped with
      | none => exact shaped_stop cfg _ _ _ _ h
      | some p =>
        obtain ⟨st, r⟩ := p
        exact shaped_close_natural _ (Status.outcome_isStop st) h
    | stopping w t => simpa [handle] using h
    | spawning c => simpa [handle] using h
    | ended o => simpa [handle] using h
  | spawned => simpa [handle] using h
  | spawnFailed _ => simpa [handle] using h
  | timer => simpa [handle] using h

theorem advance_live_phase {cfg : Cfg} {s : St} {now : Nat}
    (hp : s.phase = .running ∨ ∃ w t, s.phase = .stopping w t)
    (hn : isEnded (advance cfg s now).1.phase = false) :
    (advance cfg s now).1.phase = .running ∨ ∃ w t, (advance cfg s now).1.phase = .stopping w t := by
  have hns := advance_not_spawning (cfg := cfg) (s := s)
    (by rcases hp with h | ⟨w, t, h⟩ <;> intro c hc <;> rw [h] at hc <;> cases hc) now
  generalize (advance cfg s now).1.phase = p at hn hns
  cases p with
  | spawning c => exact absurd rfl (hns c)
  | running => exact Or.inl rfl
  | stopping w t => exact Or.inr ⟨w, t, rfl⟩
  | ended o => simp [isEnded] at hn

theorem shaped_step (cfg : Cfg) {s : St} (e : Event) (now : Nat) {fx : List Effect} (h : Shaped s.phase fx) :
    Shaped (step cfg s e now).1.phase (fx ++ (step cfg s e now).2) := by
  obtain ⟨phase, reaped, outDone, off, trunc⟩ := s
  have hlive : ∀ (s : St), (s.phase = .running ∨ ∃ w t, s.phase = .stopping w t) → Shaped s.phase fx →
      Shaped (live cfg s e now).1.phase (fx ++ (live cfg s e now).2) := by
    intro s hp h
    unfold live
    dsimp only
    have ha := shaped_advance cfg now h
    split
    · exact ha
    · rename_i hn
      have hb := shaped_handle cfg e now (advance_live_phase hp (by simpa using hn)) ha
      have hc := shaped_advance cfg now hb
      simpa [List.append_assoc] using hc
  cases phase with
  | ended o => simpa [step] using h
  | running => exact hlive _ (Or.inl rfl) h
  | stopping w t => exact hlive _ (Or.inr ⟨w, t, rfl⟩) h
  | spawning c =>
    simp only [Shaped] at h
    subst h
    simp only [step]
    split
    · exact shaped_stop cfg _ _ _ _ emits_nil
    cases e <;> simp only
    case spawnFailed err => exact shaped_close_natural _ rfl emits_nil
    case spawned =>
      simp only [begin]
      cases c with
      | some c => simp only; split <;> exact shaped_stop cfg _ _ _ _ emits_nil
      | none =>
        simp only
        split
        · exact shaped_stop cfg _ _ _ _ emits_nil
        · exact emits_nil
    case cancel =>
      split
      · exact shaped_stop cfg _ _ _ _ emits_nil
      · rfl
    all_goals rfl

theorem shaped_run_from (cfg : Cfg) {s : St} {fx : List Effect} (h : Shaped s.phase fx)
    (es : List (Event × Nat)) : Shaped (run cfg s es).1.phase (fx ++ (run cfg s es).2) := by
  induction es generalizing s fx with
  | nil => simpa [run] using h
  | cons e es ih =>
    obtain ⟨e, t⟩ := e
    have := ih (shaped_step cfg e t h)
    simpa [run, List.append_assoc] using this

/-- I1 and I6 over every trace: nothing before the spawn, only output while
the command runs, one soft kill while it stops, and one `finish`, last — for a
timeout or a cancel after the soft kill and then the hard kill, and for any
other outcome after output alone. -/
theorem shaped_run (cfg : Cfg) (es : List (Event × Nat)) :
    Shaped (run cfg St.start es).1.phase (run cfg St.start es).2 := by
  simpa using shaped_run_from cfg (fx := []) (s := St.start) rfl es


theorem step_of_ended {cfg : Cfg} {s : St} (h : isEnded s.phase = true) (e : Event) (now : Nat) :
    step cfg s e now = (s, []) := by
  obtain ⟨phase, reaped, outDone, off, trunc⟩ := s
  cases phase <;> simp_all [isEnded, step]

theorem run_of_ended {cfg : Cfg} {s : St} (h : isEnded s.phase = true) (es : List (Event × Nat)) :
    run cfg s es = (s, []) := by
  induction es with
  | nil => rfl
  | cons e es ih =>
    obtain ⟨e, t⟩ := e
    simp only [run, step_of_ended h, ih, List.nil_append]

theorem run_append (cfg : Cfg) (s : St) (es es' : List (Event × Nat)) :
    run cfg s (es ++ es') =
      ((run cfg (run cfg s es).1 es').1, (run cfg s es).2 ++ (run cfg (run cfg s es).1 es').2) := by
  induction es generalizing s with
  | nil => simp [run]
  | cons e es ih =>
    obtain ⟨e, t⟩ := e
    simp only [List.cons_append, run, ih, List.append_assoc]

/-- I1: nothing after the end. Once an exec has ended, no event changes it or
has an effect. -/
theorem run_ended_stable {cfg : Cfg} {s : St} {es : List (Event × Nat)}
    (h : isEnded (run cfg s es).1.phase = true) (es' : List (Event × Nat)) :
    run cfg s (es ++ es') = run cfg s es := by
  rw [run_append, run_of_ended h]
  simp

def Effect.isFinish : Effect → Bool
  | .finish _ => true
  | _ => false

theorem emits_no_finish {fx : List Effect} (h : Emits fx) (f : End) : .finish f ∉ fx :=
  fun hm => by have := h _ hm; simp [Effect.isEmit] at this

theorem emits_no_kill {fx : List Effect} (h : Emits fx) (k : Bool) : .kill k ∉ fx :=
  fun hm => by have := h _ hm; simp [Effect.isEmit] at this

theorem mem_stop_shape {a b : List Effect} {f g : End}
    (hf : .finish f ∈ a ++ .kill false :: b ++ [.kill true, .finish g]) (ha : Emits a) (hb : Emits b) :
    f = g := by
  rw [List.mem_append, List.mem_append, List.mem_cons, List.mem_cons, List.mem_singleton] at hf
  rcases hf with (hf | hf | hf) | hf | hf
  · exact absurd hf (emits_no_finish ha f)
  · cases hf
  · exact absurd hf (emits_no_finish hb f)
  · cases hf
  · exact Effect.finish.inj hf

/-- Where a `finish` shows up, the exec has ended with its outcome, and the
effects are one of the two shapes. -/
theorem shaped_finish {p : Phase} {fx : List Effect} (h : Shaped p fx) {f : End} (hf : .finish f ∈ fx) :
    p = .ended f.outcome ∧
      ((f.outcome.isStop = false ∧ ∃ a, fx = a ++ [.finish f] ∧ Emits a) ∨
       (f.outcome.isStop = true ∧ ∃ a b, fx = a ++ .kill false :: b ++ [.kill true, .finish f] ∧ Emits a ∧
          Emits b)) := by
  cases p with
  | spawning c => simp only [Shaped] at h; subst h; cases hf
  | running => exact absurd hf (emits_no_finish h f)
  | stopping w t =>
    obtain ⟨a, b, rfl, ha, hb⟩ := h
    simp only [List.mem_append, List.mem_cons] at hf
    rcases hf with hf | hf | hf
    · exact absurd hf (emits_no_finish ha f)
    · cases hf
    · exact absurd hf (emits_no_finish hb f)
  | ended o =>
    rcases h with ⟨ho, a, g, rfl, ha, hg⟩ | ⟨ho, a, b, g, rfl, ha, hb, hg⟩
    · have : f = g := by
        simp only [List.mem_append, List.mem_singleton] at hf
        rcases hf with hf | hf
        · exact absurd hf (emits_no_finish ha f)
        · exact Effect.finish.inj hf
      subst this
      exact ⟨by rw [hg], Or.inl ⟨by rw [hg]; exact ho, a, rfl, ha⟩⟩
    · have : f = g := mem_stop_shape hf ha hb
      subst this
      exact ⟨by rw [hg], Or.inr ⟨by rw [hg]; exact ho, a, b, by simp, ha, hb⟩⟩

/-- I3, exit fidelity: an exec's outcome is the contract's, `firstCause` (see
`scanStep`). A cancel or a deadline before the spawn is kept and decides when
the spawn goes through or its bound passes; a spawn failure inside that bound
decides first. Once the child runs, the first of its reap, a cancel and the
deadline decides. -/
theorem finish_outcome (cfg : Cfg) (es : List (Event × Nat)) {f : End}
    (hf : .finish f ∈ (run cfg St.start es).2) : firstCause cfg es = some f.outcome := by
  have hp := (shaped_finish (shaped_run cfg es) hf).1
  have hc := cause_run (start_inv cfg) es
  rw [cause_of_committed (Or.inr (Or.inr hp))] at hc
  have h0 : cause St.start = .before none := rfl
  rw [h0] at hc
  unfold firstCause
  rw [← hc]

/-- A decided scan stays decided. -/
theorem scan_decided (cfg : Cfg) (o : Outcome) :
    ∀ es : List (Event × Nat), es.foldl (scanStep cfg) (.decided o) = .decided o
  | [] => rfl
  | _ :: es => by rw [List.foldl_cons]; exact scan_decided cfg o es

/-- A scan that decided did so at one event of the trace. -/
theorem scan_decided_at (cfg : Cfg) {o : Outcome} :
    ∀ (es : List (Event × Nat)) {s : Scan}, (∀ o', s ≠ .decided o') →
      es.foldl (scanStep cfg) s = .decided o →
      ∃ es₁ e es₂, es = es₁ ++ e :: es₂ ∧ (∀ o', es₁.foldl (scanStep cfg) s ≠ .decided o') ∧
        scanStep cfg (es₁.foldl (scanStep cfg) s) e = .decided o
  | [], _, hs, h => absurd h (hs o)
  | e :: es, s, hs, h => by
    rw [List.foldl_cons] at h
    by_cases hd : ∃ o', scanStep cfg s e = .decided o'
    · obtain ⟨o', hd⟩ := hd
      rw [hd, scan_decided] at h
      exact ⟨[], e, es, rfl, hs, by rw [List.foldl_nil, hd, h]⟩
    · obtain ⟨es₁, e', es₂, hes, h1, h2⟩ := scan_decided_at cfg es (fun o' ho => hd ⟨o', ho⟩) h
      exact ⟨e :: es₁, e', es₂, by rw [hes]; rfl, by simpa using h1, by simpa using h2⟩

/-- Once a cancel is kept before the spawn, the child is never watched: the
spawn stops it. -/
theorem scan_kept_cancel (cfg : Cfg) :
    ∀ (es : List (Event × Nat)) (c : Nat), es.foldl (scanStep cfg) (.before (some c)) ≠ .watching
  | [], _ => by simp
  | (e, t) :: es, c => by
    rw [List.foldl_cons]
    have key : (∃ o, scanStep cfg (.before (some c)) (e, t) = .decided o) ∨
        ∃ c', scanStep cfg (.before (some c)) (e, t) = .before (some c') := by
      cases e <;> simp only [scanStep] <;> (repeat' split) <;> simp
    rcases key with ⟨o, h⟩ | ⟨c', h⟩
    · rw [h, scan_decided]; simp
    · rw [h]; exact scan_kept_cancel cfg es c'

/-- While the child is watched, no cancel has come. -/
theorem scan_watching_uncancelled (cfg : Cfg) :
    ∀ (es : List (Event × Nat)) {s : Scan}, s = .watching ∨ s = .before none →
      es.foldl (scanStep cfg) s = .watching → ∀ e ∈ es, e.1 ≠ .cancel
  | [], _, _, _ => by simp
  | (e, t) :: es, s, hs, h => by
    rw [List.foldl_cons] at h
    have key : (∃ o, scanStep cfg s (e, t) = .decided o) ∨ (∃ c, scanStep cfg s (e, t) = .before (some c)) ∨
        ((scanStep cfg s (e, t) = .watching ∨ scanStep cfg s (e, t) = .before none) ∧ e ≠ .cancel) := by
      rcases hs with hs | hs <;> subst hs <;> cases e <;> simp only [scanStep] <;> split <;> simp
      all_goals (split <;> simp <;> omega)
    rcases key with ⟨o, hk⟩ | ⟨c, hk⟩ | ⟨hk, hne⟩
    · rw [hk, scan_decided] at h; simp at h
    · rw [hk] at h; exact absurd h (scan_kept_cancel cfg es c)
    · intro x hx
      rcases List.mem_cons.mp hx with hx | hx
      · rw [hx]; exact hne
      · exact scan_watching_uncancelled cfg es hk h x hx

/-- I3, for the exit code a caller reads: an exec ends `Exited c` exactly when
the running child was reaped with status `c` before the deadline, and then no
cancel had come before the reap. (`.watching`: the child runs and nothing has
decided the outcome yet.) -/
theorem exited_exact (cfg : Cfg) (es : List (Event × Nat)) {f : End}
    (hf : .finish f ∈ (run cfg St.start es).2) (c : Nat) :
    f.outcome = .exited c ↔
      ∃ es₁ t es₂, es = es₁ ++ (.exited (.exited c), t) :: es₂ ∧ t < cfg.deadline ∧
        es₁.foldl (scanStep cfg) (.before none) = .watching ∧ ∀ e ∈ es₁, e.1 ≠ .cancel := by
  have ho := finish_outcome cfg es hf
  constructor
  · intro hc
    rw [hc] at ho
    have hd : es.foldl (scanStep cfg) (.before none) = .decided (.exited c) := by
      unfold firstCause at ho
      split at ho
      · rename_i o h; rw [h, Option.some.inj ho]
      · exact absurd ho (by simp)
    obtain ⟨es₁, ⟨e, t⟩, es₂, hes, h1, h2⟩ := scan_decided_at cfg es (by simp) hd
    cases hs : es₁.foldl (scanStep cfg) (.before none) with
    | decided o' => exact absurd hs (h1 o')
    | before k =>
      exfalso
      have hstop : ∀ w : Why, w.outcome ≠ .exited c := by intro w; cases w <;> simp [Why.outcome]
      rw [hs] at h2
      cases e <;> simp only [scanStep] at h2 <;> split at h2 <;>
        first
          | exact hstop _ (Scan.decided.inj h2)
          | (simp at h2; done)
          | (split at h2 <;> first
              | exact hstop _ (Scan.decided.inj h2)
              | (simp at h2; done)
              | (split at h2 <;> simp at h2))
    | watching =>
      rw [hs] at h2
      simp only [scanStep] at h2
      split at h2
      · simp at h2
      · rename_i hlt
        cases e with
        | exited st =>
          cases st with
          | exited c' =>
            simp only [Status.outcome, Scan.decided.injEq, Outcome.exited.injEq] at h2
            subst h2
            exact ⟨es₁, t, es₂, hes, by omega, hs,
              scan_watching_uncancelled cfg es₁ (Or.inr rfl) hs⟩
          | signaled s => simp [Status.outcome] at h2
        | _ => simp at h2
  · rintro ⟨es₁, t, es₂, hes, hlt, hw, _⟩
    have hd : firstCause cfg es = some (.exited c) := by
      unfold firstCause
      rw [hes, List.foldl_append, List.foldl_cons, hw]
      have : scanStep cfg .watching (.exited (.exited c), t) = .decided (.exited c) := by
        simp only [scanStep, Status.outcome]
        rw [ite_eq_right (by omega)]
      rw [this, scan_decided]
    rw [hd] at ho
    exact (Option.some.inj ho).symm

/-- I1: an exec ends at most once, and its end is the last thing it does. -/
theorem finish_last (cfg : Cfg) (es : List (Event × Nat)) {f : End}
    (hf : .finish f ∈ (run cfg St.start es).2) :
    ∃ a, (run cfg St.start es).2 = a ++ [.finish f] ∧ ∀ g, .finish g ∉ a := by
  rcases (shaped_finish (shaped_run cfg es) hf).2 with ⟨_, a, ha, hae⟩ | ⟨_, a, b, hab, hae, hbe⟩
  · exact ⟨a, ha, emits_no_finish hae⟩
  · refine ⟨a ++ .kill false :: b ++ [.kill true], by simp [hab], ?_⟩
    intro g hg
    rw [List.mem_append, List.mem_append, List.mem_cons, List.mem_singleton] at hg
    rcases hg with (hg | hg | hg) | hg
    · exact emits_no_finish hae g hg
    · cases hg
    · exact emits_no_finish hbe g hg
    · cases hg

/-- I6: a timeout or a cancel is preceded by the soft kill and then the hard
kill of the command's tree, with nothing but output between them, and the
hard kill comes right before the end. -/
theorem stop_outcome_killed (cfg : Cfg) (es : List (Event × Nat)) {f : End}
    (hf : .finish f ∈ (run cfg St.start es).2) (hs : f.outcome.isStop = true) :
    ∃ a b, (run cfg St.start es).2 = a ++ .kill false :: b ++ [.kill true, .finish f] ∧ Emits a ∧ Emits b := by
  rcases (shaped_finish (shaped_run cfg es) hf).2 with ⟨hn, _⟩ | ⟨_, h⟩
  · rw [hs] at hn; cases hn
  · exact h

/-- I6: on any other outcome the machine asks for no kill. (After such an end
the driver still hangs up what is left of the command's process group.) -/
theorem natural_outcome_unkilled (cfg : Cfg) (es : List (Event × Nat)) {f : End}
    (hf : .finish f ∈ (run cfg St.start es).2) (hs : f.outcome.isStop = false) (k : Bool) :
    .kill k ∉ (run cfg St.start es).2 := by
  rcases (shaped_finish (shaped_run cfg es) hf).2 with ⟨_, a, ha, hae⟩ | ⟨hn, _⟩
  · rw [ha]
    simp only [List.mem_append, List.mem_singleton, not_or]
    exact ⟨emits_no_kill hae k, by simp⟩
  · rw [hs] at hn; cases hn


/-! ## I2 and I4: the stream -/

/-- The chunks delivered, in order: offset and bytes. -/
def emitted : List Effect → List (Nat × Bytes)
  | [] => []
  | .emit o b :: fx => (o, b) :: emitted fx
  | _ :: fx => emitted fx

/-- The bytes delivered, in order. -/
def bytesOut (fx : List Effect) : Bytes := ((emitted fx).map Prod.snd).flatten

/-- Nonempty chunks at contiguous offsets from `o`, ending at `o'`. -/
def Contig : Nat → List (Nat × Bytes) → Nat → Prop
  | o, [], o' => o = o'
  | o, (p, b) :: r, o' => p = o ∧ b ≠ [] ∧ Contig (o + b.length) r o'

theorem emitted_append (a b : List Effect) : emitted (a ++ b) = emitted a ++ emitted b := by
  induction a with
  | nil => rfl
  | cons x a ih => cases x <;> simp [emitted, ih]

theorem bytesOut_append (a b : List Effect) : bytesOut (a ++ b) = bytesOut a ++ bytesOut b := by
  simp [bytesOut, emitted_append]

theorem contig_append {o o₁ o₂ : Nat} {xs ys : List (Nat × Bytes)} (h₁ : Contig o xs o₁) (h₂ : Contig o₁ ys o₂) :
    Contig o (xs ++ ys) o₂ := by
  induction xs generalizing o with
  | nil => simp only [Contig] at h₁; subst h₁; exact h₂
  | cons x xs ih =>
    obtain ⟨p, b⟩ := x
    obtain ⟨hp, hb, hr⟩ := h₁
    exact ⟨hp, hb, ih hr⟩

theorem emitted_stop (cfg : Cfg) (s : St) (why : Why) (since now : Nat) :
    emitted (stop cfg s why since now).2 = [] := by
  rcases stop_cases cfg s why since now with e | e <;> rw [e] <;> rfl

theorem emitted_advanceStop (cfg : Cfg) (s : St) (why : Why) (since now : Nat) :
    emitted (advanceStop cfg s why since now).2 = [] := by
  rcases advanceStop_cases cfg s why since now with ⟨_, e⟩ | ⟨_, e⟩ <;> rw [e] <;> rfl

theorem emitted_advance (cfg : Cfg) (s : St) (now : Nat) : emitted (advance cfg s now).2 = [] := by
  unfold advance
  split
  · split
    · split
      · rfl
      · rfl
    · split
      · exact emitted_stop _ _ _ _ _
      · rfl
  · exact emitted_advanceStop _ _ _ _ _
  · rfl

/-- The only output `handle` delivers is a chunk's. -/
theorem handle_contig (cfg : Cfg) (s : St) (e : Event) (now : Nat) :
    Contig s.off (emitted (handle cfg s e now).2) (handle cfg s e now).1.off := by
  have quiet : ∀ r : St × List Effect, emitted r.2 = [] → r.1.off = s.off →
      Contig s.off (emitted r.2) r.1.off := by
    intro r h1 h2; rw [h1, h2]; rfl
  cases e with
  | chunk b =>
    simp only [handle, output]
    split
    · rename_i hk; simp [emitted, Contig, hk]
    · rename_i hk; simp [emitted, Contig, hk]
  | eof => exact quiet _ rfl rfl
  | drained => simp only [handle]; split <;> rfl
  | exited st => simp only [handle]; split <;> rfl
  | cancel =>
    simp only [handle]
    split
    · exact quiet _ (emitted_stop _ _ _ _ _) (by rw [stop_only_phase])
    · rfl
    · rfl
  | spawned => exact quiet _ rfl rfl
  | spawnFailed _ => exact quiet _ rfl rfl
  | timer => exact quiet _ rfl rfl

theorem advance_off (cfg : Cfg) (s : St) (now : Nat) : (advance cfg s now).1.off = s.off := by
  rw [advance_only_phase]

theorem step_contig (cfg : Cfg) (s : St) (e : Event) (now : Nat) :
    Contig s.off (emitted (step cfg s e now).2) (step cfg s e now).1.off := by
  have live_contig : ∀ s : St, Contig s.off (emitted (live cfg s e now).2) (live cfg s e now).1.off := by
    intro s
    unfold live
    dsimp only
    split
    · rw [emitted_advance, advance_off]; rfl
    · rw [emitted_append, emitted_append, emitted_advance, emitted_advance, advance_off, List.nil_append,
        List.append_nil]
      have := handle_contig cfg (advance cfg s now).1 e now
      rwa [advance_off] at this
  obtain ⟨phase, reaped, outDone, off, trunc⟩ := s
  cases phase with
  | ended o => simp [step, emitted, Contig]
  | running => exact live_contig _
  | stopping w t => exact live_contig _
  | spawning c =>
    simp only [step]
    split
    · unfold giveUp; rw [emitted_stop, stop_only_phase]; rfl
    cases e <;> simp only
    case spawnFailed err => simp [close, emitted, Contig]
    case spawned =>
      simp only [begin]
      cases c with
      | some c =>
        simp only
        split <;> (rw [emitted_stop, stop_only_phase]; rfl)
      | none =>
        simp only
        split
        · rw [emitted_stop, stop_only_phase]; rfl
        · rfl
    case cancel =>
      split
      · unfold giveUp; rw [emitted_stop, stop_only_phase]; rfl
      · rfl
    all_goals rfl

theorem run_contig (cfg : Cfg) (s : St) (es : List (Event × Nat)) :
    Contig s.off (emitted (run cfg s es).2) (run cfg s es).1.off := by
  induction es generalizing s with
  | nil => rfl
  | cons e es ih =>
    obtain ⟨e, t⟩ := e
    simp only [run, emitted_append]
    exact contig_append (step_contig cfg s e t) (ih _)

/-- I2: the stream's chunks are nonempty and contiguous from offset 0, and it
ends where the machine's offset stands. -/
theorem contig_run (cfg : Cfg) (es : List (Event × Nat)) :
    Contig 0 (emitted (run cfg St.start es).2) (run cfg St.start es).1.off :=
  run_contig cfg St.start es

/-- The end records the final state: the outcome it ended with, the stream's
length, and its flags. -/
def Records (s : St) (f : End) : Prop :=
  s.phase = .ended f.outcome ∧ f.total = s.off ∧ f.truncated = s.truncated ∧ f.complete = s.outDone

theorem records_close (s : St) (o : Outcome) {f : End} (h : .finish f ∈ (close s o).2) :
    Records (close s o).1 f := by
  simp only [close, List.mem_singleton, Effect.finish.injEq] at h
  subst h
  exact ⟨rfl, rfl, rfl, rfl⟩

theorem records_advanceStop (cfg : Cfg) (s : St) (why : Why) (since now : Nat) {f : End}
    (h : .finish f ∈ (advanceStop cfg s why since now).2) : Records (advanceStop cfg s why since now).1 f := by
  rcases advanceStop_cases cfg s why since now with ⟨_, e⟩ | ⟨_, e⟩ <;> rw [e] at h ⊢
  · cases h
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with h | h
    · cases h
    · cases h; exact ⟨rfl, rfl, rfl, rfl⟩

theorem records_stop (cfg : Cfg) (s : St) (why : Why) (since now : Nat) {f : End}
    (h : .finish f ∈ (stop cfg s why since now).2) : Records (stop cfg s why since now).1 f := by
  unfold stop at h ⊢
  simp only [List.mem_cons] at h
  rcases h with h | h
  · cases h
  · exact records_advanceStop cfg _ _ _ _ h

theorem records_advance (cfg : Cfg) (s : St) (now : Nat) {f : End} (h : .finish f ∈ (advance cfg s now).2) :
    Records (advance cfg s now).1 f := by
  revert h
  unfold advance
  split
  · split
    · split
      · exact records_close _ _
      · intro h; cases h
    · split
      · exact records_stop _ _ _ _ _
      · intro h; cases h
  · exact records_advanceStop _ _ _ _ _
  · intro h; cases h

theorem records_handle (cfg : Cfg) (s : St) (e : Event) (now : Nat) {f : End}
    (h : .finish f ∈ (handle cfg s e now).2) : Records (handle cfg s e now).1 f := by
  cases e with
  | chunk b =>
    simp only [handle, output] at h
    split at h
    · cases h
    · simp at h
  | cancel =>
    revert h
    simp only [handle]
    split
    · exact records_stop _ _ _ _ _
    · exact records_close _ _
    · intro h; cases h
  | drained => simp only [handle] at h; cases h
  | exited _ => simp only [handle] at h; cases h
  | eof => cases h
  | spawned => cases h
  | spawnFailed _ => cases h
  | timer => cases h

theorem records_ended {s : St} {f : End} (h : Records s f) : isEnded s.phase = true := by
  rw [h.1]; rfl

theorem advance_of_ended {cfg : Cfg} {s : St} (h : isEnded s.phase = true) (now : Nat) :
    advance cfg s now = (s, []) := by
  obtain ⟨phase, reaped, outDone, off, trunc⟩ := s
  cases phase <;> simp_all [isEnded, advance]

theorem records_step (cfg : Cfg) (s : St) (e : Event) (now : Nat) {f : End}
    (h : .finish f ∈ (step cfg s e now).2) : Records (step cfg s e now).1 f := by
  have hlive : ∀ s : St, .finish f ∈ (live cfg s e now).2 → Records (live cfg s e now).1 f := by
    intro s h
    unfold live at h ⊢
    dsimp only at h ⊢
    split at h
    · rename_i hend
      simp only [hend, ↓reduceIte]
      exact records_advance cfg s now h
    · rename_i hend
      simp only [hend, ↓reduceIte, Bool.false_eq_true]
      simp only [List.mem_append] at h
      rcases h with (h | h) | h
      · exact absurd (records_ended (records_advance cfg s now h)) hend
      · have hr := records_handle cfg _ e now h
        rw [advance_of_ended (records_ended hr)]
        exact hr
      · exact records_advance cfg _ now h
  obtain ⟨phase, reaped, outDone, off, trunc⟩ := s
  cases phase with
  | ended o => cases h
  | running => exact hlive _ h
  | stopping w t => exact hlive _ h
  | spawning c =>
    revert h
    simp only [step]
    split
    · exact records_stop _ _ _ _ _
    cases e <;> simp only
    case spawnFailed err => exact records_close _ _
    case spawned =>
      simp only [begin]
      cases c with
      | some c => simp only; split <;> exact records_stop _ _ _ _ _
      | none =>
        simp only
        split
        · exact records_stop _ _ _ _ _
        · intro h; cases h
    case cancel =>
      split
      · exact records_stop _ _ _ _ _
      · intro h; cases h
    all_goals intro h; cases h

theorem records_run (cfg : Cfg) (s : St) (es : List (Event × Nat)) {f : End}
    (h : .finish f ∈ (run cfg s es).2) : Records (run cfg s es).1 f := by
  induction es generalizing s with
  | nil => cases h
  | cons e es ih =>
    obtain ⟨e, t⟩ := e
    simp only [run, List.mem_append] at h ⊢
    rcases h with h | h
    · have hr := records_step cfg s e t h
      rw [run_of_ended (records_ended hr)]
      exact hr
    · exact ih _ h

/-- The end reports the stream's length and flags as they stand at the end. -/
theorem finish_records (cfg : Cfg) (es : List (Event × Nat)) {f : End}
    (hf : .finish f ∈ (run cfg St.start es).2) : Records (run cfg St.start es).1 f :=
  records_run cfg St.start es hf


/-- The bytes an event carries: a chunk's. -/
def Event.payload : Event → Bytes
  | .chunk b => b
  | _ => []

def chunksOf : List (Event × Nat) → Bytes
  | [] => []
  | (e, _) :: es => e.payload ++ chunksOf es

/-- What the child wrote, as the driver read it: every chunk after the spawn. -/
def outputOf : List (Event × Nat) → Bytes
  | [] => []
  | (.spawned, _) :: es => chunksOf es
  | _ :: es => outputOf es

/-- The stream so far is `out`, capped, and the machine's offset and
truncation flag say so. -/
def Tracks (cfg : Cfg) (s : St) (fx : List Effect) (out : Bytes) : Prop :=
  bytesOut fx = out.take cfg.cap ∧ s.off = min out.length cfg.cap ∧
    s.truncated = decide (cfg.cap < out.length)

theorem tracks_output {cfg : Cfg} {s : St} {fx : List Effect} {out : Bytes} (h : Tracks cfg s fx out)
    (b : Bytes) : Tracks cfg (output cfg s b).1 (fx ++ (output cfg s b).2) (out ++ b) := by
  obtain ⟨h1, h2, h3⟩ := h
  have hk : cfg.cap - s.off = cfg.cap - out.length := by rw [h2]; omega
  refine ⟨?_, ?_, ?_⟩
  · rw [bytesOut_append, h1, List.take_append]
    simp only [output]
    split
    · rename_i he
      rw [hk] at he
      simp [bytesOut, emitted, he]
    · simp [bytesOut, emitted, hk]
  · simp only [output, List.length_take, List.length_append]
    rw [hk, h2]
    omega
  · simp only [output, List.length_take, List.length_append]
    rw [hk, h3]
    by_cases ha : cfg.cap < out.length
    · simp [ha]; omega
    · simp only [ha, decide_false, Bool.false_or, decide_eq_decide]
      omega

theorem tracks_quiet {cfg : Cfg} {s s' : St} {fx ys : List Effect} {out : Bytes} (h : Tracks cfg s fx out)
    (hy : emitted ys = []) (ho : s'.off = s.off) (ht : s'.truncated = s.truncated) :
    Tracks cfg s' (fx ++ ys) out := by
  obtain ⟨h1, h2, h3⟩ := h
  refine ⟨?_, by rw [ho, h2], by rw [ht, h3]⟩
  rw [bytesOut_append, h1]
  simp [bytesOut, hy]

theorem advance_truncated (cfg : Cfg) (s : St) (now : Nat) : (advance cfg s now).1.truncated = s.truncated := by
  rw [advance_only_phase]

/-- An event without bytes delivers none. -/
theorem handle_quiet (cfg : Cfg) (s : St) {e : Event} (he : e.payload = []) (now : Nat) :
    emitted (handle cfg s e now).2 = [] ∧ (handle cfg s e now).1.off = s.off ∧
      (handle cfg s e now).1.truncated = s.truncated := by
  cases e with
  | chunk b => simp only [Event.payload] at he; subst he; simp [handle, output, emitted]
  | cancel =>
    simp only [handle]
    split
    · exact ⟨emitted_stop _ _ _ _ _, by rw [stop_only_phase], by rw [stop_only_phase]⟩
    · exact ⟨rfl, rfl, rfl⟩
    · exact ⟨rfl, rfl, rfl⟩
  | drained => simp only [handle]; split <;> exact ⟨rfl, rfl, rfl⟩
  | exited _ => simp only [handle]; split <;> exact ⟨rfl, rfl, rfl⟩
  | eof => exact ⟨rfl, rfl, rfl⟩
  | spawned => exact ⟨rfl, rfl, rfl⟩
  | spawnFailed _ => exact ⟨rfl, rfl, rfl⟩
  | timer => exact ⟨rfl, rfl, rfl⟩

theorem tracks_handle {cfg : Cfg} {s : St} {fx : List Effect} {out : Bytes} (h : Tracks cfg s fx out)
    (e : Event) (now : Nat) :
    Tracks cfg (handle cfg s e now).1 (fx ++ (handle cfg s e now).2) (out ++ e.payload) := by
  by_cases hc : ∃ b, e = .chunk b
  · obtain ⟨b, rfl⟩ := hc; exact tracks_output h b
  · have hp : e.payload = [] := by
      cases e with
      | chunk b => exact absurd ⟨b, rfl⟩ hc
      | _ => rfl
    have hq := handle_quiet cfg s hp now
    rw [hp, List.append_nil]
    exact tracks_quiet h hq.1 hq.2.1 hq.2.2

theorem tracks_live {cfg : Cfg} {s : St} {fx : List Effect} {out : Bytes} (h : Tracks cfg s fx out)
    (e : Event) (now : Nat) (hn : isEnded (live cfg s e now).1.phase = false) :
    Tracks cfg (live cfg s e now).1 (fx ++ (live cfg s e now).2) (out ++ e.payload) := by
  unfold live at hn ⊢
  dsimp only at hn ⊢
  by_cases hend : isEnded (advance cfg s now).1.phase = true
  · simp only [hend, ↓reduceIte] at hn; cases hn
  · simp only [hend, ↓reduceIte, Bool.false_eq_true]
    have ha := tracks_quiet (s' := (advance cfg s now).1) h (emitted_advance cfg s now) (advance_off cfg s now)
      (advance_truncated cfg s now)
    have hb := tracks_handle ha e now
    have hc := tracks_quiet (s' := (advance cfg (handle cfg (advance cfg s now).1 e now).1 now).1) hb
      (emitted_advance cfg (handle cfg (advance cfg s now).1 e now).1 now)
      (advance_off cfg (handle cfg (advance cfg s now).1 e now).1 now)
      (advance_truncated cfg (handle cfg (advance cfg s now).1 e now).1 now)
    simpa [List.append_assoc] using hc


theorem handle_not_spawning {cfg : Cfg} {s : St} (h : ∀ c, s.phase ≠ .spawning c) (e : Event) (now : Nat) :
    ∀ c, (handle cfg s e now).1.phase ≠ .spawning c := by
  intro c
  cases e with
  | cancel =>
    simp only [handle]
    split
    · rcases stop_cases cfg s .cancel now now with e | e <;> rw [e] <;> simp
    · simp [close]
    · exact h c
  | drained => simp only [handle]; split <;> exact h c
  | exited _ => simp only [handle]; split <;> exact h c
  | chunk _ => exact h c
  | eof => exact h c
  | spawned => exact h c
  | spawnFailed _ => exact h c
  | timer => exact h c

theorem live_not_spawning {cfg : Cfg} {s : St} (h : ∀ c, s.phase ≠ .spawning c) (e : Event) (now : Nat) :
    ∀ c, (live cfg s e now).1.phase ≠ .spawning c := by
  unfold live
  dsimp only
  split
  · exact advance_not_spawning h now
  · exact advance_not_spawning (handle_not_spawning (advance_not_spawning h now) e now) now

theorem not_spawning_iff {p : Phase} (h : ∀ c, p ≠ .spawning c) (hn : isEnded p = false) :
    p = .running ∨ ∃ w t, p = .stopping w t := by
  cases p with
  | spawning c => exact absurd rfl (h c)
  | running => exact Or.inl rfl
  | stopping w t => exact Or.inr ⟨w, t, rfl⟩
  | ended o => simp [isEnded] at hn

theorem tracks_run {cfg : Cfg} {s : St} {fx : List Effect} {out : Bytes} (h : Tracks cfg s fx out)
    (hp : s.phase = .running ∨ ∃ w t, s.phase = .stopping w t) (es : List (Event × Nat))
    (hn : isEnded (run cfg s es).1.phase = false) :
    Tracks cfg (run cfg s es).1 (fx ++ (run cfg s es).2) (out ++ chunksOf es) := by
  induction es generalizing s fx out with
  | nil => simpa [run, chunksOf] using h
  | cons e es ih =>
    obtain ⟨e, t⟩ := e
    have hns : ∀ c, s.phase ≠ .spawning c := by
      rcases hp with hp | ⟨w, t, hp⟩ <;> intro c hc <;> rw [hp] at hc <;> cases hc
    have hstep : step cfg s e t = live cfg s e t := by
      rcases hp with hp | ⟨w, t', hp⟩ <;> simp only [step, hp]
    simp only [run] at hn ⊢
    have h1n : isEnded (step cfg s e t).1.phase = false := by
      cases hq : isEnded (step cfg s e t).1.phase
      · rfl
      · rw [run_of_ended hq] at hn; rw [hq] at hn; cases hn
    rw [hstep] at h1n hn ⊢
    have h1 := tracks_live h e t h1n
    have hp1 := not_spawning_iff (live_not_spawning hns e t) h1n
    have := ih h1 hp1 hn
    simpa [chunksOf, List.append_assoc] using this

/-- I4 and I8 while the exec is open: the stream so far is exactly what the
child wrote after the spawn, in order, up to the cap — nothing lost, added,
reordered or rewritten, whatever the bytes are — and the offset and the
truncation flag say how much of it was kept. -/
theorem output_exact_open (cfg : Cfg) (es : List (Event × Nat))
    (hn : isEnded (run cfg St.start es).1.phase = false) :
    Tracks cfg (run cfg St.start es).1 (run cfg St.start es).2 (outputOf es) := by
  suffices ∀ c (es : List (Event × Nat)),
      isEnded (run cfg ⟨.spawning c, none, false, 0, false⟩ es).1.phase = false →
      Tracks cfg (run cfg ⟨.spawning c, none, false, 0, false⟩ es).1
        (run cfg ⟨.spawning c, none, false, 0, false⟩ es).2 (outputOf es) from this none es hn
  intro c es
  induction es generalizing c with
  | nil => intro _; exact ⟨by simp [run, bytesOut, emitted, outputOf], by simp [run, outputOf],
      by simp [run, outputOf]⟩
  | cons e es ih =>
    obtain ⟨e, t⟩ := e
    intro hn
    by_cases hdue : spawnBound cfg c ≤ t
    · exfalso
      simp only [run, step, hdue, ↓reduceIte] at hn
      rw [giveUp_eq rfl hdue, run_of_ended (by rfl)] at hn
      cases hn
    cases e with
    | spawned =>
      simp only [run] at hn ⊢
      have h1n : isEnded (step cfg ⟨.spawning c, none, false, 0, false⟩ .spawned t).1.phase = false := by
        cases hq : isEnded (step cfg ⟨.spawning c, none, false, 0, false⟩ .spawned t).1.phase
        · rfl
        · rw [run_of_ended hq] at hn; rw [hq] at hn; cases hn
      have h0 : Tracks cfg (step cfg ⟨.spawning c, none, false, 0, false⟩ .spawned t).1
          (step cfg ⟨.spawning c, none, false, 0, false⟩ .spawned t).2 [] := by
        refine ⟨?_, ?_, ?_⟩
        · simp only [step, hdue, ↓reduceIte, begin]
          cases c with
          | some c => simp only; split <;> simp [bytesOut, emitted_stop]
          | none => simp only; split <;> simp [bytesOut, emitted_stop, emitted]
        · simp only [step, hdue, ↓reduceIte, begin]
          cases c with
          | some c => simp only; split <;> (rw [stop_only_phase]; simp)
          | none => simp only; split <;> (try rw [stop_only_phase]) <;> simp
        · simp only [step, hdue, ↓reduceIte, begin]
          cases c with
          | some c => simp only; split <;> (rw [stop_only_phase]; simp)
          | none => simp only; split <;> (try rw [stop_only_phase]) <;> simp
      have hns : ∀ c', (step cfg ⟨.spawning c, none, false, 0, false⟩ .spawned t).1.phase ≠ .spawning c' := by
        intro c' hc'
        revert hc'
        simp only [step, hdue, ↓reduceIte, begin]
        cases c with
        | some c => simp only; split <;> (rcases stop_cases cfg _ _ _ t with e | e <;> rw [e] <;> simp)
        | none =>
          simp only; split
          · rcases stop_cases cfg _ _ _ t with e | e <;> rw [e] <;> simp
          · simp
      have := tracks_run h0 (not_spawning_iff hns h1n) es hn
      simpa [outputOf] using this
    | spawnFailed err =>
      simp only [run, step, hdue, ↓reduceIte] at hn
      rw [run_of_ended (by rfl)] at hn
      cases hn
    | cancel =>
      by_cases hd2 : spawnBound cfg (some (c.getD t)) ≤ t
      · exfalso
        simp only [run, step, hdue, hd2, ↓reduceIte] at hn
        rw [giveUp_eq rfl hd2, run_of_ended (by rfl)] at hn
        cases hn
      · simp only [run, step, hdue, hd2, ↓reduceIte]
        have := ih (some (c.getD t))
        simp only [run, step, hdue, hd2, ↓reduceIte] at hn
        simpa [outputOf] using this hn
    | chunk b =>
      simp only [run, step, hdue, ↓reduceIte] at hn ⊢
      simpa [outputOf] using ih c hn
    | eof =>
      simp only [run, step, hdue, ↓reduceIte] at hn ⊢
      simpa [outputOf] using ih c hn
    | drained =>
      simp only [run, step, hdue, ↓reduceIte] at hn ⊢
      simpa [outputOf] using ih c hn
    | exited st =>
      simp only [run, step, hdue, ↓reduceIte] at hn ⊢
      simpa [outputOf] using ih c hn
    | timer =>
      simp only [run, step, hdue, ↓reduceIte] at hn ⊢
      simpa [outputOf] using ih c hn


/-- Whether `advance` ends the exec: a function of where it is, its reap,
whether its output is done, and the time — never of its bytes. -/
def advanceEnds (cfg : Cfg) (s : St) (now : Nat) : Bool :=
  match s.phase with
  | .running =>
    match s.reaped with
    | some (_, r) => s.outDone || decide (drainEnd cfg r ≤ now)
    | none => decide (cfg.deadline ≤ now) && stopDue cfg s cfg.deadline now
  | .stopping _ since => stopDue cfg s since now
  | .spawning _ => false
  | .ended _ => true

theorem stopDue_phase (cfg : Cfg) (s : St) (p : Phase) (since now : Nat) :
    stopDue cfg { s with phase := p } since now = stopDue cfg s since now := rfl

theorem advanceStop_ended (cfg : Cfg) (s : St) (why : Why) (since now : Nat)
    (hp : s.phase = .stopping why since) :
    isEnded (advanceStop cfg s why since now).1.phase = stopDue cfg s since now := by
  rcases advanceStop_cases cfg s why since now with ⟨h, e⟩ | ⟨h, e⟩ <;> rw [e, h]
  · rw [hp]; rfl
  · rfl

theorem stop_ended (cfg : Cfg) (s : St) (why : Why) (since now : Nat) :
    isEnded (stop cfg s why since now).1.phase = stopDue cfg s since now := by
  unfold stop
  rw [advanceStop_ended cfg _ why since now rfl, stopDue_phase]

theorem advance_ended (cfg : Cfg) (s : St) (now : Nat) :
    isEnded (advance cfg s now).1.phase = advanceEnds cfg s now := by
  obtain ⟨phase, reaped, outDone, off, trunc⟩ := s
  cases phase with
  | spawning c => rfl
  | ended o => rfl
  | stopping w t => exact advanceStop_ended cfg _ w t now rfl
  | running =>
    cases reaped with
    | none =>
      simp only [advance, advanceEnds]
      split
      · rename_i hd; rw [stop_ended]; simp [hd]
      · rename_i hd; simp [hd, isEnded]
    | some p =>
      obtain ⟨st, r⟩ := p
      simp only [advance, advanceEnds]
      split
      · rename_i hd; simp only [close, isEnded]; exact hd.symm
      · rename_i hd; simp only [isEnded]; simpa using hd

/-- Time decides nothing twice: what `advance` left open, advancing again at
the same time leaves open. -/
theorem advanceEnds_advance (cfg : Cfg) (s : St) (now : Nat) (h : advanceEnds cfg s now = false) :
    advanceEnds cfg (advance cfg s now).1 now = false := by
  obtain ⟨phase, reaped, outDone, off, trunc⟩ := s
  cases phase with
  | spawning c => simpa [advance] using h
  | ended o => simp [advanceEnds] at h
  | stopping w t =>
    simp only [advance]
    rcases advanceStop_cases cfg ⟨.stopping w t, reaped, outDone, off, trunc⟩ w t now with ⟨_, e⟩ | ⟨hd, e⟩
    · rw [e]; exact h
    · simp only [advanceEnds] at h; rw [hd] at h; cases h
  | running =>
    cases reaped with
    | none =>
      simp only [advance]
      split
      · rename_i hd
        simp only [advanceEnds, hd, decide_true, Bool.true_and] at h
        rcases stop_cases cfg ⟨.running, none, outDone, off, trunc⟩ .deadline cfg.deadline now with e | e
        · rw [e]; exact h
        · have := stop_ended cfg ⟨.running, none, outDone, off, trunc⟩ .deadline cfg.deadline now
          rw [e, h] at this; cases this
      · exact h
    | some p =>
      obtain ⟨st, r⟩ := p
      simp only [advance]
      split
      · rename_i hd; simp only [advanceEnds] at h; rw [h] at hd; cases hd
      · exact h

theorem advanceEnds_congr (cfg : Cfg) {s s' : St} (hp : s.phase = s'.phase) (hr : s.reaped = s'.reaped)
    (ho : s.outDone = s'.outDone) (now : Nat) : advanceEnds cfg s now = advanceEnds cfg s' now := by
  unfold advanceEnds stopDue stopEnd
  rw [hp, hr, ho]

/-- I4: the step that ends an exec delivers no output. So the stream is what
was delivered while the exec was open (`output_exact`). -/
theorem ending_step_emits_nothing (cfg : Cfg) {s : St} (hs : isEnded s.phase = false) (e : Event) (now : Nat)
    (he : isEnded (step cfg s e now).1.phase = true) : emitted (step cfg s e now).2 = [] := by
  have hlive : ∀ s : St, isEnded (live cfg s e now).1.phase = true → emitted (live cfg s e now).2 = [] := by
    intro s he
    unfold live at he ⊢
    dsimp only at he ⊢
    by_cases hend : isEnded (advance cfg s now).1.phase = true
    · simp only [hend, ↓reduceIte]; exact emitted_advance cfg s now
    · simp only [hend, ↓reduceIte, Bool.false_eq_true] at he ⊢
      rw [emitted_append, emitted_append, emitted_advance, emitted_advance, List.nil_append, List.append_nil]
      by_cases hc : ∃ b, e = .chunk b
      · obtain ⟨b, rfl⟩ := hc
        exfalso
        rw [advance_ended] at he hend
        have h1 : advanceEnds cfg (advance cfg s now).1 now = false := by
          simpa using advanceEnds_advance cfg s now (by simpa using hend)
        rw [advanceEnds_congr cfg (s := (handle cfg (advance cfg s now).1 (.chunk b) now).1)
          (s' := (advance cfg s now).1) rfl rfl rfl, h1] at he
        cases he
      · have hp : e.payload = [] := by
          cases e with
          | chunk b => exact absurd ⟨b, rfl⟩ hc
          | _ => rfl
        exact (handle_quiet cfg _ hp now).1
  obtain ⟨phase, reaped, outDone, off, trunc⟩ := s
  cases phase with
  | ended o => simp [isEnded] at hs
  | running => exact hlive _ he
  | stopping w t => exact hlive _ he
  | spawning c =>
    simp only [step]
    split
    · exact emitted_stop _ _ _ _ _
    cases e <;> simp only
    case spawned =>
      simp only [begin]
      cases c with
      | some c => simp only; split <;> exact emitted_stop _ _ _ _ _
      | none => simp only; split <;> first | exact emitted_stop _ _ _ _ _ | rfl
    case cancel =>
      split
      · exact emitted_stop _ _ _ _ _
      · rfl
    all_goals rfl


theorem run_snoc (cfg : Cfg) (s : St) (es : List (Event × Nat)) (e : Event) (t : Nat) :
    run cfg s (es ++ [(e, t)]) =
      ((step cfg (run cfg s es).1 e t).1, (run cfg s es).2 ++ (step cfg (run cfg s es).1 e t).2) := by
  rw [run_append]
  simp [run]

theorem snoc_ind {α : Type} {P : List α → Prop} (nil : P []) (snoc : ∀ l a, P l → P (l ++ [a]))
    (l : List α) : P l := by
  rw [← List.reverse_reverse l]
  induction l.reverse with
  | nil => exact nil
  | cons a l ih => rw [List.reverse_cons]; exact snoc _ _ ih

/-- I4 and I8 over every trace: the stream is exactly what the child wrote
after the spawn, up to the cap, as delivered while the exec was open — up to
the event that ended it (the `k`-th), which delivers nothing. -/
theorem output_exact (cfg : Cfg) (es : List (Event × Nat)) :
    ∃ k ≤ es.length, isEnded (run cfg St.start (es.take k)).1.phase = false ∧
      bytesOut (run cfg St.start es).2 = (outputOf (es.take k)).take cfg.cap ∧
      (k < es.length → isEnded (run cfg St.start (es.take (k + 1))).1.phase = true) := by
  induction es using snoc_ind with
  | nil => exact ⟨0, Nat.le_refl _, rfl, by simp [run, bytesOut, emitted, outputOf], by simp⟩
  | snoc es x ih =>
    obtain ⟨e, t⟩ := x
    obtain ⟨k, hk, hopen, hbytes, hnext⟩ := ih
    by_cases hend : isEnded (run cfg St.start es).1.phase = true
    · have hlt : k < es.length := by
        rcases Nat.lt_or_eq_of_le hk with h | h
        · exact h
        · rw [h, List.take_length] at hopen; rw [hopen] at hend; cases hend
      refine ⟨k, by simp; omega, ?_, ?_, ?_⟩
      · rwa [List.take_append_of_le_length hk]
      · rw [run_ended_stable hend, List.take_append_of_le_length hk]; exact hbytes
      · intro _
        rw [List.take_append_of_le_length (by omega)]
        exact hnext hlt
    · have hopen' : isEnded (run cfg St.start es).1.phase = false := by simpa using hend
      have htk : (es ++ [(e, t)]).take es.length = es := by simp
      have htk1 : (es ++ [(e, t)]).take (es.length + 1) = es ++ [(e, t)] :=
        List.take_of_length_le (by simp)
      by_cases hend2 : isEnded (run cfg St.start (es ++ [(e, t)])).1.phase = true
      · refine ⟨es.length, by simp, by rw [htk]; exact hopen', ?_, ?_⟩
        · rw [run_snoc, bytesOut_append, htk]
          rw [run_snoc] at hend2
          have hq := ending_step_emits_nothing cfg hopen' e t hend2
          simp only [bytesOut, hq, List.map_nil, List.flatten_nil, List.append_nil]
          exact (output_exact_open cfg es hopen').1
        · intro _
          rw [htk1]; exact hend2
      · have hopen2 : isEnded (run cfg St.start (es ++ [(e, t)])).1.phase = false := by simpa using hend2
        refine ⟨es.length + 1, by simp, by rw [htk1]; exact hopen2, ?_, by simp⟩
        rw [htk1]
        exact (output_exact_open cfg _ hopen2).1


/-! ## I5: bounded completion -/

theorem satAdd_mono {a b : Nat} (h : a ≤ b) (k : Nat) : satAdd a k ≤ satAdd b k := by
  simp only [satAdd]; omega

theorem stopEnd_le_since (cfg : Cfg) (s : St) (since : Nat) : stopEnd cfg s since ≤ satAdd since cfg.killGrace := by
  unfold stopEnd
  split <;> omega

/-- I5: however the command behaves, the exec ends by the deadline plus the
kill grace. -/
theorem endBy_le_deadline {cfg : Cfg} {s : St} (h : Inv cfg s) {b : Nat} (hb : endBy cfg s = some b) :
    b ≤ satAdd cfg.deadline cfg.killGrace := by
  obtain ⟨phase, reaped, outDone, off, trunc⟩ := s
  cases phase with
  | spawning c =>
    simp only [endBy, Option.some.injEq] at hb
    subst hb
    exact satAdd_mono (spawnStop_le cfg c) _
  | ended o => simp [endBy] at hb
  | running =>
    cases reaped with
    | none => simp only [endBy, Option.some.injEq] at hb; omega
    | some p =>
      obtain ⟨st, r⟩ := p
      simp only [endBy, Option.some.injEq] at hb
      subst hb
      simp only [drainEnd]; omega
  | stopping w since =>
    simp only [endBy, Option.some.injEq] at hb
    subst hb
    have hs := (h.stopping w since rfl).1
    have : since ≤ cfg.deadline := by rcases hs with ⟨_, h⟩ | ⟨_, h⟩ <;> omega
    exact Nat.le_trans (stopEnd_le_since cfg _ since) (satAdd_mono this _)

/-- I5: once reaped, the exec ends by the reap plus the drain grace, even if a
job the child left behind holds its output open. -/
theorem endBy_le_reap {cfg : Cfg} {s : St} (h : Inv cfg s) {st : Status} {r b : Nat} (hr : s.reaped = some (st, r))
    (hb : endBy cfg s = some b) : b ≤ satAdd r cfg.drainGrace := by
  obtain ⟨phase, reaped, outDone, off, trunc⟩ := s
  simp only at hr
  subst hr
  cases phase with
  | spawning c =>
    have := (h.spawning c rfl).1
    simp at this
  | ended o => simp [endBy] at hb
  | running =>
    simp only [endBy, Option.some.injEq] at hb
    subst hb; simp only [drainEnd]; omega
  | stopping w since =>
    simp only [endBy, stopEnd, Option.some.injEq] at hb
    subst hb; omega

/-- I5: a cancel ends the exec by its time plus the kill grace — one that
stopped the running command, and one that came while the spawn was pending,
before the deadline. -/
theorem endBy_le_cancel {cfg : Cfg} {s : St} {c b : Nat}
    (hp : s.phase = .stopping .cancel c ∨ (s.phase = .spawning (some c) ∧ c < cfg.deadline))
    (hb : endBy cfg s = some b) : b ≤ satAdd c cfg.killGrace := by
  unfold endBy at hb
  rcases hp with hp | ⟨hp, hc⟩ <;> rw [hp] at hb <;> simp only [Option.some.injEq] at hb <;> subst hb
  · exact stopEnd_le_since cfg s c
  · simp [spawnBound, spawnStop, hc]

theorem advance_finishes {cfg : Cfg} {s : St} {now : Nat} (hs : isEnded s.phase = false)
    (he : isEnded (advance cfg s now).1.phase = true) : ∃ f, .finish f ∈ (advance cfg s now).2 := by
  obtain ⟨phase, reaped, outDone, off, trunc⟩ := s
  cases phase with
  | ended o => simp [isEnded] at hs
  | spawning c => simp [advance, isEnded] at he
  | stopping w t =>
    revert he
    simp only [advance]
    rcases advanceStop_cases cfg ⟨.stopping w t, reaped, outDone, off, trunc⟩ w t now with ⟨_, e⟩ | ⟨_, e⟩ <;>
      rw [e]
    · simp [isEnded]
    · intro _; exact ⟨⟨w.outcome, off, trunc, outDone⟩, by simp⟩
  | running =>
    revert he
    cases reaped with
    | none =>
      simp only [advance]
      split
      · rcases stop_cases cfg ⟨.running, none, outDone, off, trunc⟩ .deadline cfg.deadline now with e | e <;>
          rw [e]
        · simp [isEnded]
        · intro _; exact ⟨⟨Why.deadline.outcome, off, trunc, outDone⟩, by simp⟩
      · simp [isEnded]
    | some p =>
      obtain ⟨st, r⟩ := p
      simp only [advance]
      split
      · intro _; exact ⟨⟨st.outcome, off, trunc, outDone⟩, by simp [close]⟩
      · simp [isEnded]

/-- I5: any event at or past `endBy` — the timer the driver arms for
`nextWake` among them — ends the exec, with its `finish`. -/
theorem ends_at_endBy {cfg : Cfg} {s : St} (h : Inv cfg s) (hd : cfg.deadline ≤ u64Max) {b now : Nat}
    (hb : endBy cfg s = some b) (hnow : b ≤ now) (e : Event) :
    ∃ f, .finish f ∈ (step cfg s e now).2 ∧ (step cfg s e now).1.phase = .ended f.outcome := by
  have key : ∀ s : St, isEnded s.phase = false → advanceEnds cfg s now = true →
      ∃ f, .finish f ∈ (live cfg s e now).2 ∧ (live cfg s e now).1.phase = .ended f.outcome := by
    intro s hs ha
    have hae : isEnded (advance cfg s now).1.phase = true := by rw [advance_ended]; exact ha
    obtain ⟨f, hf⟩ := advance_finishes hs hae
    refine ⟨f, ?_, ?_⟩
    · unfold live; dsimp only; simp only [hae, ↓reduceIte]; exact hf
    · unfold live; dsimp only; simp only [hae, ↓reduceIte]; exact (records_advance cfg s now hf).1
  obtain ⟨phase, reaped, outDone, off, trunc⟩ := s
  cases phase with
  | spawning c =>
    have hr := (h.spawning c rfl).1
    simp only at hr
    subst hr
    simp only [endBy, Option.some.injEq] at hb
    subst hb
    simp only [step, hnow, ↓reduceIte]
    rw [giveUp_eq rfl hnow]
    exact ⟨⟨(spawnStop cfg c).1.outcome, off, trunc, outDone⟩, by simp, rfl⟩
  | ended o => simp [endBy] at hb
  | running =>
    apply key _ rfl
    cases reaped with
    | none =>
      simp only [endBy, Option.some.injEq] at hb
      subst hb
      simp only [advanceEnds, stopDue, stopEnd, Bool.and_eq_true, decide_eq_true_eq, Bool.or_eq_true,
        Option.isSome_none, Bool.false_and]
      simp only [Bool.false_eq_true, or_false]
      have h1 : cfg.deadline ≤ satAdd cfg.deadline cfg.killGrace :=
        Nat.le_min.mpr ⟨Nat.le_add_right _ _, hd⟩
      exact ⟨Nat.le_trans h1 hnow, decide_eq_true hnow⟩
    | some p =>
      obtain ⟨st, r⟩ := p
      simp only [endBy, Option.some.injEq] at hb
      subst hb
      simp [advanceEnds, hnow]
  | stopping w t =>
    apply key _ rfl
    simp only [endBy, Option.some.injEq] at hb
    subst hb
    simp [advanceEnds, stopDue, hnow]

/-- The timer is armed no later than the end is due, and exactly while the
exec has not ended, the spawn included. -/
theorem nextWake_le_endBy {cfg : Cfg} {s : St} (hd : cfg.deadline ≤ u64Max) :
    (∀ w, nextWake cfg s = some w → ∃ b, endBy cfg s = some b ∧ w ≤ b) ∧
      (∀ b, endBy cfg s = some b → ∃ w, nextWake cfg s = some w) := by
  obtain ⟨phase, reaped, outDone, off, trunc⟩ := s
  cases phase with
  | spawning c => simp [nextWake, endBy]
  | ended o => simp [nextWake, endBy]
  | stopping w t => simp [nextWake, endBy]
  | running =>
    cases reaped with
    | none =>
      simp only [nextWake, endBy, Option.some.injEq, forall_eq', exists_eq_left', exists_eq', implies_true,
        and_true]
      simp only [satAdd, u64Max] at hd ⊢; omega
    | some p => simp [nextWake, endBy]

/-- A timer that fires before the wake does nothing. -/
theorem timer_early_idle {cfg : Cfg} {s : St} (h : Inv cfg s) {w now : Nat} (hw : nextWake cfg s = some w)
    (hlt : now < w) : step cfg s .timer now = (s, []) := by
  have hidle : advance cfg s now = (s, []) := by
    obtain ⟨phase, reaped, outDone, off, trunc⟩ := s
    cases phase with
    | spawning c => rfl
    | ended o => rfl
    | stopping why since =>
      simp only [nextWake, Option.some.injEq] at hw
      subst hw
      simp only [advance, advanceStop]
      have hn := (h.stopping why since rfl).2
      have : stopDue cfg ⟨.stopping why since, reaped, outDone, off, trunc⟩ since now = false := by
        simp only [stopDue, Bool.or_eq_false_iff, decide_eq_false_iff_not, Nat.not_le, Bool.and_eq_false_iff]
        refine ⟨hlt, ?_⟩
        cases hr : reaped.isSome <;> cases outDone <;> simp_all
      simp [this]
    | running =>
      cases reaped with
      | none =>
        simp only [nextWake, Option.some.injEq] at hw
        subst hw
        exact advance_running_idle rfl rfl hlt
      | some p =>
        obtain ⟨st, r⟩ := p
        simp only [nextWake, Option.some.injEq] at hw
        subst hw
        have ho := (h.running rfl st r rfl).2
        simp only at ho
        simp [advance, ho, Nat.not_le.mpr hlt]
  obtain ⟨phase, reaped, outDone, off, trunc⟩ := s
  cases phase with
  | spawning c =>
    simp only [nextWake, Option.some.injEq] at hw
    subst hw
    simp [step, Nat.not_le.mpr hlt]
  | ended o => rfl
  | running => simp [step, live, hidle, handle, isEnded]
  | stopping why since => simp [step, live, hidle, handle, isEnded]


/-! ## I8: no control information in the output -/

/-- An event with a chunk's bytes forgotten. -/
def Event.control : Event → Event
  | .chunk _ => .chunk []
  | e => e

/-- A state with the stream's bookkeeping forgotten. -/
def St.forget (s : St) : St := { s with off := 0, truncated := false }

/-- An effect's control part: the kills and the outcome, never the output. -/
def Effect.ctl : Effect → Option Effect
  | .emit _ _ => none
  | .kill h => some (.kill h)
  | .finish f => some (.finish ⟨f.outcome, 0, false, f.complete⟩)

def controls (fx : List Effect) : List Effect := fx.filterMap Effect.ctl

theorem controls_append (a b : List Effect) : controls (a ++ b) = controls a ++ controls b := by
  simp [controls, List.filterMap_append]

theorem scanStep_control (cfg : Cfg) (sc : Scan) (e : Event) (t : Nat) :
    scanStep cfg sc (e.control, t) = scanStep cfg sc (e, t) := by
  cases sc <;> cases e <;> rfl

theorem foldl_scan_control (cfg : Cfg) (sc : Scan) (es : List (Event × Nat)) :
    (es.map fun p => (p.1.control, p.2)).foldl (scanStep cfg) sc = es.foldl (scanStep cfg) sc := by
  induction es generalizing sc with
  | nil => rfl
  | cons e es ih => simp only [List.map_cons, List.foldl_cons, scanStep_control, ih]

/-- I8, for the outcome: the contract's outcome never depends on the bytes
the command printed — a line that looks like an exit code decides nothing. -/
theorem firstCause_ignores_output (cfg : Cfg) {es es' : List (Event × Nat)}
    (h : es.map (fun p => (p.1.control, p.2)) = es'.map (fun p => (p.1.control, p.2))) :
    firstCause cfg es = firstCause cfg es' := by
  unfold firstCause
  rw [← foldl_scan_control cfg _ es, h, foldl_scan_control]

theorem close_forget (s : St) (o : Outcome) :
    (close s o).1.forget = (close s.forget o).1.forget ∧ controls (close s o).2 = controls (close s.forget o).2 :=
  ⟨rfl, rfl⟩

theorem advanceStop_forget (cfg : Cfg) (s : St) (why : Why) (since now : Nat) :
    (advanceStop cfg s why since now).1.forget = (advanceStop cfg s.forget why since now).1.forget ∧
      controls (advanceStop cfg s why since now).2 = controls (advanceStop cfg s.forget why since now).2 := by
  have hd : stopDue cfg s.forget since now = stopDue cfg s since now := rfl
  unfold advanceStop
  rw [hd]
  split <;> exact ⟨rfl, rfl⟩

theorem stop_forget (cfg : Cfg) (s : St) (why : Why) (since now : Nat) :
    (stop cfg s why since now).1.forget = (stop cfg s.forget why since now).1.forget ∧
      controls (stop cfg s why since now).2 = controls (stop cfg s.forget why since now).2 := by
  unfold stop
  have := advanceStop_forget cfg { s with phase := .stopping why since } why since now
  exact ⟨this.1, by simp only [controls, List.filterMap_cons] at this ⊢; rw [this.2]; rfl⟩

theorem advance_forget (cfg : Cfg) (s : St) (now : Nat) :
    (advance cfg s now).1.forget = (advance cfg s.forget now).1.forget ∧
      controls (advance cfg s now).2 = controls (advance cfg s.forget now).2 := by
  obtain ⟨phase, reaped, outDone, off, trunc⟩ := s
  cases phase with
  | spawning c => exact ⟨rfl, rfl⟩
  | ended o => exact ⟨rfl, rfl⟩
  | stopping w t => exact advanceStop_forget cfg _ w t now
  | running =>
    cases reaped with
    | none =>
      simp only [advance, St.forget]
      by_cases hd : cfg.deadline ≤ now <;> simp only [hd, ↓reduceIte]
      · exact stop_forget cfg _ _ _ _
      · simp
    | some p =>
      obtain ⟨st, r⟩ := p
      simp only [advance, St.forget]
      by_cases hc : (outDone || decide (drainEnd cfg r ≤ now)) = true <;> simp only [hc, ↓reduceIte] <;>
        exact ⟨rfl, rfl⟩

theorem handle_forget (cfg : Cfg) (s : St) (e : Event) (now : Nat) :
    (handle cfg s e now).1.forget = (handle cfg s.forget e.control now).1.forget ∧
      controls (handle cfg s e now).2 = controls (handle cfg s.forget e.control now).2 := by
  obtain ⟨phase, reaped, outDone, off, trunc⟩ := s
  cases e with
  | chunk b =>
    simp only [handle, output, Event.control, St.forget]
    refine ⟨by simp, ?_⟩
    split <;> simp [controls, Effect.ctl]
  | cancel =>
    cases phase with
    | running =>
      cases reaped with
      | none => exact stop_forget cfg _ _ _ _
      | some p => obtain ⟨st, r⟩ := p; exact ⟨rfl, rfl⟩
    | _ => exact ⟨rfl, rfl⟩
  | drained =>
    simp only [handle, Event.control, St.forget]
    by_cases hc : reaped.isSome = true <;> simp only [hc, ↓reduceIte] <;> simp
  | exited st =>
    simp only [handle, Event.control, St.forget]
    by_cases hc : reaped.isSome = true <;> simp only [hc, ↓reduceIte] <;> simp
  | eof => exact ⟨rfl, rfl⟩
  | spawned => exact ⟨rfl, rfl⟩
  | spawnFailed _ => exact ⟨rfl, rfl⟩
  | timer => exact ⟨rfl, rfl⟩

/-- Two states that agree but for the stream's bookkeeping step alike. -/
theorem forget_congr {s s' : St} (h : s.forget = s'.forget) :
    s.phase = s'.phase ∧ s.reaped = s'.reaped ∧ s.outDone = s'.outDone := by
  simp only [St.forget, St.mk.injEq] at h
  exact ⟨h.1, h.2.1, h.2.2.1⟩

theorem forget_forget (s : St) : s.forget.forget = s.forget := rfl


theorem control_control (e : Event) : e.control.control = e.control := by cases e <;> rfl

theorem advance_forget_eq (cfg : Cfg) {s s' : St} (h : s.forget = s'.forget) (now : Nat) :
    (advance cfg s now).1.forget = (advance cfg s' now).1.forget ∧
      controls (advance cfg s now).2 = controls (advance cfg s' now).2 := by
  have h1 := advance_forget cfg s now
  have h2 := advance_forget cfg s' now
  rw [h] at h1
  exact ⟨h1.1.trans h2.1.symm, h1.2.trans h2.2.symm⟩

theorem handle_forget_eq (cfg : Cfg) {s s' : St} (h : s.forget = s'.forget) {e e' : Event}
    (he : e.control = e'.control) (now : Nat) :
    (handle cfg s e now).1.forget = (handle cfg s' e' now).1.forget ∧
      controls (handle cfg s e now).2 = controls (handle cfg s' e' now).2 := by
  have h1 := handle_forget cfg s e now
  have h2 := handle_forget cfg s' e' now
  rw [h, he] at h1
  exact ⟨h1.1.trans h2.1.symm, h1.2.trans h2.2.symm⟩

theorem live_forget_eq (cfg : Cfg) {s s' : St} (h : s.forget = s'.forget) {e e' : Event}
    (he : e.control = e'.control) (now : Nat) :
    (live cfg s e now).1.forget = (live cfg s' e' now).1.forget ∧
      controls (live cfg s e now).2 = controls (live cfg s' e' now).2 := by
  have ha := advance_forget_eq cfg h now
  have hp := (forget_congr ha.1).1
  unfold live
  dsimp only
  rw [hp]
  split
  · exact ha
  · have hb := handle_forget_eq cfg ha.1 he now
    have hc := advance_forget_eq cfg hb.1 now
    refine ⟨hc.1, ?_⟩
    simp only [controls_append, ha.2, hb.2, hc.2]

theorem step_forget_eq (cfg : Cfg) {s s' : St} (h : s.forget = s'.forget) {e e' : Event}
    (he : e.control = e'.control) (now : Nat) :
    (step cfg s e now).1.forget = (step cfg s' e' now).1.forget ∧
      controls (step cfg s e now).2 = controls (step cfg s' e' now).2 := by
  have hp := (forget_congr h).1
  have hlive := live_forget_eq cfg h he now
  obtain ⟨phase, reaped, outDone, off, trunc⟩ := s
  obtain ⟨phase', reaped', outDone', off', trunc'⟩ := s'
  simp only at hp
  subst hp
  cases phase with
  | ended o => exact ⟨h, rfl⟩
  | running => exact hlive
  | stopping w t => exact hlive
  | spawning c =>
    have hrest := forget_congr h
    simp only at hrest
    obtain ⟨_, rfl, rfl⟩ := hrest
    simp only [step]
    by_cases hdue : spawnBound cfg c ≤ now
    · simp only [hdue, ↓reduceIte, giveUp]; exact stop_forget_eq' cfg h _ _ _
    simp only [hdue, ↓reduceIte]
    cases e <;> cases e' <;> simp only [Event.control] at he <;> try cases he
    all_goals first
      | exact ⟨h, rfl⟩
      | (simp [close, St.forget, controls, Effect.ctl]; done)
      | skip
    · -- spawned
      simp only [begin]
      cases c with
      | some c =>
        simp only
        split
        · exact stop_forget_eq' cfg h _ _ _
        · exact stop_forget_eq' cfg h _ _ _
      | none =>
        simp only
        split
        · exact stop_forget_eq' cfg h _ _ _
        · simp [St.forget]
    · -- cancel
      simp only
      split
      · simp only [giveUp]; exact stop_forget_eq' cfg h _ _ _
      · exact ⟨by simp [St.forget], rfl⟩
  where
    stop_forget_eq' (cfg : Cfg) {s s' : St} (h : s.forget = s'.forget) (why : Why) (since now : Nat) :
        (stop cfg s why since now).1.forget = (stop cfg s' why since now).1.forget ∧
          controls (stop cfg s why since now).2 = controls (stop cfg s' why since now).2 := by
      have h1 := stop_forget cfg s why since now
      have h2 := stop_forget cfg s' why since now
      rw [h] at h1
      exact ⟨h1.1.trans h2.1.symm, h1.2.trans h2.2.symm⟩


theorem nextWake_forget (cfg : Cfg) {s s' : St} (h : s.forget = s'.forget) : nextWake cfg s = nextWake cfg s' := by
  obtain ⟨hp, hr, _⟩ := forget_congr h
  unfold nextWake stopEnd
  rw [hp, hr]

theorem trace_forget (cfg : Cfg) {s s' : St} (h : s.forget = s'.forget) {es es' : List (Event × Nat)}
    (he : es.map (fun p => (p.1.control, p.2)) = es'.map (fun p => (p.1.control, p.2))) :
    (trace cfg s es).map (fun r => (r.1.forget, controls r.2.1, r.2.2)) =
      (trace cfg s' es').map (fun r => (r.1.forget, controls r.2.1, r.2.2)) := by
  induction es generalizing s s' es' with
  | nil => cases es' with
    | nil => rfl
    | cons _ _ => simp at he
  | cons e es ih =>
    cases es' with
    | nil => simp at he
    | cons e' es' =>
      obtain ⟨e, t⟩ := e
      obtain ⟨e', t'⟩ := e'
      simp only [List.map_cons, List.cons.injEq, Prod.mk.injEq] at he
      obtain ⟨⟨hc, rfl⟩, hrest⟩ := he
      have hs := step_forget_eq cfg h hc t
      simp only [trace, List.map_cons, List.cons.injEq, Prod.mk.injEq]
      exact ⟨⟨hs.1, hs.2, nextWake_forget cfg hs.1⟩, ih hs.1 hrest⟩

/-- I8 over every trace: step by step — where the exec is, its reap, whether
its output is done, every kill, the end and its outcome, and the next wake —
nothing depends on the bytes the command printed. Only the stream does. -/
theorem control_ignores_output (cfg : Cfg) {es es' : List (Event × Nat)}
    (h : es.map (fun p => (p.1.control, p.2)) = es'.map (fun p => (p.1.control, p.2))) :
    (trace cfg St.start es).map (fun r => (r.1.forget, controls r.2.1, r.2.2)) =
      (trace cfg St.start es').map (fun r => (r.1.forget, controls r.2.1, r.2.2)) :=
  trace_forget cfg rfl h


/-! ## When things happen -/

theorem kill_false_advanceStop (cfg : Cfg) (s : St) (why : Why) (since now : Nat) :
    .kill false ∉ (advanceStop cfg s why since now).2 := by
  rcases advanceStop_cases cfg s why since now with ⟨_, e⟩ | ⟨_, e⟩ <;> rw [e] <;> simp

theorem kill_false_advance {cfg : Cfg} {s : St} {now : Nat} (h : .kill false ∈ (advance cfg s now).2) :
    cfg.deadline ≤ now := by
  revert h
  unfold advance
  split
  · split
    · split
      · simp [close]
      · simp
    · split
      · intro _; assumption
      · simp
  · intro h; exact absurd h (kill_false_advanceStop _ _ _ _ _)
  · simp

theorem kill_false_handle {cfg : Cfg} {s : St} {e : Event} {now : Nat} (h : .kill false ∈ (handle cfg s e now).2) :
    e = .cancel := by
  cases e with
  | cancel => rfl
  | chunk b => simp only [handle, output] at h; split at h <;> simp at h
  | drained => simp only [handle] at h; cases h
  | exited _ => simp only [handle] at h; cases h
  | eof => cases h
  | spawned => cases h
  | spawnFailed _ => cases h
  | timer => cases h

/-- The tree is never stopped early: the soft kill goes out only once the
deadline has come, or for a cancel (one that just arrived, or one that came
during the spawn). -/
theorem kill_soft_when (cfg : Cfg) (hd : cfg.deadline ≤ u64Max) (s : St) (e : Event) (now : Nat)
    (h : .kill false ∈ (step cfg s e now).2) :
    cfg.deadline ≤ now ∨ e = .cancel ∨ ∃ c, s.phase = .spawning (some c) := by
  have hlive : ∀ s : St, .kill false ∈ (live cfg s e now).2 → cfg.deadline ≤ now ∨ e = .cancel := by
    intro s h
    unfold live at h
    dsimp only at h
    split at h
    · exact Or.inl (kill_false_advance h)
    · simp only [List.mem_append] at h
      rcases h with (h | h) | h
      · exact Or.inl (kill_false_advance h)
      · exact Or.inr (kill_false_handle h)
      · exact Or.inl (kill_false_advance h)
  obtain ⟨phase, reaped, outDone, off, trunc⟩ := s
  cases phase with
  | ended o => cases h
  | running => rcases hlive _ h with h | h; exact Or.inl h; exact Or.inr (Or.inl h)
  | stopping w t => rcases hlive _ h with h | h; exact Or.inl h; exact Or.inr (Or.inl h)
  | spawning c =>
    cases c with
    | some c => exact Or.inr (Or.inr ⟨c, rfl⟩)
    | none =>
      simp only [step] at h
      by_cases hdue : spawnBound cfg none ≤ now
      · left
        have : cfg.deadline ≤ spawnBound cfg none := Nat.le_min.mpr ⟨Nat.le_add_right _ _, hd⟩
        omega
      simp only [hdue, ↓reduceIte] at h
      cases e with
      | spawned =>
        simp only [begin] at h
        split at h
        · exact Or.inl (by assumption)
        · cases h
      | cancel => exact Or.inr (Or.inl rfl)
      | spawnFailed _ => simp [close] at h
      | chunk _ => cases h
      | eof => cases h
      | drained => cases h
      | exited _ => cases h
      | timer => cases h

/-- The output is done only by EOF, or by `drained` after the reap (or, for a
spawn failure, because there is none). -/
theorem outDone_step (cfg : Cfg) (s : St) (e : Event) (now : Nat)
    (h : (step cfg s e now).1.outDone = true) :
    s.outDone = true ∨ e = .eof ∨ (e = .drained ∧ s.reaped.isSome = true) ∨ ∃ err, e = .spawnFailed err := by
  have hadv : ∀ s : St, (advance cfg s now).1.outDone = s.outDone := fun s => by rw [advance_only_phase]
  have hadvr : ∀ s : St, (advance cfg s now).1.reaped = s.reaped := fun s => by rw [advance_only_phase]
  have hlive : ∀ s : St, (live cfg s e now).1.outDone = true →
      s.outDone = true ∨ e = .eof ∨ (e = .drained ∧ s.reaped.isSome = true) := by
    intro s h
    unfold live at h
    dsimp only at h
    split at h
    · exact Or.inl (by rw [hadv] at h; exact h)
    · rw [hadv] at h
      cases e with
      | eof => exact Or.inr (Or.inl rfl)
      | drained =>
        simp only [handle] at h
        split at h
        · rename_i hr; rw [hadvr] at hr; exact Or.inr (Or.inr ⟨rfl, hr⟩)
        · exact Or.inl (by rw [hadv] at h; exact h)
      | chunk b => exact Or.inl (by simpa [handle, output, hadv] using h)
      | exited st =>
        simp only [handle] at h
        split at h <;> exact Or.inl (by simpa [hadv] using h)
      | cancel =>
        simp only [handle] at h
        split at h
        · rw [stop_only_phase] at h; exact Or.inl (by simpa [hadv] using h)
        · exact Or.inl (by simpa [close, hadv] using h)
        · exact Or.inl (by simpa [hadv] using h)
      | spawned => exact Or.inl (by simpa [handle, hadv] using h)
      | spawnFailed _ => exact Or.inl (by simpa [handle, hadv] using h)
      | timer => exact Or.inl (by simpa [handle, hadv] using h)
  obtain ⟨phase, reaped, outDone, off, trunc⟩ := s
  cases phase with
  | ended o => exact Or.inl h
  | running => rcases hlive _ h with h | h | h; exact Or.inl h; exact Or.inr (Or.inl h); exact Or.inr (Or.inr (Or.inl h))
  | stopping w t => rcases hlive _ h with h | h | h; exact Or.inl h; exact Or.inr (Or.inl h); exact Or.inr (Or.inr (Or.inl h))
  | spawning c =>
    simp only [step] at h
    by_cases hdue : spawnBound cfg c ≤ now
    · simp only [hdue, ↓reduceIte, giveUp] at h
      rw [stop_only_phase] at h; exact Or.inl h
    simp only [hdue, ↓reduceIte] at h
    cases e with
    | spawnFailed err => exact Or.inr (Or.inr (Or.inr ⟨err, rfl⟩))
    | spawned =>
      left
      simp only [begin] at h
      cases c with
      | some c => simp only at h; split at h <;> (rw [stop_only_phase] at h; exact h)
      | none => simp only at h; split at h <;> first | (rw [stop_only_phase] at h; exact h) | exact h
    | cancel =>
      left
      simp only at h
      split at h
      · simp only [giveUp] at h; rw [stop_only_phase] at h; exact h
      · exact h
    | _ => exact Or.inl h


theorem advance_natural_finish {cfg : Cfg} {s : St} {now : Nat} {f : End} (hf : .finish f ∈ (advance cfg s now).2)
    (hn : f.outcome.isStop = false) :
    ∃ st r, s.reaped = some (st, r) ∧ (s.outDone = true ∨ drainEnd cfg r ≤ now) := by
  obtain ⟨phase, reaped, outDone, off, trunc⟩ := s
  cases phase with
  | spawning c => cases hf
  | ended o => cases hf
  | stopping w t =>
    have hr := records_advance cfg _ now hf
    rcases advanceStop_cases cfg ⟨.stopping w t, reaped, outDone, off, trunc⟩ w t now with ⟨_, e⟩ | ⟨_, e⟩
    · simp only [advance, e] at hf; cases hf
    · simp only [advance, e] at hr
      have := hr.1
      simp only [Phase.ended.injEq] at this
      rw [← this, Why.outcome_isStop] at hn; cases hn
  | running =>
    cases reaped with
    | none =>
      simp only [advance] at hf
      split at hf
      · rcases stop_cases cfg ⟨.running, none, outDone, off, trunc⟩ .deadline cfg.deadline now with e | e <;>
          rw [e] at hf
        · simp at hf
        · simp only [List.mem_cons, Effect.finish.injEq, reduceCtorEq, false_or, List.not_mem_nil,
            or_false] at hf
          subst hf; simp [Why.outcome, Outcome.isStop] at hn
      · cases hf
    | some p =>
      obtain ⟨st, r⟩ := p
      simp only [advance] at hf
      split at hf
      · rename_i hc
        refine ⟨st, r, rfl, ?_⟩
        simp only [Bool.or_eq_true, decide_eq_true_eq] at hc
        exact hc
      · cases hf

theorem handle_natural_finish {cfg : Cfg} {s : St} {e : Event} {now : Nat} {f : End}
    (hf : .finish f ∈ (handle cfg s e now).2) : e = .cancel := by
  cases e with
  | cancel => rfl
  | chunk b => simp only [handle, output] at hf; split at hf <;> simp at hf
  | drained => simp only [handle] at hf; cases hf
  | exited _ => simp only [handle] at hf; cases hf
  | eof => cases hf
  | spawned => cases hf
  | spawnFailed _ => cases hf
  | timer => cases hf

/-- I4: a child that exited on its own ends with its output incomplete only
when the drain bound has passed since its reap, or a cancel cut the wait: the
machine never gives up on output it could still get. -/
theorem natural_incomplete_due (cfg : Cfg) {s : St} (hs : isEnded s.phase = false) (e : Event) (now : Nat)
    {f : End} (hf : .finish f ∈ (step cfg s e now).2) (hn : f.outcome.isStop = false)
    (hsf : ∀ err, f.outcome ≠ .spawnFailed err) (hc : f.complete = false) :
    e = .cancel ∨ ∃ st r, (step cfg s e now).1.reaped = some (st, r) ∧ drainEnd cfg r ≤ now := by
  have hrec := records_step cfg s e now hf
  have hadvo : ∀ s : St, (advance cfg s now).1.outDone = s.outDone := fun s => by rw [advance_only_phase]
  have hadvr : ∀ s : St, (advance cfg s now).1.reaped = s.reaped := fun s => by rw [advance_only_phase]
  -- the end's `complete` is the last state's `outDone`, which is false
  have hdone : (step cfg s e now).1.outDone = false := by rw [← hrec.2.2.2]; exact hc
  obtain ⟨phase, reaped, outDone, off, trunc⟩ := s
  have hlive : phase = .running ∨ (∃ w t, phase = .stopping w t) →
      e = .cancel ∨ ∃ st r, (step cfg ⟨phase, reaped, outDone, off, trunc⟩ e now).1.reaped = some (st, r) ∧
        drainEnd cfg r ≤ now := by
    intro hp
    have hstep : step cfg ⟨phase, reaped, outDone, off, trunc⟩ e now =
        live cfg ⟨phase, reaped, outDone, off, trunc⟩ e now := by
      rcases hp with rfl | ⟨w, t, rfl⟩ <;> rfl
    rw [hstep] at hf hdone ⊢
    unfold live at hf hdone ⊢
    dsimp only at hf hdone ⊢
    by_cases hend : isEnded (advance cfg ⟨phase, reaped, outDone, off, trunc⟩ now).1.phase = true
    · simp only [hend, ↓reduceIte] at hf hdone ⊢
      obtain ⟨st, r, hr, hd⟩ := advance_natural_finish hf hn
      rw [hadvo] at hdone
      right
      refine ⟨st, r, by rw [hadvr]; exact hr, ?_⟩
      rcases hd with hd | hd
      · rw [hd] at hdone; cases hdone
      · exact hd
    · simp only [hend, ↓reduceIte, Bool.false_eq_true, List.mem_append] at hf hdone ⊢
      rcases hf with (hf | hf) | hf
      · exact absurd (records_ended (records_advance cfg _ now hf)) hend
      · exact Or.inl (handle_natural_finish hf)
      · obtain ⟨st, r, hr, hd⟩ := advance_natural_finish hf hn
        rw [hadvo] at hdone
        right
        refine ⟨st, r, by rw [hadvr]; exact hr, ?_⟩
        rcases hd with hd | hd
        · rw [hd] at hdone; cases hdone
        · exact hd
  cases phase with
  | ended o => simp [isEnded] at hs
  | running => exact hlive (Or.inl rfl)
  | stopping w t => exact hlive (Or.inr ⟨w, t, rfl⟩)
  | spawning c =>
    exfalso
    have key : ∀ why since, .finish f ∈ (stop cfg ⟨.spawning c, reaped, outDone, off, trunc⟩ why since now).2 →
        False := by
      intro why since h
      have := (records_stop cfg _ why since now h).1
      rcases stop_cases cfg ⟨.spawning c, reaped, outDone, off, trunc⟩ why since now with e | e <;>
        rw [e] at this
      · cases this
      · simp only [Phase.ended.injEq] at this
        rw [← this, Why.outcome_isStop] at hn; cases hn
    simp only [step] at hf
    by_cases hdue : spawnBound cfg c ≤ now
    · simp only [hdue, ↓reduceIte, giveUp] at hf; exact key _ _ hf
    simp only [hdue, ↓reduceIte] at hf
    cases e with
    | spawnFailed err =>
      simp only [close, List.mem_singleton, Effect.finish.injEq] at hf
      subst hf; exact absurd rfl (hsf err)
    | spawned =>
      simp only [begin] at hf
      cases c with
      | some c => simp only at hf; split at hf <;> exact key _ _ hf
      | none => simp only at hf; split at hf; exact key _ _ hf; cases hf
    | cancel =>
      simp only at hf
      split at hf
      · simp only [giveUp] at hf; exact key _ _ hf
      · cases hf
    | chunk _ => cases hf
    | eof => cases hf
    | drained => cases hf
    | exited _ => cases hf
    | timer => cases hf


/-! ## Liveness -/

theorem endBy_some {cfg : Cfg} {s : St} (hp : isEnded s.phase = false) : ∃ b, endBy cfg s = some b := by
  unfold endBy
  obtain ⟨phase, reaped, outDone, off, trunc⟩ := s
  cases phase with
  | ended o => simp [isEnded] at hp
  | spawning c => exact ⟨_, rfl⟩
  | stopping w t => exact ⟨_, rfl⟩
  | running =>
    cases reaped with
    | none => exact ⟨_, rfl⟩
    | some p => exact ⟨_, rfl⟩

/-- I5, with no assumption on the command or the spawn: an exec that has not
ended ends at the first event at or past its deadline plus the kill grace —
while the spawn is pending too. -/
theorem ends_after_deadline {cfg : Cfg} {s : St} (h : Inv cfg s) (hd : cfg.deadline ≤ u64Max)
    (hp : isEnded s.phase = false) (e : Event) {now : Nat}
    (hnow : satAdd cfg.deadline cfg.killGrace ≤ now) :
    ∃ f, .finish f ∈ (step cfg s e now).2 ∧ (step cfg s e now).1.phase = .ended f.outcome := by
  obtain ⟨b, hb⟩ := endBy_some (cfg := cfg) hp
  exact ends_at_endBy h hd hb (Nat.le_trans (endBy_le_deadline h hb) hnow) e

/-- I5 while the spawn is pending: a spawn that does not come back holds the
exec no longer than its bound — the deadline plus the kill grace, or a cancel
plus it. Any event at or past it (the timer armed for `nextWake` among them)
ends the exec, with the stop's outcome. -/
theorem late_spawn_ends {cfg : Cfg} {s : St} (h : Inv cfg s) {c : Option Nat} (hp : s.phase = .spawning c)
    (e : Event) {now : Nat} (hnow : spawnBound cfg c ≤ now) :
    ∃ f, .finish f ∈ (step cfg s e now).2 ∧ (step cfg s e now).1.phase = .ended f.outcome ∧
      f.outcome = (spawnStop cfg c).1.outcome := by
  have hr := (h.spawning c hp).1
  unfold step
  rw [hp]
  simp only [hnow, ↓reduceIte]
  rw [giveUp_eq hr hnow]
  exact ⟨⟨(spawnStop cfg c).1.outcome, s.off, s.truncated, s.outDone⟩, by simp, rfl, rfl⟩

/-! ## The REMOTE_EXEC mapping -/

/-- Every outcome becomes a terminal state of the cross-device FSM. -/
theorem remoteExec_terminal (o : Outcome) : (remoteExec o).1.terminal = true := by
  cases o with
  | exited c => cases c <;> rfl
  | _ => rfl

/-- DONE_OK exactly for a zero exit. -/
theorem remoteExec_doneOk_iff (o : Outcome) : (remoteExec o).1 = .doneOk ↔ o = .exited 0 := by
  cases o with
  | exited c => cases c <;> simp [remoteExec]
  | _ => simp [remoteExec]

/-- CANCELLED exactly for a cancel. -/
theorem remoteExec_cancelled_iff (o : Outcome) : (remoteExec o).1 = .cancelled ↔ o = .cancelled := by
  cases o with
  | exited c => cases c <;> simp [remoteExec]
  | _ => simp [remoteExec]

/-- The exit code: a normal exit's own, `128 + signal` for a signal death, 124
for a timeout, 130 for a cancel, 1 when nothing ran. -/
theorem remoteExec_code (o : Outcome) :
    (remoteExec o).2 = match o with
      | .exited c => c
      | .signaled s => 128 + s
      | .timedOut => 124
      | .cancelled => 130
      | .spawnFailed _ => 1 := by
  cases o with
  | exited c => cases c <;> rfl
  | _ => rfl

/-- The terminal frame is a legal FSM step from EXECUTING — for a cancel, by
way of CANCEL_REQUESTED, which the cancel handler has already entered. -/
theorem remoteExec_valid (o : Outcome) :
    (o ≠ .cancelled → fsmValid .executing (remoteExec o).1 = true) ∧
      (o = .cancelled → fsmValid .executing .cancelRequested = true ∧
        fsmValid .cancelRequested (remoteExec o).1 = true) := by
  refine ⟨fun h => ?_, fun h => ?_⟩
  · cases o with
    | exited c => cases c <;> rfl
    | cancelled => exact absurd rfl h
    | _ => rfl
  · subst h; exact ⟨rfl, rfl⟩


/-- A hard kill's circumstances: the exec ended with the stop's outcome, the
stop was decided for the deadline (at the deadline) or for a cancel (before
it), and it was due — its grace over, or the child reaped with its output
done. -/
def HardDue (cfg : Cfg) (s : St) (now : Nat) : Prop :=
  ∃ (why : Why) (since : Nat), s.phase = .ended why.outcome ∧ stopDue cfg s since now = true ∧
    ((why = .deadline ∧ since = cfg.deadline) ∨ (why = .cancel ∧ since < cfg.deadline))

theorem hard_advanceStop {cfg : Cfg} {s : St} {why : Why} {since now : Nat}
    (hw : (why = .deadline ∧ since = cfg.deadline) ∨ (why = .cancel ∧ since < cfg.deadline))
    (h : .kill true ∈ (advanceStop cfg s why since now).2) : HardDue cfg (advanceStop cfg s why since now).1 now := by
  rcases advanceStop_cases cfg s why since now with ⟨_, e⟩ | ⟨hd, e⟩ <;> rw [e] at h ⊢
  · cases h
  · exact ⟨why, since, rfl, hd, hw⟩

theorem hard_stop {cfg : Cfg} {s : St} {why : Why} {since now : Nat}
    (hw : (why = .deadline ∧ since = cfg.deadline) ∨ (why = .cancel ∧ since < cfg.deadline))
    (h : .kill true ∈ (stop cfg s why since now).2) : HardDue cfg (stop cfg s why since now).1 now := by
  unfold stop at h ⊢
  simp only [List.mem_cons, Effect.kill.injEq, Bool.true_eq_false, false_or] at h
  have := hard_advanceStop (s := { s with phase := .stopping why since }) hw h
  exact this

theorem hard_advance {cfg : Cfg} {s : St} (hi : Loose cfg s) {now : Nat} (h : .kill true ∈ (advance cfg s now).2) :
    HardDue cfg (advance cfg s now).1 now := by
  obtain ⟨phase, reaped, outDone, off, trunc⟩ := s
  cases phase with
  | spawning c => cases h
  | ended o => cases h
  | stopping w t => exact hard_advanceStop (hi.stopping w t rfl) h
  | running =>
    cases reaped with
    | none =>
      simp only [advance] at h ⊢
      split at h
      · rename_i hd; simp only [hd, ↓reduceIte]; exact hard_stop (Or.inl ⟨rfl, rfl⟩) h
      · cases h
    | some p =>
      obtain ⟨st, r⟩ := p
      simp only [advance] at h
      split at h
      · simp [close] at h
      · cases h

theorem hard_handle {cfg : Cfg} {s : St} {e : Event} {now : Nat}
    (hlt : s.phase = .running → s.reaped = none → now < cfg.deadline)
    (h : .kill true ∈ (handle cfg s e now).2) : HardDue cfg (handle cfg s e now).1 now := by
  cases e with
  | cancel =>
    obtain ⟨phase, reaped, outDone, off, trunc⟩ := s
    cases phase with
    | running =>
      cases reaped with
      | none => exact hard_stop (Or.inr ⟨rfl, hlt rfl rfl⟩) h
      | some p => obtain ⟨st, r⟩ := p; simp [handle, close] at h
    | _ => cases h
  | chunk b => simp only [handle, output] at h; split at h <;> simp at h
  | drained => simp only [handle] at h; cases h
  | exited _ => simp only [handle] at h; cases h
  | eof => cases h
  | spawned => cases h
  | spawnFailed _ => cases h
  | timer => cases h

theorem hardDue_advance {cfg : Cfg} {s : St} {now : Nat} (h : HardDue cfg s now) :
    advance cfg s now = (s, []) := by
  obtain ⟨why, since, hp, _⟩ := h
  exact advance_of_ended (by rw [hp]; rfl) now

/-- I6, the grace: the hard kill goes out only when the stop is due — its
kill grace over (counted from the deadline, or from the cancel), or the child
reaped with its output done — and it ends the exec with the stop's outcome. -/
theorem kill_hard_due {cfg : Cfg} {s : St} (hi : Inv cfg s) (e : Event) (now : Nat)
    (h : .kill true ∈ (step cfg s e now).2) : HardDue cfg (step cfg s e now).1 now := by
  have hlive : ∀ s : St, Inv cfg s → (∀ c, s.phase ≠ .spawning c) → .kill true ∈ (live cfg s e now).2 →
      HardDue cfg (live cfg s e now).1 now := by
    intro s hi hsp h
    unfold live at h ⊢
    dsimp only at h ⊢
    by_cases hend : isEnded (advance cfg s now).1.phase = true
    · simp only [hend, ↓reduceIte] at h ⊢; exact hard_advance hi.loose h
    · simp only [hend, ↓reduceIte, Bool.false_eq_true, List.mem_append] at h ⊢
      rcases h with (h | h) | h
      · have := hard_advance hi.loose h
        obtain ⟨_, _, hp, _⟩ := this
        rw [hp] at hend; exact absurd rfl hend
      · have hd := hard_handle (fun hp hr => advance_running_lt hp hr) h
        rw [hardDue_advance hd]; exact hd
      · exact hard_advance (loose_handle (inv_advance (cfg := cfg) hi.loose now)
          (advance_not_spawning hsp now) e (fun hp hr => advance_running_lt hp hr)) h
  obtain ⟨phase, reaped, outDone, off, trunc⟩ := s
  cases phase with
  | ended o => cases h
  | running => exact hlive _ hi (fun c hc => by cases hc) h
  | stopping w t => exact hlive _ hi (fun c hc => by cases hc) h
  | spawning c =>
    revert h
    simp only [step]
    split
    · simp only [giveUp]; exact hard_stop (spawnStop_ok cfg c)
    cases e <;> simp only
    case spawnFailed err => simp [close]
    case spawned =>
      simp only [begin]
      cases c with
      | some c =>
        simp only
        split
        · rename_i hc; exact hard_stop (Or.inr ⟨rfl, hc⟩)
        · exact hard_stop (Or.inl ⟨rfl, rfl⟩)
      | none =>
        simp only
        split
        · exact hard_stop (Or.inl ⟨rfl, rfl⟩)
        · intro h; cases h
    case cancel =>
      split
      · simp only [giveUp]; exact hard_stop (spawnStop_ok cfg _)
      · intro h; cases h
    all_goals intro h; cases h

/-! ## What the replaced paths do, characterized -/

/-- What a REMOTE_EXEC frame cannot tell apart: `exit 124` and a timeout are
the same state and code, and so are `exit 1` and a spawn failure; `exit 130`
and a cancel share a code (the state tells them apart). Only the frame's
`error` text distinguishes the first two. -/
theorem remoteExec_code_collides (e : Bytes) :
    remoteExec (.exited 124) = remoteExec .timedOut ∧ remoteExec (.exited 1) = remoteExec (.spawnFailed e) ∧
      (remoteExec (.exited 130)).2 = (remoteExec .cancelled).2 ∧
      (remoteExec (.exited 130)).1 ≠ (remoteExec .cancelled).1 := by
  refine ⟨rfl, rfl, rfl, by decide⟩

/-- After CANCEL_REQUESTED, whatever the exec's outcome, its terminal frame is
a legal step: CANCELLED for the cancel's own stop, DONE_NOT_OK for a failure,
and DONE_OK for a cancel that lost the race to the child's `exit 0`. The
cancel handler answers CANCEL_REQUESTED before the exec decides, so every
outcome can follow it. -/
theorem remoteExec_after_cancel_request (o : Outcome) :
    fsmValid .cancelRequested (remoteExec o).1 = true := by
  cases o with
  | exited c => cases c <;> rfl
  | _ => rfl

/-- A cancel that loses the race to the child's exit: the exec's outcome is
the exit (I3), the cancel handler has already answered CANCEL_REQUESTED, and
the DONE_OK that follows is a step the FSM accepts (it used to reject it: the
`remoteExec_after_cancel_request_breaks` this replaces). -/
theorem remoteExec_cancel_race_lost :
    firstCause ⟨100, 10, 10, 64⟩ [(.spawned, 0), (.exited (.exited 0), 5), (.cancel, 6)] = some (.exited 0) ∧
      fsmValid .executing .cancelRequested = true ∧
      remoteExec (.exited 0) = (.doneOk, 0) ∧
      fsmValid .cancelRequested (remoteExec (.exited 0)).1 = true := by
  decide +kernel

end Clu.Mux.Exec
