import CluSpec.Mux.ArbiterProofs
import CluSpec.Mux.Slot

/-!
# sessiond viewer slot: properties

Stated from the contract, not read off the implementation: the slot
invariants (I1, I2, I4, the echo invariant, and I5: the owner has a size
whenever a viewer does), the echo condition, "resize never creates a viewer",
the ATTACH, DETACH and RESIZE postconditions, who a keystroke
gives the grid to (`write_takes_grid`), and convergence with the settle timer.
-/

namespace Clu.Mux.Slot

open Clu Clu.Mux.Arbiter

/-! ## `recompute`, field by field -/

theorem recompute_empty {s : Slot} (h : s.viewers = []) (now : Nat) : recompute s now = (s, none') := by
  simp [recompute, h]

/-- Unfold `recompute` on a slot with viewers, by the grid. -/
theorem recompute_of_some {s : Slot} {now : Nat} {g : Nat × Nat} (h : s.viewers ≠ [])
    (hg : gridSize s.viewers s.owner now = some g) :
    recompute s now =
      ({ s with deferred := false, lastApplied := some g,
                ptySize := if s.lastApplied = some g then s.ptySize else g,
                lastEchoed := some s.viewers.length },
        { resize := if s.lastApplied = some g then none else some g,
          echo := if s.lastApplied = some g ∧ s.lastEchoed = some s.viewers.length then none
                  else some (g.1, g.2, s.viewers.length) }) := by
  simp only [recompute, h, ↓reduceIte, hg]

theorem recompute_of_none {s : Slot} {now : Nat} (h : s.viewers ≠ [])
    (hg : gridSize s.viewers s.owner now = none) :
    recompute s now =
      ({ s with deferred := false, lastEchoed := some s.viewers.length },
        if s.lastEchoed = some s.viewers.length then none'
        else { echo := some (s.ptySize.1, s.ptySize.2, s.viewers.length) }) := by
  simp only [recompute, h, ↓reduceIte, hg]

theorem recompute_viewers (s : Slot) (now : Nat) : (recompute s now).1.viewers = s.viewers := by
  by_cases h : s.viewers = []
  · rw [recompute_empty h]
  · cases hg : gridSize s.viewers s.owner now
    · rw [recompute_of_none h hg]
    · rw [recompute_of_some h hg]

theorem recompute_owner (s : Slot) (now : Nat) : (recompute s now).1.owner = s.owner := by
  by_cases h : s.viewers = []
  · rw [recompute_empty h]
  · cases hg : gridSize s.viewers s.owner now
    · rw [recompute_of_none h hg]
    · rw [recompute_of_some h hg]

theorem recompute_lease (s : Slot) (now : Nat) : (recompute s now).1.leaseUntil = s.leaseUntil := by
  by_cases h : s.viewers = []
  · rw [recompute_empty h]
  · cases hg : gridSize s.viewers s.owner now
    · rw [recompute_of_none h hg]
    · rw [recompute_of_some h hg]

theorem recompute_deferred {s : Slot} (h : s.viewers ≠ []) (now : Nat) :
    (recompute s now).1.deferred = false := by
  cases hg : gridSize s.viewers s.owner now
  · rw [recompute_of_none h hg]
  · rw [recompute_of_some h hg]

theorem recompute_lastEchoed {s : Slot} (h : s.viewers ≠ []) (now : Nat) :
    (recompute s now).1.lastEchoed = some s.viewers.length := by
  cases hg : gridSize s.viewers s.owner now
  · rw [recompute_of_none h hg]
  · rw [recompute_of_some h hg]

theorem recompute_resize_iff (s : Slot) (now : Nat) (g : Nat × Nat) :
    (recompute s now).2.resize = some g ↔
      s.viewers ≠ [] ∧ gridSize s.viewers s.owner now = some g ∧ s.lastApplied ≠ some g := by
  by_cases h : s.viewers = []
  · simp [recompute_empty h, none', h]
  · cases hg : gridSize s.viewers s.owner now with
    | none =>
      rw [recompute_of_none h hg]
      split <;> simp [none']
    | some g' =>
      rw [recompute_of_some h hg]
      constructor
      · intro hr
        by_cases ha : s.lastApplied = some g'
        · simp [ha] at hr
        · simp only [ha, ↓reduceIte, Option.some.injEq] at hr
          subst hr; exact ⟨h, rfl, ha⟩
      · rintro ⟨_, e, ha⟩
        simp only [Option.some.injEq] at e
        subst e
        simp [ha]

theorem recompute_echo_iff (s : Slot) (now : Nat) :
    (recompute s now).2.echo.isSome ↔
      s.viewers ≠ [] ∧ (s.lastEchoed ≠ some s.viewers.length ∨
        ∃ g, gridSize s.viewers s.owner now = some g ∧ s.lastApplied ≠ some g) := by
  by_cases h : s.viewers = []
  · simp [recompute_empty h, none', h]
  · cases hg : gridSize s.viewers s.owner now with
    | none =>
      rw [recompute_of_none h hg]
      split <;> simp_all [none']
    | some g' =>
      rw [recompute_of_some h hg]
      by_cases ha : s.lastApplied = some g' <;> by_cases he : s.lastEchoed = some s.viewers.length <;>
        simp [ha, he, h]

theorem recompute_echo_payload {s : Slot} {now c r n : Nat}
    (h : (recompute s now).2.echo = some (c, r, n)) :
    n = s.viewers.length ∧
      (gridSize s.viewers s.owner now = some (c, r) ∨
        (gridSize s.viewers s.owner now = none ∧ (c, r) = s.ptySize)) := by
  by_cases hv : s.viewers = []
  · simp [recompute_empty hv, none'] at h
  · cases hg : gridSize s.viewers s.owner now with
    | none =>
      rw [recompute_of_none hv hg] at h
      simp only at h
      by_cases hc : s.lastEchoed = some s.viewers.length
      · simp [hc, none'] at h
      · simp only [hc, ↓reduceIte] at h
        simp only [Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨h1, h2, h3⟩ := h
        exact ⟨h3.symm, Or.inr ⟨rfl, by rw [← h1, ← h2]⟩⟩
    | some g =>
      rw [recompute_of_some hv hg] at h
      simp only at h
      by_cases hc : s.lastApplied = some g ∧ s.lastEchoed = some s.viewers.length
      · simp [hc] at h
      · simp only [hc, ↓reduceIte] at h
        simp only [Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨h1, h2, h3⟩ := h
        exact ⟨h3.symm, Or.inl (by rw [← h1, ← h2])⟩

theorem recompute_resize_echoed {s : Slot} {now : Nat} {g : Nat × Nat}
    (h : (recompute s now).2.resize = some g) :
    (recompute s now).2.echo = some (g.1, g.2, s.viewers.length) := by
  obtain ⟨hv, hg, ha⟩ := (recompute_resize_iff s now g).mp h
  rw [recompute_of_some hv hg]
  simp [ha]

/-! ## `normalize`: the owner has a size whenever a viewer does (I5) -/

theorem ownerBinds_iff {s : Slot} :
    ownerBinds s = true ↔ ∃ o, lookup s.owner s.viewers = some o ∧ o.binding = true := by
  unfold ownerBinds
  cases lookup s.owner s.viewers <;> simp

theorem ownerBinds_congr {s t : Slot} (ho : s.owner = t.owner) (hv : s.viewers = t.viewers) :
    ownerBinds s = ownerBinds t := by
  unfold ownerBinds; rw [ho, hv]

theorem any_binding_iff {m : Viewers} : m.any (·.2.binding) = true ↔ ∃ e ∈ m, e.2.binding = true := by
  simp [List.any_eq_true]

theorem normalize_viewers (s : Slot) : (normalize s).viewers = s.viewers := by
  unfold normalize; split <;> rfl

theorem normalize_applied (s : Slot) : (normalize s).lastApplied = s.lastApplied := by
  unfold normalize; split <;> rfl

theorem normalize_echoed (s : Slot) : (normalize s).lastEchoed = s.lastEchoed := by
  unfold normalize; split <;> rfl

theorem normalize_pty (s : Slot) : (normalize s).ptySize = s.ptySize := by
  unfold normalize; split <;> rfl

theorem normalize_deferred (s : Slot) : (normalize s).deferred = s.deferred := by
  unfold normalize; split <;> rfl

theorem normalize_of_binds {s : Slot} (h : ownerBinds s = true) : normalize s = s := by
  unfold normalize; simp [h]

theorem normalize_of_sizeless {s : Slot} (h : ∀ e ∈ s.viewers, e.2.binding = false) :
    normalize s = s := by
  unfold normalize
  have : s.viewers.any (·.2.binding) = false := by
    rw [List.any_eq_false]; intro e he; simp [h e he]
  simp [this]

theorem normalize_owner_mem {s : Slot} (hv : s.viewers ≠ []) (ho : s.owner ∈ keys s.viewers) :
    (normalize s).owner ∈ keys (normalize s).viewers := by
  rw [normalize_viewers]
  unfold normalize
  split
  · exact largestViewer_mem hv
  · exact ho

/-- After `normalize`, the owner has a size if any viewer does. -/
theorem normalize_binds {s : Slot} (hn : (keys s.viewers).Nodup)
    (hb : ∃ e ∈ s.viewers, e.2.binding = true) : ownerBinds (normalize s) = true := by
  by_cases hob : ownerBinds s = true
  · rw [normalize_of_binds hob]; exact hob
  · have hany : s.viewers.any (·.2.binding) = true := any_binding_iff.mpr hb
    have hf : ownerBinds s = false := by simpa using hob
    unfold normalize
    simp only [hf, hany, and_self, ↓reduceIte]
    have hne : s.viewers ≠ [] := by
      obtain ⟨e, he, _⟩ := hb; intro h; rw [h] at he; simp at he
    cases hl : largestEntry s.viewers with
    | none => exact absurd ((argmax_eq_none outranks).mp hl) hne
    | some r =>
      have hrb := largestEntry_binding hn hl hb
      have hrm := largestEntry_mem hl
      apply ownerBinds_iff.mpr
      refine ⟨r.2, ?_, hrb⟩
      simp only [largestViewer, hl, Option.map_some, Option.getD_some]
      exact mem_lookup hn hrm

/-! ## `apply` -/

theorem apply_eq (s : Slot) (now : Nat) : apply s now = recompute (normalize s) now := rfl

theorem apply_viewers (s : Slot) (now : Nat) : (apply s now).1.viewers = s.viewers := by
  rw [apply_eq, recompute_viewers, normalize_viewers]

theorem apply_owner (s : Slot) (now : Nat) : (apply s now).1.owner = (normalize s).owner := by
  rw [apply_eq, recompute_owner]

theorem apply_lease (s : Slot) (now : Nat) :
    (apply s now).1.leaseUntil = (normalize s).leaseUntil := by
  rw [apply_eq, recompute_lease]

theorem apply_deferred {s : Slot} (h : s.viewers ≠ []) (now : Nat) :
    (apply s now).1.deferred = false := by
  rw [apply_eq]; exact recompute_deferred (by rw [normalize_viewers]; exact h) now

theorem apply_lastEchoed {s : Slot} (h : s.viewers ≠ []) (now : Nat) :
    (apply s now).1.lastEchoed = some s.viewers.length := by
  rw [apply_eq, recompute_lastEchoed (by rw [normalize_viewers]; exact h), normalize_viewers]

/-! ## The echo condition -/

/-- The PTY is resized exactly when there are viewers and the grid — computed
with the owner settled (`normalize`) — differs from the last one applied; to
that grid. -/
theorem apply_resize_iff (s : Slot) (now : Nat) (g : Nat × Nat) :
    (apply s now).2.resize = some g ↔
      s.viewers ≠ [] ∧ gridSize s.viewers (normalize s).owner now = some g ∧
        s.lastApplied ≠ some g := by
  rw [apply_eq, recompute_resize_iff, normalize_viewers, normalize_applied]

/-- The echo condition: every viewer is told the grid exactly when there are
viewers and the grid changed or the viewer count changed since the last echo. -/
theorem apply_echo_iff (s : Slot) (now : Nat) :
    (apply s now).2.echo.isSome ↔
      s.viewers ≠ [] ∧ (s.lastEchoed ≠ some s.viewers.length ∨
        ∃ g, gridSize s.viewers (normalize s).owner now = some g ∧ s.lastApplied ≠ some g) := by
  rw [apply_eq, recompute_echo_iff, normalize_viewers, normalize_applied, normalize_echoed]

/-- What an echo says: the live viewer count, and the grid, or the PTY's size
when there is no grid (no viewer has a size). -/
theorem apply_echo_payload {s : Slot} {now c r n : Nat} (h : (apply s now).2.echo = some (c, r, n)) :
    n = s.viewers.length ∧
      (gridSize s.viewers (normalize s).owner now = some (c, r) ∨
        (gridSize s.viewers (normalize s).owner now = none ∧ (c, r) = s.ptySize)) := by
  rw [apply_eq] at h
  have := recompute_echo_payload h
  rwa [normalize_viewers, normalize_pty] at this

/-- A PTY resize is always announced: with it comes an echo of that grid and
the live viewer count. -/
theorem apply_resize_echoed {s : Slot} {now : Nat} {g : Nat × Nat}
    (h : (apply s now).2.resize = some g) :
    (apply s now).2.echo = some (g.1, g.2, s.viewers.length) := by
  rw [apply_eq] at h ⊢
  rw [recompute_resize_echoed h, normalize_viewers]

/-! ## The slot invariants -/

/-- The slot invariants: one entry per viewer id; I1,
the owner is a viewer while there are any; I2, a slot without viewers is at
rest; the echo invariant, the last echo carried the live viewer count (the
registry's `viewer_count` atomic, I3 proper, is glue it sets from the arbiter
after every step); I4, the last grid applied is the PTY's size; the PTY is
never under the grid floor; and I5, the owner has a size whenever a viewer
does, so a viewer with a size is never left without a grid
(`sized_viewer_has_grid`). -/
structure Inv (s : Slot) : Prop where
  nodup : (keys s.viewers).Nodup
  owner_mem : s.viewers ≠ [] → s.owner ∈ keys s.viewers
  at_rest : s.viewers = [] →
    s.owner = [] ∧ s.leaseUntil = 0 ∧ s.lastApplied = none ∧ s.lastEchoed = none ∧ s.deferred = false
  echoed : s.viewers ≠ [] → s.lastEchoed = some s.viewers.length
  applied : ∀ g, s.lastApplied = some g → s.ptySize = g
  floor : minGridDim ≤ s.ptySize.1 ∧ minGridDim ≤ s.ptySize.2
  owner_binds : (∃ e ∈ s.viewers, e.2.binding = true) → ownerBinds s = true

/-- What a slot satisfies between changing its viewers and recomputing:
`Inv` without the echo invariant and I5, which the recompute restores. -/
structure Pre (s : Slot) : Prop where
  nodup : (keys s.viewers).Nodup
  owner_mem : s.viewers ≠ [] → s.owner ∈ keys s.viewers
  at_rest : s.viewers = [] →
    s.owner = [] ∧ s.leaseUntil = 0 ∧ s.lastApplied = none ∧ s.lastEchoed = none ∧ s.deferred = false
  applied : ∀ g, s.lastApplied = some g → s.ptySize = g
  floor : minGridDim ≤ s.ptySize.1 ∧ minGridDim ≤ s.ptySize.2

theorem Inv.pre {s : Slot} (h : Inv s) : Pre s := ⟨h.nodup, h.owner_mem, h.at_rest, h.applied, h.floor⟩

theorem fresh_inv (pty : Nat × Nat) : Inv (Slot.fresh pty) := by
  refine ⟨by simp [Slot.fresh, keys], by simp [Slot.fresh], by simp [Slot.fresh], by simp [Slot.fresh],
    by simp [Slot.fresh], clampGrid_floor pty, ?_⟩
  intro ⟨e, he, _⟩; simp [Slot.fresh] at he

/-- With I5, a viewer with a size always has a grid: the grid is `none` only
while no viewer has a size. -/
theorem sized_viewer_has_grid {s : Slot} (h : Inv s) (hb : ∃ e ∈ s.viewers, e.2.binding = true)
    (now : Nat) : ∃ g, gridSize s.viewers s.owner now = some g := by
  obtain ⟨o, ho, hob⟩ := ownerBinds_iff.mp (h.owner_binds hb)
  cases hg : gridSize s.viewers s.owner now with
  | some g => exact ⟨g, rfl⟩
  | none =>
    have := (gridSize_eq_none.mp hg).2 o ho
    rw [hob] at this
    exact absurd this (by decide)

theorem normalize_pre {s : Slot} (h : Pre s) :
    Pre (normalize s) ∧ ((∃ e ∈ (normalize s).viewers, e.2.binding = true) →
      ownerBinds (normalize s) = true) := by
  refine ⟨⟨?_, ?_, ?_, ?_, ?_⟩, ?_⟩
  · rw [normalize_viewers]; exact h.nodup
  · intro hv
    rw [normalize_viewers] at hv
    exact normalize_owner_mem hv (h.owner_mem hv)
  · intro hv
    rw [normalize_viewers] at hv
    rw [normalize_of_sizeless (by simp [hv])]
    exact h.at_rest hv
  · rw [normalize_applied, normalize_pty]; exact h.applied
  · rw [normalize_pty]; exact h.floor
  · intro hb
    rw [normalize_viewers] at hb
    exact normalize_binds h.nodup hb

/-- Recomputing a slot whose owner has a size whenever a viewer does restores
every invariant. -/
theorem recompute_inv {s : Slot} (h : Pre s)
    (hb : (∃ e ∈ s.viewers, e.2.binding = true) → ownerBinds s = true) (now : Nat) :
    Inv (recompute s now).1 := by
  have hbinds : (∃ e ∈ (recompute s now).1.viewers, e.2.binding = true) →
      ownerBinds (recompute s now).1 = true := by
    intro he
    rw [recompute_viewers] at he
    rw [ownerBinds_congr (recompute_owner s now) (recompute_viewers s now)]
    exact hb he
  by_cases hv : s.viewers = []
  · have hr := recompute_empty hv now
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, hbinds⟩ <;> rw [hr]
    · exact h.nodup
    · exact h.owner_mem
    · exact h.at_rest
    · exact fun hne => absurd hv hne
    · exact h.applied
    · exact h.floor
  · cases hg : gridSize s.viewers s.owner now with
    | none =>
      have hr := recompute_of_none hv hg
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_, hbinds⟩ <;> rw [hr]
      · exact h.nodup
      · exact h.owner_mem
      · exact fun e => absurd e hv
      · exact fun _ => rfl
      · exact h.applied
      · exact h.floor
    | some g =>
      have hr := recompute_of_some hv hg
      have hfl := gridSize_floor hg
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_, hbinds⟩ <;> rw [hr]
      · exact h.nodup
      · exact h.owner_mem
      · exact fun e => absurd e hv
      · exact fun _ => rfl
      · intro g' hg'
        simp only [Option.some.injEq] at hg'
        subst hg'
        by_cases ha : s.lastApplied = some g
        · simp only [ha, ↓reduceIte]; exact h.applied g ha
        · simp [ha]
      · by_cases ha : s.lastApplied = some g
        · simp only [ha, ↓reduceIte]; exact h.floor
        · simp only [ha, ↓reduceIte]; exact hfl

/-- Settling the owner, then recomputing, restores every invariant. -/
theorem apply_inv {s : Slot} (h : Pre s) (now : Nat) : Inv (apply s now).1 := by
  rw [apply_eq]
  exact recompute_inv (normalize_pre h).1 (normalize_pre h).2 now

theorem reset_inv {s : Slot} (h : Inv s) : Inv (reset s) :=
  ⟨by simp [reset, keys], by simp [reset], by simp [reset], by simp [reset], by simp [reset], h.floor,
    fun ⟨e, he, _⟩ => by simp [reset] at he⟩

theorem upsert_ne_nil (k : Bytes) (v : Viewer) (m : Viewers) : upsert k v m ≠ [] := by
  simp [upsert]

theorem lookup_mem_keys {k : Bytes} {m : Viewers} {v : Viewer} (h : lookup k m = some v) : k ∈ keys m :=
  mem_keys_of_mem (lookup_some_mem h)

theorem mem_upsert {k : Bytes} {v : Viewer} {m : Viewers} {e : Entry} :
    e ∈ upsert k v m ↔ e = (k, v) ∨ (e ∈ m ∧ e.1 ≠ k) := by
  simp only [upsert, List.mem_cons, mem_erase]

/-- A slot whose viewer map changed only by replacing an existing viewer's
entry satisfies `Pre`. -/
theorem replaced_pre {s : Slot} (h : Inv s) {k : Bytes} (hk : k ∈ keys s.viewers) (v : Viewer) :
    Pre { s with viewers := upsert k v s.viewers } := by
  have hne : s.viewers ≠ [] := by intro e; rw [e] at hk; simp [keys] at hk
  exact ⟨nodup_upsert h.nodup k v, fun _ => (keys_upsert_of_mem hk v s.owner).mpr (h.owner_mem hne),
    fun e => absurd e (upsert_ne_nil k v _), h.applied, h.floor⟩

/-- Replacing an existing viewer's entry by one with the same binding keeps
every invariant. -/
theorem replace_inv {s : Slot} (h : Inv s) {k : Bytes} {v : Viewer} (hv : lookup k s.viewers = some v)
    (v' : Viewer) (hb : v'.binding = v.binding) :
    Inv { s with viewers := upsert k v' s.viewers } := by
  have hk := lookup_mem_keys hv
  have hne : s.viewers ≠ [] := by intro e; rw [e] at hk; simp [keys] at hk
  have hp := replaced_pre h hk v'
  refine ⟨hp.nodup, hp.owner_mem, hp.at_rest, ?_, h.applied, h.floor, ?_⟩
  · intro _; rw [length_upsert_of_mem h.nodup hk]; exact h.echoed hne
  · intro ⟨e, he, heb⟩
    have hbs : ∃ e ∈ s.viewers, e.2.binding = true := by
      rcases mem_upsert.mp he with he | ⟨he, _⟩
      · exact ⟨(k, v), lookup_some_mem hv, by rw [he] at heb; simpa [hb] using heb⟩
      · exact ⟨e, he, heb⟩
    obtain ⟨o, ho, hob⟩ := ownerBinds_iff.mp (h.owner_binds hbs)
    apply ownerBinds_iff.mpr
    by_cases hok : s.owner = k
    · refine ⟨v', ?_, ?_⟩
      · simp only; rw [hok]; exact lookup_upsert_self _ _ _
      · rw [hok, hv] at ho; simp only [Option.some.injEq] at ho; rw [hb, ho]; exact hob
    · exact ⟨o, by simp only; rw [lookup_upsert_ne hok]; exact ho, hob⟩

theorem resized_viewers (s : Slot) (conn : Bytes) (p : Viewer) (cols rows : Nat) :
    (resized s conn p cols rows).viewers =
      upsert conn { p with cols := cols, rows := rows, binding := true } s.viewers := by
  unfold resized; rw [normalize_viewers]

/-- The slot a RESIZE leaves before the lease decides satisfies `Pre`, its
owner has a size (the resizing viewer has one now), and the echo invariant
still holds. -/
theorem resized_pre {s : Slot} (h : Inv s) {conn : Bytes} {p : Viewer}
    (hp : lookup conn s.viewers = some p) (cols rows : Nat) :
    Pre (resized s conn p cols rows) ∧
      ownerBinds (resized s conn p cols rows) = true ∧
      (resized s conn p cols rows).lastEchoed = some (resized s conn p cols rows).viewers.length := by
  have hk := lookup_mem_keys hp
  have hpre := replaced_pre h hk { p with cols := cols, rows := rows, binding := true }
  refine ⟨(normalize_pre hpre).1, ?_, ?_⟩
  · apply normalize_binds hpre.nodup
    exact ⟨(conn, { p with cols := cols, rows := rows, binding := true }), by simp [upsert], rfl⟩
  · rw [resized_viewers]
    unfold resized
    rw [normalize_echoed]
    have hne : s.viewers ≠ [] := by intro e; rw [e] at hk; simp [keys] at hk
    rw [length_upsert_of_mem h.nodup hk]
    exact h.echoed hne

theorem resized_ne_nil (s : Slot) (conn : Bytes) (p : Viewer) (cols rows : Nat) :
    (resized s conn p cols rows).viewers ≠ [] := by
  rw [resized_viewers]; exact upsert_ne_nil _ _ _

theorem resized_conn_mem (s : Slot) (conn : Bytes) (p : Viewer) (cols rows : Nat) :
    conn ∈ keys (resized s conn p cols rows).viewers := by
  rw [resized_viewers]; exact mem_keys_upsert.mpr (Or.inl rfl)

/-- I1, I2, I4, I5, the echo invariant and the floor hold after every step. -/
theorem step_inv {s : Slot} (h : Inv s) (e : Event) (now : Nat) : Inv (step s e now).1 := by
  cases e with
  | attach conn cols rows binding =>
    by_cases hc : conn = []
    · simp only [step, ite_eq_left hc]; exact h
    simp only [step, ite_eq_right hc, attach]
    apply apply_inv
    generalize (binding && hasSize cols rows) = b
    generalize hvs : upsert conn (joiner s conn cols rows b now) s.viewers = vs
    have hn : (keys vs).Nodup := hvs ▸ nodup_upsert h.nodup conn _
    have hne : vs ≠ [] := hvs ▸ upsert_ne_nil _ _ _
    have hconn : conn ∈ keys vs := hvs ▸ mem_keys_upsert.mpr (Or.inl rfl)
    have hmem : ∀ k, k ∈ keys s.viewers → k ∈ keys vs :=
      fun k hk => hvs ▸ mem_keys_upsert.mpr (Or.inr hk)
    split
    · exact ⟨hn, fun _ => hconn, fun e => absurd e hne, h.applied, h.floor⟩
    · rename_i hv
      split
      · exact ⟨hn, fun _ => hmem _ (h.owner_mem hv), fun e => absurd e hne, h.applied, h.floor⟩
      · exact ⟨hn, fun _ => hmem _ (h.owner_mem hv), fun e => absurd e hne, h.applied, h.floor⟩
  | detachViewer conn =>
    simp only [step, detachViewer]
    split
    · exact reset_inv h
    · rename_i hvs
      have hn := nodup_erase h.nodup conn
      split
      · apply apply_inv
        exact ⟨hn, fun _ => largestViewer_mem hvs, fun e => absurd e hvs, h.applied, h.floor⟩
      · rename_i ho
        apply apply_inv
        have hne : s.viewers ≠ [] := by
          intro e; apply hvs; rw [e]; rfl
        refine ⟨hn, fun _ => ?_, fun e => absurd e hvs, h.applied, h.floor⟩
        rw [keys_erase, List.mem_filter]
        exact ⟨h.owner_mem hne, by simp [ho]⟩
  | detach => exact reset_inv h
  | write conn =>
    simp only [step, write]
    split
    · exact h
    · rename_i v hv
      split
      · exact replace_inv h hv { v with lastInput := max now 1 } rfl
      · exact apply_inv (replace_inv h hv { v with lastInput := max now 1 } rfl).pre now
  | resize conn cols rows =>
    simp only [step, resize]
    split
    · exact h
    · rename_i p hp
      split
      · exact h
      · obtain ⟨hpre, hob, hech⟩ := resized_pre h hp cols rows
        split
        · exact apply_inv hpre now
        · apply apply_inv
          exact ⟨hpre.nodup, fun _ => resized_conn_mem s conn p cols rows,
            fun e => absurd e (resized_ne_nil s conn p cols rows), hpre.applied, hpre.floor⟩
        · exact ⟨hpre.nodup, hpre.owner_mem, fun e => absurd e (resized_ne_nil s conn p cols rows),
            fun _ => hech, hpre.applied, hpre.floor, fun _ => hob⟩
  | settle => exact apply_inv h.pre now

/-- Every reachable slot satisfies the invariants: a fresh slot does, and
every step keeps them. -/
theorem trace_inv {s : Slot} (h : Inv s) (es : List (Event × Nat)) :
    ∀ r ∈ trace s es, Inv r.1 := by
  induction es generalizing s with
  | nil => simp [trace]
  | cons e es ih =>
    obtain ⟨e, t⟩ := e
    intro r hr
    simp only [trace, List.mem_cons] at hr
    rcases hr with hr | hr
    · rw [hr]; exact step_inv h e t
    · exact ih (step_inv h e t) r hr

/-- Every reachable slot satisfies the invariants, by `run` too. -/
theorem run_inv {s : Slot} (h : Inv s) (es : List (Event × Nat)) : Inv (run s es) := by
  induction es generalizing s with
  | nil => exact h
  | cons e es ih => exact ih (step_inv h e.1 e.2)

/-! ## Viewers come in through ATTACH only -/

theorem keys_step_resize (s : Slot) (conn : Bytes) (cols rows now : Nat) (k : Bytes) :
    k ∈ keys (step s (.resize conn cols rows) now).1.viewers ↔ k ∈ keys s.viewers := by
  simp only [step, resize]
  split
  · rfl
  · rename_i p hp
    split
    · rfl
    · have hk := lookup_mem_keys hp
      split <;> simp only [apply_viewers, resized_viewers] <;> exact keys_upsert_of_mem hk _ k

/-- A RESIZE never creates a viewer, nor removes one. -/
theorem resize_never_creates_viewer {s : Slot} (h : Inv s) (conn : Bytes) (cols rows now : Nat) :
    (∀ k, k ∈ keys (step s (.resize conn cols rows) now).1.viewers ↔ k ∈ keys s.viewers) ∧
      (step s (.resize conn cols rows) now).1.viewers.length = s.viewers.length := by
  refine ⟨keys_step_resize s conn cols rows now, ?_⟩
  simp only [step, resize]
  split
  · rfl
  · rename_i p hp
    split
    · rfl
    · have hk := lookup_mem_keys hp
      split <;> simp only [apply_viewers, resized_viewers] <;>
        exact length_upsert_of_mem h.nodup hk _

/-- Every event but ATTACH leaves no viewer that was not there before. -/
theorem step_keys_sub (s : Slot) (e : Event)
    (he : ∀ c w r b, e ≠ .attach c w r b) (now : Nat) :
    ∀ k ∈ keys (step s e now).1.viewers, k ∈ keys s.viewers := by
  intro k hk
  cases e with
  | attach c w r b => exact absurd rfl (he c w r b)
  | detachViewer conn =>
    simp only [step, detachViewer] at hk
    split at hk
    · simp [reset, keys] at hk
    · split at hk <;> rw [apply_viewers, keys_erase, List.mem_filter] at hk <;> exact hk.1
  | detach => simp [step, reset, keys] at hk
  | write conn =>
    simp only [step, write] at hk
    split at hk
    · exact hk
    · rename_i v hv
      have hkm := lookup_mem_keys hv
      split at hk
      · exact (keys_upsert_of_mem hkm _ k).mp hk
      · rw [apply_viewers] at hk; exact (keys_upsert_of_mem hkm _ k).mp hk
  | resize conn cols rows => exact (keys_step_resize s conn cols rows now k).mp hk
  | settle => simp only [step, apply_viewers] at hk; exact hk

/-! ## ATTACH, RESIZE, DETACH and WRITE postconditions -/

/-- ATTACH records the viewer at its reported size, with a fresh join grace
and its typist standing kept. It binds only if it said so and reported a size:
a zero on either axis is no size opinion. (The empty id is refused:
`attach_empty_refused`.) -/
theorem attach_records (s : Slot) {conn : Bytes} (hc : conn ≠ []) (cols rows : Nat) (binding : Bool)
    (now : Nat) :
    lookup conn (step s (.attach conn cols rows binding) now).1.viewers =
      some ⟨cols, rows, now, binding && hasSize cols rows,
        ((lookup conn s.viewers).map (·.lastInput)).getD 0⟩ := by
  simp only [step, ite_eq_right hc, attach, apply_viewers]
  split
  · exact lookup_upsert_self _ _ _
  · split <;> exact lookup_upsert_self _ _ _

/-- The first viewer owns the grid, with a cold lease. -/
theorem attach_first_owns {s : Slot} (hv : s.viewers = []) {conn : Bytes} (hc : conn ≠ [])
    (cols rows : Nat) (binding : Bool) (now : Nat) :
    (step s (.attach conn cols rows binding) now).1.owner = conn ∧
      (step s (.attach conn cols rows binding) now).1.leaseUntil = 0 := by
  simp only [step, ite_eq_right hc, attach, apply_owner, apply_lease, hv, ↓reduceIte]
  generalize joiner s conn cols rows (binding && hasSize cols rows) now = v
  have hvs : upsert conn v [] = [(conn, v)] := by simp [upsert, erase]
  rw [hvs]
  cases hb : v.binding
  · rw [normalize_of_sizeless (by simp [hb])]; exact ⟨rfl, rfl⟩
  · rw [normalize_of_binds (by simp [ownerBinds, lookup, hb])]; exact ⟨rfl, rfl⟩

theorem resize_cond_false {p : Viewer} {cols rows : Nat} (hsz : 0 < cols ∧ 0 < rows)
    (hne : ¬ (p.binding = true ∧ p.cols = cols ∧ p.rows = rows)) :
    (!hasSize cols rows || (p.binding && (decide (p.cols = cols) && decide (p.rows = rows)))) = false := by
  by_cases h1 : p.cols = cols <;> by_cases h2 : p.rows = rows <;> cases h3 : p.binding <;>
    simp_all [hasSize]

/-- With the owner holding a size, a resize suppressed inside
the lease stores the new size and makes the viewer binding, says nothing, and
defers the recompute to the lease's expiry (`nextWake_deferred`). The size is
not dropped: dropping it would leave a size the viewer no longer has in the
MIN once the lease is cold. -/
theorem resize_suppressed {s : Slot} {conn : Bytes} {cols rows now : Nat} {p : Viewer}
    (hp : lookup conn s.viewers = some p) (hob : ownerBinds s = true) (hsz : 0 < cols ∧ 0 < rows)
    (hne : ¬ (p.binding = true ∧ p.cols = cols ∧ p.rows = rows))
    (hc : classifyResize (decide (s.owner = conn)) now p.joinedAt s.leaseUntil = .suppress) :
    step s (.resize conn cols rows) now =
      ({ s with viewers := upsert conn { p with cols := cols, rows := rows, binding := true } s.viewers,
                deferred := true }, none') := by
  have hno : s.owner ≠ conn := by
    intro e
    have := (classify_suppress_iff _ _ _ _).mp hc
    simp [e] at this
  have hr : resized s conn p cols rows =
      { s with viewers := upsert conn { p with cols := cols, rows := rows, binding := true } s.viewers } := by
    unfold resized
    apply normalize_of_binds
    rw [← hob]
    unfold ownerBinds
    simp only
    rw [lookup_upsert_ne hno]
  simp only [step, resize, hp, resize_cond_false hsz hne, Bool.false_eq_true, ↓reduceIte, hr, hc]

/-- A viewer whose first size arrives by RESIZE while the owner has none
takes the grid (I5): it becomes the owner, claims (a fresh lease), and its
size — floored — is applied to the PTY. -/
theorem resize_sizeless_owner_claims {s : Slot} (h : Inv s) {conn : Bytes} {cols rows now : Nat}
    {p : Viewer} (hp : lookup conn s.viewers = some p) (hob : ownerBinds s = false)
    (hsz : 0 < cols ∧ 0 < rows) (hne : ¬ (p.binding = true ∧ p.cols = cols ∧ p.rows = rows)) :
    (step s (.resize conn cols rows) now).1.owner = conn ∧
      (step s (.resize conn cols rows) now).1.leaseUntil = satAdd now leaseMs ∧
      (step s (.resize conn cols rows) now).1.lastApplied = some (clampGrid (cols, rows)) := by
  have hnone : ∀ e ∈ s.viewers, e.2.binding = false := by
    intro e he
    cases hb : e.2.binding
    · rfl
    · have := h.owner_binds ⟨e, he, hb⟩; rw [hob] at this; exact absurd this (by decide)
  have hro : (resized s conn p cols rows).owner = conn := by
    unfold resized normalize
    split
    · generalize hq : upsert conn { p with cols := cols, rows := rows, binding := true } s.viewers = q
      have hqn : (keys q).Nodup := hq ▸ nodup_upsert h.nodup conn _
      have hqb : ∃ e ∈ q, e.2.binding = true :=
        ⟨(conn, { p with cols := cols, rows := rows, binding := true }), by rw [← hq]; simp [upsert], rfl⟩
      simp only
      cases hl : largestEntry q with
      | none =>
        have : q = [] := (argmax_eq_none outranks).mp hl
        rw [this] at hqb; simp at hqb
      | some r =>
        have hrb := largestEntry_binding hqn hl hqb
        have hrm := largestEntry_mem hl
        rw [← hq] at hrm
        simp only [largestViewer, hl, Option.map_some, Option.getD_some]
        rcases mem_upsert.mp hrm with hr | ⟨hr, _⟩
        · rw [hr]
        · rw [hnone r hr] at hrb; exact absurd hrb (by decide)
    · rename_i hc
      by_cases ho : s.owner = conn
      · exact ho
      · exfalso
        apply hc
        refine ⟨?_, ?_⟩
        · unfold ownerBinds at hob ⊢
          simp only
          rw [lookup_upsert_ne ho]; exact hob
        · exact any_binding_iff.mpr
            ⟨(conn, { p with cols := cols, rows := rows, binding := true }), by simp [upsert], rfl⟩
  have hcl : classifyResize (decide ((resized s conn p cols rows).owner = conn)) now p.joinedAt
      (resized s conn p cols rows).leaseUntil = .claim := by
    rw [hro]; simp [classify_owner]
  -- Every other viewer is size-less, so the grid is the resizing viewer's own size.
  have hgrid : gridSize (upsert conn { p with cols := cols, rows := rows, binding := true } s.viewers)
      conn now = some (clampGrid (cols, rows)) := by
    have hmem : ∀ e ∈ upsert conn { p with cols := cols, rows := rows, binding := true } s.viewers,
        e = (conn, { p with cols := cols, rows := rows, binding := true }) ∨ e.2.binding = false := by
      intro e he
      rcases mem_upsert.mp he with he | ⟨he, _⟩
      · exact Or.inl he
      · exact Or.inr (hnone e he)
    cases ha : activeEntry (upsert conn { p with cols := cols, rows := rows, binding := true } s.viewers) with
    | some a =>
      rw [gridSize_typist ha]
      rcases hmem a (activeEntry_mem ha).1 with hae | hae
      · rw [hae]
      · rw [activeEntry_binding ha] at hae; exact absurd hae (by decide)
    | none =>
      rw [gridSize_of_none ha, lookup_upsert_self]
      have hf : (upsert conn { p with cols := cols, rows := rows, binding := true } s.viewers).filter
          (binds conn now) = [] := by
        rw [List.filter_eq_nil_iff]
        intro e he
        rcases hmem e he with hae | hae
        · rw [hae]; simp [binds]
        · simp [binds, hae]
      simp [hf]
  have key : ∀ t : Slot,
      t.viewers = upsert conn { p with cols := cols, rows := rows, binding := true } s.viewers →
      t.owner = conn →
      (apply t now).1.owner = conn ∧ (apply t now).1.leaseUntil = t.leaseUntil ∧
        (apply t now).1.lastApplied = some (clampGrid (cols, rows)) := by
    intro t hv ho
    have hb : ownerBinds t = true := by
      apply ownerBinds_iff.mpr
      refine ⟨{ p with cols := cols, rows := rows, binding := true }, ?_, rfl⟩
      rw [ho, hv]; exact lookup_upsert_self _ _ _
    have hne' : t.viewers ≠ [] := by rw [hv]; exact upsert_ne_nil _ _ _
    have hg : gridSize t.viewers t.owner now = some (clampGrid (cols, rows)) := by
      rw [hv, ho]; exact hgrid
    rw [apply_eq, normalize_of_binds hb, recompute_of_some hne' hg]
    exact ⟨ho, rfl, rfl⟩
  obtain ⟨k1, k2, k3⟩ :=
    key { resized s conn p cols rows with owner := conn, leaseUntil := satAdd now leaseMs }
      (by simp only; rw [resized_viewers]) rfl
  simp only [step, resize, hp, resize_cond_false hsz hne, Bool.false_eq_true, ↓reduceIte, hcl]
  exact ⟨k1, k2, k3⟩

/-- A resize with a zero on either axis is ignored: no size opinion. -/
theorem resize_zero_ignored (s : Slot) (conn : Bytes) (cols rows now : Nat)
    (h0 : cols = 0 ∨ rows = 0) : step s (.resize conn cols rows) now = (s, none') := by
  simp only [step, resize]
  split
  · rfl
  · rcases h0 with h0 | h0 <;> simp [hasSize, h0]

/-- A viewer's resize to any real size leaves it binding at that size, whatever
the lease decides: when it changes the size, when it is a size-less viewer's
first report, even of the very size it was attached with (a phone that
attaches size-less and really is 80×24), and when it repeats the size of a
viewer that had one (then nothing changes). -/
theorem resize_stores {s : Slot} {conn : Bytes} {cols rows now : Nat} {p : Viewer}
    (hp : lookup conn s.viewers = some p) (hsz : 0 < cols ∧ 0 < rows) :
    lookup conn (step s (.resize conn cols rows) now).1.viewers =
      some { p with cols := cols, rows := rows, binding := true } := by
  by_cases hsame : p.binding = true ∧ p.cols = cols ∧ p.rows = rows
  · obtain ⟨hb, hc, hr⟩ := hsame
    have hnop : (step s (.resize conn cols rows) now).1 = s := by simp [step, resize, hp, hb, hc, hr]
    rw [hnop, hp, ← hb, ← hc, ← hr]
  · simp only [step, resize, hp, resize_cond_false hsz hsame, Bool.false_eq_true, ↓reduceIte]
    split <;> simp only [apply_viewers, resized_viewers] <;> exact lookup_upsert_self _ _ _

/-- DETACH: no viewers, no owner, no lease, nothing applied or echoed, nothing
said; the PTY keeps its size (`reset_viewing_state`). -/
theorem detach_rests (s : Slot) (now : Nat) :
    step s .detach now = (reset s, none') ∧ (reset s).viewers = [] ∧ (reset s).owner = [] ∧
      (reset s).leaseUntil = 0 ∧ (reset s).lastApplied = none ∧ (reset s).lastEchoed = none ∧
      (reset s).deferred = false ∧ (reset s).ptySize = s.ptySize := by
  simp [step, reset]

/-- The last viewer leaving rests the slot the same way. -/
theorem detachViewer_last {s : Slot} {conn : Bytes} (h : erase conn s.viewers = []) (now : Nat) :
    step s (.detachViewer conn) now = (reset s, none') := by
  simp [step, detachViewer, h]

/-- The owner leaving hands the grid to the remaining viewer that outranks the
rest, with a cold lease. -/
theorem detachViewer_owner {s : Slot} (hs : Inv s) {conn : Bytes} (ho : s.owner = conn)
    (h : erase conn s.viewers ≠ []) (now : Nat) :
    (step s (.detachViewer conn) now).1.owner = largestViewer (erase conn s.viewers) ∧
      (step s (.detachViewer conn) now).1.leaseUntil = 0 := by
  simp only [step, detachViewer, h, ho, ↓reduceIte, apply_owner, apply_lease]
  have hn := nodup_erase hs.nodup conn
  by_cases hb : ∃ e ∈ erase conn s.viewers, e.2.binding = true
  · cases hl : largestEntry (erase conn s.viewers) with
    | none => exact absurd ((argmax_eq_none outranks).mp hl) h
    | some r =>
      have hrb := largestEntry_binding hn hl hb
      rw [normalize_of_binds]
      · exact ⟨rfl, rfl⟩
      · apply ownerBinds_iff.mpr
        refine ⟨r.2, ?_, hrb⟩
        simp only [largestViewer, hl, Option.map_some, Option.getD_some]
        exact mem_lookup hn (largestEntry_mem hl)
  · rw [normalize_of_sizeless]
    · exact ⟨rfl, rfl⟩
    · intro e he
      cases hb' : e.2.binding
      · rfl
      · exact absurd ⟨e, he, hb'⟩ hb

/-- WRITE records the keystroke, never as `0` ("never typed"): a binding writer
is a typist afterwards. -/
theorem write_records {s : Slot} {conn : Bytes} {v : Viewer} (hv : lookup conn s.viewers = some v)
    (now : Nat) :
    lookup conn (step s (.write conn) now).1.viewers = some { v with lastInput := max now 1 } ∧
      0 < max now 1 := by
  refine ⟨?_, by omega⟩
  simp only [step, write, hv]
  split <;> simp only [apply_viewers] <;> exact lookup_upsert_self _ _ _

/-- The viewers after a WRITE: the writer's entry, with the keystroke. -/
theorem write_viewers {s : Slot} {conn : Bytes} {v : Viewer} (hv : lookup conn s.viewers = some v)
    (now : Nat) :
    (step s (.write conn) now).1.viewers = upsert conn { v with lastInput := max now 1 } s.viewers := by
  simp only [step, write, hv]
  split <;> simp only [apply_viewers]

/-- The viewer typing now sets the grid. When a viewer with a size types at a
`now` later than every other sized viewer's last keystroke, the grid is its own
size (floored), from that keystroke on, whatever the time `t` it is computed
at, whoever owns the slot and whatever the lease says.

`hlast` is about the clock: it holds on a clock that never goes backwards,
unless the two typed in the same millisecond (then the larger id wins, like
every tie). `run_write_takes_grid` proves it from the event times.
`clock_step_back_freezes_grid` is what happens without it. -/
theorem write_takes_grid {s : Slot} (h : Inv s) {conn : Bytes} {v : Viewer} {now : Nat}
    (hv : lookup conn s.viewers = some v) (hb : v.binding = true)
    (hlast : ∀ e ∈ s.viewers, e.1 ≠ conn → e.2.binding = true → e.2.lastInput < now) (t : Nat) :
    gridSize (step s (.write conn) now).1.viewers (step s (.write conn) now).1.owner t =
      some (clampGrid (v.cols, v.rows)) := by
  rw [write_viewers hv]
  generalize (step s (.write conn) now).1.owner = owner
  have hn := nodup_upsert h.nodup conn { v with lastInput := max now 1 }
  have hself : (conn, { v with lastInput := max now 1 }) ∈
      upsert conn { v with lastInput := max now 1 } s.viewers := by simp [upsert]
  have htyp : typist (conn, { v with lastInput := max now 1 }) = true := by
    simp only [typist, hb, Bool.true_and, decide_eq_true_eq]; omega
  cases ha : activeEntry (upsert conn { v with lastInput := max now 1 } s.viewers) with
  | none => rw [activeEntry_eq_none.mp ha _ hself] at htyp; exact absurd htyp (by decide)
  | some a =>
    rw [gridSize_typist ha]
    rcases mem_upsert.mp (activeEntry_mem ha).1 with hae | ⟨ham, hak⟩
    · rw [hae]
    · exfalso
      have hlt := hlast a ham hak (activeEntry_binding ha)
      rcases activeEntry_top hn ha _ hself htyp with he | he
      · exact hak (by rw [← he])
      · simp only [typedAfter, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at he
        omega

/-- Every keystroke on record is from before `n`. -/
def TypedBefore (s : Slot) (n : Nat) : Prop := ∀ e ∈ s.viewers, e.2.lastInput < n

/-- An event before `n` records no keystroke at or after `n`. (`1 < n`: a
keystroke at time 0 is recorded as 1.) -/
theorem step_typedBefore {s : Slot} {n t : Nat} (h : TypedBefore s n) (h1 : 1 < n) (ht : t < n)
    (e : Event) : TypedBefore (step s e t).1 n := by
  have hlook : ∀ {k : Bytes} {v : Viewer}, lookup k s.viewers = some v → v.lastInput < n :=
    fun hk => h _ (lookup_some_mem hk)
  have hups : ∀ (k : Bytes) (v : Viewer), v.lastInput < n → ∀ x ∈ upsert k v s.viewers, x.2.lastInput < n := by
    intro k v hvn x hx
    rcases mem_upsert.mp hx with hx | ⟨hx, _⟩
    · rw [hx]; exact hvn
    · exact h x hx
  have hers : ∀ k : Bytes, ∀ x ∈ erase k s.viewers, x.2.lastInput < n :=
    fun k x hx => h x (mem_erase.mp hx).1
  intro x hx
  cases e with
  | attach conn cols rows binding =>
    by_cases hc : conn = []
    · simp only [step, ite_eq_left hc] at hx; exact h x hx
    simp only [step, ite_eq_right hc, attach, apply_viewers] at hx
    have hj : (joiner s conn cols rows (binding && hasSize cols rows) t).lastInput < n := by
      simp only [joiner]
      cases hl : lookup conn s.viewers with
      | none => simp only [Option.map_none, Option.getD_none]; omega
      | some v => simp only [Option.map_some, Option.getD_some]; exact hlook hl
    split at hx
    · exact hups _ _ hj x hx
    · split at hx <;> exact hups _ _ hj x hx
  | detachViewer conn =>
    simp only [step, detachViewer] at hx
    split at hx
    · simp [reset] at hx
    · split at hx <;> (rw [apply_viewers] at hx; exact hers conn x hx)
  | detach => simp [step, reset] at hx
  | write conn =>
    cases hl : lookup conn s.viewers with
    | none => simp only [step, write, hl] at hx; exact h x hx
    | some v =>
      rw [write_viewers hl] at hx
      exact hups conn _ (by simp only; omega) x hx
  | resize conn cols rows =>
    simp only [step, resize] at hx
    split at hx
    · exact h x hx
    · rename_i p hp
      split at hx
      · exact h x hx
      · have hpn := hlook hp
        split at hx <;> simp only [apply_viewers, resized_viewers] at hx <;>
          exact hups conn _ (by simpa using hpn) x hx
  | settle => simp only [step, apply_viewers] at hx; exact h x hx

theorem run_typedBefore {n : Nat} (h1 : 1 < n) :
    ∀ (es : List (Event × Nat)) {s : Slot}, TypedBefore s n → (∀ e ∈ es, e.2 < n) →
      TypedBefore (run s es) n
  | [], _, h, _ => h
  | e :: es, _, h, ht => by
    simp only [run, List.foldl_cons]
    exact run_typedBefore h1 es
      (step_typedBefore h h1 (ht e List.mem_cons_self) e.1) (fun x hx => ht x (List.mem_cons_of_mem _ hx))

/-- `write_takes_grid` over a session's whole life, from its creation: if every
event so far came before `now` — which a clock that never goes backwards gives,
but for a tie — a viewer with a size that types at `now` has the grid at its
own size. -/
theorem run_write_takes_grid (pty : Nat × Nat) {es : List (Event × Nat)} {conn : Bytes} {v : Viewer}
    {now : Nat} (h1 : 1 < now) (hes : ∀ e ∈ es, e.2 < now)
    (hv : lookup conn (run (Slot.fresh pty) es).viewers = some v) (hb : v.binding = true) (t : Nat) :
    gridSize (step (run (Slot.fresh pty) es) (.write conn) now).1.viewers
        (step (run (Slot.fresh pty) es) (.write conn) now).1.owner t = some (clampGrid (v.cols, v.rows)) :=
  write_takes_grid (run_inv (fresh_inv pty) es) hv hb
    (fun e he _ _ => run_typedBefore h1 es (fun x hx => by simp [Slot.fresh] at hx) hes e he) t

/-- Two sized viewers, `a` at 200×50 and `b` at 80×24, that both typed: `b`
last, at 3 600 000 ms. -/
def bothTyped : List (Event × Nat) :=
  [(.attach [0x61] 200 50 true, 0), (.attach [0x62] 80 24 true, 0), (.write [0x61], 1000),
   (.write [0x62], 3600000)]

/-- `run_write_takes_grid` is not vacuous: `bothTyped` meets its hypotheses for
`a` typing next, and the grid moves from `b`'s 80×24 to `a`'s 200×50. -/
example :
    gridSize (run (Slot.fresh (80, 24)) bothTyped).viewers (run (Slot.fresh (80, 24)) bothTyped).owner
        3600001 = some (80, 24) ∧
      gridSize (step (run (Slot.fresh (80, 24)) bothTyped) (.write [0x61]) 3600001).1.viewers
        (step (run (Slot.fresh (80, 24)) bothTyped) (.write [0x61]) 3600001).1.owner 3600001 =
          some (200, 50) :=
  ⟨by decide +kernel,
    run_write_takes_grid (80, 24) (v := ⟨200, 50, 0, true, 1000⟩) (by decide) (by decide +kernel)
      (by decide +kernel) rfl 3600001⟩

/-- Why `write_takes_grid` needs the clock: the same two viewers, with the
clock stepped back an hour before `a` types. `a`'s keystroke is on record, but
`b`'s is "later", so the grid stays `b`'s 80×24 at every time until `a` types
past 3 600 000 again or `b` leaves. The registry reads a monotonic clock so
that this cannot happen. -/
theorem clock_step_back_freezes_grid (t : Nat) :
    gridSize (step (run (Slot.fresh (80, 24)) bothTyped) (.write [0x61]) 2000).1.viewers
      (step (run (Slot.fresh (80, 24)) bothTyped) (.write [0x61]) 2000).1.owner t = some (80, 24) := by
  have ha : activeEntry (step (run (Slot.fresh (80, 24)) bothTyped) (.write [0x61]) 2000).1.viewers =
      some ([0x62], ⟨80, 24, 0, true, 3600000⟩) := by decide +kernel
  rw [gridSize_typist ha]; decide

/-! ## The effects of a step -/

/-- A step's effects are nothing, or a recompute's on a slot that satisfies
`Pre`, whose viewers are the step's result's. -/
theorem step_effects {s : Slot} (h : Inv s) (e : Event) (now : Nat) :
    (step s e now).2 = none' ∨
      ∃ s', Pre s' ∧ (step s e now) = apply s' now := by
  cases e with
  | attach conn cols rows binding =>
    by_cases hc : conn = []
    · left; simp only [step, ite_eq_left hc]
    right
    have hs : step s (.attach conn cols rows binding) now =
        attach s conn cols rows (binding && hasSize cols rows) now := by
      simp only [step, ite_eq_right hc]
    rw [hs]
    refine ⟨_, ?_, rfl⟩
    generalize (binding && hasSize cols rows) = b
    generalize hvs : upsert conn (joiner s conn cols rows b now) s.viewers = vs
    have hn : (keys vs).Nodup := hvs ▸ nodup_upsert h.nodup conn _
    have hne : vs ≠ [] := hvs ▸ upsert_ne_nil _ _ _
    have hconn : conn ∈ keys vs := hvs ▸ mem_keys_upsert.mpr (Or.inl rfl)
    have hmem : ∀ k, k ∈ keys s.viewers → k ∈ keys vs :=
      fun k hk => hvs ▸ mem_keys_upsert.mpr (Or.inr hk)
    split
    · exact ⟨hn, fun _ => hconn, fun e => absurd e hne, h.applied, h.floor⟩
    · rename_i hv
      split
      · exact ⟨hn, fun _ => hmem _ (h.owner_mem hv), fun e => absurd e hne, h.applied, h.floor⟩
      · exact ⟨hn, fun _ => hmem _ (h.owner_mem hv), fun e => absurd e hne, h.applied, h.floor⟩
  | detachViewer conn =>
    simp only [step, detachViewer]
    split
    · left; rfl
    · rename_i hvs
      right
      have hn := nodup_erase h.nodup conn
      split
      · refine ⟨_, ?_, rfl⟩
        exact ⟨hn, fun _ => largestViewer_mem hvs, fun e => absurd e hvs, h.applied, h.floor⟩
      · rename_i ho
        have hne : s.viewers ≠ [] := by
          intro e; apply hvs; rw [e]; rfl
        refine ⟨_, ?_, rfl⟩
        refine ⟨hn, fun _ => ?_, fun e => absurd e hvs, h.applied, h.floor⟩
        rw [keys_erase, List.mem_filter]
        exact ⟨h.owner_mem hne, by simp [ho]⟩
  | detach => left; rfl
  | write conn =>
    simp only [step, write]
    split
    · left; rfl
    · rename_i v hv
      split
      · left; rfl
      · right; refine ⟨_, ?_, rfl⟩; exact (replace_inv h hv { v with lastInput := max now 1 } rfl).pre
  | resize conn cols rows =>
    simp only [step, resize]
    split
    · left; rfl
    · rename_i p hp
      split
      · left; rfl
      · obtain ⟨hpre, _, _⟩ := resized_pre h hp cols rows
        split
        · right; refine ⟨_, ?_, rfl⟩; exact hpre
        · right
          refine ⟨_, ?_, rfl⟩
          exact ⟨hpre.nodup, fun _ => resized_conn_mem s conn p cols rows,
            fun e => absurd e (resized_ne_nil s conn p cols rows), hpre.applied, hpre.floor⟩
        · left; rfl
  | settle => right; exact ⟨s, h.pre, rfl⟩

/-- Every PTY resize is announced: the same step echoes that grid with the
live viewer count. -/
theorem step_resize_echoed {s : Slot} (h : Inv s) {e : Event} {now : Nat} {g : Nat × Nat}
    (hr : (step s e now).2.resize = some g) :
    (step s e now).2.echo = some (g.1, g.2, (step s e now).1.viewers.length) := by
  rcases step_effects h e now with h0 | ⟨s', _, hs'⟩
  · rw [h0] at hr; simp [none'] at hr
  · rw [hs'] at hr ⊢
    rw [apply_viewers]
    exact apply_resize_echoed hr

/-- No step resizes the PTY, or tells a viewer, a grid under the floor. -/
theorem step_effects_floor {s : Slot} (h : Inv s) (e : Event) (now : Nat) :
    (∀ g, (step s e now).2.resize = some g → minGridDim ≤ g.1 ∧ minGridDim ≤ g.2) ∧
      (∀ c r n, (step s e now).2.echo = some (c, r, n) → minGridDim ≤ c ∧ minGridDim ≤ r) := by
  rcases step_effects h e now with h0 | ⟨s', hp, hs'⟩
  · rw [h0]; simp [none']
  · rw [hs']
    constructor
    · intro g hg
      exact gridSize_floor ((apply_resize_iff s' now g).mp hg).2.1
    · intro c r n hc
      rcases (apply_echo_payload hc).2 with hg | ⟨_, hpty⟩
      · exact gridSize_floor hg
      · have := hp.floor; rw [← hpty] at this; exact this

/-- An echo carries the live viewer count. -/
theorem step_echo_count {s : Slot} (h : Inv s) {e : Event} {now c r n : Nat}
    (he : (step s e now).2.echo = some (c, r, n)) : n = (step s e now).1.viewers.length := by
  rcases step_effects h e now with h0 | ⟨s', _, hs'⟩
  · rw [h0] at he; simp [none'] at he
  · rw [hs'] at he ⊢
    rw [apply_viewers]
    exact (apply_echo_payload he).1

/-! ## Convergence: the settle timer -/

/-- The PTY is at the arbiter's grid at `now` — required as soon as any viewer
has a size (with I5 there is then a grid, `sized_viewer_has_grid`); vacuous
only while no viewer has one. -/
def Fresh (s : Slot) (now : Nat) : Prop :=
  (∃ e ∈ s.viewers, e.2.binding = true) →
    ∃ g, gridSize s.viewers s.owner now = some g ∧ s.lastApplied = some g

/-- Fresh, and no suppressed resize waiting for the lease. -/
def Settled (s : Slot) (now : Nat) : Prop := Fresh s now ∧ s.deferred = false

theorem gridSize_nil (owner : Bytes) (now : Nat) : gridSize [] owner now = none := by
  simp [gridSize, rawGrid, activeEntry, argmax, lookup]

theorem apply_settled {s : Slot} (hn : (keys s.viewers).Nodup)
    (hd : s.viewers = [] → s.deferred = false) (now : Nat) : Settled (apply s now).1 now := by
  rw [apply_eq]
  by_cases hv : s.viewers = []
  · rw [normalize_of_sizeless (by simp [hv]), recompute_empty hv]
    exact ⟨fun ⟨e, he, _⟩ => by simp [hv] at he, hd hv⟩
  · have hv' : (normalize s).viewers ≠ [] := by rw [normalize_viewers]; exact hv
    refine ⟨fun hb => ?_, recompute_deferred hv' now⟩
    rw [recompute_viewers, normalize_viewers] at hb
    obtain ⟨o, ho, hob⟩ := ownerBinds_iff.mp (normalize_binds hn hb)
    cases hg : gridSize (normalize s).viewers (normalize s).owner now with
    | none =>
      have := (gridSize_eq_none.mp hg).2 o ho
      rw [hob] at this
      exact absurd this (by decide)
    | some g =>
      refine ⟨g, ?_, ?_⟩
      · rw [recompute_viewers, recompute_owner]; exact hg
      · rw [recompute_of_some hv' hg]

theorem foldl_min_le (xs : List Nat) (x : Nat) :
    xs.foldl min x ≤ x ∧ ∀ y ∈ xs, xs.foldl min x ≤ y := by
  induction xs generalizing x with
  | nil => simp
  | cons y ys ih =>
    simp only [List.foldl_cons, List.mem_cons]
    obtain ⟨h1, h2⟩ := ih (min x y)
    refine ⟨by omega, ?_⟩
    intro z hz
    rcases hz with hz | hz
    · rw [hz]; omega
    · exact h2 z hz

theorem foldl_min_mem (xs : List Nat) (x : Nat) : xs.foldl min x ∈ x :: xs := by
  induction xs generalizing x with
  | nil => simp
  | cons y ys ih =>
    simp only [List.foldl_cons]
    have := ih (min x y)
    simp only [List.mem_cons] at this ⊢
    rcases this with h | h
    · by_cases hxy : x ≤ y
      · exact Or.inl (by rw [h]; omega)
      · exact Or.inr (Or.inl (by rw [h]; omega))
    · exact Or.inr (Or.inr h)

theorem minOf_le {l : List Nat} {x : Nat} (hx : x ∈ l) : ∃ w, minOf l = some w ∧ w ≤ x := by
  cases l with
  | nil => simp at hx
  | cons y ys =>
    refine ⟨ys.foldl min y, rfl, ?_⟩
    obtain ⟨h1, h2⟩ := foldl_min_le ys y
    simp only [List.mem_cons] at hx
    rcases hx with hx | hx
    · rw [hx]; exact h1
    · exact h2 x hx

theorem minOf_mem {l : List Nat} {w : Nat} (h : minOf l = some w) : w ∈ l := by
  cases l with
  | nil => simp [minOf] at h
  | cons y ys =>
    simp only [minOf, Option.some.injEq] at h
    rw [← h]; exact foldl_min_mem ys y

/-- The timer is armed no later than every future grace expiry of a binding
follower: when `gridSize` can next change on its own. -/
theorem nextWake_grace {s : Slot} {now d : Nat} (hd : d ∈ graceDeadlines s.owner s.viewers)
    (hlt : now < d) : ∃ w, nextWake s now = some w ∧ w ≤ d :=
  minOf_le (List.mem_append_left _ (List.mem_filter.mpr ⟨hd, by simp [hlt]⟩))

/-- After a suppressed resize, the timer is armed no later than the lease's
expiry. -/
theorem nextWake_deferred {s : Slot} (hd : s.deferred = true) (now : Nat) :
    ∃ w, nextWake s now = some w ∧ w ≤ s.leaseUntil :=
  minOf_le (List.mem_append_right _ (by simp [hd]))

/-- The timer is never armed for nothing: a wake is a future grace expiry, or
the lease's expiry after a suppressed resize. -/
theorem nextWake_real {s : Slot} {now w : Nat} (h : nextWake s now = some w) :
    (w ∈ graceDeadlines s.owner s.viewers ∧ now < w) ∨ (s.deferred = true ∧ w = s.leaseUntil) := by
  have hm := minOf_mem h
  rcases List.mem_append.mp hm with hm | hm
  · rw [List.mem_filter] at hm
    exact Or.inl ⟨hm.1, by simpa using hm.2⟩
  · cases hd : s.deferred <;> simp [hd] at hm
    exact Or.inr ⟨rfl, hm⟩

/-- A settled slot stays settled, with no event, until its next wake: the grid
cannot change before a grace expiry, and the timer is armed at the first one. -/
theorem settled_until_wake {s : Slot} {t₀ t : Nat} (hs : Settled s t₀) (h : t₀ ≤ t)
    (hmax : t ≤ u64Max) (hw : ∀ w, nextWake s t₀ = some w → t < w) : Settled s t := by
  refine ⟨fun hb => ?_, hs.2⟩
  have hst : gridSize s.viewers s.owner t₀ = gridSize s.viewers s.owner t := by
    apply gridSize_stable h hmax
    intro d hd ⟨hlt, hle⟩
    obtain ⟨w, hw', hwd⟩ := nextWake_grace hd hlt
    have := hw w hw'
    omega
  obtain ⟨g, hg, ha⟩ := hs.1 hb
  exact ⟨g, by rw [← hst]; exact hg, ha⟩

/-- The settle timer's recompute leaves the slot settled: whenever a viewer
has a size, the PTY is at the grid. -/
theorem settle_settled {s : Slot} (h : Inv s) (now : Nat) : Settled (step s .settle now).1 now :=
  apply_settled h.nodup (fun hv => (h.at_rest hv).2.2.2.2) now

/-- Every event leaves a settled or deferred slot settled — the PTY at the
arbiter's grid whenever a viewer has a size — or deferred; and only a
suppressed resize defers. With `nextWake_deferred`, `settle_settled` and
`settled_until_wake`: once events stop, the PTY size the arbiter has asked for
is its grid by the next wake and stays so, given a clock that does not go
backwards, a settle timer that fires at each wake, and PTY resizes that
succeed. -/
theorem step_settled_or_deferred {s : Slot} (h : Inv s) {now : Nat}
    (hs : Settled s now ∨ s.deferred = true) (e : Event) :
    Settled (step s e now).1 now ∨ (step s e now).1.deferred = true := by
  cases e with
  | attach conn cols rows binding =>
    by_cases hc : conn = []
    · simp only [step, ite_eq_left hc]; exact hs
    left
    simp only [step, ite_eq_right hc, attach]
    generalize (binding && hasSize cols rows) = b
    have hn := nodup_upsert h.nodup conn (joiner s conn cols rows b now)
    apply apply_settled
    · split
      · exact hn
      · split <;> exact hn
    · intro hv
      split at hv
      · exact absurd hv (upsert_ne_nil _ _ _)
      · split at hv <;> exact absurd hv (upsert_ne_nil _ _ _)
  | detachViewer conn =>
    left
    simp only [step, detachViewer]
    split
    · exact ⟨fun ⟨e, he, _⟩ => by simp [reset] at he, rfl⟩
    · rename_i hvs
      have hn := nodup_erase h.nodup conn
      split
      · exact apply_settled hn (fun e => absurd e hvs) now
      · exact apply_settled hn (fun e => absurd e hvs) now
  | detach =>
    left
    exact ⟨fun ⟨e, he, _⟩ => by simp [step, reset] at he, rfl⟩
  | write conn =>
    simp only [step, write]
    split
    · exact hs
    · rename_i v hv
      split
      · rename_i hskip
        simp only [Bool.and_eq_true, decide_eq_true_eq] at hskip
        obtain ⟨hwas, his⟩ := hskip
        rcases hs with hs | hs
        · left
          refine ⟨fun _ => ?_, hs.2⟩
          -- the writer is the last typist before and after, so the grid is its size either way
          cases ha : activeEntry s.viewers with
          | none => simp [activeViewer, ha] at hwas
          | some a =>
            have ha1 : a.1 = conn := by simpa [activeViewer, ha] using hwas
            have hamem := (activeEntry_mem ha).1
            have hav : a.2 = v := by
              have := mem_lookup h.nodup (show (conn, a.2) ∈ s.viewers from ha1 ▸ hamem)
              rw [hv] at this
              exact (Option.some.inj this).symm
            have hbs : ∃ e ∈ s.viewers, e.2.binding = true :=
              ⟨a, hamem, activeEntry_binding ha⟩
            obtain ⟨g, hg, hga⟩ := hs.1 hbs
            cases hb' : activeEntry (upsert conn { v with lastInput := max now 1 } s.viewers) with
            | none => simp [activeViewer, hb'] at his
            | some b =>
              obtain ⟨bk, bv⟩ := b
              have hb1 : bk = conn := by simpa [activeViewer, hb'] using his
              have hbmem := (activeEntry_mem hb').1
              rw [hb1] at hbmem
              have hbv : bv = { v with lastInput := max now 1 } := by
                have := mem_lookup (nodup_upsert h.nodup conn _) hbmem
                rw [lookup_upsert_self] at this
                exact (Option.some.inj this).symm
              refine ⟨g, ?_, hga⟩
              simp only
              rw [gridSize_typist hb', hbv]
              rw [gridSize_typist ha, hav] at hg
              exact hg
        · right; exact hs
      · left
        exact apply_settled (nodup_upsert h.nodup conn _) (fun e => absurd e (upsert_ne_nil _ _ _)) now
  | resize conn cols rows =>
    simp only [step, resize]
    split
    · exact hs
    · rename_i p hp
      split
      · exact hs
      · obtain ⟨hpre, _, _⟩ := resized_pre h hp cols rows
        split
        · left; exact apply_settled hpre.nodup (fun e => absurd e (resized_ne_nil s conn p cols rows)) now
        · left
          refine apply_settled ?_ ?_ now
          · exact hpre.nodup
          · exact fun e => absurd e (resized_ne_nil s conn p cols rows)
        · right; rfl
  | settle => left; exact settle_settled h now

/-! ## The rules this machine replaced, characterized -/

/-- The owner claims (lease until 1400), then a settled follower's resize to
90×25 is suppressed inside the lease: `b14_suppressed_then_lease` up to 1100. -/
def suppressedTrace : List (Event × Nat) :=
  [(.attach [0x6f] 120 40 true, 0), (.attach [0x66] 100 30 true, 0), (.settle, 800),
   (.resize [0x6f] 110 35, 1000), (.resize [0x66] 90 25, 1100)]

/-- Without the lease wake: a settle timer armed only at join-grace
expiries never fires after a suppressed resize. The PTY is left at 100×30 while
the grid is 90×25, and, with no event, stays there for good. `nextWake_deferred` is the fix: the lease's
expiry is a wake too. -/
theorem grace_only_timer_breaks :
    Inv (run (Slot.fresh (80, 24)) suppressedTrace) ∧
      (run (Slot.fresh (80, 24)) suppressedTrace).deferred = true ∧
      (graceDeadlines (run (Slot.fresh (80, 24)) suppressedTrace).owner
        (run (Slot.fresh (80, 24)) suppressedTrace).viewers).filter (fun d => decide (1100 < d)) = [] ∧
      ∀ t, 1100 ≤ t → t ≤ u64Max → ¬ Fresh (run (Slot.fresh (80, 24)) suppressedTrace) t := by
  refine ⟨run_inv (fresh_inv _) _, by decide +kernel, by decide +kernel, ?_⟩
  intro t h1 h2 hf
  have hd : graceDeadlines (run (Slot.fresh (80, 24)) suppressedTrace).owner
      (run (Slot.fresh (80, 24)) suppressedTrace).viewers = [800] := by decide +kernel
  have hg : gridSize (run (Slot.fresh (80, 24)) suppressedTrace).viewers
      (run (Slot.fresh (80, 24)) suppressedTrace).owner 1100 = some (90, 25) := by decide +kernel
  have hst := gridSize_stable (m := (run (Slot.fresh (80, 24)) suppressedTrace).viewers)
    (owner := (run (Slot.fresh (80, 24)) suppressedTrace).owner) h1 h2
    (by rw [hd]; intro d hd'; simp at hd'; omega)
  have ha : (run (Slot.fresh (80, 24)) suppressedTrace).lastApplied = some (100, 30) := by
    decide +kernel
  have hb : ∃ e ∈ (run (Slot.fresh (80, 24)) suppressedTrace).viewers, e.2.binding = true :=
    ⟨([0x66], ⟨90, 25, 0, true, 0⟩), by decide +kernel, rfl⟩
  obtain ⟨g, hg', ha'⟩ := hf hb
  rw [← hst, hg] at hg'
  rw [ha] at ha'
  simp only [Option.some.injEq] at hg' ha'
  rw [← hg'] at ha'
  simp at ha'

/-! ## The empty id is never a viewer -/

/-- ATTACH refuses the empty id: nothing changes and nothing is done, whatever
the size and binding it reports. -/
theorem attach_empty_refused (s : Slot) (cols rows : Nat) (binding : Bool) (now : Nat) :
    step s (.attach [] cols rows binding) now = (s, none') := by
  simp [step]

/-- An admitted ATTACH's viewers: the old ones, and the joiner's entry. -/
theorem attach_viewers (s : Slot) (conn : Bytes) (cols rows : Nat) (binding : Bool) (now : Nat) :
    (attach s conn cols rows binding now).1.viewers =
      upsert conn (joiner s conn cols rows binding now) s.viewers := by
  simp only [attach, apply_viewers]
  split
  · rfl
  · split <;> rfl

/-- No step makes the empty id a viewer: ATTACH refuses it, and every other
event adds no viewer (`step_keys_sub`). -/
theorem step_no_empty {s : Slot} (h : [] ∉ keys s.viewers) (e : Event) (now : Nat) :
    [] ∉ keys (step s e now).1.viewers := by
  by_cases ha : ∃ c w r b, e = .attach c w r b
  · obtain ⟨c, w, r, b, rfl⟩ := ha
    by_cases hc : c = []
    · simp only [step, ite_eq_left hc]; exact h
    · simp only [step, ite_eq_right hc, attach_viewers, mem_keys_upsert]
      rintro (h' | h')
      · exact hc h'.symm
      · exact h h'
  · intro hk
    exact h (step_keys_sub s e (fun c w r b he => ha ⟨c, w, r, b, he⟩) now [] hk)

/-- A slot with no empty-id viewer never gets one, whatever the events. -/
theorem run_no_empty {s : Slot} (h : [] ∉ keys s.viewers) (es : List (Event × Nat)) :
    [] ∉ keys (run s es).viewers := by
  induction es generalizing s with
  | nil => exact h
  | cons e es ih => exact ih (step_no_empty h e.1 e.2)

/-- Every state a trace visits, too. -/
theorem trace_no_empty {s : Slot} (h : [] ∉ keys s.viewers) (es : List (Event × Nat)) :
    ∀ r ∈ trace s es, [] ∉ keys r.1.viewers := by
  induction es generalizing s with
  | nil => simp [trace]
  | cons e es ih =>
    obtain ⟨e, t⟩ := e
    intro r hr
    simp only [trace, List.mem_cons] at hr
    rcases hr with hr | hr
    · rw [hr]; exact step_no_empty h e t
    · exact ih (step_no_empty h e t) r hr

/-- No reachable slot holds the empty id as a viewer. -/
theorem reachable_no_empty_viewer (pty : Nat × Nat) (es : List (Event × Nat)) :
    [] ∉ keys (run (Slot.fresh pty) es).viewers :=
  run_no_empty (by simp [Slot.fresh, keys]) es

/-- An unattributed WRITE on a slot with no empty-id viewer changes nothing:
no keystroke is recorded, and there is no effect. -/
theorem write_unattributed {s : Slot} (h : [] ∉ keys s.viewers) (now : Nat) :
    step s (.write []) now = (s, none') := by
  simp only [step, write]
  split
  · rfl
  · rename_i v hv
    exact absurd (lookup_mem_keys hv) h

/-- The contract for the empty id: on every reachable slot an unattributed WRITE (input
with no viewer behind it) is inert. The bytes still reach the shell; the
registry queues them before it steps the arbiter. -/
theorem unattributed_write_inert (pty : Nat × Nat) (es : List (Event × Nat)) (now : Nat) :
    step (run (Slot.fresh pty) es) (.write []) now = (run (Slot.fresh pty) es, none') :=
  write_unattributed (reachable_no_empty_viewer pty es) now

/-- So an unattributed WRITE never makes a viewer the typist, never moves the
owner or the lease, and never changes the grid at any time. -/
theorem unattributed_write_moves_nothing (pty : Nat × Nat) (es : List (Event × Nat)) (now t : Nat) :
    activeViewer (step (run (Slot.fresh pty) es) (.write []) now).1.viewers =
        activeViewer (run (Slot.fresh pty) es).viewers ∧
      (step (run (Slot.fresh pty) es) (.write []) now).1.owner = (run (Slot.fresh pty) es).owner ∧
      (step (run (Slot.fresh pty) es) (.write []) now).1.leaseUntil =
        (run (Slot.fresh pty) es).leaseUntil ∧
      gridSize (step (run (Slot.fresh pty) es) (.write []) now).1.viewers
          (step (run (Slot.fresh pty) es) (.write []) now).1.owner t =
        gridSize (run (Slot.fresh pty) es).viewers (run (Slot.fresh pty) es).owner t := by
  rw [unattributed_write_inert]
  exact ⟨rfl, rfl, rfl, rfl⟩

end Clu.Mux.Slot
