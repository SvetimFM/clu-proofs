import CluSpec.Mux.Arbiter

/-!
# sessiond grid arbiter: properties

Stated from the contract in `Arbiter.lean`, not read off the implementation.
-/

namespace Clu.Mux.Arbiter

open Clu

/-! ## The order on ids -/

theorem bytesLt_irrefl (a : Bytes) : bytesLt a a = false := by
  induction a with
  | nil => rfl
  | cons x xs ih => simp [bytesLt, ih]

theorem bytesLt_trans {a b c : Bytes} (hab : bytesLt a b = true) (hbc : bytesLt b c = true) :
    bytesLt a c = true := by
  induction a generalizing b c with
  | nil => cases b <;> cases c <;> simp_all [bytesLt]
  | cons x xs ih =>
    cases b with
    | nil => simp [bytesLt] at hab
    | cons y ys =>
      cases c with
      | nil => simp [bytesLt] at hbc
      | cons z zs =>
        simp only [bytesLt, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at hab hbc ⊢
        rcases hab with h1 | ⟨h1, h2⟩ <;> rcases hbc with h3 | ⟨h3, h4⟩
        · left; omega
        · left; omega
        · left; omega
        · right; exact ⟨by omega, ih h2 h4⟩

theorem bytesLt_total {a b : Bytes} (h : a ≠ b) : bytesLt a b = true ∨ bytesLt b a = true := by
  induction a generalizing b with
  | nil =>
    cases b with
    | nil => exact absurd rfl h
    | cons => simp [bytesLt]
  | cons x xs ih =>
    cases b with
    | nil => simp [bytesLt]
    | cons y ys =>
      simp only [bytesLt, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq]
      by_cases hxy : x.toNat = y.toNat
      · have hx : x = y := UInt8.toNat_inj.mp hxy
        subst hx
        have hne : xs ≠ ys := fun e => h (by rw [e])
        rcases ih hne with h1 | h1
        · exact Or.inl (Or.inr ⟨rfl, h1⟩)
        · exact Or.inr (Or.inr ⟨rfl, h1⟩)
      · rcases Nat.lt_or_gt_of_ne hxy with h1 | h1
        · exact Or.inl (Or.inl h1)
        · exact Or.inr (Or.inl h1)

theorem bytesLt_asymm {a b : Bytes} (h : bytesLt a b = true) : bytesLt b a = false := by
  cases hba : bytesLt b a
  · rfl
  · have := bytesLt_trans h hba
    rw [bytesLt_irrefl] at this
    exact absurd this (by decide)

/-! ## Maximum by a strict order -/

section Argmax

variable {α : Type} (beats : α → α → Bool)

/-- The fold's step. -/
def pick (b y : α) : α := if beats y b then y else b

theorem argmax_eq_none {l : List α} : argmax beats l = none ↔ l = [] := by
  cases l <;> simp [argmax]

theorem pick_cases (b y : α) : pick beats b y = y ∨ pick beats b y = b := by
  unfold pick; split <;> simp

theorem foldl_pick_mem (l : List α) (x : α) : l.foldl (pick beats) x ∈ x :: l := by
  induction l generalizing x with
  | nil => simp
  | cons y ys ih =>
    simp only [List.foldl_cons]
    have h := ih (pick beats x y)
    generalize ys.foldl (pick beats) (pick beats x y) = r at h ⊢
    simp only [List.mem_cons] at h ⊢
    rcases h with h | h
    · rcases pick_cases beats x y with hp | hp <;> rw [hp] at h <;> simp [h]
    · exact Or.inr (Or.inr h)

theorem argmax_mem {l : List α} {r : α} (h : argmax beats l = some r) : r ∈ l := by
  cases l with
  | nil => simp [argmax] at h
  | cons x xs =>
    simp only [argmax, Option.some.injEq] at h
    rw [← h]
    exact foldl_pick_mem beats xs x

/-- The fold's result beats every element it does not equal, given a strict
order that is total on the list. -/
theorem foldl_pick_top
    (htrans : ∀ x y z, beats x y = true → beats y z = true → beats x z = true)
    (l : List α) (x : α)
    (htot : ∀ a ∈ x :: l, ∀ b ∈ x :: l, a ≠ b → beats a b = true ∨ beats b a = true) :
    ∀ y ∈ x :: l, y = l.foldl (pick beats) x ∨ beats (l.foldl (pick beats) x) y = true := by
  induction l generalizing x with
  | nil =>
    intro y hy
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hy
    simp [hy]
  | cons z zs ih =>
    simp only [List.foldl_cons]
    have hsub : ∀ c ∈ pick beats x z :: zs, c ∈ x :: z :: zs := by
      intro c hc
      simp only [List.mem_cons] at hc ⊢
      rcases hc with hc | hc
      · rcases pick_cases beats x z with hp | hp <;> rw [hp] at hc <;> simp [hc]
      · exact Or.inr (Or.inr hc)
    have ih' := ih (pick beats x z) (fun a ha b hb hab => htot a (hsub a ha) b (hsub b hb) hab)
    generalize zs.foldl (pick beats) (pick beats x z) = r at ih' ⊢
    intro y hy
    simp only [List.mem_cons] at hy
    by_cases hzx : beats z x = true
    · have hp : pick beats x z = z := by simp [pick, hzx]
      rw [hp] at ih'
      rcases hy with hy | hy | hy
      · rw [hy]
        rcases ih' z (by simp) with h | h
        · rw [← h]; exact Or.inr hzx
        · exact Or.inr (htrans _ _ _ h hzx)
      · rw [hy]; exact ih' _ (by simp)
      · exact ih' _ (by simp [hy])
    · have hp : pick beats x z = x := by simp [pick, hzx]
      rw [hp] at ih'
      rcases hy with hy | hy | hy
      · rw [hy]; exact ih' _ (by simp)
      · rw [hy]
        by_cases hxz : z = x
        · rw [hxz]; exact ih' _ (by simp)
        · rcases htot z (by simp) x (by simp) hxz with h | h
          · exact absurd h hzx
          · rcases ih' x (by simp) with h' | h'
            · rw [← h']; exact Or.inr h
            · exact Or.inr (htrans _ _ _ h' h)
      · exact ih' _ (by simp [hy])

/-- `argmax` returns the element that beats every other one. -/
theorem argmax_top
    (htrans : ∀ x y z, beats x y = true → beats y z = true → beats x z = true)
    {l : List α} {r : α}
    (htot : ∀ a ∈ l, ∀ b ∈ l, a ≠ b → beats a b = true ∨ beats b a = true)
    (h : argmax beats l = some r) : ∀ y ∈ l, y = r ∨ beats r y = true := by
  cases l with
  | nil => simp [argmax] at h
  | cons x xs =>
    simp only [argmax, Option.some.injEq] at h
    rw [← h]
    exact foldl_pick_top beats htrans xs x htot

/-- At most one element of a list beats every other one. -/
theorem top_unique
    (hirr : ∀ x, beats x x = false)
    (htrans : ∀ x y z, beats x y = true → beats y z = true → beats x z = true)
    {l : List α} {r₁ r₂ : α} (h₁ : r₁ ∈ l) (h₂ : r₂ ∈ l)
    (t₁ : ∀ y ∈ l, y = r₁ ∨ beats r₁ y = true) (t₂ : ∀ y ∈ l, y = r₂ ∨ beats r₂ y = true) :
    r₁ = r₂ := by
  rcases t₁ r₂ h₂ with h | h
  · exact h.symm
  · rcases t₂ r₁ h₁ with h' | h'
    · exact h'
    · have := htrans _ _ _ h h'
      rw [hirr] at this
      exact absurd this (by decide)

/-- `argmax` does not depend on the order of the list. -/
theorem argmax_perm
    (hirr : ∀ x, beats x x = false)
    (htrans : ∀ x y z, beats x y = true → beats y z = true → beats x z = true)
    {l₁ l₂ : List α} (hp : l₁.Perm l₂)
    (htot : ∀ a ∈ l₁, ∀ b ∈ l₁, a ≠ b → beats a b = true ∨ beats b a = true) :
    argmax beats l₁ = argmax beats l₂ := by
  have htot₂ : ∀ a ∈ l₂, ∀ b ∈ l₂, a ≠ b → beats a b = true ∨ beats b a = true := by
    intro a ha b hb hab
    exact htot a (hp.mem_iff.mpr ha) b (hp.mem_iff.mpr hb) hab
  cases h₁ : argmax beats l₁ with
  | none =>
    rw [argmax_eq_none] at h₁
    rw [h₁] at hp
    rw [List.nil_perm.mp hp]
    rfl
  | some r₁ =>
    cases h₂ : argmax beats l₂ with
    | none =>
      rw [argmax_eq_none] at h₂
      rw [h₂] at hp
      rw [List.perm_nil.mp hp] at h₁
      simp [argmax] at h₁
    | some r₂ =>
      have m₁ := argmax_mem beats h₁
      have m₂ := argmax_mem beats h₂
      have t₁ := argmax_top beats htrans htot h₁
      have t₂ := argmax_top beats htrans htot₂ h₂
      have t₂' : ∀ y ∈ l₁, y = r₂ ∨ beats r₂ y = true := fun y hy => t₂ y (hp.mem_iff.mp hy)
      rw [top_unique beats hirr htrans m₁ (hp.mem_iff.mpr m₂) t₁ t₂']

end Argmax

/-! ## The viewer map -/

theorem keys_cons (e : Entry) (m : Viewers) : keys (e :: m) = e.1 :: keys m := rfl

theorem lookup_some_mem {k : Bytes} {m : Viewers} {v : Viewer} (h : lookup k m = some v) :
    (k, v) ∈ m := by
  induction m with
  | nil => simp [lookup] at h
  | cons e m ih =>
    simp only [lookup] at h
    split at h
    · rename_i he
      simp only [Option.some.injEq] at h
      rw [← he, ← h]
      simp
    · exact List.mem_cons_of_mem _ (ih h)

theorem lookup_eq_none {k : Bytes} {m : Viewers} : lookup k m = none ↔ k ∉ keys m := by
  induction m with
  | nil => simp [lookup, keys]
  | cons e m ih =>
    simp only [lookup, keys_cons, List.mem_cons]
    split
    · rename_i he; simp [he]
    · rename_i he
      rw [ih]
      constructor
      · intro h hk; rcases hk with hk | hk
        · exact he hk.symm
        · exact h hk
      · intro h hk; exact h (Or.inr hk)

theorem mem_keys_of_mem {m : Viewers} {e : Entry} (h : e ∈ m) : e.1 ∈ keys m :=
  List.mem_map.mpr ⟨e, h, rfl⟩

theorem eq_of_mem_key {m : Viewers} (hn : (keys m).Nodup) {a b : Entry} (ha : a ∈ m) (hb : b ∈ m)
    (h : a.1 = b.1) : a = b := by
  induction m with
  | nil => simp at ha
  | cons e m ih =>
    rw [keys_cons, List.nodup_cons] at hn
    simp only [List.mem_cons] at ha hb
    rcases ha with ha | ha <;> rcases hb with hb | hb
    · rw [ha, hb]
    · exact absurd (by rw [← ha, h]; exact mem_keys_of_mem hb) hn.1
    · exact absurd (by rw [← hb, ← h]; exact mem_keys_of_mem ha) hn.1
    · exact ih hn.2 ha hb

theorem mem_lookup {m : Viewers} (hn : (keys m).Nodup) {k : Bytes} {v : Viewer} (h : (k, v) ∈ m) :
    lookup k m = some v := by
  cases hl : lookup k m with
  | none => exact absurd (mem_keys_of_mem h) (lookup_eq_none.mp hl)
  | some w =>
    have := eq_of_mem_key hn (lookup_some_mem hl) h rfl
    simp only [Prod.mk.injEq, true_and] at this
    rw [this]

theorem keys_perm {m₁ m₂ : Viewers} (hp : m₁.Perm m₂) : (keys m₁).Perm (keys m₂) := by
  unfold keys; exact hp.map _

theorem nodup_keys_perm {m₁ m₂ : Viewers} (hp : m₁.Perm m₂) (hn : (keys m₁).Nodup) :
    (keys m₂).Nodup :=
  (keys_perm hp).nodup_iff.mp hn

theorem lookup_perm {m₁ m₂ : Viewers} (hn : (keys m₁).Nodup) (hp : m₁.Perm m₂) (k : Bytes) :
    lookup k m₁ = lookup k m₂ := by
  have hn₂ := nodup_keys_perm hp hn
  cases h : lookup k m₁ with
  | none =>
    have hk := lookup_eq_none.mp h
    have hk₂ : k ∉ keys m₂ := fun hk₂ => hk ((keys_perm hp).mem_iff.mpr hk₂)
    exact (lookup_eq_none.mpr hk₂).symm
  | some v => exact (mem_lookup hn₂ (hp.mem_iff.mp (lookup_some_mem h))).symm

theorem mem_erase {k : Bytes} {m : Viewers} {e : Entry} : e ∈ erase k m ↔ e ∈ m ∧ e.1 ≠ k := by
  simp [erase, List.mem_filter]

theorem keys_erase (k : Bytes) (m : Viewers) : keys (erase k m) = (keys m).filter (· != k) := by
  induction m with
  | nil => rfl
  | cons e m ih =>
    simp only [erase, List.filter_cons, keys_cons] at ih ⊢
    split <;> simp_all [keys]

theorem nodup_erase {m : Viewers} (hn : (keys m).Nodup) (k : Bytes) : (keys (erase k m)).Nodup := by
  rw [keys_erase]; exact hn.sublist (List.filter_sublist)

theorem not_mem_keys_erase (k : Bytes) (m : Viewers) : k ∉ keys (erase k m) := by
  rw [keys_erase]; simp

theorem erase_of_not_mem {k : Bytes} {m : Viewers} (h : k ∉ keys m) : erase k m = m := by
  unfold erase
  rw [List.filter_eq_self]
  intro e he
  have : e.1 ≠ k := fun hk => h (hk ▸ mem_keys_of_mem he)
  simp [this]

theorem lookup_erase_ne {k k' : Bytes} (h : k' ≠ k) (m : Viewers) :
    lookup k' (erase k m) = lookup k' m := by
  induction m with
  | nil => rfl
  | cons e m ih =>
    simp only [erase, List.filter_cons] at ih ⊢
    by_cases he : e.1 = k
    · have hek : ¬ e.1 = k' := fun h' => h (h' ▸ he)
      simp only [he, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte, ih]
      simp only [lookup, hek, ↓reduceIte]
    · simp only [he, bne_iff_ne, ne_eq, not_false_eq_true, ↓reduceIte, lookup]
      split <;> simp_all

theorem nodup_upsert {m : Viewers} (hn : (keys m).Nodup) (k : Bytes) (v : Viewer) :
    (keys (upsert k v m)).Nodup := by
  rw [upsert, keys_cons, List.nodup_cons]
  exact ⟨not_mem_keys_erase k m, nodup_erase hn k⟩

theorem lookup_upsert_self (k : Bytes) (v : Viewer) (m : Viewers) : lookup k (upsert k v m) = some v := by
  simp [upsert, lookup]

theorem lookup_upsert_ne {k k' : Bytes} (h : k' ≠ k) (v : Viewer) (m : Viewers) :
    lookup k' (upsert k v m) = lookup k' m := by
  have : k ≠ k' := fun e => h e.symm
  simp only [upsert, lookup, this, ↓reduceIte]
  exact lookup_erase_ne h m

theorem mem_keys_upsert {k k' : Bytes} {v : Viewer} {m : Viewers} :
    k' ∈ keys (upsert k v m) ↔ k' = k ∨ k' ∈ keys m := by
  rw [upsert, keys_cons, List.mem_cons, keys_erase, List.mem_filter]
  by_cases h : k' = k <;> simp [h]

theorem length_erase_of_mem {m : Viewers} (hn : (keys m).Nodup) {k : Bytes} (hk : k ∈ keys m) :
    (erase k m).length + 1 = m.length := by
  induction m with
  | nil => simp [keys] at hk
  | cons e m ih =>
    rw [keys_cons, List.nodup_cons] at hn
    rw [keys_cons, List.mem_cons] at hk
    by_cases he : e.1 = k
    · have hnot : k ∉ keys m := he ▸ hn.1
      simp only [erase, List.filter_cons, he, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte]
      have := erase_of_not_mem hnot
      unfold erase at this
      rw [this, List.length_cons]
    · have hk' : k ∈ keys m := by
        rcases hk with hk | hk
        · exact absurd hk.symm he
        · exact hk
      simp only [erase, List.filter_cons, he, bne_iff_ne, ne_eq, not_false_eq_true, ↓reduceIte,
        List.length_cons]
      have := ih hn.2 hk'
      unfold erase at this
      omega

theorem length_upsert_of_mem {m : Viewers} (hn : (keys m).Nodup) {k : Bytes} (hk : k ∈ keys m)
    (v : Viewer) : (upsert k v m).length = m.length := by
  rw [upsert, List.length_cons, length_erase_of_mem hn hk]

theorem keys_upsert_of_mem {m : Viewers} {k : Bytes} (hk : k ∈ keys m) (v : Viewer) (k' : Bytes) :
    k' ∈ keys (upsert k v m) ↔ k' ∈ keys m := by
  rw [mem_keys_upsert]
  constructor
  · rintro (h | h)
    · exact h ▸ hk
    · exact h
  · exact Or.inr

/-! ## The two orders are strict, and total on distinct ids -/

theorem typedAfter_irrefl (e : Entry) : typedAfter e e = false := by
  simp [typedAfter, bytesLt_irrefl]

theorem typedAfter_trans (a b c : Entry) (hab : typedAfter a b = true) (hbc : typedAfter b c = true) :
    typedAfter a c = true := by
  simp only [typedAfter, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at hab hbc ⊢
  rcases hab with h1 | ⟨h1, h2⟩ <;> rcases hbc with h3 | ⟨h3, h4⟩
  · left; omega
  · left; omega
  · left; omega
  · right; exact ⟨by omega, bytesLt_trans h4 h2⟩

theorem typedAfter_total {a b : Entry} (h : a.1 ≠ b.1) :
    typedAfter a b = true ∨ typedAfter b a = true := by
  simp only [typedAfter, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq]
  rcases Nat.lt_trichotomy a.2.lastInput b.2.lastInput with h1 | h1 | h1
  · exact Or.inr (Or.inl h1)
  · rcases bytesLt_total h with h2 | h2
    · exact Or.inr (Or.inr ⟨h1.symm, h2⟩)
    · exact Or.inl (Or.inr ⟨h1, h2⟩)
  · exact Or.inl (Or.inl h1)

theorem outranks_irrefl (e : Entry) : outranks e e = false := by
  simp [outranks, bytesLt_irrefl]

theorem outranks_trans (a b c : Entry) (hab : outranks a b = true) (hbc : outranks b c = true) :
    outranks a c = true := by
  simp only [outranks, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq,
    Bool.not_eq_true'] at hab hbc ⊢
  rcases hab with ⟨ha, hb⟩ | ⟨hab, h1 | ⟨h1, h2⟩⟩ <;>
    rcases hbc with ⟨hb', hc⟩ | ⟨hbc, h3 | ⟨h3, h4⟩⟩
  all_goals first
    | (left; constructor <;> simp_all; done)
    | (right; refine ⟨by simp_all, Or.inl (by omega)⟩)
    | (right; exact ⟨by simp_all, Or.inr ⟨by omega, bytesLt_trans h4 h2⟩⟩)
    | simp_all

theorem areaIdLex_total {a b : Entry} (h : a.1 ≠ b.1) :
    (area b.2 < area a.2 ∨ area a.2 = area b.2 ∧ bytesLt b.1 a.1 = true) ∨
      (area a.2 < area b.2 ∨ area b.2 = area a.2 ∧ bytesLt a.1 b.1 = true) := by
  rcases Nat.lt_trichotomy (area a.2) (area b.2) with h1 | h1 | h1
  · exact Or.inr (Or.inl h1)
  · rcases bytesLt_total h with h2 | h2
    · exact Or.inr (Or.inr ⟨h1.symm, h2⟩)
    · exact Or.inl (Or.inr ⟨h1, h2⟩)
  · exact Or.inl (Or.inl h1)

theorem outranks_total {a b : Entry} (h : a.1 ≠ b.1) :
    outranks a b = true ∨ outranks b a = true := by
  have hl := areaIdLex_total h
  simp only [outranks, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq,
    Bool.not_eq_true']
  cases ha : a.2.binding <;> cases hb : b.2.binding <;> simp_all

theorem totalOn_of_nodup {beats : Entry → Entry → Bool}
    (htot : ∀ a b : Entry, a.1 ≠ b.1 → beats a b = true ∨ beats b a = true)
    {m : Viewers} (hn : (keys m).Nodup) {l : List Entry} (hl : ∀ e ∈ l, e ∈ m) :
    ∀ a ∈ l, ∀ b ∈ l, a ≠ b → beats a b = true ∨ beats b a = true := by
  intro a ha b hb hab
  exact htot a b (fun h => hab (eq_of_mem_key hn (hl a ha) (hl b hb) h))

/-! ## The lease (`classify_resize`) -/

/-- The owner's resize always takes effect. -/
theorem classify_owner (now joinedAt leaseUntil : Nat) :
    classifyResize true now joinedAt leaseUntil = .claim := by
  simp [classifyResize]

/-- Grace is exactly a non-owner inside its join grace, whatever the lease. -/
theorem classify_grace_iff (isOwner : Bool) (now joinedAt leaseUntil : Nat) :
    classifyResize isOwner now joinedAt leaseUntil = .grace ↔
      isOwner = false ∧ now - joinedAt < graceMs := by
  unfold classifyResize inGrace
  cases isOwner <;> by_cases h : now - joinedAt < graceMs <;> by_cases hl : leaseUntil ≤ now <;>
    simp [h, hl]

/-- A resize claims the grid exactly when it is the owner's, or a non-owner's
past its grace with the lease cold. -/
theorem classify_claim_iff (isOwner : Bool) (now joinedAt leaseUntil : Nat) :
    classifyResize isOwner now joinedAt leaseUntil = .claim ↔
      isOwner = true ∨ (graceMs ≤ now - joinedAt ∧ leaseUntil ≤ now) := by
  unfold classifyResize inGrace
  cases isOwner <;> by_cases h : now - joinedAt < graceMs <;> by_cases hl : leaseUntil ≤ now <;>
    simp [h, hl] <;> omega

/-- Suppression is exactly a settled non-owner inside a warm lease. -/
theorem classify_suppress_iff (isOwner : Bool) (now joinedAt leaseUntil : Nat) :
    classifyResize isOwner now joinedAt leaseUntil = .suppress ↔
      isOwner = false ∧ graceMs ≤ now - joinedAt ∧ now < leaseUntil := by
  unfold classifyResize inGrace
  cases isOwner <;> by_cases h : now - joinedAt < graceMs <;> by_cases hl : leaseUntil ≤ now <;>
    simp [h, hl] <;> omega

/-- Once a non-owner's resize would claim, a later one still does: neither the
grace nor the lease comes back with time. -/
theorem classify_claim_mono {now later joinedAt leaseUntil : Nat}
    (h : classifyResize false now joinedAt leaseUntil = .claim) (hle : now ≤ later) :
    classifyResize false later joinedAt leaseUntil = .claim := by
  rw [classify_claim_iff] at h ⊢
  simp only [Bool.false_eq_true, false_or] at h ⊢
  omega

/-! ## The keyboard (`active_viewer`) -/

theorem activeEntry_mem {m : Viewers} {a : Entry} (h : activeEntry m = some a) :
    a ∈ m ∧ typist a = true := by
  have := argmax_mem typedAfter h
  exact List.mem_filter.mp this

theorem activeEntry_eq_none {m : Viewers} : activeEntry m = none ↔ ∀ e ∈ m, typist e = false := by
  unfold activeEntry
  rw [argmax_eq_none, List.filter_eq_nil_iff]
  simp

/-- The active viewer typed after every other typist (a later keystroke, or
the same instant and a larger id). -/
theorem activeEntry_top {m : Viewers} (hn : (keys m).Nodup) {a : Entry} (h : activeEntry m = some a) :
    ∀ e ∈ m, typist e = true → e = a ∨ typedAfter a e = true := by
  intro e he ht
  have htot := totalOn_of_nodup (beats := typedAfter) (fun _ _ => typedAfter_total) hn
    (l := m.filter typist) (fun x hx => (List.mem_filter.mp hx).1)
  exact argmax_top typedAfter typedAfter_trans htot h e (List.mem_filter.mpr ⟨he, ht⟩)

/-- A size-less viewer never takes the grid by typing. -/
theorem activeEntry_binding {m : Viewers} {a : Entry} (h : activeEntry m = some a) :
    a.2.binding = true := by
  have := (activeEntry_mem h).2
  simp only [typist, Bool.and_eq_true] at this
  exact this.1

theorem activeEntry_perm {m₁ m₂ : Viewers} (hn : (keys m₁).Nodup) (hp : m₁.Perm m₂) :
    activeEntry m₁ = activeEntry m₂ := by
  unfold activeEntry
  have htot := totalOn_of_nodup (beats := typedAfter) (fun _ _ => typedAfter_total) hn
    (l := m₁.filter typist) (fun x hx => (List.mem_filter.mp hx).1)
  exact argmax_perm typedAfter typedAfter_irrefl typedAfter_trans (hp.filter typist) htot

/-- No map order changes who typed last. -/
theorem activeViewer_perm {m₁ m₂ : Viewers} (hn : (keys m₁).Nodup) (hp : m₁.Perm m₂) :
    activeViewer m₁ = activeViewer m₂ := by
  unfold activeViewer; rw [activeEntry_perm hn hp]

/-! ## The grid (`grid_size`) -/

theorem clampGrid_floor (g : Nat × Nat) : minGridDim ≤ (clampGrid g).1 ∧ minGridDim ≤ (clampGrid g).2 := by
  simp only [clampGrid]; omega

/-- A grid already at or above the floor is unchanged. -/
theorem clampGrid_of_ge {g : Nat × Nat} (h1 : minGridDim ≤ g.1) (h2 : minGridDim ≤ g.2) :
    clampGrid g = g := by
  obtain ⟨c, r⟩ := g
  simp only [clampGrid] at h1 h2 ⊢
  congr 1 <;> omega

/-- The grid is never under the floor on either axis. -/
theorem gridSize_floor {m : Viewers} {owner : Bytes} {now : Nat} {g : Nat × Nat}
    (h : gridSize m owner now = some g) : minGridDim ≤ g.1 ∧ minGridDim ≤ g.2 := by
  unfold gridSize at h
  cases hr : rawGrid m owner now with
  | none => simp [hr] at h
  | some r =>
    simp only [hr, Option.map_some, Option.some.injEq] at h
    rw [← h]; exact clampGrid_floor r

/-- Someone has typed: the grid is the last typist's own size (floored). -/
theorem gridSize_typist {m : Viewers} {a : Entry} (h : activeEntry m = some a) (owner : Bytes)
    (now : Nat) : gridSize m owner now = some (clampGrid (a.2.cols, a.2.rows)) := by
  simp [gridSize, rawGrid, h]

theorem gridSize_of_none {m : Viewers} (h : activeEntry m = none) (owner : Bytes) (now : Nat) :
    gridSize m owner now = ((lookup owner m).bind fun o =>
      if o.binding then some ((m.filter (binds owner now)).foldl minGrid (o.cols, o.rows)) else none).map
        clampGrid := by
  unfold gridSize rawGrid
  rw [h]
  cases lookup owner m <;> rfl

/-- `none` exactly when nobody has typed and the owner is absent or size-less. -/
theorem gridSize_eq_none {m : Viewers} {owner : Bytes} {now : Nat} :
    gridSize m owner now = none ↔
      activeEntry m = none ∧ ∀ o, lookup owner m = some o → o.binding = false := by
  cases ha : activeEntry m with
  | some a => simp [gridSize_typist ha]
  | none =>
    rw [gridSize_of_none ha]
    cases hl : lookup owner m with
    | none => simp
    | some o => cases hb : o.binding <;> simp [hb]

theorem foldl_minGrid_le (l : List Entry) (g : Nat × Nat) :
    (l.foldl minGrid g).1 ≤ g.1 ∧ (l.foldl minGrid g).2 ≤ g.2 ∧
      ∀ e ∈ l, (l.foldl minGrid g).1 ≤ e.2.cols ∧ (l.foldl minGrid g).2 ≤ e.2.rows := by
  induction l generalizing g with
  | nil => simp
  | cons e l ih =>
    simp only [List.foldl_cons, List.mem_cons]
    obtain ⟨h1, h2, h3⟩ := ih (minGrid g e)
    simp only [minGrid] at h1 h2 h3 ⊢
    refine ⟨by omega, by omega, ?_⟩
    intro x hx
    rcases hx with hx | hx
    · rw [hx]; exact ⟨by omega, by omega⟩
    · exact h3 x hx

theorem foldl_minGrid_attained (l : List Entry) (g : Nat × Nat) :
    ((l.foldl minGrid g).1 = g.1 ∨ ∃ e ∈ l, (l.foldl minGrid g).1 = e.2.cols) ∧
      ((l.foldl minGrid g).2 = g.2 ∨ ∃ e ∈ l, (l.foldl minGrid g).2 = e.2.rows) := by
  induction l generalizing g with
  | nil => simp
  | cons e l ih =>
    simp only [List.foldl_cons, List.mem_cons]
    obtain ⟨h1, h2⟩ := ih (minGrid g e)
    have e1 : (minGrid g e).1 = min g.1 e.2.cols := rfl
    have e2 : (minGrid g e).2 = min g.2 e.2.rows := rfl
    generalize List.foldl minGrid (minGrid g e) l = r at h1 h2 ⊢
    rw [e1] at h1
    rw [e2] at h2
    constructor
    · rcases h1 with h1 | ⟨x, hx, h1⟩
      · by_cases hc : g.1 ≤ e.2.cols
        · rw [Nat.min_eq_left hc] at h1; exact Or.inl h1
        · rw [Nat.min_eq_right (by omega)] at h1; exact Or.inr ⟨e, Or.inl rfl, h1⟩
      · exact Or.inr ⟨x, Or.inr hx, h1⟩
    · rcases h2 with h2 | ⟨x, hx, h2⟩
      · by_cases hc : g.2 ≤ e.2.rows
        · rw [Nat.min_eq_left hc] at h2; exact Or.inl h2
        · rw [Nat.min_eq_right (by omega)] at h2; exact Or.inr ⟨e, Or.inl rfl, h2⟩
      · exact Or.inr ⟨x, Or.inr hx, h2⟩

/-- Nobody has typed: the grid is no larger than the owner (floored). -/
theorem gridSize_le_owner {m : Viewers} {owner : Bytes} {now : Nat} {o : Viewer} {g : Nat × Nat}
    (hna : activeEntry m = none) (ho : lookup owner m = some o) (h : gridSize m owner now = some g) :
    g.1 ≤ max o.cols minGridDim ∧ g.2 ≤ max o.rows minGridDim := by
  rw [gridSize_of_none hna, ho] at h
  cases hb : o.binding <;> simp only [hb, Option.bind_some, ↓reduceIte, Option.map_some,
    Option.map_none, Option.some.injEq, reduceCtorEq, Bool.false_eq_true] at h
  rw [← h]
  obtain ⟨h1, h2, _⟩ := foldl_minGrid_le (m.filter (binds owner now)) (o.cols, o.rows)
  simp only [clampGrid] at h1 h2 ⊢
  omega

/-- Nobody has typed: the grid is no larger than any binding follower past its
grace (floored). -/
theorem gridSize_le_follower {m : Viewers} {owner : Bytes} {now : Nat} {e : Entry} {g : Nat × Nat}
    (hna : activeEntry m = none) (he : e ∈ m) (hb : binds owner now e = true)
    (h : gridSize m owner now = some g) :
    g.1 ≤ max e.2.cols minGridDim ∧ g.2 ≤ max e.2.rows minGridDim := by
  rw [gridSize_of_none hna] at h
  cases ho : lookup owner m with
  | none => simp [ho] at h
  | some o =>
    rw [ho] at h
    cases hob : o.binding <;> simp only [hob, Option.bind_some, ↓reduceIte, Option.map_some,
      Option.map_none, Option.some.injEq, reduceCtorEq, Bool.false_eq_true] at h
    rw [← h]
    obtain ⟨_, _, h3⟩ := foldl_minGrid_le (m.filter (binds owner now)) (o.cols, o.rows)
    have := h3 e (List.mem_filter.mpr ⟨he, hb⟩)
    simp only [clampGrid]
    omega

/-- Nobody has typed: each axis of the grid is the floored size of the owner
or of a binding follower past its grace. With the two bounds above, the grid
is exactly the per-axis MIN over them. -/
theorem gridSize_attained {m : Viewers} {owner : Bytes} {now : Nat} {g : Nat × Nat}
    (hna : activeEntry m = none) (h : gridSize m owner now = some g) :
    ∃ o, lookup owner m = some o ∧ o.binding = true ∧
      (g.1 = max o.cols minGridDim ∨ ∃ e ∈ m, binds owner now e = true ∧ g.1 = max e.2.cols minGridDim) ∧
      (g.2 = max o.rows minGridDim ∨ ∃ e ∈ m, binds owner now e = true ∧ g.2 = max e.2.rows minGridDim) := by
  rw [gridSize_of_none hna] at h
  cases ho : lookup owner m with
  | none => simp [ho] at h
  | some o =>
    rw [ho] at h
    cases hob : o.binding <;> simp only [hob, Option.bind_some, ↓reduceIte, Option.map_some,
      Option.map_none, Option.some.injEq, reduceCtorEq, Bool.false_eq_true] at h
    refine ⟨o, rfl, hob, ?_⟩
    rw [← h]
    obtain ⟨h1, h2⟩ := foldl_minGrid_attained (m.filter (binds owner now)) (o.cols, o.rows)
    simp only [clampGrid]
    constructor
    · rcases h1 with h1 | ⟨e, he, h1⟩
      · exact Or.inl (by rw [h1])
      · exact Or.inr ⟨e, (List.mem_filter.mp he).1, (List.mem_filter.mp he).2, by rw [h1]⟩
    · rcases h2 with h2 | ⟨e, he, h2⟩
      · exact Or.inl (by rw [h2])
      · exact Or.inr ⟨e, (List.mem_filter.mp he).1, (List.mem_filter.mp he).2, by rw [h2]⟩

/-- A size-less viewer joining never changes the grid. -/
theorem gridSize_sizeless_joins {m : Viewers} {owner id : Bytes} {v : Viewer} (hid : id ≠ owner)
    (hv : v.binding = false) (now : Nat) :
    gridSize ((id, v) :: m) owner now = gridSize m owner now := by
  have ht : typist (id, v) = false := by simp [typist, hv]
  have hb : binds owner now (id, v) = false := by simp [binds, hv]
  have hl : lookup owner ((id, v) :: m) = lookup owner m := by simp [lookup, hid]
  simp only [gridSize, rawGrid, activeEntry, List.filter_cons, ht, hb, hl, Bool.false_eq_true,
    ↓reduceIte]

/-- A viewer joining inside its grace, before typing, never changes the grid. -/
theorem gridSize_in_grace_joins {m : Viewers} {owner id : Bytes} {v : Viewer} {now : Nat}
    (hid : id ≠ owner) (hg : inGrace now v.joinedAt = true) (hv : v.lastInput = 0) :
    gridSize ((id, v) :: m) owner now = gridSize m owner now := by
  have ht : typist (id, v) = false := by simp [typist, hv]
  have hb : binds owner now (id, v) = false := by simp [binds, hg]
  have hl : lookup owner ((id, v) :: m) = lookup owner m := by simp [lookup, hid]
  simp only [gridSize, rawGrid, activeEntry, List.filter_cons, ht, hb, hl, Bool.false_eq_true,
    ↓reduceIte]

/-- No map order changes the grid. -/
theorem gridSize_perm {m₁ m₂ : Viewers} (hn : (keys m₁).Nodup) (hp : m₁.Perm m₂) (owner : Bytes)
    (now : Nat) : gridSize m₁ owner now = gridSize m₂ owner now := by
  unfold gridSize rawGrid
  rw [activeEntry_perm hn hp, lookup_perm hn hp]
  cases activeEntry m₂ with
  | some a => rfl
  | none =>
    cases lookup owner m₂ with
    | none => rfl
    | some o =>
      simp only
      split
      · rw [(hp.filter (binds owner now)).foldl_eq' (fun x _ y _ z => by
          simp only [minGrid]; congr 1 <;> omega)]
      · rfl

/-- The grid changes with time alone only at a binding follower's grace
expiry: between two instants with no deadline in `(t₁, t₂]`, it is the same.
The settle timer (`Slot.nextWake`) is armed at exactly these deadlines. -/
theorem gridSize_stable {m : Viewers} {owner : Bytes} {t₁ t₂ : Nat} (h12 : t₁ ≤ t₂)
    (hmax : t₂ ≤ u64Max) (hd : ∀ d ∈ graceDeadlines owner m, ¬ (t₁ < d ∧ d ≤ t₂)) :
    gridSize m owner t₁ = gridSize m owner t₂ := by
  have hf : m.filter (binds owner t₁) = m.filter (binds owner t₂) := by
    apply List.filter_congr
    intro e he
    unfold binds
    by_cases ho : e.1 = owner
    · simp [ho]
    · cases hb : e.2.binding
      · simp
      · have hmem : satAdd e.2.joinedAt graceMs ∈ graceDeadlines owner m := by
          unfold graceDeadlines
          exact List.mem_map.mpr ⟨e, List.mem_filter.mpr ⟨he, by simp [ho, hb]⟩, rfl⟩
        have := hd _ hmem
        simp only [u64Max] at hmax
        simp only [inGrace, satAdd, u64Max, graceMs] at this ⊢
        by_cases h1 : t₁ - e.2.joinedAt < 800 <;> by_cases h2 : t₂ - e.2.joinedAt < 800 <;>
          simp [h1, h2] <;> omega
  unfold gridSize rawGrid
  rw [hf]

/-! ## The next owner (`largest_viewer`) -/

theorem largestEntry_mem {m : Viewers} {r : Entry} (h : largestEntry m = some r) : r ∈ m :=
  argmax_mem outranks h

/-- The next owner outranks every other viewer: binding first, then area, then
the larger id. So it is determined by the viewers alone. -/
theorem largestEntry_top {m : Viewers} (hn : (keys m).Nodup) {r : Entry} (h : largestEntry m = some r) :
    ∀ e ∈ m, e = r ∨ outranks r e = true :=
  argmax_top outranks outranks_trans
    (totalOn_of_nodup (fun _ _ => outranks_total) hn (fun _ hx => hx)) h

theorem largestViewer_empty : largestViewer [] = [] := rfl

/-- With viewers, the next owner is one of them. -/
theorem largestViewer_mem {m : Viewers} (h : m ≠ []) : largestViewer m ∈ keys m := by
  cases hl : largestEntry m with
  | none => exact absurd ((argmax_eq_none outranks).mp hl) h
  | some r =>
    simp only [largestViewer, hl, Option.map_some, Option.getD_some]
    exact mem_keys_of_mem (largestEntry_mem hl)

/-- A size-less viewer is chosen only when no binding viewer is left. -/
theorem largestEntry_binding {m : Viewers} (hn : (keys m).Nodup) {r : Entry}
    (h : largestEntry m = some r) (hb : ∃ e ∈ m, e.2.binding = true) : r.2.binding = true := by
  obtain ⟨e, he, heb⟩ := hb
  rcases largestEntry_top hn h e he with h' | h'
  · rw [← h']; exact heb
  · cases hr : r.2.binding
    · simp [outranks, hr, heb] at h'
    · rfl

/-- No map order changes the next owner. -/
theorem largestViewer_perm {m₁ m₂ : Viewers} (hn : (keys m₁).Nodup) (hp : m₁.Perm m₂) :
    largestViewer m₁ = largestViewer m₂ := by
  unfold largestViewer largestEntry
  rw [argmax_perm outranks outranks_irrefl outranks_trans hp
    (totalOn_of_nodup (fun _ _ => outranks_total) hn (fun _ hx => hx))]

/-! ## Capacity (`admits_create`) -/

/-- Admitted exactly while the live sessions plus the creates in flight are
below the cap: at the cap a create is refused, and nothing is evicted. -/
theorem admitsCreate_iff (live inFlight cap : Nat) :
    admitsCreate live inFlight cap = true ↔ live + inFlight < cap := by
  simp [admitsCreate]

/-- Fewer sessions never turn an admission into a refusal. -/
theorem admitsCreate_mono {live live' inFlight inFlight' cap : Nat}
    (h : admitsCreate live inFlight cap = true) (hl : live' ≤ live) (hf : inFlight' ≤ inFlight) :
    admitsCreate live' inFlight' cap = true := by
  rw [admitsCreate_iff] at h ⊢; omega

end Clu.Mux.Arbiter
