import RemoteMcp.DeviceAS

namespace RemoteMcp.Dev
open RemoteMcp

/-! ## Field equations of the store helpers -/

section fields
variable (P : Params) (s : State) (g c t id : Nat) (st : PStatus)
@[simp] theorem setStatus_next : (setStatus s id st).next = s.next := rfl
@[simp] theorem setStatus_now : (setStatus s id st).now = s.now := rfl
@[simp] theorem setStatus_owners : (setStatus s id st).owners = s.owners := rfl
@[simp] theorem setStatus_knows : (setStatus s id st).knows = s.knows := rfl
@[simp] theorem setStatus_grants : (setStatus s id st).grants = s.grants := rfl
@[simp] theorem setStatus_codes : (setStatus s id st).codes = s.codes := rfl
@[simp] theorem setStatus_tokens : (setStatus s id st).tokens = s.tokens := rfl
@[simp] theorem setStatus_clients : (setStatus s id st).clients = s.clients := rfl
@[simp] theorem setStatus_answers : (setStatus s id st).answers = s.answers := rfl
@[simp] theorem setStatus_pending : (setStatus s id st).pending =
    s.pending.map fun r => if r.id == id then { r with status := st, decidedAt := some s.now } else r :=
  rfl
@[simp] theorem burn_next : (burn s c).next = s.next := rfl
@[simp] theorem burn_now : (burn s c).now = s.now := rfl
@[simp] theorem burn_owners : (burn s c).owners = s.owners := rfl
@[simp] theorem burn_knows : (burn s c).knows = s.knows := rfl
@[simp] theorem burn_grants : (burn s c).grants = s.grants := rfl
@[simp] theorem burn_tokens : (burn s c).tokens = s.tokens := rfl
@[simp] theorem burn_pending : (burn s c).pending = s.pending := rfl
@[simp] theorem burn_answers : (burn s c).answers = s.answers := rfl
@[simp] theorem burn_clients : (burn s c).clients = s.clients := rfl
@[simp] theorem burn_codes : (burn s c).codes =
    s.codes.map fun r => if r.code == c then { r with used := true } else r := rfl
@[simp] theorem retire_next : (retire s t).next = s.next := rfl
@[simp] theorem retire_now : (retire s t).now = s.now := rfl
@[simp] theorem retire_owners : (retire s t).owners = s.owners := rfl
@[simp] theorem retire_knows : (retire s t).knows = s.knows := rfl
@[simp] theorem retire_grants : (retire s t).grants = s.grants := rfl
@[simp] theorem retire_codes : (retire s t).codes = s.codes := rfl
@[simp] theorem retire_pending : (retire s t).pending = s.pending := rfl
@[simp] theorem retire_answers : (retire s t).answers = s.answers := rfl
@[simp] theorem retire_clients : (retire s t).clients = s.clients := rfl
@[simp] theorem retire_tokens : (retire s t).tokens = s.tokens.map fun r =>
    if r.tok == t && r.kind == .refresh then { r with retired := true } else r := rfl
@[simp] theorem deleteGrant_next : (deleteGrant P s g).next = s.next := rfl
@[simp] theorem deleteGrant_now : (deleteGrant P s g).now = s.now := rfl
@[simp] theorem deleteGrant_owners : (deleteGrant P s g).owners = s.owners := rfl
@[simp] theorem deleteGrant_knows : (deleteGrant P s g).knows = s.knows := rfl
@[simp] theorem deleteGrant_pending : (deleteGrant P s g).pending = s.pending := rfl
@[simp] theorem deleteGrant_answers : (deleteGrant P s g).answers = s.answers := rfl
@[simp] theorem deleteGrant_clients : (deleteGrant P s g).clients = s.clients := rfl
@[simp] theorem deleteGrant_grants : (deleteGrant P s g).grants = s.grants.filter (·.id != g) := rfl
@[simp] theorem deleteGrant_codes : (deleteGrant P s g).codes = s.codes.filter (·.grant != g) := rfl
@[simp] theorem deleteGrant_tokens : (deleteGrant P s g).tokens = s.tokens.filter (·.grant != g) :=
  rfl
end fields

structure Fresh (s : State) : Prop where
  owners : ∀ e ∈ s.owners, e.1 < s.next
  grants : ∀ g ∈ s.grants, g.id < s.next
  codes : ∀ c ∈ s.codes, c.code < s.next ∧ c.grant < s.next
  tokens : ∀ t ∈ s.tokens, t.tok < s.next ∧ t.grant < s.next
  pending : ∀ p ∈ s.pending, p.id < s.next

theorem Fresh.deleteGrant {P : Params} {s : State} (g : Nat) (h : Fresh s) :
    Fresh (deleteGrant P s g) := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := h
  constructor <;> simp [RemoteMcp.Dev.deleteGrant] <;> grind

theorem Fresh.burn {s : State} (c : Nat) (h : Fresh s) : Fresh (burn s c) := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := h
  constructor <;> simp [RemoteMcp.Dev.burn] <;> grind

theorem Fresh.retire {s : State} (t : Nat) (h : Fresh s) : Fresh (retire s t) := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := h
  constructor <;> simp [RemoteMcp.Dev.retire] <;> grind

theorem Fresh.setStatus {s : State} (id : Nat) (st : PStatus) (h : Fresh s) :
    Fresh (setStatus s id st) := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := h
  constructor <;> simp [RemoteMcp.Dev.setStatus] <;> grind

theorem Fresh.issue {s : State} (p : Party) (g : GrantRow) (h : Fresh s) (hg : g.id < s.next) :
    Fresh (issue s p g).1 := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := h
  constructor <;> simp [RemoteMcp.Dev.issue] <;> grind

theorem findGrant_mem {s : State} {g : Nat} {row : GrantRow} (h : findGrant s g = some row) :
    row ∈ s.grants ∧ row.id = g := by
  unfold findGrant at h
  exact ⟨List.mem_of_find?_eq_some h, by simpa using List.find?_some h⟩

theorem fresh_step (P : Params) (s : State) (a : Act) (h : Fresh s) : Fresh (step P s a).1 := by
  cases a with
  | http p hh =>
    cases hh <;>
      simp only [step, stepHttp, register, authorize, status, tokenCode, tokenRefresh, revoke, mcp] <;>
      repeat' split
    all_goals first
      | exact h
      | exact h.deleteGrant _
      | exact h.burn _
      | (apply Fresh.issue _ _ (h.burn _); rename_i hg; exact h.grants _ (findGrant_mem hg).1)
      | (apply Fresh.issue _ _ (h.retire _); rename_i hg _ _; exact h.grants _ (findGrant_mem hg).1)
      | (obtain ⟨h1, h2, h3, h4, h5⟩ := h; constructor <;> simp <;> grind)
  | answer id ap r =>
    simp only [step, answer]
    repeat' split
    all_goals first
      | exact h
      | (obtain ⟨h1, h2, h3, h4, h5⟩ := h; constructor <;> simp <;> grind)
  | ownerRevoke g =>
    simp only [step]
    split
    · exact h.deleteGrant _
    · exact h
  | ownerSetAcl g acl =>
    obtain ⟨h1, h2, h3, h4, h5⟩ := h
    simp only [step]; repeat' split
    all_goals exact ⟨h1, h2, h3, h4, h5⟩
  | tick dt => obtain ⟨h1, h2, h3, h4, h5⟩ := h; exact ⟨h1, h2, h3, h4, h5⟩
  | relay => exact h
  | acme => exact h
  | allowNew m => simp only [step]; split <;> first | exact h | (obtain ⟨h1, h2, h3, h4, h5⟩ := h; exact ⟨h1, h2, h3, h4, h5⟩)
  | closeWindow => obtain ⟨h1, h2, h3, h4, h5⟩ := h; exact ⟨h1, h2, h3, h4, h5⟩
  | sweep => obtain ⟨h1, h2, h3, h4, h5⟩ := h; constructor <;> simp [step, sweep] <;> grind

/-! ## Grants come only from owner-client approvals -/

/-- Grant `g` is backed by a pending request with the SAME client, scopes
    and requester, which an owner client approved while it was live. -/
def Approved (s : State) (g : GrantRow) : Prop :=
  ∃ pr ∈ s.pending, pr.id = g.req ∧ pr.client = g.client ∧ pr.scopes = g.scopes ∧
    pr.requester = g.requester ∧
    ∃ t, t < pr.expires ∧ (⟨pr.id, pr.corr, .ownerClient, true, t⟩ : Answered) ∈ s.answers

def GrantInv (s : State) : Prop := ∀ g ∈ s.grants, Approved s g

/-- Pending rows are never deleted and never change what they asked for. -/
def PendKept (s s' : State) : Prop :=
  ∀ pr ∈ s.pending, ∃ pr' ∈ s'.pending, pr'.id = pr.id ∧ pr'.client = pr.client ∧
    pr'.scopes = pr.scopes ∧ pr'.requester = pr.requester ∧ pr'.expires = pr.expires ∧
    pr'.redirect = pr.redirect ∧ pr'.challenge = pr.challenge ∧ pr'.corr = pr.corr

theorem PendKept.refl (s : State) : PendKept s s :=
  fun pr h => ⟨pr, h, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem PendKept.of_sub {s s' : State} (h : ∀ pr ∈ s.pending, pr ∈ s'.pending) : PendKept s s' :=
  fun pr hp => ⟨pr, h pr hp, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem PendKept.setStatus (s : State) (id : Nat) (st : PStatus) : PendKept s (setStatus s id st) := by
  intro pr hp
  refine ⟨if pr.id == id then { pr with status := st, decidedAt := some s.now } else pr, ?_, ?_⟩
  · simp only [setStatus_pending, List.mem_map]; exact ⟨pr, hp, rfl⟩
  · split <;> simp

theorem Approved.mono {s s' : State} {g : GrantRow} (hp : PendKept s s')
    (ha : ∀ x ∈ s.answers, x ∈ s'.answers) (h : Approved s g) : Approved s' g := by
  obtain ⟨pr, hpr, h1, h2, h3, h4, t, ht, hans⟩ := h
  obtain ⟨pr', hpr', e1, e2, e3, e4, e5, -, -, e8⟩ := hp pr hpr
  exact ⟨pr', hpr', by rw [e1, h1], by rw [e2, h2], by rw [e3, h3], by rw [e4, h4], t,
    by rw [e5]; exact ht, by rw [e1, e8]; exact ha _ hans⟩

theorem find?_pending {s : State} {id : Nat} {pr : PendingRow}
    (h : s.pending.find? (·.id == id) = some pr) : pr ∈ s.pending ∧ pr.id = id :=
  ⟨List.mem_of_find?_eq_some h, by simpa using List.find?_some h⟩

theorem find?_corr {s : State} {corr : Nat} {pr : PendingRow}
    (h : s.pending.find? (·.corr == corr) = some pr) : pr ∈ s.pending ∧ pr.corr = corr :=
  ⟨List.mem_of_find?_eq_some h, by simpa using List.find?_some h⟩

theorem step_pendKept (P : Params) (s : State) (a : Act) : PendKept s (step P s a).1 := by
  cases a with
  | http p hh =>
    cases hh <;>
      simp only [step, stepHttp, register, authorize, status, tokenCode, tokenRefresh, revoke, mcp,
        issue] <;>
      repeat' split
    all_goals first
      | exact PendKept.refl _
      | (apply PendKept.of_sub; intro pr hp; (try simp); grind)
  | answer id ap r =>
    simp only [step, answer]
    repeat' split
    all_goals first
      | exact PendKept.refl _
      | exact PendKept.setStatus _ _ _
  | ownerRevoke g =>
    simp only [step]; split
    · exact PendKept.of_sub (fun pr hp => by simpa using hp)
    · exact PendKept.refl _
  | ownerSetAcl g acl =>
    simp only [step]; repeat' split
    all_goals exact PendKept.of_sub (fun pr hp => hp)
  | tick dt => exact PendKept.of_sub (fun pr hp => hp)
  | relay => exact PendKept.refl _
  | acme => exact PendKept.refl _
  | allowNew m => simp only [step]; split <;> first | exact PendKept.refl _ | exact PendKept.of_sub (fun pr hp => hp)
  | closeWindow => exact PendKept.of_sub (fun pr hp => hp)
  | sweep => exact PendKept.of_sub (fun pr hp => by simpa [step, sweep] using hp)

theorem step_answers (P : Params) (s : State) (a : Act) :
    ∀ x ∈ s.answers, x ∈ (step P s a).1.answers := by
  cases a with
  | http p hh =>
    cases hh <;>
      simp only [step, stepHttp, register, authorize, status, tokenCode, tokenRefresh, revoke, mcp,
        issue] <;>
      repeat' split
    all_goals (intro x hx; (try simp); grind)
  | answer id ap r =>
    simp only [step, answer]
    repeat' split
    all_goals (intro x hx; (try simp); grind)
  | ownerRevoke g => simp only [step]; split <;> (intro x hx; simpa using hx)
  | ownerSetAcl g acl => simp only [step]; repeat' split
                         all_goals (intro x hx; exact hx)
  | tick dt => intro x hx; exact hx
  | relay => intro x hx; exact hx
  | acme => intro x hx; exact hx
  | allowNew m => simp only [step]; split <;> (intro x hx; exact hx)
  | closeWindow => intro x hx; exact hx
  | sweep => intro x hx; simpa [step, sweep] using hx

/-- Every grant after a step was there before, or was created by THIS step
    as an owner-client approval of a live request. -/
theorem step_grants (P : Params) (s : State) (a : Act) :
    ∀ g ∈ (step P s a).1.grants, g ∈ s.grants ∨ Approved (step P s a).1 g := by
  cases a with
  | http p hh =>
    cases hh <;>
      simp only [step, stepHttp, register, authorize, status, tokenCode, tokenRefresh, revoke, mcp,
        issue] <;>
      repeat' split
    all_goals (intro g hg; left; (try simp at hg); grind)
  | answer id ap r =>
    simp only [step, answer]
    repeat' split
    all_goals first
      | (intro g hg; left; simpa using hg)
      | skip
    rename_i hadm _ pr hf hexp _ _ _ _ _
    intro g hg
    simp only [List.mem_append, List.mem_singleton] at hg
    rcases hg with hg | rfl
    · exact Or.inl (by simpa using hg)
    · right
      have hr : r = .ownerClient := by cases r <;> simp_all [admitsR]
      subst hr
      obtain ⟨hmem, hcorr⟩ := find?_corr hf
      refine ⟨{ pr with status := .approved (s.next + 1), decidedAt := some s.now }, ?_, rfl, rfl, rfl, rfl, s.now, ?_, ?_⟩
      · simp only [setStatus_pending, List.mem_map]
        exact ⟨pr, hmem, by simp⟩
      · simp only at *; omega
      · simp_all
  | ownerRevoke g => simp only [step]; split <;> (intro x hx; left; simp at hx; grind)
  | ownerSetAcl g acl => simp only [step]; repeat' split
                         all_goals (intro x hx; exact Or.inl hx)
  | tick dt => intro g hg; exact Or.inl hg
  | relay => intro g hg; exact Or.inl hg
  | acme => intro g hg; exact Or.inl hg
  | allowNew m => simp only [step]; split <;> (intro g hg; exact Or.inl hg)
  | closeWindow => intro g hg; exact Or.inl hg
  | sweep => intro g hg; left; simp [step, sweep] at hg; exact hg.1

theorem grantInv_step (P : Params) (s : State) (a : Act) (h : GrantInv s) :
    GrantInv (step P s a).1 := by
  intro g hg
  rcases step_grants P s a g hg with hg | hg
  · exact (h g hg).mono (step_pendKept P s a) (step_answers P s a)
  · exact hg

/-! ## Who holds which secret (for H1) -/

/-- The knowledge invariant: every observed secret was minted for its
    observer; each secret has ONE owner; a request's id and code belong to
    its requester; a grant's codes and tokens belong to the grant's
    requester; grant ids are unique. -/
structure KInv (s : State) : Prop where
  fn : ∀ x p q, (x, p) ∈ s.owners → (x, q) ∈ s.owners → p = q
  knows : ∀ p x, (p, x) ∈ s.knows → (x, p) ∈ s.owners
  pend : ∀ pr ∈ s.pending, (pr.id, pr.requester) ∈ s.owners ∧
    ∀ c, pr.status = .approved c → (c, pr.requester) ∈ s.owners
  cookie : ∀ pr ∈ s.pending, (pr.cookie, pr.requester) ∈ s.owners
  codes : ∀ c ∈ s.codes, ∀ g ∈ s.grants, g.id = c.grant → (c.code, g.requester) ∈ s.owners
  toks : ∀ t ∈ s.tokens, ∀ g ∈ s.grants, g.id = t.grant → (t.tok, g.requester) ∈ s.owners
  guniq : ∀ g ∈ s.grants, ∀ g' ∈ s.grants, g.id = g'.id → g = g'

theorem status_req {s : State} {p : Party} {req : Nat} {rest : List Nat} {pr : PendingRow}
    (k1 : ∀ x p q, (x, p) ∈ s.owners → (x, q) ∈ s.owners → p = q)
    (k2 : ∀ p x, (p, x) ∈ s.knows → (x, p) ∈ s.owners)
    (k3 : ∀ pr ∈ s.pending, (pr.id, pr.requester) ∈ s.owners ∧
      ∀ c, pr.status = .approved c → (c, pr.requester) ∈ s.owners)
    (hU : ∀ x ∈ req :: rest, (∃ q, (x, q) ∈ s.owners) → (p, x) ∈ s.knows)
    (hf : s.pending.find? (·.id == req) = some pr) : p = pr.requester := by
  obtain ⟨hm, hid⟩ := find?_pending hf
  have ho := (k3 pr hm).1
  rw [hid] at ho
  exact k1 _ _ _ (k2 _ _ (hU req (by simp) ⟨_, ho⟩)) ho

theorem code_req {s : State} {p : Party} {c : Nat} {row : CodeRow} {g : GrantRow}
    (k1 : ∀ x p q, (x, p) ∈ s.owners → (x, q) ∈ s.owners → p = q)
    (k2 : ∀ p x, (p, x) ∈ s.knows → (x, p) ∈ s.owners)
    (k4 : ∀ c ∈ s.codes, ∀ g ∈ s.grants, g.id = c.grant → (c.code, g.requester) ∈ s.owners)
    (hU : ∀ x ∈ [c], (∃ q, (x, q) ∈ s.owners) → (p, x) ∈ s.knows)
    (hf : s.codes.find? (·.code == c) = some row) (hg : findGrant s row.grant = some g) :
    p = g.requester := by
  have hm := List.mem_of_find?_eq_some hf
  have hc : row.code = c := by simpa using List.find?_some hf
  obtain ⟨hgm, hgid⟩ := findGrant_mem hg
  have ho := k4 row hm g hgm hgid
  rw [hc] at ho
  exact k1 _ _ _ (k2 _ _ (hU c (by simp) ⟨_, ho⟩)) ho

theorem rt_req {s : State} {p : Party} {t : Nat} {row : TokRow} {g : GrantRow}
    (k1 : ∀ x p q, (x, p) ∈ s.owners → (x, q) ∈ s.owners → p = q)
    (k2 : ∀ p x, (p, x) ∈ s.knows → (x, p) ∈ s.owners)
    (k5 : ∀ t ∈ s.tokens, ∀ g ∈ s.grants, g.id = t.grant → (t.tok, g.requester) ∈ s.owners)
    (hU : ∀ x ∈ [t], (∃ q, (x, q) ∈ s.owners) → (p, x) ∈ s.knows)
    (hf : s.tokens.find? (fun r => r.tok == t && r.kind == .refresh) = some row)
    (hg : findGrant s row.grant = some g) : p = g.requester := by
  have hm := List.mem_of_find?_eq_some hf
  have hc : row.tok = t := by
    have := List.find?_some hf
    simp only [Bool.and_eq_true, beq_iff_eq] at this; exact this.1
  obtain ⟨hgm, hgid⟩ := findGrant_mem hg
  have ho := k5 row hm g hgm hgid
  rw [hc] at ho
  exact k1 _ _ _ (k2 _ _ (hU t (by simp) ⟨_, ho⟩)) ho

/-- Deleting rows (grants, codes, tokens) keeps the knowledge invariant. -/
theorem KInv.of_sub {s s' : State} (h : KInv s) (ho : s'.owners = s.owners) (hk : s'.knows = s.knows)
    (hp : s'.pending = s.pending) (hg : ∀ g ∈ s'.grants, g ∈ s.grants)
    (hc : ∀ c ∈ s'.codes, c ∈ s.codes) (ht : ∀ t ∈ s'.tokens, t ∈ s.tokens) : KInv s' := by
  obtain ⟨k1, k2, k3, kc, k4, k5, k6⟩ := h
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [ho]; exact k1
  · rw [ho, hk]; exact k2
  · rw [ho, hp]; exact k3
  · rw [ho, hp]; exact kc
  · rw [ho]; exact fun c h1 g h2 h3 => k4 c (hc c h1) g (hg g h2) h3
  · rw [ho]; exact fun t h1 g h2 h3 => k5 t (ht t h1) g (hg g h2) h3
  · exact fun g h1 g' h2 h3 => k6 g (hg g h1) g' (hg g' h2) h3

theorem kinv_step (P : Params) (s : State) (a : Act) (hF : Fresh s) (hK : KInv s)
    (hU : Unguessable s a) : KInv (step P s a).1 := by
  obtain ⟨f1, f2, f3, f4, f5⟩ := hF
  obtain ⟨k1, k2, k3, kc, k4, k5, k6⟩ := hK
  cases a with
  | http p hh =>
    cases hh <;>
      simp only [step, stepHttp, register, authorize, status, tokenCode, tokenRefresh, revoke, mcp,
        issue] <;>
      repeat' split
    all_goals first
      | exact ⟨k1, k2, k3, kc, k4, k5, k6⟩
      | (constructor <;> simp <;> grind)
      | skip
    · rename_i hf _ _ _ _ _
      simp only [Unguessable, presented] at hU
      have hp := status_req k1 k2 k3 hU hf; subst hp; constructor <;> simp <;> grind
    · rename_i hf _ _ _ _ _ _ _ _ hg
      simp only [Unguessable, presented] at hU
      have hp := code_req k1 k2 k4 hU hf hg; subst hp
      have hgm := findGrant_mem hg
      constructor <;> simp <;> grind
    · rename_i hf _ _ _ _ hg _ _
      simp only [Unguessable, presented] at hU
      have hp := rt_req k1 k2 k5 hU hf hg; subst hp
      have hgm := findGrant_mem hg
      constructor <;> simp <;> grind
  | answer id ap r =>
    simp only [step, answer]
    repeat' split
    all_goals first
      | exact ⟨k1, k2, k3, kc, k4, k5, k6⟩
      | (constructor <;> simp <;> grind)
  | ownerRevoke g =>
    simp only [step]; split
    · constructor <;> simp <;> grind
    · exact ⟨k1, k2, k3, kc, k4, k5, k6⟩
  | ownerSetAcl g acl => simp only [step]; repeat' split
                         all_goals exact ⟨k1, k2, k3, kc, k4, k5, k6⟩
  | tick dt => exact ⟨k1, k2, k3, kc, k4, k5, k6⟩
  | relay => exact ⟨k1, k2, k3, kc, k4, k5, k6⟩
  | acme => exact ⟨k1, k2, k3, kc, k4, k5, k6⟩
  | allowNew m => simp only [step]; split <;> exact ⟨k1, k2, k3, kc, k4, k5, k6⟩
  | closeWindow => exact ⟨k1, k2, k3, kc, k4, k5, k6⟩
  | sweep =>
    exact KInv.of_sub ⟨k1, k2, k3, kc, k4, k5, k6⟩ rfl rfl rfl
      (fun g hg => by simp [step, sweep] at hg; exact hg.1)
      (fun c hc => by simp [step, sweep] at hc; exact hc.1)
      (fun t ht => by simp [step, sweep] at ht; exact ht.1)

/-! ## Codes carry exactly what the approved request asked for -/

def CodeInv (s : State) : Prop :=
  ∀ row ∈ s.codes, ∃ g ∈ s.grants, g.id = row.grant ∧ ∃ pr ∈ s.pending, pr.id = g.req ∧
    pr.client = row.client ∧ pr.redirect = row.redirect ∧ pr.challenge = row.challenge

theorem CodeInv.mono {s s' : State} (h : CodeInv s) (hp : PendKept s s')
    (hc : ∀ row ∈ s'.codes, ∃ row0 ∈ s.codes, row0.grant = row.grant ∧ row0.client = row.client ∧
      row0.redirect = row.redirect ∧ row0.challenge = row.challenge)
    (hg : ∀ row ∈ s'.codes, ∀ g ∈ s.grants, g.id = row.grant → g ∈ s'.grants) : CodeInv s' := by
  intro row hr
  obtain ⟨row0, hr0, e1, e2, e3, e4⟩ := hc row hr
  obtain ⟨g, hgm, hgid, pr, hpr, p1, p2, p3, p4⟩ := h row0 hr0
  obtain ⟨pr', hpr', q1, q2, -, -, -, q6, q7, -⟩ := hp pr hpr
  exact ⟨g, hg row hr g hgm (by rw [hgid, e1]), by rw [hgid, e1], pr', hpr', by rw [q1, p1],
    by rw [q2, p2, e2], by rw [q6, p3, e3], by rw [q7, p4, e4]⟩

theorem codeInv_step (P : Params) (s : State) (a : Act) (h : CodeInv s) :
    CodeInv (step P s a).1 := by
  cases a with
  | http p hh =>
    cases hh <;>
      simp only [step, stepHttp, register, authorize, status, tokenCode, tokenRefresh, revoke, mcp,
        issue] <;>
      repeat' split
    all_goals first
      | exact h
      | (apply h.mono
         · first
             | exact PendKept.refl _
             | (apply PendKept.of_sub; intro pr hp; (try simp); grind)
         all_goals (intro row hr; (try simp at hr ⊢); grind))
  | answer id ap r =>
    simp only [step, answer]
    repeat' split
    all_goals first
      | exact h
      | (apply h.mono (PendKept.setStatus _ _ _) <;> (intro row hr; (try simp at hr ⊢); grind))
      | skip
    rename_i pr hf _ _ _ _ _ _
    have hp := PendKept.setStatus s pr.id (.approved (s.next + 1))
    obtain ⟨hmem, _⟩ := find?_corr hf
    intro row hr
    simp only [List.mem_append, List.mem_singleton] at hr
    rcases hr with hr | rfl
    · obtain ⟨g, hgm, hgid, pr0, hpr0, p1, p2, p3, p4⟩ := h row (by simpa using hr)
      obtain ⟨pr', hpr', q1, q2, -, -, -, q6, q7, -⟩ := hp pr0 hpr0
      exact ⟨g, by simp [hgm], hgid, pr', hpr', by rw [q1, p1], by rw [q2, p2], by rw [q6, p3],
        by rw [q7, p4]⟩
    · refine ⟨⟨s.next, pr.client, pr.scopes, pr.requester, pr.id⟩, by simp, rfl,
        { pr with status := .approved (s.next + 1), decidedAt := some s.now }, ?_, rfl, rfl, rfl, rfl⟩
      simp only [setStatus_pending, List.mem_map]
      exact ⟨pr, hmem, by simp⟩
  | ownerRevoke g =>
    simp only [step]; split
    · apply h.mono (PendKept.of_sub (fun pr hp => by simpa using hp)) <;>
        (intro row hr; (try simp at hr ⊢); grind)
    · exact h
  | ownerSetAcl g acl => simp only [step]; repeat' split
                         all_goals exact h
  | tick dt => exact h
  | relay => exact h
  | acme => exact h
  | allowNew m => simp only [step]; split <;> exact h
  | closeWindow => exact h
  | sweep =>
    apply h.mono (PendKept.of_sub (fun pr hp => by simpa [step, sweep] using hp)) <;>
      (intro row hr; simp [step, sweep] at hr ⊢; grind)

/-! ## Monotone facts: used codes stay used, retired tokens stay retired,
    deleted grants stay deleted -/

def UsedOrGone (c : Nat) (s : State) : Prop :=
  c < s.next ∧ ∀ r ∈ s.codes, r.code = c → r.used = true

def RetiredOrGone (t : Nat) (s : State) : Prop :=
  t < s.next ∧ ∀ r ∈ s.tokens, r.tok = t → r.kind = .refresh → r.retired = true

def Gone (g : Nat) (s : State) : Prop :=
  g < s.next ∧ ∀ r ∈ s.grants, r.id ≠ g

theorem usedOrGone_step (P : Params) (s : State) (a : Act) (c : Nat) (h : UsedOrGone c s) :
    UsedOrGone c (step P s a).1 := by
  obtain ⟨h1, h2⟩ := h
  cases a with
  | http p hh =>
    cases hh <;>
      simp only [step, stepHttp, register, authorize, status, tokenCode, tokenRefresh, revoke, mcp,
        issue] <;>
      repeat' split
    all_goals first
      | exact ⟨h1, h2⟩
      | (constructor <;> simp <;> grind)
  | answer id ap r =>
    simp only [step, answer]
    repeat' split
    all_goals first
      | exact ⟨h1, h2⟩
      | (constructor <;> simp <;> grind)
  | ownerRevoke g => simp only [step]; split <;> first | exact ⟨h1, h2⟩ | (constructor <;> simp <;> grind)
  | ownerSetAcl g acl => simp only [step]; repeat' split
                         all_goals exact ⟨h1, h2⟩
  | tick dt => exact ⟨h1, h2⟩
  | relay => exact ⟨h1, h2⟩
  | acme => exact ⟨h1, h2⟩
  | allowNew m => simp only [step]; split <;> exact ⟨h1, h2⟩
  | closeWindow => exact ⟨h1, h2⟩
  | sweep => constructor <;> simp [step, sweep] <;> grind

theorem retiredOrGone_step (P : Params) (s : State) (a : Act) (t : Nat) (h : RetiredOrGone t s) :
    RetiredOrGone t (step P s a).1 := by
  obtain ⟨h1, h2⟩ := h
  cases a with
  | http p hh =>
    cases hh <;>
      simp only [step, stepHttp, register, authorize, status, tokenCode, tokenRefresh, revoke, mcp,
        issue] <;>
      repeat' split
    all_goals first
      | exact ⟨h1, h2⟩
      | (constructor <;> simp <;> grind)
  | answer id ap r =>
    simp only [step, answer]
    repeat' split
    all_goals first
      | exact ⟨h1, h2⟩
      | (constructor <;> simp <;> grind)
  | ownerRevoke g => simp only [step]; split <;> first | exact ⟨h1, h2⟩ | (constructor <;> simp <;> grind)
  | ownerSetAcl g acl => simp only [step]; repeat' split
                         all_goals exact ⟨h1, h2⟩
  | tick dt => exact ⟨h1, h2⟩
  | relay => exact ⟨h1, h2⟩
  | acme => exact ⟨h1, h2⟩
  | allowNew m => simp only [step]; split <;> exact ⟨h1, h2⟩
  | closeWindow => exact ⟨h1, h2⟩
  | sweep => constructor <;> simp [step, sweep] <;> grind

theorem gone_step (P : Params) (s : State) (a : Act) (g : Nat) (h : Gone g s) :
    Gone g (step P s a).1 := by
  obtain ⟨h1, h2⟩ := h
  cases a with
  | http p hh =>
    cases hh <;>
      simp only [step, stepHttp, register, authorize, status, tokenCode, tokenRefresh, revoke, mcp,
        issue] <;>
      repeat' split
    all_goals first
      | exact ⟨h1, h2⟩
      | (constructor <;> simp <;> grind)
  | answer id ap r =>
    simp only [step, answer]
    repeat' split
    all_goals first
      | exact ⟨h1, h2⟩
      | (constructor <;> simp <;> grind)
  | ownerRevoke g => simp only [step]; split <;> first | exact ⟨h1, h2⟩ | (constructor <;> simp <;> grind)
  | ownerSetAcl g acl => simp only [step]; repeat' split
                         all_goals exact ⟨h1, h2⟩
  | tick dt => exact ⟨h1, h2⟩
  | relay => exact ⟨h1, h2⟩
  | acme => exact ⟨h1, h2⟩
  | allowNew m => simp only [step]; split <;> exact ⟨h1, h2⟩
  | closeWindow => exact ⟨h1, h2⟩
  | sweep => constructor <;> simp [step, sweep] <;> grind

/-! ## Where ghost answers come from -/

/-- A new entry in the answer log is written only by an `answer` act, from
    an admitted (owner-client) responder, at the step's own time. -/
theorem step_answers_new (P : Params) (s : State) (a : Act) :
    ∀ e ∈ (step P s a).1.answers, e ∈ s.answers ∨
      (a = .answer e.corr e.approve e.by_ ∧ e.time = s.now ∧ admitsR e.by_ = true) := by
  cases a with
  | http p hh =>
    cases hh <;>
      simp only [step, stepHttp, register, authorize, status, tokenCode, tokenRefresh, revoke, mcp,
        issue] <;>
      repeat' split
    all_goals (intro e he; left; (try simp at he); exact he)
  | answer id ap r =>
    simp only [step, answer]
    repeat' split
    all_goals first
      | (intro e he; left; exact he)
      | (rename_i hadm _ _ _ _ _
         intro e he
         simp only [List.mem_append, List.mem_singleton] at he
         rcases he with he | rfl
         · exact Or.inl he
         · right; simp_all)
      | (rename_i hadm _ _ _ _ _ _ _ _
         intro e he
         simp only [List.mem_append, List.mem_singleton] at he
         rcases he with he | rfl
         · exact Or.inl he
         · right; simp_all)
      | (rename_i hadm _ _ _ _ _ _ _
         intro e he
         simp only [List.mem_append, List.mem_singleton] at he
         rcases he with he | rfl
         · exact Or.inl he
         · right; simp_all)
  | ownerRevoke g => simp only [step]; split <;> (intro e he; left; simpa using he)
  | ownerSetAcl g acl => simp only [step]; repeat' split
                         all_goals (intro e he; exact Or.inl he)
  | tick dt => intro e he; exact Or.inl he
  | relay => intro e he; exact Or.inl he
  | acme => intro e he; exact Or.inl he
  | allowNew m => simp only [step]; split <;> (intro e he; exact Or.inl he)
  | closeWindow => intro e he; exact Or.inl he
  | sweep => intro e he; left; simpa [step, sweep] using he

/-! ## Where tokens come from -/

/-- A token row after an HTTP step was there before (same value, same
    grant), or was minted by this step for a grant whose REQUESTER is the
    party that made the request (under H1). -/
theorem step_tokens_http (P : Params) (s : State) (p : Party) (h : Http) (hK : KInv s)
    (hU : Unguessable s (.http p h)) :
    ∀ t ∈ (step P s (.http p h)).1.tokens, (∃ t0 ∈ s.tokens, t0.tok = t.tok ∧ t0.grant = t.grant) ∨
      ∃ g ∈ s.grants, g.id = t.grant ∧ g.requester = p := by
  obtain ⟨k1, k2, k3, kc, k4, k5, k6⟩ := hK
  cases h <;>
    simp only [step, stepHttp, register, authorize, status, tokenCode, tokenRefresh, revoke, mcp,
      issue] <;>
    repeat' split
  all_goals first
    | (intro t ht; left; (try simp at ht); grind)
    | skip
  · rename_i hf _ _ _ _ _ _ _ _ hg
    simp only [Unguessable, presented] at hU
    have hp := code_req k1 k2 k4 hU hf hg; subst hp
    have hgm := findGrant_mem hg
    intro t ht; simp at ht; grind
  · rename_i hf _ _ _ _ hg _ _
    simp only [Unguessable, presented] at hU
    have hp := rt_req k1 k2 k5 hU hf hg; subst hp
    have hgm := findGrant_mem hg
    intro t ht; simp at ht; grind

/-- Only HTTP steps can add a token row. -/
theorem step_tokens_other (P : Params) (s : State) (a : Act) (ha : ∀ p h, a ≠ .http p h) :
    ∀ t ∈ (step P s a).1.tokens, t ∈ s.tokens := by
  cases a with
  | http p h => exact absurd rfl (ha p h)
  | answer id ap r =>
    simp only [step, answer]
    repeat' split
    all_goals (intro t ht; simpa using ht)
  | ownerRevoke g => simp only [step]; split <;> (intro t ht; simp at ht; grind)
  | ownerSetAcl g acl => simp only [step]; repeat' split
                         all_goals (intro t ht; exact ht)
  | tick dt => intro t ht; exact ht
  | relay => intro t ht; exact ht
  | acme => intro t ht; exact ht
  | allowNew m => simp only [step]; split <;> (intro t ht; exact ht)
  | closeWindow => intro t ht; exact ht
  | sweep => intro t ht; simp [step, sweep] at ht; exact ht.1

/-! ## Invariants along traces -/

/-- The store invariant: holds on every trace, guessable or not. -/
structure SInv (s : State) : Prop where
  fresh : Fresh s
  grants : GrantInv s
  codes : CodeInv s

theorem SInv.initial : SInv init := ⟨⟨by simp [Dev.init], by simp [Dev.init], by simp [Dev.init],
  by simp [Dev.init], by simp [Dev.init]⟩, by simp [GrantInv, Dev.init], by simp [CodeInv, Dev.init]⟩

theorem SInv.step (P : Params) {s : State} (a : Act) (h : SInv s) : SInv (step P s a).1 :=
  ⟨fresh_step P s a h.fresh, grantInv_step P s a h.grants, codeInv_step P s a h.codes⟩

theorem SInv.run (P : Params) {s : State} (acts : List Act) (h : SInv s) : SInv (run P s acts) := by
  induction acts generalizing s with
  | nil => exact h
  | cons a as ih => exact ih (h.step P a)

theorem KInv.initial : KInv init := ⟨by simp [Dev.init], by simp [Dev.init], by simp [Dev.init],
  by simp [Dev.init], by simp [Dev.init], by simp [Dev.init], by simp [Dev.init]⟩

theorem KInv.run (P : Params) {s : State} (acts : List Act) (hS : SInv s) (hK : KInv s)
    (hU : TraceUnguessable P s acts) : KInv (run P s acts) := by
  induction acts generalizing s with
  | nil => exact hK
  | cons a as ih =>
    exact ih (hS.step P a) (kinv_step P s a hS.fresh hK hU.1) hU.2

/-- Every pre-state of a trace from a state with the store invariant has it. -/
theorem exec_sinv (P : Params) {s : State} (acts : List Act) (h : SInv s) :
    ∀ x ∈ exec P s acts, SInv x.1 := by
  induction acts generalizing s with
  | nil => intro x hx; cases hx
  | cons a as ih =>
    intro x hx
    simp only [exec, List.mem_cons] at hx
    rcases hx with rfl | hx
    · exact h
    · exact ih (h.step P a) x hx

theorem run_append (P : Params) (s : State) (xs ys : List Act) :
    run P s (xs ++ ys) = run P (run P s xs) ys := by
  induction xs generalizing s with
  | nil => rfl
  | cons a as ih => exact ih _

theorem run_gen {Q : State → Prop} (P : Params) (hQ : ∀ s a, Q s → Q (step P s a).1) :
    ∀ (acts : List Act) (s : State), Q s → Q (run P s acts) := by
  intro acts
  induction acts with
  | nil => intro s h; exact h
  | cons a as ih => intro s h; exact ih _ (hQ s a h)

theorem exec_gen {Q : State → Prop} (P : Params) (hQ : ∀ s a, Q s → Q (step P s a).1) :
    ∀ (acts : List Act) (s : State), Q s → ∀ x ∈ exec P s acts, Q x.1 := by
  intro acts
  induction acts with
  | nil => intro s _ x hx; cases hx
  | cons a as ih =>
    intro s h x hx
    simp only [exec, List.mem_cons] at hx
    rcases hx with rfl | hx
    · exact h
    · exact ih _ (hQ s a h) x hx

theorem exec_outcome (P : Params) (s : State) (acts : List Act) (x : State × Act × Outcome)
    (hx : x ∈ exec P s acts) : x.2.2 = (step P x.1 x.2.1).2 := by
  induction acts generalizing s with
  | nil => cases hx
  | cons a as ih =>
    simp only [exec, List.mem_cons] at hx
    rcases hx with rfl | hx
    · rfl
    · exact ih _ hx

end RemoteMcp.Dev
