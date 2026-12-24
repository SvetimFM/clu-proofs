/-
  Hardening.lean — the round-2 rules of spec §8 on the device AS: the
  owner-opened window for new connections (§8.3), consent secrets that never
  leave the device (§8.2: correlation id in the prompt, the request id and
  the page cookie only to the requester), eviction protection for clients
  with a live request (§8.3), refresh that needs its `client_id` and the
  grant sweep (§8.5). What the relays and cluterm.com can do about TLS and
  certificates (§8.1) is `RemoteMcp/Transport.lean`.
-/
import RemoteMcp.Proofs.Limits

namespace RemoteMcp.Dev

open RemoteMcp

/-! ## §8.3 — new connections only inside the owner-opened window -/

/-- **W1.** Outside the window an authorize raises no prompt and changes
    nothing — no pending request, no budget spent — whatever it asks. -/
theorem W1_window_closed_inert (P : Params) (s : State) (p : Party) (a : AuthzReq) (e : Bool)
    (hc : s.windowUntil ≤ s.now) :
    (step P s (.http p (.authorize a e))).1 = s ∧
    (∀ id, (step P s (.http p (.authorize a e))).2 ≠ .consentPage id) := by
  have hnp : ∀ id, (step P s (.http p (.authorize a e))).2 ≠ .consentPage id := by
    have : ¬ s.now < s.windowUntil := by omega
    simp only [step, stepHttp, authorize]
    repeat' split
    all_goals simp_all
  exact ⟨B1_authorize_refusal_inert P s p a e hnp, hnp⟩

/-- **W2.** Only the machine's owner moves the window: every step other
    than `allow-new` / `allow-new --close` leaves it where it was — in
    particular no adversary action (HTTP as `adv`, any consent answer it can
    produce, relay, ACME) can open it. -/
theorem W2_only_the_owner_opens_the_window (P : Params) (s : State) (a : Act)
    (h1 : ∀ m, a ≠ .allowNew m) (h2 : a ≠ .closeWindow) :
    (step P s a).1.windowUntil = s.windowUntil := by
  cases a with
  | http p hh =>
    cases hh <;>
      simp only [step, stepHttp, register, authorize, status, tokenCode, tokenRefresh, revoke, mcp,
        issue] <;>
      repeat' split
    all_goals simp_all [RemoteMcp.Dev.deleteGrant, RemoteMcp.Dev.burn, RemoteMcp.Dev.retire]
  | answer c ap r =>
    simp only [step, answer]
    repeat' split
    all_goals simp_all [RemoteMcp.Dev.setStatus]
  | ownerRevoke g => simp only [step]; split <;> rfl
  | ownerSetAcl g acl => simp only [step]; repeat' split
                         all_goals rfl
  | tick dt => rfl
  | relay => rfl
  | acme => rfl
  | allowNew m => exact absurd rfl (h1 m)
  | closeWindow => exact absurd rfl h2
  | sweep => rfl

/-! ## §8.2 — consent secrets stay on the device -/

/-- **K1.** The status poll answers `expired` — and teaches nothing — to
    anyone without the page's cookie, even holding the request id. -/
theorem K1_status_needs_the_cookie (P : Params) (s : State) (p : Party) (pr : PendingRow)
    (c : Option Nat) (hf : s.pending.find? (·.id == pr.id) = some pr) (hc : c ≠ some pr.cookie) :
    step P s (.http p (.status pr.id c)) = (s, .stExpired) := by
  simp only [step, stepHttp, status, hf]
  simp [hc]

/-- **K2 (H1 for page secrets).** Under the knowledge invariant, the only
    party that has ever observed a pending request's id or its cookie is the
    party that made the request: no other party of the model (the honest
    chatbots, the adversary) observes either. What the prompt and the push
    contain is not modelled; the conformance test checks it. -/
theorem K2_page_secrets_stay_with_the_requester (s : State) (hK : KInv s) (pr : PendingRow)
    (hpr : pr ∈ s.pending) (q : Party) (x : Nat) (hx : x = pr.id ∨ x = pr.cookie)
    (hk : (q, x) ∈ s.knows) : q = pr.requester := by
  have hq := hK.knows _ _ hk
  rcases hx with rfl | rfl
  · exact hK.fn _ _ _ hq (hK.pend pr hpr).1
  · exact hK.fn _ _ _ hq (hK.cookie pr hpr)

/-- Every request's prompt correlation id, request id and cookie are three
    distinct fresh values. -/
def PendShape (s : State) : Prop := ∀ pr ∈ s.pending, pr.corr = pr.id + 1 ∧ pr.cookie = pr.id + 2

theorem pendShape_step (P : Params) (s : State) (a : Act) (h : PendShape s) :
    PendShape (step P s a).1 := by
  cases a with
  | http p hh =>
    cases hh <;>
      simp only [step, stepHttp, register, authorize, status, tokenCode, tokenRefresh, revoke, mcp,
        issue] <;>
      repeat' split
    all_goals first
      | exact h
      | (unfold PendShape at h ⊢; intro pr hp; simp at hp; grind)
  | answer c ap r =>
    simp only [step, answer]
    repeat' split
    all_goals first
      | exact h
      | (unfold PendShape at h ⊢; intro pr hp; simp at hp; grind)
  | ownerRevoke g => simp only [step]; split <;> first | exact h | (unfold PendShape at h ⊢; intro pr hp; simp at hp; grind)
  | ownerSetAcl g acl => simp only [step]; repeat' split
                         all_goals exact h
  | allowNew m => simp only [step]; split <;> exact h
  | sweep => intro pr hp; simp [step, sweep] at hp; exact h pr hp
  | _ => exact h

/-- **K3.** The correlation id the model gives the prompt is a value distinct
    from the request id and the cookie. Answering it needs an owner client
    (C1); the status route needs both page secrets (K1). That the real prompt
    carries neither secret is checked by the conformance test. -/
theorem K3_prompt_carries_no_page_secret (acts : List Act) (P : Params) :
    ∀ pr ∈ (run P init acts).pending, pr.corr ≠ pr.id ∧ pr.corr ≠ pr.cookie := by
  have h := run_gen P (Q := PendShape) (fun s a h => pendShape_step P s a h) acts init
    (by simp [PendShape, Dev.init])
  intro pr hpr
  obtain ⟨h1, h2⟩ := h pr hpr
  omega

/-! ## §8.3 — a client with a live request is never evicted -/

/-- Every request that can still be answered belongs to a client that
    still exists. -/
def ClientInv (s : State) : Prop :=
  ∀ pr ∈ s.pending, liveWaiting s pr = true → ∃ c ∈ s.clients, c.id = pr.client

theorem clientInv_step (P : Params) (s : State) (a : Act) (h : ClientInv s) :
    ClientInv (step P s a).1 := by
  cases a with
  | http p hh =>
    cases hh <;>
      simp only [step, stepHttp, register, authorize, status, tokenCode, tokenRefresh, revoke, mcp,
        issue] <;>
      repeat' split
    all_goals first
      | exact h
      | (unfold ClientInv at h ⊢; intro pr hp hl; simp [liveWaiting] at hp hl ⊢; grind [findClient, List.mem_of_find?_eq_some, liveWaiting])
      | fail "LEAF"
  | answer c ap r =>
    simp only [step, answer]
    repeat' split
    all_goals first
      | exact h
      | (unfold ClientInv at h ⊢; intro pr hp hl; simp [liveWaiting] at hp hl ⊢; grind [liveWaiting])
  | ownerRevoke g => simp only [step]; split <;> first | exact h | (unfold ClientInv at h ⊢; intro pr hp hl; simp [liveWaiting] at hp hl ⊢; grind [liveWaiting])
  | ownerSetAcl g acl =>
    simp only [step]; repeat' split
    all_goals first
      | exact h
      | (unfold ClientInv at h ⊢; intro pr hp hl; simp [liveWaiting] at hp hl ⊢; grind [liveWaiting])
  | tick dt => unfold ClientInv at h ⊢; intro pr hp hl; simp [step, liveWaiting] at hp hl ⊢; grind [liveWaiting]
  | allowNew m => simp only [step]; split <;> first | exact h | (unfold ClientInv at h ⊢; intro pr hp hl; simp [liveWaiting] at hp hl ⊢; grind [liveWaiting])
  | closeWindow => unfold ClientInv at h ⊢; intro pr hp hl; simp [step, liveWaiting] at hp hl ⊢; grind [liveWaiting]
  | sweep => unfold ClientInv at h ⊢; intro pr hp hl; simp [step, sweep, liveWaiting] at hp hl ⊢; grind [liveWaiting]
  | relay => exact h
  | acme => exact h

/-- **E1.** On every trace from a fresh device, every request that can
    still be answered belongs to a client that still exists: the client cap
    never evicts a client out from under a live request. -/
theorem E1_no_eviction_under_a_live_request (P : Params) (acts : List Act) :
    ClientInv (run P init acts) :=
  run_gen P (fun s a h => clientInv_step P s a h) acts init (by simp [ClientInv, Dev.init])

/-- **E2.** Hence an owner-client approval of a live request always creates
    the grant — the "client evicted mid-consent" denial is unreachable. -/
theorem E2_live_approval_creates_the_grant (P : Params) (s : State) (h : ClientInv s) (corr : Nat)
    (pr : PendingRow) (hf : s.pending.find? (·.corr == corr) = some pr)
    (hl : liveWaiting s pr = true) :
    (step P s (.answer corr true .ownerClient)).2 = .answered true := by
  obtain ⟨hm, -⟩ := find?_corr hf
  obtain ⟨c, hc, hcid⟩ := h pr hm hl
  have hfc : ∃ c', findClient s pr.client = some c' := by
    unfold findClient
    cases hx : s.clients.find? (·.id == pr.client) with
    | none =>
      rw [List.find?_eq_none] at hx
      exact absurd (by simp [hcid]) (hx c hc)
    | some c' => exact ⟨c', rfl⟩
  obtain ⟨c', hc'⟩ := hfc
  simp only [liveWaiting, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hl
  simp [step, answer, admitsR, hf, hc', hl.1, Nat.not_le.mpr hl.2]

/-! ## §8.5 — refresh needs its client; the sweep -/

/-- **R1.** A refresh without `client_id` is `invalid_request` and changes
    nothing (not even reuse detection runs). -/
theorem R1_refresh_needs_client_id (P : Params) (s : State) (p : Party) (rt : Option Nat) (e : Bool) :
    step P s (.http p (.tokenRefresh rt none e)) = (s, .tokenError "invalid_request") := by
  cases rt <;> rfl

/-- **S1.** After the sweep every grant left has a live refresh token or a
    live unused code; a grant with neither is gone with all its tokens and
    codes. The sweep creates nothing. -/
theorem S1_sweep (P : Params) (s : State) :
    (∀ g ∈ (step P s .sweep).1.grants, g ∈ s.grants ∧ liveGrant s g = true) ∧
    (∀ g ∈ s.grants, liveGrant s g = false →
      g ∉ (step P s .sweep).1.grants ∧ (∀ t ∈ (step P s .sweep).1.tokens, t.grant ≠ g.id) ∧
      (∀ c ∈ (step P s .sweep).1.codes, c.grant ≠ g.id)) := by
  refine ⟨fun g hg => by simpa [step, sweep] using hg, fun g hg hd => ⟨?_, ?_, ?_⟩⟩
  · simp [step, sweep, hd]
  · intro t ht heq
    simp [step, sweep] at ht
    exact ht.2 g hg hd heq.symm
  · intro c hc heq
    simp [step, sweep] at hc
    exact hc.2 g hg hd heq.symm

/-! ## Post-decision grace on the status poll -/

/-- **G1.** The status poll — inside the grace or not — changes nothing but
    who has seen the code: no grant, code, token, pending request, client or
    secret is created, extended or re-enabled. So the grace opens no new
    grant / code / token path; the code keeps its own 60 s TTL from minting. -/
theorem G1_status_changes_only_knowledge (P : Params) (s : State) (p : Party) (r : Nat)
    (c : Option Nat) :
    (step P s (.http p (.status r c))).1.grants = s.grants ∧
    (step P s (.http p (.status r c))).1.codes = s.codes ∧
    (step P s (.http p (.status r c))).1.tokens = s.tokens ∧
    (step P s (.http p (.status r c))).1.pending = s.pending ∧
    (step P s (.http p (.status r c))).1.clients = s.clients ∧
    (step P s (.http p (.status r c))).1.owners = s.owners ∧
    (step P s (.http p (.status r c))).1.now = s.now := by
  simp only [step, stepHttp, status]
  repeat' split
  all_goals simp

/-- **G2.** A decided request stays readable to its own page (request id AND
    cookie — K1 still applies first) for `DECIDED_GRACE` after the decision,
    even past the 5 minutes: an approval at 299 s reaches the page. -/
theorem G2_decision_readable_in_grace (P : Params) (s : State) (p : Party) (pr : PendingRow)
    (code d : Nat) (hf : s.pending.find? (·.id == pr.id) = some pr)
    (ha : pr.status = .approved code) (hd : pr.decidedAt = some d) (hg : s.now < d + DECIDED_GRACE) :
    (step P s (.http p (.status pr.id (some pr.cookie)))).2 = .stApproved code := by
  simp [step, stepHttp, status, hf, readable, ha, hd, hg]

/-- **G3.** The grace ends: a decided request past both `created + 300` and
    `decided + 60` reads `expired`, like an undecided one past `created + 300`
    (C2). -/
theorem G3_grace_ends (P : Params) (s : State) (p : Party) (pr : PendingRow) (d : Nat) (c : Option Nat)
    (hf : s.pending.find? (·.id == pr.id) = some pr) (he : pr.expires ≤ s.now)
    (hd : pr.decidedAt = some d) (hg : d + DECIDED_GRACE ≤ s.now) :
    step P s (.http p (.status pr.id c)) = (s, .stExpired) := by
  have h1 : ¬ s.now < pr.expires := by omega
  have h2 : ¬ s.now < d + DECIDED_GRACE := by omega
  simp only [step, stepHttp, status, hf, readable, hd]
  split <;> simp_all

end RemoteMcp.Dev
