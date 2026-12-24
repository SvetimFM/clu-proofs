/-
  DeviceAS.lean (proofs) — the v2 headline theorems V1–V9 over the device
  AS + consent channel + adversary of `RemoteMcp/DeviceAS.lean`.

  Store-level theorems (V1, V3–V9 and the consent facts) hold over EVERY
  trace — the adversary may present any value at any step. The theorems
  about WHO can use a token (V1 for a caller, V2's token clause) take H1
  (`Unguessable` / `TraceUnguessable`) as an explicit hypothesis.
-/
import RemoteMcp.Proofs.Store
import RemoteMcp.Proofs.Agent

namespace RemoteMcp.Dev

open RemoteMcp

/-! ## The token authority -/

theorem authority_none (P : Params) (s : State) : authority P s none = .error .missing := rfl

theorem authority_ok {P : Params} {s : State} {b : Option Nat} {G : Grant}
    (h : authority P s b = .ok G) :
    ∃ t g c, b = some t.tok ∧ authorityRow s b = some (t, g) ∧ t ∈ s.tokens ∧ t.kind = .access ∧
      ¬ t.expires ≤ s.now ∧ t.retired = false ∧ g ∈ s.grants ∧ g.id = t.grant ∧
      findClient s g.client = some c ∧
      G = { clientName := c.name, grantId := P.grantUuid g.id, scopes := g.scopes,
            acl := aclOf s g } := by
  unfold authority at h
  split at h
  · cases h
  · rename_i x
    split at h
    · cases h
    · rename_i t hf
      have hm := List.mem_of_find?_eq_some hf
      have hp := List.find?_some hf
      simp only [Bool.and_eq_true, beq_iff_eq] at hp
      split at h
      · cases h
      · rename_i hexp
        split at h
        · cases h
        · rename_i hret
          split at h
          · cases h
          · rename_i g hg
            split at h
            · cases h
            · rename_i c hc
              cases h
              obtain ⟨hgm, hgid⟩ := findGrant_mem hg
              refine ⟨t, g, c, by rw [hp.1], ?_, hm, hp.2, hexp, by simpa using hret, hgm, hgid, hc, rfl⟩
              simp [authorityRow, hf, hexp, hret, hg]

/-- `authorityRow` names a live access-token row and its grant. -/
theorem authorityRow_spec {s : State} {b : Option Nat} {t : TokRow} {g : GrantRow}
    (h : authorityRow s b = some (t, g)) :
    b = some t.tok ∧ t ∈ s.tokens ∧ t.kind = .access ∧ g ∈ s.grants ∧ g.id = t.grant := by
  unfold authorityRow at h
  split at h
  · cases h
  · split at h
    · cases h
    · rename_i t' hf
      have hm := List.mem_of_find?_eq_some hf
      have hp := List.find?_some hf
      simp only [Bool.and_eq_true, beq_iff_eq] at hp
      split at h
      · cases h
      · split at h
        · cases h
        · rename_i g' hg
          cases h
          obtain ⟨hgm, hgid⟩ := findGrant_mem hg
          exact ⟨by rw [hp.1], hm, hp.2, hgm, hgid⟩

/-! ## Provenance of the answer log -/

theorem answers_provenance (P : Params) (s : State) (acts : List Act) :
    ∀ e ∈ (run P s acts).answers, e ∈ s.answers ∨
      ∃ x ∈ exec P s acts, x.2.1 = .answer e.corr e.approve e.by_ ∧ x.1.now = e.time ∧
        admitsR e.by_ = true := by
  induction acts generalizing s with
  | nil => intro e he; exact Or.inl he
  | cons a as ih =>
    intro e he
    rcases ih _ e he with h | ⟨x, hx, hrest⟩
    · rcases step_answers_new P s a e h with h | ⟨ha, ht, hadm⟩
      · exact Or.inl h
      · exact Or.inr ⟨(s, a, (step P s a).2), by simp [exec], ha, ht.symm, hadm⟩
    · exact Or.inr ⟨x, by simp [exec, hx], hrest⟩

/-! ## V1 — every accepted token traces back to an owner-client approval -/

/-- **V1 (token soundness).** On ANY trace from a fresh device, a bearer the
    `/mcp` token authority accepts is an access token THIS device's store
    issued, unexpired and unretired right now, for a live grant, whose client
    and scopes are exactly those of a pending authorization request that an
    OWNER CLIENT approved — an `answer … true ownerClient` step of the trace,
    taken while that request was still inside its 5-minute window. The grant
    the surface sees has that grant's UUID and scopes (and its permissions as
    they stand now: V6). No signing key, no server, no relay appears. -/
theorem V1_live (P : Params) (acts : List Act) (b : Option Nat) (G : Grant)
    (h : authority P (run P init acts) b = .ok G) :
    ∃ t g, t ∈ (run P init acts).tokens ∧ b = some t.tok ∧ t.kind = .access ∧
      (run P init acts).now < t.expires ∧ t.retired = false ∧
      g ∈ (run P init acts).grants ∧ g.id = t.grant ∧
      G.grantId = P.grantUuid g.id ∧ G.scopes = g.scopes ∧ G.acl = aclOf (run P init acts) g ∧
      ∃ pr ∈ (run P init acts).pending, pr.id = g.req ∧ pr.client = g.client ∧
        pr.scopes = g.scopes ∧
        ∃ x ∈ exec P init acts, x.2.1 = .answer pr.corr true .ownerClient ∧ x.1.now < pr.expires := by
  obtain ⟨t, g, c, hb, _, ht, hk, he, hr, hg, hgid, _, rfl⟩ := authority_ok h
  have hS := SInv.run P acts SInv.initial
  obtain ⟨pr, hpr, p1, p2, p3, _, tm, htm, hans⟩ := hS.grants g hg
  refine ⟨t, g, ht, hb, hk, by omega, hr, hg, hgid, rfl, rfl, rfl, pr, hpr, p1, p2, p3, ?_⟩
  rcases answers_provenance P init acts _ hans with h0 | ⟨x, hx, ha, hnow, _⟩
  · simp [Dev.init] at h0
  · exact ⟨x, hx, ha, by rw [hnow]; exact htm⟩

/-- V1 without the liveness half — the form older text cites; a corollary of
    `V1_live`. -/
theorem V1_token_soundness (P : Params) (acts : List Act) (b : Option Nat) (G : Grant)
    (h : authority P (run P init acts) b = .ok G) :
    ∃ t g, t ∈ (run P init acts).tokens ∧ b = some t.tok ∧ t.kind = .access ∧
      g ∈ (run P init acts).grants ∧ g.id = t.grant ∧
      G.grantId = P.grantUuid g.id ∧ G.scopes = g.scopes ∧
      ∃ pr ∈ (run P init acts).pending, pr.id = g.req ∧ pr.client = g.client ∧
        pr.scopes = g.scopes ∧
        ∃ x ∈ exec P init acts, x.2.1 = .answer pr.corr true .ownerClient ∧ x.1.now < pr.expires := by
  obtain ⟨t, g, h1, h2, h3, _, _, h4, h5, h6, h7, _, h8⟩ := V1_live P acts b G h
  exact ⟨t, g, h1, h2, h3, h4, h5, h6, h7, h8⟩

/-- **V1 (the caller).** Under H1, whoever gets a `/mcp` request accepted —
    in particular the adversary — is riding a grant that came from an
    authorization request THAT SAME PARTY made, and that an owner client
    approved. So neither cluterm.com nor a relay ever uses a grant an honest
    chatbot obtained; the most it can use is a grant for its own request,
    which the owner had to approve on a prompt that showed the request's
    self-declared client name, its redirect host and its scopes. -/
theorem V1_caller_owns_the_grant (P : Params) (acts : List Act) (p : Party) (q : Req) (G : Grant)
    (hU : TraceUnguessable P init acts) (hU' : Unguessable (run P init acts) (.http p (.mcp q)))
    (h : authority P (run P init acts) q.auth = .ok G) :
    ∃ g ∈ (run P init acts).grants, G.grantId = P.grantUuid g.id ∧ G.scopes = g.scopes ∧
      g.requester = p ∧ Approved (run P init acts) g := by
  have hS := SInv.run P acts SInv.initial
  have hK := KInv.run P acts SInv.initial KInv.initial hU
  obtain ⟨t, g, c, hb, _, ht, _, _, _, hg, hgid, _, rfl⟩ := authority_ok h
  refine ⟨g, hg, rfl, rfl, ?_, hS.grants g hg⟩
  have ho := hK.toks t ht g hg hgid
  have hk : (p, t.tok) ∈ (run P init acts).knows := by
    simp only [Unguessable, presented, hb] at hU'
    exact hU' t.tok (by simp) ⟨_, ho⟩
  exact (hK.fn _ _ _ (hK.knows _ _ hk) ho).symm

theorem V1_adversary (P : Params) (acts : List Act) (q : Req) (G : Grant)
    (hU : TraceUnguessable P init acts) (hU' : Unguessable (run P init acts) (.http .adv (.mcp q)))
    (h : authority P (run P init acts) q.auth = .ok G) :
    ∃ g ∈ (run P init acts).grants, G.grantId = P.grantUuid g.id ∧ g.requester = .adv ∧
      Approved (run P init acts) g := by
  obtain ⟨g, hg, h1, _, h3, h4⟩ := V1_caller_owns_the_grant P acts .adv q G hU hU' h
  exact ⟨g, hg, h1, h3, h4⟩

/-! ## V2 — the adversary creates no grant, no code, and no token of anyone else's -/

/-- **V2a.** No adversary action — any HTTP request as `adv`, any consent
    answer it can produce, relay routing/refusal/observation, the ACME TXT
    write — creates a grant or an authorization code. (Codes may be burned,
    never born.) -/
theorem V2_no_adversary_grant_or_code (P : Params) (s : State) (a : Act) (ha : AdvAct a) :
    (∀ g ∈ (step P s a).1.grants, g ∈ s.grants) ∧
    (∀ c ∈ (step P s a).1.codes, ∃ c0 ∈ s.codes, c0.code = c.code ∧ c0.grant = c.grant) := by
  cases a with
  | http p hh =>
    cases hh <;>
      simp only [step, stepHttp, register, authorize, status, tokenCode, tokenRefresh, revoke, mcp,
        issue] <;>
      repeat' split
    all_goals (constructor <;> intro x hx <;> (try simp at hx) <;> grind)
  | answer id ap r =>
    have hr : admitsR r = false := by cases r <;> simp_all [AdvAct, admitsR]
    simp only [step, answer, hr, Bool.not_false, ite_true]
    exact ⟨fun g h => h, fun c h => ⟨c, h, rfl, rfl⟩⟩
  | ownerRevoke g => exact absurd ha (by simp [AdvAct])
  | ownerSetAcl g acl => exact absurd ha (by simp [AdvAct])
  | tick dt => exact absurd ha (by simp [AdvAct])
  | relay => exact ⟨fun g h => h, fun c h => ⟨c, h, rfl, rfl⟩⟩
  | acme => exact ⟨fun g h => h, fun c h => ⟨c, h, rfl, rfl⟩⟩
  | allowNew m => exact absurd ha (by simp [AdvAct])
  | closeWindow => exact absurd ha (by simp [AdvAct])
  | sweep => exact absurd ha (by simp [AdvAct])

/-- **V2b.** The §5 PRIVILEGED capabilities of the relays and cluterm.com —
    answering a consent prompt (as the server, a relay, or a peer device),
    routing / refusing / observing, writing the ACME TXT record — leave the
    device's AS state exactly as it was. (The fourth, the entitlement answer,
    is V9.) -/
theorem V2_privileged_capabilities_inert (P : Params) (s : State) (a : Act) (ha : PrivAct a) :
    (step P s a).1 = s := by
  cases a with
  | answer id ap r =>
    have hr : admitsR r = false := by cases r <;> simp_all [PrivAct, admitsR]
    simp [step, answer, hr]
  | relay => rfl
  | acme => rfl
  | _ => simp [PrivAct] at ha

/-- **V2c.** Under H1, a token minted by an HTTP step belongs to a grant the
    REQUESTING party itself asked for. With `p = adv`: the adversary's
    requests mint tokens only for grants from the adversary's own
    authorization requests (each of which an owner client approved — V1). No
    other step mints a token at all. -/
theorem V2_adversary_tokens_are_its_own (P : Params) (s : State) (p : Party) (h : Http)
    (hK : KInv s) (hU : Unguessable s (.http p h)) :
    ∀ t ∈ (step P s (.http p h)).1.tokens,
      (∃ t0 ∈ s.tokens, t0.tok = t.tok ∧ t0.grant = t.grant) ∨
      ∃ g ∈ s.grants, g.id = t.grant ∧ g.requester = p :=
  step_tokens_http P s p h hK hU

theorem V2_only_http_mints (P : Params) (s : State) (a : Act) (ha : ∀ p h, a ≠ .http p h) :
    ∀ t ∈ (step P s a).1.tokens, t ∈ s.tokens :=
  step_tokens_other P s a ha

/-! ## V3 / V5 — authorization codes: single use, reuse revokes, PKCE -/

/-- What a successful code exchange required, and what it did. -/
theorem tokenCode_tokens_spec {P : Params} {s : State} {p : Party} {c : Nat} {v r : String}
    {cl : Nat} {res : Option String} {a b : Nat}
    (h : (step P s (.http p (.tokenCode (some c) (some v) (some r) (some cl) res))).2 = .tokens a b) :
    ∃ row g, s.codes.find? (·.code == c) = some row ∧ row.used = false ∧ ¬ row.expires ≤ s.now ∧
      row.client = cl ∧ row.redirect = r ∧ (res = none ∨ res = some P.resource) ∧
      P.verifierOk v = true ∧ P.s256 v = row.challenge ∧ findGrant s row.grant = some g ∧
      step P s (.http p (.tokenCode (some c) (some v) (some r) (some cl) res)) =
        issue (burn s c) p g := by
  simp only [step, stepHttp, tokenCode] at h ⊢
  split at h
  · cases h
  · rename_i row hf
    refine ⟨row, ?_⟩
    simp only [hf]
    by_cases hu : row.used = true
    · simp [hu] at h
    · simp only [hu] at h ⊢
      by_cases he : row.expires ≤ s.now
      · simp [he] at h
      · by_cases hc : row.client = cl
        · by_cases hr : row.redirect = r
          · by_cases hres : (res.isNone || res == some P.resource) = true
            · by_cases hv : (P.verifierOk v && P.s256 v == row.challenge) = true
              · cases hg : findGrant s row.grant with
                | none => simp [he, hc, hr, hres, hv, hg] at h
                | some g =>
                  refine ⟨g, trivial, by simpa using hu, he, hc, hr, ?_, ?_, ?_, rfl, ?_⟩
                  · cases res <;> simp_all
                  · simp only [Bool.and_eq_true, beq_iff_eq] at hv; exact hv.1
                  · simp only [Bool.and_eq_true, beq_iff_eq] at hv; exact hv.2
                  · simp [he, hc, hr, hres, hv, hg]
              · simp [he, hc, hr, hres, hv] at h
            · simp [he, hc, hr, hres] at h
          · simp [he, hc, hr] at h
        · simp [he, hc] at h

/-- **V3a (reuse revokes).** Presenting an authorization code that was
    already presented once (successfully or not) deletes its grant — with
    every code, token and connector session of it — and answers
    `invalid_grant`. -/
theorem V3_reuse_revokes (P : Params) (s : State) (p : Party) (c : Nat) (v r : String) (cl : Nat)
    (res : Option String) (row : CodeRow) (hf : s.codes.find? (·.code == c) = some row)
    (hu : row.used = true) :
    step P s (.http p (.tokenCode (some c) (some v) (some r) (some cl) res)) =
      (deleteGrant P s row.grant, .tokenError "invalid_grant") ∧
    (∀ g ∈ (deleteGrant P s row.grant).grants, g.id ≠ row.grant) ∧
    (∀ t ∈ (deleteGrant P s row.grant).tokens, t.grant ≠ row.grant) := by
  refine ⟨by simp [step, stepHttp, tokenCode, hf, hu], ?_, ?_⟩ <;> intro x hx <;> simp at hx <;> grind

theorem tokenCode_blocked {P : Params} {s : State} {c : Nat} (h : UsedOrGone c s) (p : Party)
    (v r : Option String) (cl : Option Nat) (res : Option String) :
    isTokens (step P s (.http p (.tokenCode (some c) v r cl res))).2 = false := by
  cases v <;> cases r <;> cases cl <;> simp only [step, stepHttp, tokenCode, isTokens]
  cases hf : s.codes.find? (·.code == c) with
  | none => simp
  | some row =>
    have hm := List.mem_of_find?_eq_some hf
    have hcode : row.code = c := by simpa using List.find?_some hf
    simp [h.2 row hm hcode]

/-- **V3b (single use).** Once a code has been exchanged for tokens, no
    later presentation of it — by anyone, with any verifier, client,
    redirect or resource, after any sequence of steps — yields tokens again. -/
theorem V3_code_single_use (P : Params) (s : State) (hS : SInv s) (p : Party) (c : Nat)
    (v r : String) (cl : Nat) (res : Option String)
    (h : isTokens (step P s (.http p (.tokenCode (some c) (some v) (some r) (some cl) res))).2 = true)
    (acts : List Act) :
    ∀ x ∈ exec P (step P s (.http p (.tokenCode (some c) (some v) (some r) (some cl) res))).1 acts,
      ∀ p' v' r' cl' res', x.2.1 = .http p' (.tokenCode (some c) v' r' cl' res') →
        isTokens x.2.2 = false := by
  have hspec : ∃ a b, (step P s (.http p (.tokenCode (some c) (some v) (some r) (some cl) res))).2 =
      .tokens a b := by
    revert h
    cases (step P s (.http p (.tokenCode (some c) (some v) (some r) (some cl) res))).2 <;>
      simp [isTokens]
  obtain ⟨a, b, hab⟩ := hspec
  obtain ⟨row, g, hf, -, -, -, -, -, -, -, -, heq⟩ := tokenCode_tokens_spec hab
  have hm := List.mem_of_find?_eq_some hf
  have hcode : row.code = c := by simpa using List.find?_some hf
  have hU0 : UsedOrGone c
      (step P s (.http p (.tokenCode (some c) (some v) (some r) (some cl) res))).1 := by
    rw [heq]
    refine ⟨?_, ?_⟩
    · have := (hS.fresh.codes row hm).1
      simp [issue]; omega
    · intro r' hr' hc'
      simp [issue] at hr'
      obtain ⟨r0, _, hr0⟩ := hr'
      subst hr0; split <;> simp_all
  intro x hx p' v' r' cl' res' hact
  have hUx := exec_gen P (fun s a h => usedOrGone_step P s a c h) acts _ hU0 x hx
  obtain ⟨s', a', o'⟩ := x
  simp only at hact hUx ⊢
  subst hact
  have ho : o' = (step P s' (.http p' (.tokenCode (some c) v' r' cl' res'))).2 := by
    exact exec_outcome P _ acts (s', _, o') hx
  rw [ho]
  exact tokenCode_blocked hUx p' v' r' cl' res'

/-- **V5 (PKCE and binding).** A code exchange yields tokens only if: the
    code is live and unused, presented by the client it was issued to, with
    the redirect URI it was issued for, for this device's resource (or none),
    and with a verifier whose S256 IS the code's challenge — and (by the code
    invariant) that client, redirect and challenge are exactly the ones of
    the authorization request the owner approved. -/
theorem V5_pkce_binding (P : Params) (s : State) (hS : SInv s) (p : Party) (c : Nat) (v r : String)
    (cl : Nat) (res : Option String) (a b : Nat)
    (h : (step P s (.http p (.tokenCode (some c) (some v) (some r) (some cl) res))).2 = .tokens a b) :
    ∃ row ∈ s.codes, row.code = c ∧ row.used = false ∧ s.now < row.expires ∧ row.client = cl ∧
      row.redirect = r ∧ (res = none ∨ res = some P.resource) ∧ P.verifierOk v = true ∧
      P.s256 v = row.challenge ∧
      ∃ g ∈ s.grants, g.id = row.grant ∧ ∃ pr ∈ s.pending, pr.id = g.req ∧ pr.client = cl ∧
        pr.redirect = r ∧ pr.challenge = P.s256 v := by
  obtain ⟨row, g, hf, hu, he, hc, hr, hres, hvo, hv, _, _⟩ := tokenCode_tokens_spec h
  have hm := List.mem_of_find?_eq_some hf
  have hcode : row.code = c := by simpa using List.find?_some hf
  obtain ⟨g', hg', hgid, pr, hpr, q1, q2, q3, q4⟩ := hS.codes row hm
  exact ⟨row, hm, hcode, hu, by omega, hc, hr, hres, hvo, hv, g', hg', hgid, pr, hpr, q1,
    by rw [q2, hc], by rw [q3, hr], by rw [q4, hv]⟩

/-! ## V4 — refresh rotation; a retired refresh token revokes -/

theorem tokenRefresh_tokens_spec {P : Params} {s : State} {p : Party} {t : Nat} {cl : Option Nat}
    {e : Bool} {a b : Nat}
    (h : (step P s (.http p (.tokenRefresh (some t) cl e))).2 = .tokens a b) :
    ∃ row g, s.tokens.find? (fun r => r.tok == t && r.kind == .refresh) = some row ∧
      row.retired = false ∧ ¬ row.expires ≤ s.now ∧ findGrant s row.grant = some g ∧
      cl = some g.client ∧ e = true ∧
      step P s (.http p (.tokenRefresh (some t) cl e)) = issue (retire s t) p g := by
  cases cl with
  | none => simp [step, stepHttp, tokenRefresh] at h
  | some c =>
  simp only [step, stepHttp, tokenRefresh] at h ⊢
  split at h
  · cases h
  · rename_i row hf
    refine ⟨row, ?_⟩
    simp only [hf]
    by_cases hr : row.retired = true
    · simp [hr] at h
    · simp only [hr] at h ⊢
      by_cases hx : row.expires ≤ s.now
      · simp [hx] at h
      · cases hg : findGrant s row.grant with
        | none => simp [hx, hg] at h
        | some g =>
          by_cases hc : c = g.client
          · cases e
            · simp [hx, hg, hc] at h
            · exact ⟨g, trivial, by simpa using hr, hx, rfl, by rw [hc], rfl, by simp [hx, hg, hc]⟩
          · simp [hx, hg, hc] at h

/-- **V4a (rotation).** A successful refresh retires the presented refresh
    token and returns a NEW refresh token (distinct from it) that is live in
    the store, bound to the same grant. -/
theorem V4_rotation (P : Params) (s : State) (hS : SInv s) (p : Party) (t : Nat) (cl : Option Nat)
    (e : Bool) (a b : Nat)
    (h : (step P s (.http p (.tokenRefresh (some t) cl e))).2 = .tokens a b) :
    (∀ r ∈ (step P s (.http p (.tokenRefresh (some t) cl e))).1.tokens,
        r.tok = t → r.kind = .refresh → r.retired = true) ∧
      b ≠ t ∧
      ∃ g : GrantRow, (⟨b, .refresh, g.id, s.now + REFRESH_TTL, false⟩ : TokRow) ∈
        (step P s (.http p (.tokenRefresh (some t) cl e))).1.tokens := by
  obtain ⟨row, g, hf, -, -, hg, -, -, heq⟩ := tokenRefresh_tokens_spec h
  have hm := List.mem_of_find?_eq_some hf
  have ht : row.tok = t := by
    have := List.find?_some hf; simp only [Bool.and_eq_true, beq_iff_eq] at this; exact this.1
  have hlt := (hS.fresh.tokens row hm).1
  rw [heq] at h ⊢
  simp only [issue, retire_next, retire_now, retire_tokens, Outcome.tokens.injEq] at h ⊢
  obtain ⟨-, rfl⟩ := h
  refine ⟨?_, by omega, g, by simp⟩
  intro r hr h1 h2
  simp only [List.mem_append, List.mem_map, List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with ⟨r0, _, hr0⟩ | hr | hr
  · subst hr0; split <;> simp_all
  · subst hr; simp at h2
  · subst hr; simp at h1; omega

/-- **V4b (reuse revokes).** Presenting a retired refresh token deletes the
    whole grant — the live successor token included. -/
theorem V4_reuse_revokes (P : Params) (s : State) (p : Party) (t : Nat) (cl : Nat) (e : Bool)
    (row : TokRow) (hf : s.tokens.find? (fun r => r.tok == t && r.kind == .refresh) = some row)
    (hr : row.retired = true) :
    step P s (.http p (.tokenRefresh (some t) (some cl) e)) =
      (deleteGrant P s row.grant, .tokenError "invalid_grant") ∧
    (∀ g ∈ (deleteGrant P s row.grant).grants, g.id ≠ row.grant) ∧
    (∀ x ∈ (deleteGrant P s row.grant).tokens, x.grant ≠ row.grant) := by
  refine ⟨by simp [step, stepHttp, tokenRefresh, hf, hr], ?_, ?_⟩ <;> intro x hx <;> simp at hx <;>
    grind

theorem tokenRefresh_blocked {P : Params} {s : State} {t : Nat} (h : RetiredOrGone t s) (p : Party)
    (cl : Option Nat) (e : Bool) :
    isTokens (step P s (.http p (.tokenRefresh (some t) cl e))).2 = false := by
  cases cl with
  | none => simp [step, stepHttp, tokenRefresh, isTokens]
  | some c =>
  simp only [step, stepHttp, tokenRefresh]
  split
  · rfl
  · rename_i row hf
    have hm := List.mem_of_find?_eq_some hf
    have hp := List.find?_some hf
    simp only [Bool.and_eq_true, beq_iff_eq] at hp
    simp [h.2 row hm hp.1 hp.2, isTokens]

/-- **V4c (single use).** Once a refresh token has been rotated, no later
    presentation of it yields tokens. -/
theorem V4_refresh_single_use (P : Params) (s : State) (hS : SInv s) (p : Party) (t : Nat)
    (cl : Option Nat) (e : Bool)
    (h : isTokens (step P s (.http p (.tokenRefresh (some t) cl e))).2 = true) (acts : List Act) :
    ∀ x ∈ exec P (step P s (.http p (.tokenRefresh (some t) cl e))).1 acts,
      ∀ p' cl' e', x.2.1 = .http p' (.tokenRefresh (some t) cl' e') → isTokens x.2.2 = false := by
  have hspec : ∃ a b, (step P s (.http p (.tokenRefresh (some t) cl e))).2 = .tokens a b := by
    revert h
    cases (step P s (.http p (.tokenRefresh (some t) cl e))).2 <;> simp [isTokens]
  obtain ⟨a, b, hab⟩ := hspec
  obtain ⟨hret, -, -⟩ := V4_rotation P s hS p t cl e a b hab
  obtain ⟨row, g, hf, -, -, -, -, -, heq⟩ := tokenRefresh_tokens_spec hab
  have hm := List.mem_of_find?_eq_some hf
  have ht : row.tok = t := by
    have := List.find?_some hf; simp only [Bool.and_eq_true, beq_iff_eq] at this; exact this.1
  have hR : RetiredOrGone t (step P s (.http p (.tokenRefresh (some t) cl e))).1 := by
    refine ⟨?_, hret⟩
    have := (hS.fresh.tokens row hm).1
    rw [heq]; simp [issue]; omega
  intro x hx p' cl' e' hact
  have hRx := exec_gen P (fun s a h => retiredOrGone_step P s a t h) acts _ hR x hx
  obtain ⟨s', a', o'⟩ := x
  simp only at hact hRx ⊢
  subst hact
  have ho := exec_outcome P _ acts _ hx
  simp only at ho
  rw [ho]
  exact tokenRefresh_blocked hRx p' cl' e'

/-! ## V6 — a grant does what its permissions say, and only the owner edits them -/

/-- **V6 (permission confinement).** A `/mcp` request served on the device (a
    tool ran, or the tool list came back) was authorized by the store as grant
    `G`; a tool call ran `memory` with a SAFE action `G`'s CURRENT permissions
    allow (`save` = write; `search`, `list`, `get` = read), or `ask_clu` with
    the ask permission; and `tools/list` returned exactly the tools of those
    permissions. -/
theorem V6_acl_confinement (P : Params) (s : State) (q : Req) (st' : SurfaceState) (r : Resp)
    (h : handle (authority P s) { sessions := s.sessions, next := s.nextSid } q = (st', r))
    (hr : r.served = true) :
    ∃ G, authority P s q.auth = .ok G ∧
      (∀ a, r = .servedMemory a → a ∈ MEMORY_SAFE ∧ G.acl.permitsMemory a = true) ∧
      (∀ x, r = .servedAsk x → G.acl.ask = true) ∧
      (∀ ts, r = .listed ts → ts = toolsFor G) := by
  obtain ⟨G, hG, h1, h2, h3⟩ := T3_surface_confinement h hr
  exact ⟨G, hG, fun a ha => ⟨(h1 a ha).1, (h1 a ha).2.1⟩, fun x hx => (h2 x hx).1,
    fun ts hts => (h3 ts hts).1⟩

/-- **V6.** What a grant's permissions leave out is neither listed nor
    callable: `memory` without a memory bit, `ask_clu` without the ask bit;
    and with one memory bit, the other half of `memory` is refused. -/
theorem V6_unpermitted_tool_unreachable (G : Grant) (ma : Option String) (args : ConnectorArgs) :
    (G.acl.memRead = false → G.acl.memWrite = false →
      Tool.memory ∉ toolsFor G ∧ callTool G "memory" ma args = .unknownTool) ∧
    (G.acl.ask = false →
      Tool.askClu ∉ toolsFor G ∧ callTool G "ask_clu" ma args = .unknownTool) ∧
    (∀ a, G.acl.permitsMemory a = false → callTool G "memory" (some a) args ≠ .servedMemory a) := by
  refine ⟨fun h1 h2 => ?_, fun h => ?_, fun a h hc => ?_⟩
  · have hn : Tool.memory ∉ toolsFor G := by
      intro hm; rcases (toolsFor_spec G).1.mp hm with h | h <;> simp_all
    refine ⟨hn, ?_⟩
    simp [callTool, hn]
  · have hn : Tool.askClu ∉ toolsFor G := by
      intro hm; rw [((toolsFor_spec G).2.mp hm).1] at h; cases h
    refine ⟨hn, ?_⟩
    simp [callTool, hn]
  · rw [((callTool_cases G "memory" (some a) args).1 a hc).2.2.2] at h; cases h

/-- **V6a (scope confinement, unedited grants).** For a grant whose permissions
    the owner has not edited, the permissions ARE the scopes the owner
    consented to: `memory` ran only under `mcp:memory`, `ask_clu` only under
    `mcp:ask`. -/
theorem V6_scope_confinement (P : Params) (s : State) (q : Req) (st' : SurfaceState) (r : Resp)
    (h : handle (authority P s) { sessions := s.sessions, next := s.nextSid } q = (st', r))
    (hr : r.served = true) :
    ∃ G, authority P s q.auth = .ok G ∧ (G.Unedited →
      (∀ a, r = .servedMemory a → a ∈ MEMORY_SAFE ∧ G.hasScope SCOPE_MEMORY = true) ∧
      (∀ x, r = .servedAsk x → G.hasScope SCOPE_ASK = true) ∧
      (∀ ts, r = .listed ts → ts = toolsFor G)) := by
  obtain ⟨G, hG, h1, h2, h3⟩ := V6_acl_confinement P s q st' r h hr
  refine ⟨G, hG, fun hu => ⟨fun a ha => ⟨(h1 a ha).1, ?_⟩, fun x hx => ?_, h3⟩⟩
  · rw [← (unedited_acl hu).2.2.2 a]; exact (h1 a ha).2
  · rw [← (unedited_acl hu).2.2.1]; exact h2 x hx

/-- **V6b (unedited grants).** A tool whose scope the grant lacks is neither
    listed nor callable, as long as the owner has not edited the grant. -/
theorem V6_unscoped_tool_unreachable (G : Grant) (hu : G.Unedited) (ma : Option String)
    (args : ConnectorArgs) :
    (G.hasScope SCOPE_MEMORY = false →
      Tool.memory ∉ toolsFor G ∧ callTool G "memory" ma args = .unknownTool) ∧
    (G.hasScope SCOPE_ASK = false →
      Tool.askClu ∉ toolsFor G ∧ callTool G "ask_clu" ma args = .unknownTool) := by
  obtain ⟨e1, e2, e3, _⟩ := unedited_acl hu
  obtain ⟨h1, h2, _⟩ := V6_unpermitted_tool_unreachable G ma args
  exact ⟨fun h => h1 (by rw [e1, h]) (by rw [e2, h]), fun h => h2 (by rw [e3, h])⟩

/-- No other step touches the edits. -/
theorem step_edits (P : Params) (s : State) (a : Act) (h : ∀ g acl, a ≠ .ownerSetAcl g acl) :
    (step P s a).1.edits = s.edits := by
  cases a with
  | http p hh =>
    cases hh <;>
      simp only [step, stepHttp, register, authorize, status, tokenCode, tokenRefresh, revoke, mcp,
        issue, burn, retire, deleteGrant] <;>
      repeat' split
    all_goals first | rfl | simp
  | answer id ap r => simp only [step, answer]; repeat' split
                      all_goals rfl
  | ownerRevoke g => simp only [step]; split <;> rfl
  | ownerSetAcl g acl => exact absurd rfl (h g acl)
  | allowNew m => simp only [step]; split <;> rfl
  | closeWindow => simp only [step]
  | _ => rfl

/-- Every permission edit on record was made by an `ownerSetAcl` step, and
    none carries the chat tier. -/
theorem edits_provenance (P : Params) (s : State) (acts : List Act) :
    ∀ e ∈ (run P s acts).edits, e ∈ s.edits ∨ (Act.ownerSetAcl e.1 e.2 ∈ acts ∧ e.2.chat = false) := by
  induction acts generalizing s with
  | nil => intro e he; exact Or.inl he
  | cons a as ih =>
    intro e he
    rcases ih _ e he with h | ⟨h, hc⟩
    · by_cases ha : ∃ g acl, a = .ownerSetAcl g acl
      · obtain ⟨g, acl, rfl⟩ := ha
        simp only [step] at h
        split at h
        · exact Or.inl h
        · rename_i hc
          split at h
          · simp only [List.mem_cons] at h
            rcases h with rfl | h
            · exact Or.inr ⟨by simp, by simpa using hc⟩
            · exact Or.inl h
          · exact Or.inl h
      · left; rw [← step_edits P s a (fun g acl hh => ha ⟨g, acl, hh⟩)]; exact h
    · exact Or.inr ⟨List.mem_cons_of_mem _ h, hc⟩

/-- **V6 (only the owner changes what a grant may do).** No adversary step —
    no request, no consent answer it can produce, no relay action — changes the
    permissions of any grant. -/
theorem V6_only_the_owner_edits (P : Params) (s : State) (a : Act) (ha : AdvAct a) (g : GrantRow) :
    aclOf (step P s a).1 g = aclOf s g := by
  have h : (step P s a).1.edits = s.edits :=
    step_edits P s a (fun g acl hh => by subst hh; exact ha)
  simp [aclOf, h]

/-- **V6 (end to end).** On any trace from a fresh device in which the owner
    edited no permissions of the grant a bearer is accepted as, that grant's
    permissions are exactly the scopes the owner consented to; and whatever was
    edited, no grant ever has the Clu chat tier. -/
theorem V6_edits_come_from_the_owner (P : Params) (acts : List Act) (b : Option Nat) (G : Grant)
    (h : authority P (run P init acts) b = .ok G) :
    G.acl.chat = false ∧
    ∃ g ∈ (run P init acts).grants, G.grantId = P.grantUuid g.id ∧ G.scopes = g.scopes ∧
      (G.Unedited ∨ Act.ownerSetAcl g.id G.acl ∈ acts) := by
  obtain ⟨t, g, c, -, -, -, -, -, -, hg, -, -, rfl⟩ := authority_ok h
  cases hf : (run P init acts).edits.find? (·.1 == g.id) with
  | none =>
    have ha : aclOf (run P init acts) g = Acl.ofScopes g.scopes := by simp [aclOf, hf]
    exact ⟨by simp [ha, Acl.ofScopes], g, hg, rfl, rfl, Or.inl (by simp [Grant.Unedited, ha])⟩
  | some e =>
    have ha : aclOf (run P init acts) g = e.2 := by simp [aclOf, hf]
    have hid : e.1 = g.id := by simpa using List.find?_some hf
    rcases edits_provenance P init acts e (List.mem_of_find?_eq_some hf) with h0 | ⟨h1, h2⟩
    · simp [Dev.init] at h0
    · exact ⟨by simpa [ha] using h2, g, hg, rfl, rfl, Or.inr (by simpa [ha, hid] using h1)⟩

/-! ## V7 — revocation is immediate -/

theorem gone_authority {P : Params} {s : State} {g : Nat} (h : Gone g s) (b : Option Nat) :
    (∀ t gr, authorityRow s b = some (t, gr) → gr.id ≠ g) ∧
    (∀ G, authority P s b = .ok G → ∃ gr ∈ s.grants, gr.id ≠ g ∧ G.grantId = P.grantUuid gr.id) := by
  constructor
  · intro t gr hr
    exact h.2 gr (authorityRow_spec hr).2.2.2.1
  · intro G hG
    obtain ⟨t, gr, c, -, -, -, -, -, -, hgm, -, -, rfl⟩ := authority_ok hG
    exact ⟨gr, hgm, h.2 gr hgm, rfl⟩

/-- **V7a.** `cluterm connector revoke <grant>` leaves the grant gone. -/
theorem V7_owner_revoke_gone (P : Params) (s : State) (hS : SInv s) (g : Nat)
    (hg : ∃ r ∈ s.grants, r.id = g) : Gone g (step P s (.ownerRevoke g)).1 := by
  obtain ⟨r, hr, rfl⟩ := hg
  have hany : s.grants.any (·.id == r.id) = true := List.any_eq_true.mpr ⟨r, hr, by simp⟩
  simp only [step, hany, ite_true]
  exact ⟨by simpa using hS.fresh.grants r hr, fun x hx => by simp at hx; exact hx.2⟩

/-- **V7a'.** RFC 7009 with any token of a grant leaves that grant gone. -/
theorem V7_rfc7009_gone (P : Params) (s : State) (hS : SInv s) (p : Party) (t : Nat) (row : TokRow)
    (hf : s.tokens.find? (·.tok == t) = some row) :
    Gone row.grant (step P s (.http p (.revoke t))).1 := by
  have hm := List.mem_of_find?_eq_some hf
  simp only [step, stepHttp, revoke, hf]
  exact ⟨by simpa using (hS.fresh.tokens row hm).2, fun x hx => by simp at hx; exact hx.2⟩

/-- **V7b.** From the moment a grant is gone — however it went (owner
    revoke, RFC 7009, code reuse, refresh reuse) — no bearer is accepted as
    that grant, in any later state of any trace: its tokens were deleted with
    it, and no step ever re-creates a grant under a used id. There is no
    expiry window (v1's T11 bound `r + TTL + skew` is now `r`). This is about
    REQUESTS. A tool call that was already running is one step of this model
    but takes time in the program: the device re-reads the grant every two
    seconds while it runs, and once more before it answers, and stops it when
    the grant is gone. That is tested in the Rust, not proved here. -/
theorem V7_revocation_immediate (P : Params) (s : State) (g : Nat) (hG : Gone g s)
    (acts : List Act) (b : Option Nat) :
    (∀ t gr, authorityRow (run P s acts) b = some (t, gr) → gr.id ≠ g) ∧
    (∀ G, authority P (run P s acts) b = .ok G →
      ∃ gr ∈ (run P s acts).grants, gr.id ≠ g ∧ G.grantId = P.grantUuid gr.id) :=
  gone_authority (run_gen P (fun s a h => gone_step P s a g h) acts s hG) b

/-! ## V9 — entitlement can only say no -/

theorem withEnt_true_of_not_entFalse (a : Act) (h : a.entFalse = false) : a.withEnt true = a := by
  cases a with
  | http p hh =>
    cases hh with
    | authorize x e => cases e <;> simp_all [Act.entFalse, Act.withEnt, Http.withEnt]
    | tokenRefresh t cl e => cases e <;> simp_all [Act.entFalse, Act.withEnt, Http.withEnt]
    | _ => rfl
  | _ => rfl

theorem entFalse_withEnt_true (a : Act) : (a.withEnt true).entFalse = false := by
  cases a with
  | http p hh => cases hh <;> rfl
  | _ => rfl

/-- **V9a.** A NO from cluterm.com on one step either changes nothing about
    that step (the step would have been refused or revoked anyway), or turns
    it into a refusal that leaves the device's state untouched and issues
    nothing — no consent page, no prompt, no tokens. It never creates,
    extends or re-enables anything. -/
theorem V9_entitlement_only_refuses (P : Params) (s : State) (a : Act) (hf : a.entFalse = true) :
    step P s a = step P s (a.withEnt true) ∨
    ((step P s a).1 = s ∧ isTokens (step P s a).2 = false ∧ ∀ id, (step P s a).2 ≠ .consentPage id) := by
  cases a with
  | http p hh =>
    cases hh with
    | authorize x e =>
      cases e
      · simp only [Act.withEnt, Http.withEnt, step, stepHttp, authorize]
        repeat' split
        all_goals first
          | (left; rfl)
          | (right; simp_all [isTokens])
      · simp [Act.entFalse] at hf
    | tokenRefresh t cl e =>
      cases e
      · simp only [Act.withEnt, Http.withEnt, step, stepHttp, tokenRefresh]
        repeat' split
        all_goals first
          | (left; rfl)
          | (right; simp_all [isTokens])
      · simp [Act.entFalse] at hf
    | _ => simp [Act.entFalse] at hf
  | _ => simp [Act.entFalse] at hf

/-- The all-YES trace: every step whose outcome the NO did not change is kept
    (with the answer flipped to YES), every step the NO turned into a no-op
    refusal is dropped. -/
def forced (P : Params) : State → List Act → List Act
  | _, [] => []
  | s, a :: as =>
    if step P s a = step P s (a.withEnt true) then a.withEnt true :: forced P (step P s a).1 as
    else forced P (step P s a).1 as

/-- **V9b (monotonicity).** For every trace with arbitrary entitlement
    answers there is a trace in which cluterm.com said YES every time — a
    subsequence of the same requests — that reaches the SAME device state:
    the same grants, codes and live tokens, so it accepts exactly the same
    bearers. Entitlement answers can therefore only remove what a trace
    achieves, never add to it. (Flipping the answers in place is NOT
    monotone — `V9_in_place_flip_is_not_monotone` — because a refused refresh
    leaves its token unspent.) -/
theorem V9_entitlement_monotone (P : Params) (s : State) (acts : List Act) :
    run P s (forced P s acts) = run P s acts ∧ (∀ a ∈ forced P s acts, a.entFalse = false) ∧
    (forced P s acts).Sublist (acts.map (Act.withEnt true)) := by
  induction acts generalizing s with
  | nil => exact ⟨rfl, by simp [forced], by simp [forced]⟩
  | cons a as ih =>
    obtain ⟨ih1, ih2, ih3⟩ := ih (step P s a).1
    by_cases heq : step P s a = step P s (a.withEnt true)
    · rw [forced, if_pos heq]
      simp only [run, List.mem_cons, List.map_cons]
      rw [← heq]
      refine ⟨ih1, ?_, List.Sublist.cons₂ _ ih3⟩
      rintro x (rfl | hx)
      · exact entFalse_withEnt_true a
      · exact ih2 x hx
    · have hf : a.entFalse = true := by
        cases h : a.entFalse
        · rw [withEnt_true_of_not_entFalse a h] at heq; exact absurd rfl heq
        · rfl
      rcases V9_entitlement_only_refuses P s a hf with h | ⟨hs, -, -⟩
      · exact absurd h heq
      · rw [forced, if_neg heq]
        simp only [run, List.map_cons]
        rw [hs] at ih1 ih2 ih3 ⊢
        exact ⟨ih1, ih2, List.Sublist.cons _ ih3⟩

/-! ## Consent (§3.3) -/

/-- **C1.** A consent answer that the channel says came from anyone but an
    owner client — a server, a relay, a peer device — is ignored: nothing
    changes. (That nobody else can pass FOR the owner client is A-CONSENT, an
    assumption; `Consent.T17_server_attached_session_is_nobody` proves the
    part a server's label alone would need.) -/
theorem C1_non_owner_answer_ignored (P : Params) (s : State) (id : Nat) (ap : Bool) (r : Responder)
    (hr : r ≠ .ownerClient) : step P s (.answer id ap r) = (s, .ignored) := by
  have : admitsR r = false := by cases r <;> simp_all [admitsR]
  simp [step, answer, this]

/-- **C2 (timeout ⇒ deny).** An answer after the request's 5-minute window
    is ignored, and an UNDECIDED request past its window reports `expired`
    to the page: it can never be approved. -/
theorem C2_timeout (P : Params) (s : State) (p : Party) (corr : Nat) (ap : Bool) (r : Responder)
    (pr : PendingRow) (hf : s.pending.find? (·.corr == corr) = some pr) (he : pr.expires ≤ s.now)
    (c : Option Nat) (hid : s.pending.find? (·.id == pr.id) = some pr)
    (hw : pr.status = .waiting) :
    step P s (.answer corr ap r) = (s, .ignored) ∧
    step P s (.http p (.status pr.id c)) = (s, .stExpired) := by
  constructor
  · simp only [step, answer]; split <;> simp_all
  · simp only [step, stepHttp, status, hid, readable, hw]; split <;> (try cases pr.decidedAt) <;> simp_all

/-- **C3.** Deny ⇒ no grant, no code: the request is marked denied and the
    page is told so. -/
theorem C3_deny_creates_nothing (P : Params) (s : State) (id : Nat) (r : Responder) :
    (step P s (.answer id false r)).1.grants = s.grants ∧
    (step P s (.answer id false r)).1.codes = s.codes ∧
    (step P s (.answer id false r)).1.tokens = s.tokens := by
  simp only [step, answer]
  repeat' split
  all_goals simp_all

/-- **C4.** The AS's admission rule IS the approval bridge's
    `ConsentBinding::OwnerClient` (T14): for every responder that can reach
    the registry at all, the two agree; the server and the relays cannot
    reach it. -/
theorem C4_same_rule_as_the_bridge (r : Responder) :
    (admitsR r = true ↔ r = .ownerClient) ∧
    (∀ p, r.principal? = some p → admitsR r = Consent.admits .ownerClient p) ∧
    (r = .server ∨ r = .relay → r.principal? = none) := by
  cases r <;> simp [admitsR, Responder.principal?, Consent.admits]

/-- **C5.** An unadmitted client session and a peer whose claimed id is not
    verified — even one claiming the id of a device on the account — answer
    no connector consent prompt: nothing changes. -/
theorem C5_unadmitted_and_unverified_answer_nothing (P : Params) (s : State) (corr : Nat) (ap : Bool)
    (d : String) :
    step P s (.answer corr ap .unadmittedClient) = (s, .ignored) ∧
    step P s (.answer corr ap (.unverifiedPeer d)) = (s, .ignored) ∧
    step P s (.answer corr ap .deviceBoundClient) = (s, .ignored) :=
  ⟨C1_non_owner_answer_ignored P s corr ap _ (by simp),
   C1_non_owner_answer_ignored P s corr ap _ (by simp),
   C1_non_owner_answer_ignored P s corr ap _ (by simp)⟩

/-! ## T2 — cross-device isolation (restated for opaque tokens) -/

/-- **T2.** A bearer one device's store accepts was minted by that device.
    So a token of device A is refused by device B whenever the two devices'
    random values do not collide — whatever the relay does (misrouting a
    stream to the wrong device only reaches a store that never saw it). -/
theorem T2_cross_device_isolation (sA sB : State) (hB : KInv sB) (x : Nat)
    (hA : ∃ q, (x, q) ∈ sA.owners)
    (hdisj : ∀ y, (∃ q, (y, q) ∈ sA.owners) → ¬ ∃ q, (y, q) ∈ sB.owners) :
    authorityRow sB (some x) = none := by
  cases h : authorityRow sB (some x) with
  | none => rfl
  | some tg =>
    obtain ⟨t, g⟩ := tg
    obtain ⟨hb, ht, _, hg, hgid⟩ := authorityRow_spec h
    have hx : t.tok = x := by simpa using hb.symm
    exact absurd ⟨_, hx ▸ hB.toks t ht g hg hgid⟩ (hdisj x hA)

end RemoteMcp.Dev
