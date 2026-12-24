/-
  Consent.lean (proofs) — T13 consent, T14 who may answer, T15 tier
  coupling, T16 single-use approval bearer.
-/
import RemoteMcp.Consent

namespace RemoteMcp.Consent

/-! ## Registry lemmas -/

/-- Every parked entry for waiter `w` is its prompt's own: id `id`, binding `b`. -/
def OwnEntries (r : Reg) (id : String) (w : Nat) (b : Binding) : Prop :=
  ∀ p ∈ r.pending, p.waiter = w → p.id = id ∧ p.binding = b

/-- The events that do not park waiter `w` again (waiters are one-shot
    channels: each ask mints its own). -/
def NoReRegister (w : Nat) : Ev → Prop
  | .register _ _ w' => w' ≠ w
  | _ => True

theorem resolveWith_delivered {r : Reg} {id' : String} {a : Bool} {ok : Binding → Bool}
    {w : Nat} {v : Bool} (h : (w, v) ∈ (resolveWith r id' a ok).delivered) :
    (w, v) ∈ r.delivered ∨
      ∃ p, r.pending.find? (·.id == id') = some p ∧ p.waiter = w ∧ ok p.binding = true ∧ a = v := by
  unfold resolveWith at h
  split at h
  · exact Or.inl h
  · rename_i p hp
    split at h
    · rename_i hok
      simp only [List.mem_append, List.mem_singleton, Prod.mk.injEq] at h
      rcases h with h | ⟨hw, hv⟩
      · exact Or.inl h
      · exact Or.inr ⟨p, hp, hw.symm, hok, hv.symm⟩
    · exact Or.inl h

theorem resolveWith_pending_sub {r : Reg} {id' : String} {a : Bool} {ok : Binding → Bool} :
    ∀ p ∈ (resolveWith r id' a ok).pending, p ∈ r.pending := by
  intro p hp
  unfold resolveWith at hp
  split at hp
  · exact hp
  · split at hp
    · exact (List.mem_filter.mp hp).1
    · exact hp

theorem ownEntries_step {r : Reg} {id : String} {w : Nat} {b : Binding} {e : Ev}
    (h : OwnEntries r id w b) (hn : NoReRegister w e) : OwnEntries (applyEv r e) id w b := by
  intro p hp hw
  cases e with
  | register id2 b w2 =>
    simp only [applyEv, List.mem_append, List.mem_singleton] at hp
    rcases hp with hp | hp
    · exact h p (List.mem_filter.mp hp).1 hw
    · subst hp; exact absurd hw hn
  | eb id2 a resp =>
    simp only [applyEv] at hp
    split at hp
    · exact h p hp hw
    · exact h p (resolveWith_pending_sub p hp) hw
  | ack id2 a resp =>
    simp only [applyEv] at hp
    split at hp
    · exact h p hp hw
    · exact h p (resolveWith_pending_sub p hp) hw
  | discard id2 => exact h p (List.mem_filter.mp hp).1 hw
  | route id2 => exact h p hp hw

/-- The answers that may reach a waiter bound `b`, for prompt `id`. -/
def Admitted (b : Binding) (id : String) (v : Bool) (e : Ev) : Prop :=
  ∃ resp, (e = .eb id v resp ∧ admits b resp = true) ∨ (e = .ack id v resp ∧ admitsAck b resp = true)

/-- One event delivers `v` to `w` only if it is an answer for exactly this
    prompt id from a responder the prompt's binding admits on that path. -/
theorem deliver_step {r : Reg} {id : String} {w : Nat} {b : Binding} {v : Bool} {e : Ev}
    (hown : OwnEntries r id w b) (h : (w, v) ∈ (applyEv r e).delivered) :
    (w, v) ∈ r.delivered ∨ Admitted b id v e := by
  cases e with
  | register id2 b2 w2 => exact Or.inl h
  | discard id2 => exact Or.inl h
  | route id2 => exact Or.inl h
  | eb id2 a resp =>
    simp only [applyEv] at h
    split at h
    · exact Or.inl h
    · rcases resolveWith_delivered h with h | ⟨p, hf, hw, hok, hv⟩
      · exact Or.inl h
      · obtain ⟨hid, hb⟩ := hown p (List.mem_of_find?_eq_some hf) hw
        have := List.find?_some hf
        simp only [beq_iff_eq] at this
        rw [hb] at hok
        subst hv
        exact Or.inr ⟨resp, Or.inl ⟨by rw [← this, hid], hok⟩⟩
  | ack id2 a resp =>
    simp only [applyEv] at h
    split at h
    · exact Or.inl h
    · rcases resolveWith_delivered h with h | ⟨p, hf, hw, hok, hv⟩
      · exact Or.inl h
      · obtain ⟨hid, hb⟩ := hown p (List.mem_of_find?_eq_some hf) hw
        have := List.find?_some hf
        simp only [beq_iff_eq] at this
        rw [hb] at hok
        subst hv
        exact Or.inr ⟨resp, Or.inr ⟨by rw [← this, hid], hok⟩⟩

theorem deliver_all {r : Reg} {id : String} {w : Nat} {b : Binding} {v : Bool} (evs : List Ev)
    (hown : OwnEntries r id w b) (hn : ∀ e ∈ evs, NoReRegister w e)
    (h : (w, v) ∈ (applyAll r evs).delivered) :
    (w, v) ∈ r.delivered ∨ ∃ e ∈ evs, Admitted b id v e := by
  induction evs generalizing r with
  | nil => exact Or.inl h
  | cons e es ih =>
    simp only [applyAll, List.foldl_cons] at h
    have hown' := ownEntries_step hown (hn e (List.mem_cons_self ..))
    rcases ih hown' (fun e' he' => hn e' (List.mem_cons_of_mem _ he')) h with h | ⟨e', he', ha⟩
    · rcases deliver_step hown h with h | h
      · exact Or.inl h
      · exact Or.inr ⟨e, List.mem_cons_self .., h⟩
    · exact Or.inr ⟨e', List.mem_cons_of_mem _ he', ha⟩

/-- For an owner-client prompt the admitted answers are exactly the ones on
    an ADMITTED owner-client session. -/
theorem admitted_ownerClient {id : String} {v : Bool} {e : Ev} (h : Admitted .ownerClient id v e) :
    e = .eb id v .ownerClient ∨ e = .ack id v .ownerClient := by
  obtain ⟨resp, ⟨he, ha⟩ | ⟨he, ha⟩⟩ := h <;>
  · simp only [admits, admitsAck, beq_iff_eq] at ha
    subst ha; subst he; simp

/-- A waiter the registry has never seen. -/
def FreshWaiter (r : Reg) (w : Nat) : Prop :=
  (∀ p ∈ r.pending, p.waiter ≠ w) ∧ (∀ v, (w, v) ∉ r.delivered) ∧ w ∉ r.dropped

theorem own_after_register {r : Reg} {id : String} {w : Nat} {b : Binding} (hf : FreshWaiter r w) :
    OwnEntries (applyEv r (.register id b w)) id w b := by
  intro p hp hw
  simp only [applyEv, List.mem_append, List.mem_singleton] at hp
  rcases hp with hp | hp
  · exact absurd hw (hf.1 p (List.mem_filter.mp hp).1)
  · subst hp; exact ⟨rfl, rfl⟩

/-! ## T13 — consent -/

/-- **T13a.** The approval tool says `allow` only for an `Approved` answer,
    and then hands Claude Code back EXACTLY the input it asked about. -/
theorem T13_allow_only_on_approval (a : Answer) (input u : String) (secs : Nat)
    (h : verdict a input secs = .allow u) : a = .approved ∧ u = input := by
  cases a <;> simp_all [verdict]

/-- **T13b.** A connector ask comes back `Approved` only if, inside its
    window, an OWNER-CLIENT connection (no verified peer id) answered ALLOW
    for exactly its request id — on 0xEB or on the notification row. -/
theorem T13_approved_needs_owner_allow (r0 : Reg) (id : String) (w : Nat) (before : List Ev)
    (rest : Reg) (hf : FreshWaiter r0 w) (hn : ∀ e ∈ before, NoReRegister w e)
    (h : ask r0 id w before = (.approved, rest)) :
    Ev.eb id true .ownerClient ∈ before ∨ Ev.ack id true .ownerClient ∈ before := by
  unfold ask at h
  generalize hR : applyAll (applyEv r0 (.register id .ownerClient w)) before = R at h
  cases ho : outcomeOf R w <;> simp only [ho, Prod.mk.injEq] at h
  · -- approved
    unfold outcomeOf at ho
    split at ho
    · rename_i w' x hx
      have hm := List.mem_of_find?_eq_some hx
      have hw := List.find?_some hx
      simp only [beq_iff_eq] at hw
      subst hw
      rw [← hR] at hm
      rcases deliver_all before (own_after_register hf) hn hm with h | ⟨e, he, ha⟩
      · simp only [applyEv] at h; exact absurd h (hf.2.1 true)
      · rcases admitted_ownerClient ha with rfl | rfl
        · exact Or.inl he
        · exact Or.inr he
    · cases ho
    · split at ho <;> cases ho
  all_goals simp at h

/-- **T13c.** With no answer in the window the ask is `TimedOut`, the tool
    says `deny`, and the waiter is gone: a LATE answer — from anyone, on
    either path — delivers nothing to anyone. -/
theorem T13_timeout_denies_and_late_answers_resolve_nothing (r0 : Reg) (id : String) (w : Nat)
    (before : List Ev) (rest : Reg) (input : String) (secs : Nat)
    (h : ask r0 id w before = (.timedOut, rest)) (a : Bool) (resp : Principal) :
    (∃ m, verdict .timedOut input secs = .deny m) ∧
    (applyEv rest (.eb id a resp)).delivered = rest.delivered ∧
    (applyEv rest (.ack id a resp)).delivered = rest.delivered := by
  unfold ask at h
  generalize hR : applyAll (applyEv r0 (.register id .ownerClient w)) before = R at h
  cases ho : outcomeOf R w <;> simp only [ho, Prod.mk.injEq] at h
  all_goals try simp at h
  obtain ⟨-, rfl⟩ := h
  have hnone : (applyEv R (.discard id)).pending.find? (·.id == id) = none := by
    simp only [applyEv]
    rw [List.find?_eq_none]
    intro x hx
    have := (List.mem_filter.mp hx).2
    simpa using this
  refine ⟨⟨_, rfl⟩, ?_, ?_⟩ <;>
  · generalize hD : applyEv R (.discard id) = D at hnone
    simp only [applyEv]
    cases routeTakes D id resp
    · simp [resolveWith, hnone]
    · simp

/-- **T13d.** A question the approval tool cannot read is denied, never
    asked and never allowed. -/
theorem T13_malformed_denied (tn inp : Option String) (a : Answer) (secs : Nat)
    (h : tn = none ∨ inp = none ∨ tn = some "") : ∃ m, toolCall tn inp a secs = .deny m := by
  rcases h with h | h | h
  · subst h; cases inp <;> exact ⟨_, rfl⟩
  · subst h; cases tn <;> exact ⟨_, rfl⟩
  · subst h; cases inp <;> exact ⟨_, rfl⟩

/-! ## T14 — who may answer -/

/-- **T14a.** The binding rule, both paths: an owner-client prompt admits
    exactly an ADMITTED owner-client session; a device-bound prompt admits
    exactly its initiator, VERIFIED, on 0xEB — not this device's own clients,
    not any other peer, not a peer merely claiming the id — and nothing on
    the ack path. -/
theorem T14_binding_rule (b : Binding) (r : Principal) :
    (admits b r = true ↔
      (b = .ownerClient ∧ r = .ownerClient) ∨ (∃ d, b = .device d ∧ r = .device (some d))) ∧
    (admitsAck b r = true ↔ b = .ownerClient ∧ r = .ownerClient) := by
  cases b <;> cases r <;> simp [admits, admitsAck]
  all_goals (try rename_i o; cases o) <;> simp <;> exact ⟨fun h => h.symm, fun h => h.symm⟩

/-- **T14b.** Over ANY sequence of events, no prompt of this device — owner
    or peer-initiated — is resolved by a responder outside its binding: every
    value that reaches its waiter came from an answer for its request id that
    the binding admits. (The connector itself has no answer path — its
    surface serves only `memory`/`ask_clu`, T3 — and the approval bridge's
    asker is not wrapped by the standing delegation, so a grant produces no
    event.) -/
theorem T14_no_resolution_outside_the_binding (r0 : Reg) (id : String) (w : Nat) (b : Binding)
    (evs : List Ev) (v : Bool) (hf : FreshWaiter r0 w) (hn : ∀ e ∈ evs, NoReRegister w e)
    (h : (w, v) ∈ (applyAll (applyEv r0 (.register id b w)) evs).delivered) :
    ∃ e ∈ evs, Admitted b id v e := by
  rcases deliver_all evs (own_after_register hf) hn h with h | h
  · simp only [applyEv] at h; exact absurd h (hf.2.1 v)
  · exact h

/-- **T14b (connector prompts).** For an owner-client (e.g. connector) prompt
    that means an identity-less 0xEB or ack for its id. -/
theorem T14_only_owner_client_answers (r0 : Reg) (id : String) (w : Nat) (evs : List Ev) (v : Bool)
    (hf : FreshWaiter r0 w) (hn : ∀ e ∈ evs, NoReRegister w e)
    (h : (w, v) ∈ (applyAll (applyEv r0 (.register id .ownerClient w)) evs).delivered) :
    Ev.eb id v .ownerClient ∈ evs ∨ Ev.ack id v .ownerClient ∈ evs := by
  obtain ⟨e, he, ha⟩ := T14_no_resolution_outside_the_binding r0 id w .ownerClient evs v hf hn h
  rcases admitted_ownerClient ha with rfl | rfl
  · exact Or.inl he
  · exact Or.inr he

/-- **T14c.** Delivery never reaches a peer outside the binding: a prompt's
    0xEA reaches a peer device only if that device IS the prompt's
    initiator, and its notification mirror (published and replayed) reaches
    only clients, only for owner-client prompts. Composed with
    `forPrompt`: the waiter and the delivery are derived from the same
    requester, so who is asked and who may answer cannot drift apart. -/
theorem T14_delivery_within_binding (requester : Option String) (d : String) (v : Bool) :
    (deliversTo (forPrompt requester) (.peer d v) = true → requester = some d ∧ v = true) ∧
    (mirrorsTo (forPrompt requester) (.peer d v) = false) ∧
    (deliversTo (forPrompt requester) (.peer d v) = true →
      admits (forPrompt requester) (.device (some d)) = true) := by
  cases requester <;> simp [forPrompt, deliversTo, mirrorsTo, admits]
  exact ⟨fun h1 h2 _ => ⟨h2, h1⟩, fun _ h2 _ => h2.symm⟩

/-! ## T17 — who is the owner: unadmitted clients, server-attached sessions,
    unverified peers -/

/-- **T17a.** An UNADMITTED client session — one the admission floor
    refuses: quarantined, Limited, a device-kind bind presenting the nil
    browser sentinel — answers no prompt of any binding, on either path. -/
theorem T17_unadmitted_client_answers_nothing (b : Binding) :
    admits b .unadmitted = false ∧ admitsAck b .unadmitted = false := by
  cases b <;> simp [admits, admitsAck]

/-- **T17b.** A peer with no VERIFIED id — its handshake's claimed id is not
    bound to the key it presented, or is nil — is `device none`, and answers
    no prompt of any binding, on either path; in particular it cannot answer
    the prompt of the device whose id it claims. -/
theorem T17_unverified_peer_answers_nothing (b : Binding) (claimed : Option String)
    (m : OwnerProofMode) (s : ClientSess) :
    principalOf m .peerDevice claimed false s = .device none ∧
    admits b (.device none) = false ∧ admitsAck b (.device none) = false ∧
    ∀ d, claimed = some d →
      admits (.device d) (principalOf m .peerDevice claimed false s) = false := by
  refine ⟨rfl, ?_, ?_, ?_⟩
  · cases b <;> simp [admits]
  · cases b <;> simp [admitsAck]
  · intro d _; simp [principalOf, admits]

/-- **T17c.** A device-bound 0xEA is never addressed to an unverified peer —
    not even one claiming exactly the initiator's id — and no prompt's
    notification mirror reaches any peer. -/
theorem T17_unverified_peer_never_addressed (b : Binding) (d : String) :
    deliversTo b (.peer d false) = false ∧ mirrorsTo b (.peer d false) = false := by
  cases b <;> simp [deliversTo, mirrorsTo]

/-- **T17d.** Over ANY sequence of events, answers from unadmitted clients
    and unverified peers resolve nothing: if every 0xEB / ack for this
    prompt came from one of them, no value ever reaches its waiter. -/
theorem T17_registry_ignores_them (r0 : Reg) (id : String) (w : Nat) (b : Binding) (evs : List Ev)
    (v : Bool) (hf : FreshWaiter r0 w) (hn : ∀ e ∈ evs, NoReRegister w e)
    (hresp : ∀ a resp, (Ev.eb id a resp ∈ evs ∨ Ev.ack id a resp ∈ evs) →
      resp = .unadmitted ∨ resp = .device none) :
    (w, v) ∉ (applyAll (applyEv r0 (.register id b w)) evs).delivered := by
  intro h
  obtain ⟨e, he, resp, ⟨rfl, ha⟩ | ⟨rfl, ha⟩⟩ := T14_no_resolution_outside_the_binding r0 id w b evs v hf hn h
  · rcases hresp _ _ (Or.inl he) with rfl | rfl
    · simp [(T17_unadmitted_client_answers_nothing b).1] at ha
    · simp [(T17_unverified_peer_answers_nothing b none .pinOnly {}).2.1] at ha
  · rcases hresp _ _ (Or.inr he) with rfl | rfl
    · simp [(T17_unadmitted_client_answers_nothing b).2] at ha
    · simp [(T17_unverified_peer_answers_nothing b none .pinOnly {}).2.2.1] at ha

/-- **T17e.** A turn requested by an unadmitted client or an unverified peer
    is bound to the `unverified-peer` sentinel: its prompts are answerable by
    neither this device's owner clients nor the requester itself — they
    never fall to the owner. -/
theorem T17_unverified_requester_falls_to_nobody (p : Principal) (hp : p = .unadmitted ∨ p = .device none)
    (r : Principal) (hr : r = .ownerClient ∨ r = .unadmitted ∨ r = .device none) :
    admits (forPrompt (requesterOf p)) r = false ∧ admitsAck (forPrompt (requesterOf p)) r = false := by
  rcases hp with rfl | rfl <;> rcases hr with rfl | rfl | rfl <;>
    simp [requesterOf, forPrompt, admits, admitsAck]

/-- **T17f.** A client session carrying a verified 0xDF DEVICE bind is never
    the owner on the strength of a label, a relay token or a local surface: in
    any mode it is `unadmitted` and answers nothing, unless the same session
    also made an owner proof that mode accepts (with enforcement off, never). -/
theorem T17_device_bound_client_is_not_the_owner (m : OwnerProofMode) (claimed : Option String)
    (s : ClientSess) (b : Binding) (hd : s.bind = .device) (hp : proven m s = false) :
    principalOf m .client claimed false s = .unadmitted ∧
    admits b (principalOf m .client claimed false s) = false ∧
    admitsAck b (principalOf m .client claimed false s) = false := by
  have h : principalOf m .client claimed false s = .unadmitted := by
    cases m <;> simp_all [principalOf, admitsOwner]
  rw [h]
  exact ⟨rfl, T17_unadmitted_client_answers_nothing b⟩

/-- **T17h (what a server can attach is nobody).** On a machine with owner
    proof on — the shipped default, and every mode but the stated opt-out — a
    remote session that carries everything cluterm.com and the relays can give
    it (a relay session token for this very machine, the owner label) but has
    proved neither the machine's sync PIN nor an approved client key is
    `unadmitted`: it answers no prompt of any binding, on either path. -/
theorem T17_server_attached_session_is_nobody (m : OwnerProofMode) (hm : m ≠ .off)
    (claimed : Option String) (v label : Bool) (bind : BindKind) (b : Binding) :
    principalOf m .client claimed v { bind := bind, label := label } = .unadmitted ∧
    admits b (principalOf m .client claimed v { bind := bind, label := label }) = false ∧
    admitsAck b (principalOf m .client claimed v { bind := bind, label := label }) = false := by
  have h : principalOf m .client claimed v { bind := bind, label := label } = .unadmitted := by
    cases m <;> simp_all [principalOf, admitsOwner, proven]
  rw [h]
  exact ⟨rfl, T17_unadmitted_client_answers_nothing b⟩

/-- **T17h, the default.** `OWNER_PROOF_BY_DEFAULT` is one of those modes; under
    it the ONLY remote owner is a session that proved this machine's sync PIN. -/
theorem T17_default_owner_proved_the_pin (claimed : Option String) (v : Bool) (s : ClientSess)
    (hl : s.local_ = false) :
    principalOf OWNER_PROOF_BY_DEFAULT .client claimed v s = .ownerClient ↔ s.pin = true := by
  cases hp : s.pin <;> simp [principalOf, admitsOwner, proven, OWNER_PROOF_BY_DEFAULT, hl, hp]

/-- **T17i (the opt-out is a real loosening).** On a machine whose owner turned
    the proof off, a relay session token alone — which cluterm.com can mint —
    IS the owner and answers its prompts. -/
theorem T17_opted_out_takes_the_servers_word (claimed : Option String) (v : Bool) :
    principalOf .off .client claimed v { bind := .webOwner } = .ownerClient ∧
    admits .ownerClient (principalOf .off .client claimed v { bind := .webOwner }) = true := by
  simp [principalOf, admitsOwner, admits]

/-- **T17g.** A turn of an unadmitted client or an unverified peer is denied
    AT ONCE and its prompt is shown to no one: not to any client, not to any
    peer. -/
theorem T17_unverified_requester_denied_at_once_and_never_shown (p : Principal)
    (hp : p = .unadmitted ∨ p = .device none) (c : Conn) :
    deniedAtOnce (forPrompt (requesterOf p)) = true ∧ deliversTo (forPrompt (requesterOf p)) c = false ∧
    mirrorsTo (forPrompt (requesterOf p)) c = false := by
  rcases hp with rfl | rfl <;> cases c <;>
    simp [requesterOf, forPrompt, deniedAtOnce, deliversTo, mirrorsTo]

/-! ## T15 — tier coupling -/

/-- **T15.** A consent-gated (connector) turn that runs at Owner runs on
    Claude Code WITH the approval gate, under a strict MCP config, never with
    `--dangerously-skip-permissions`; on every other arm it runs at Paired or
    is refused. No inputs reach Owner-without-gate. -/
theorem T15_tier_coupling (tier : Tier) (b : Bucket) (m : Mode) (dw bs : Bool)
    (b' : Bucket) (t : Tier) (g s k : Bool)
    (h : routeTurn true tier b m dw bs = .run b' t g s k) :
    b' = b ∧ k = false ∧
    (t = .owner → b = .claude ∧ g = true ∧ s = true) ∧
    (b ≠ .claude → t = .paired ∧ g = false) := by
  cases b <;> cases m <;> cases tier <;> cases dw <;> cases bs <;>
    simp [routeTurn, consentRoute, isRepl, confinementReason, checkConsentGate, PROMPT_TOOL] at h ⊢ <;>
    (try decide) <;> (try (obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ := h; decide))

/-- The gate never rides an ungated spawn, and a gated spawn always carries
    the prompt tool and the settings isolation — with the built-ins or
    without them. -/
theorem T15_gate_flags (g : Bool) (bi : Builtins) :
    (g = false → gateFlags g bi = []) ∧
    (g = true → "--permission-prompt-tool" ∈ gateFlags g bi ∧ PROMPT_TOOL ∈ gateFlags g bi ∧
      "--setting-sources" ∈ gateFlags g bi ∧ "manual" ∈ gateFlags g bi) := by
  cases g <;> cases bi <;> simp [gateFlags]

/-! ## T16 — single-use approval bearer -/

def SInv (st : SState) : Prop := st.sessions.length ≤ 1 ∧ (st.spent = false → st.sessions = [])

theorem authPhase_keeps (st : SState) (q : SReq) :
    (authPhase st q).1.sessions = st.sessions ∧ (authPhase st q).1.spent = st.spent := by
  unfold authPhase
  by_cases h1 : q.pathOk <;> by_cases h2 : st.fails ≥ MAX_FAILS <;>
    by_cases h4 : q.cred = .good <;> by_cases h5 : st.spent = true <;>
    simp [h1, h2, h4, h5] <;> (try split) <;> simp <;> (try split) <;> simp

theorem finishPhase_inv {st : SState} (q : SReq) (c : Bool) (h : SInv st) :
    SInv (finishPhase st q c).1 := by
  obtain ⟨h1, h2⟩ := h
  unfold finishPhase
  repeat' split
  all_goals first
    | exact ⟨h1, h2⟩
    | (rename_i hc
       simp only [Bool.and_eq_true, Bool.not_eq_true'] at hc
       have := h2 (by simp_all)
       refine ⟨by simp [this], by simp⟩)

/-- **T16a.** Over ANY interleaving of requests (each authenticates, then
    finishes, in any order relative to the others), the per-turn bearer opens
    at most ONE session, and none before it is spent. -/
theorem T16_at_most_one_session (st : SState) (steps : List SStep) (h : SInv st) :
    SInv (steps.foldl sstep st) := by
  induction steps generalizing st with
  | nil => exact h
  | cons s ss ih =>
    apply ih
    cases s with
    | auth q =>
      obtain ⟨e1, e2⟩ := authPhase_keeps st q
      exact ⟨by simp only [sstep, e1]; exact h.1, by simp only [sstep, e1, e2]; exact h.2⟩
    | finish q c => exact finishPhase_inv q c h

theorem T16_fresh_inv : SInv { spent := false, sessions := [], fails := 0, next := 0 } :=
  ⟨by simp, fun _ => rfl⟩

/-- **T16b.** A request that errors before a session exists — Claude Code's
    `server/discover` probe before `initialize` — does not spend the bearer:
    a following `initialize` still opens the session. -/
theorem T16_discover_does_not_spend :
    let st0 : SState := { spent := false, sessions := [], fails := 0, next := 0 }
    let discover : SReq := { pathOk := true, cred := .good, session := none, rpcErrors := true }
    let init : SReq := { pathOk := true, cred := .good, session := none, rpcErrors := false }
    (serve st0 discover).1.spent = false ∧
    (serve (serve st0 discover).1 init).2 = .served (some "sess0") ∧
    (serve (serve (serve st0 discover).1 init).1 init).2 = .unauthorized := by
  decide

def admittedCanCreate : Except SResp Bool → Bool
  | .ok true => true
  | _ => false

/-- **T16 (observation).** The single-use rule bounds SESSIONS, not calls:
    two bearer-only requests that both authenticate before either finishes
    are both dispatched (only one mints). Stated so the README can say so. -/
theorem T16_race_dispatches_twice :
    let st0 : SState := { spent := false, sessions := [], fails := 0, next := 0 }
    let q : SReq := { pathOk := true, cred := .good, session := none, rpcErrors := false }
    admittedCanCreate (authPhase st0 q).2 = true ∧
    admittedCanCreate (authPhase (authPhase st0 q).1 q).2 = true ∧
    (finishPhase (authPhase (authPhase st0 q).1 q).1 q true).2 = .served (some "sess0") ∧
    (finishPhase (finishPhase (authPhase (authPhase st0 q).1 q).1 q true).1 q true).2 = .served none := by
  decide

end RemoteMcp.Consent
