/-
  Agent.lean — the surface / asker / switch theorems, over ANY token
  authority: T3 (surface confinement by the grant's permissions — V6
  instantiates it with the device's store), T4 (principal separation), T5 (session binding), T6 (asker
  identity — V8), T12 (default-off).
-/
import RemoteMcp.Surface

namespace RemoteMcp

/-! ## T3 — surface confinement -/

theorem toolsFor_spec (g : Grant) :
    (Tool.memory ∈ toolsFor g ↔ (g.acl.memRead = true ∨ g.acl.memWrite = true)) ∧
    (Tool.askClu ∈ toolsFor g ↔
      (g.acl.ask = true ∧ (asker g.clientName g.grantId).isSome = true)) := by
  unfold toolsFor
  constructor <;> (split <;> split <;> simp_all)

/-- For a grant whose permissions the owner has not edited, permissions and
    scopes say the same. -/
theorem unedited_acl {g : Grant} (h : g.Unedited) :
    g.acl.memRead = g.hasScope SCOPE_MEMORY ∧ g.acl.memWrite = g.hasScope SCOPE_MEMORY ∧
    g.acl.ask = g.hasScope SCOPE_ASK ∧ ∀ a, g.acl.permitsMemory a = g.hasScope SCOPE_MEMORY := by
  unfold Grant.Unedited at h
  refine ⟨?_, ?_, ?_, fun a => ?_⟩ <;> simp [h, Acl.ofScopes, Grant.hasScope, Acl.permitsMemory]

theorem callTool_cases (g : Grant) (name : String) (ma : Option String) (args : ConnectorArgs) :
    (∀ a, callTool g name ma args = .servedMemory a →
      name = "memory" ∧ ma = some a ∧ a ∈ MEMORY_SAFE ∧ g.acl.permitsMemory a = true) ∧
    (∀ r, callTool g name ma args = .servedAsk r →
      name = "ask_clu" ∧ g.acl.ask = true ∧
      ∃ a, asker g.clientName g.grantId = some a ∧ buildConnectorRequest args a = .ok r) ∧
    (∀ ts, callTool g name ma args ≠ .listed ts) ∧
    (∀ sid, callTool g name ma args ≠ .initialized sid) := by
  unfold callTool
  simp only
  by_cases h1 : (name == "memory" && (toolsFor g).contains .memory) = true
  · rw [if_pos h1]
    simp only [Bool.and_eq_true, beq_iff_eq, List.contains_iff_mem] at h1
    cases ma with
    | none => simp
    | some a' =>
      by_cases h2 : MEMORY_SAFE.contains a' = true
      · by_cases h3 : g.acl.permitsMemory a' = true
        · simp only [h2, h3, Bool.not_true, Bool.false_eq_true, ite_false]
          refine ⟨?_, by simp, by simp, by simp⟩
          intro a ha; cases ha
          exact ⟨h1.1, rfl, by simpa [List.contains_iff_mem] using h2, h3⟩
        · have h2' : a' ∈ MEMORY_SAFE := by simpa [List.contains_iff_mem] using h2
          simp [h2', h3]
      · have h2' : a' ∉ MEMORY_SAFE := by simpa [List.contains_iff_mem] using h2
        simp [h2']
  · rw [if_neg h1]
    by_cases h3 : (name == "ask_clu" && (toolsFor g).contains .askClu) = true
    · rw [if_pos h3]
      simp only [Bool.and_eq_true, beq_iff_eq, List.contains_iff_mem] at h3
      cases ha : asker g.clientName g.grantId with
      | none => simp [ha]
      | some a =>
        cases hb : buildConnectorRequest args a with
        | error e => simp [hb]
        | ok r =>
          simp only [hb]
          refine ⟨by simp, ?_, by simp, by simp⟩
          intro r' hr; cases hr
          exact ⟨h3.1, ((toolsFor_spec g).2.mp h3.2).1, a, rfl, hb⟩
    · rw [if_neg h3]; simp

theorem handle_verified {auth : Authority}
    {st st' : SurfaceState} {req : Req} {r : Resp}
    (h : handle auth st req = (st', r)) (hr : r.served = true) :
    ∃ g, auth req.auth = .ok g ∧
      (∀ sid, req.session = some sid → sessionOk st sid g.grantId = true) ∧
      req.method = .post ∧
      ((∃ name a args, req.rpc = .toolsCall name a args ∧ r = callTool g name a args) ∨
       (req.rpc = .toolsList ∧ r = .listed (toolsFor g)) ∨
       (∃ sid, req.rpc = .initialize ∧ r = .initialized sid)) := by
  obtain ⟨m, b, sess, rpc⟩ := req
  cases hv : auth b with
    | error e => cases m <;> simp [handle, hv] at h <;> (obtain ⟨_, rfl⟩ := h; simp [Resp.served] at hr)
    | ok g =>
      refine ⟨g, rfl, ?_⟩
      cases sess with
      | none =>
        cases m <;> cases rpc <;> simp [handle, hv] at h <;> (obtain ⟨_, rfl⟩ := h) <;> simp_all [Resp.served] <;> exact ⟨_, _, _, ⟨rfl, rfl, rfl⟩, rfl⟩
      | some sid =>
        cases hso : sessionOk st sid g.grantId
        · cases m <;> simp [handle, hv, hso] at h <;> (obtain ⟨_, rfl⟩ := h; simp [Resp.served] at hr)
        · cases m <;> cases rpc <;> simp [handle, hv, hso] at h <;> (obtain ⟨_, rfl⟩ := h) <;> simp_all [Resp.served] <;> exact ⟨_, _, _, ⟨rfl, rfl, rfl⟩, rfl⟩

/-- **T3.** A served request (a tool ran, or the tool list was returned)
    means: the token authority accepted the bearer as grant `g`; a tool call
    ran `memory` with a SAFE action `g`'s permissions allow (`save` needs the
    write bit; `search`, `list`, `get` the read bit), or `ask_clu` with the
    ask bit — nothing else can run; and `tools/list` returned exactly
    `toolsFor g`: `memory` iff it may read or write, `ask_clu` iff it may ask
    (and the grant can name an asker, which every AS-minted grant can — UUID
    grant id, sanitized ≤ 80-char name). -/
theorem T3_surface_confinement {auth : Authority}
    {st st' : SurfaceState} {req : Req} {r : Resp}
    (h : handle auth st req = (st', r)) (hr : r.served = true) :
    ∃ g, auth req.auth = .ok g ∧
      (∀ a, r = .servedMemory a →
        a ∈ MEMORY_SAFE ∧ g.acl.permitsMemory a = true ∧
        ∃ args, req.rpc = .toolsCall "memory" (some a) args) ∧
      (∀ q, r = .servedAsk q → g.acl.ask = true ∧
        ∃ ma args, req.rpc = .toolsCall "ask_clu" ma args) ∧
      (∀ ts, r = .listed ts → ts = toolsFor g ∧
        (Tool.memory ∈ ts ↔ (g.acl.memRead = true ∨ g.acl.memWrite = true)) ∧
        (Tool.askClu ∈ ts ↔ (g.acl.ask = true ∧
                              (asker g.clientName g.grantId).isSome = true))) := by
  obtain ⟨g, hv, _, _, hcase⟩ := handle_verified h hr
  refine ⟨g, hv, ?_, ?_, ?_⟩
  · intro a hra
    rcases hcase with ⟨name, ma, args, hrpc, hrc⟩ | ⟨_, hrc⟩ | ⟨_, _, hrc⟩
    · rw [hra] at hrc
      obtain ⟨hn, hma, hs, hsc⟩ := (callTool_cases g name ma args).1 a hrc.symm
      subst hn; subst hma
      exact ⟨hs, hsc, args, hrpc⟩
    · rw [hra] at hrc; cases hrc
    · rw [hra] at hrc; cases hrc
  · intro q hrq
    rcases hcase with ⟨name, ma, args, hrpc, hrc⟩ | ⟨_, hrc⟩ | ⟨_, _, hrc⟩
    · rw [hrq] at hrc
      obtain ⟨hn, hsc, _⟩ := (callTool_cases g name ma args).2.1 q hrc.symm
      subst hn
      exact ⟨hsc, ma, args, hrpc⟩
    · rw [hrq] at hrc; cases hrc
    · rw [hrq] at hrc; cases hrc
  · intro ts hts
    rcases hcase with ⟨name, ma, args, hrpc, hrc⟩ | ⟨_, hrc⟩ | ⟨_, _, hrc⟩
    · rw [hts] at hrc
      exact absurd hrc.symm ((callTool_cases g name ma args).2.2.1 ts)
    · rw [hts] at hrc; cases hrc
      exact ⟨rfl, (toolsFor_spec g).1, (toolsFor_spec g).2⟩
    · rw [hts] at hrc; cases hrc

/-- The registry never holds a third tool: every listed tool is `memory` or
    `ask_clu`. True by definition: the type `Tool` has no third value. That the
    Rust registry has none either is what the vectors check. -/
theorem T3_only_two_tools (g : Grant) : ∀ x ∈ toolsFor g, x = .memory ∨ x = .askClu := by
  intro x _; cases x <;> simp

/-! ## T4 — principal separation -/

theorem hex_no_underscore {l : List Char} (h : l.all isHexDigit = true) : '_' ∉ l := by
  intro hm
  have h1 := List.all_eq_true.mp h '_' hm
  have h2 : isHexDigit '_' = false := by decide
  rw [h2] at h1; cases h1

/-- **T4.** No credential is accepted by both surfaces: a string the
    loopback server accepts as its bearer (its stored hex token) is refused
    by the connector for every token authority and every hash lookup — it
    has no `_`, so it does not carry the `cca_` prefix. -/
theorem T4_principal_separation {auth : Authority} {lookup : List Char → Option Nat}
    {stored cand : List Char}
    (hstored : loopbackTokenOk stored = true) (hloop : loopbackAccepts stored cand = true) :
    connectorAcceptsRaw auth lookup cand = false := by
  have heq : cand = stored := by simpa [loopbackAccepts] using hloop
  subst heq
  have hall : cand.all isHexDigit = true := by
    simp only [loopbackTokenOk, Bool.and_eq_true] at hstored; exact hstored.2
  have hu := hex_no_underscore hall
  have hp : ACCESS_PREFIX.isPrefixOf cand = false := by
    cases hc : ACCESS_PREFIX.isPrefixOf cand
    · rfl
    · exfalso
      obtain ⟨t, ht⟩ := (List.isPrefixOf_iff_prefix).mp hc
      apply hu; rw [← ht]; simp [ACCESS_PREFIX]
  simp [connectorAcceptsRaw, hp]

/-- T4, the other direction: whatever the connector accepts, the loopback
    server refuses. -/
theorem T4_principal_separation' {auth : Authority} {lookup : List Char → Option Nat}
    {stored cand : List Char}
    (hstored : loopbackTokenOk stored = true)
    (hconn : connectorAcceptsRaw auth lookup cand = true) :
    loopbackAccepts stored cand = false := by
  cases hl : loopbackAccepts stored cand
  · rfl
  · rw [T4_principal_separation hstored hl] at hconn; cases hconn

/-! ## T5 — session binding -/

/-- **T5a.** A request carrying session `s` is served only if `s` is live
    AND was minted under the very grant the request's token verifies to. -/
theorem T5_session_binding {auth : Authority}
    {st st' : SurfaceState} {req : Req} {r : Resp} {sid : String}
    (h : handle auth st req = (st', r)) (hr : r.served = true) (hs : req.session = some sid) :
    ∃ g, auth req.auth = .ok g ∧
      ∃ entry ∈ st.sessions, entry.1 = sid ∧ entry.2 = g.grantId := by
  obtain ⟨g, hv, hsess, _⟩ := handle_verified h hr
  refine ⟨g, hv, ?_⟩
  have hok := hsess sid hs
  unfold sessionOk at hok
  split at hok
  · rename_i sid' g' hf
    have hm := List.mem_of_find?_eq_some hf
    have hp := List.find?_some hf
    simp at hp hok
    exact ⟨(sid', g'), hm, hp, hok⟩
  · cases hok

/-- **T5b.** A session id alone never authorizes: with no token, every
    request but a CORS preflight is `401`, whatever session it names, and the
    state is untouched (for any authority that refuses a missing bearer, as
    the store's does — `authority_none`). -/
theorem T5_session_alone_never_authorizes {auth : Authority}
    (hA : auth none = .error .missing) (st : SurfaceState) (m : HttpMethod) (sess : Option String)
    (rpc : Rpc) (hm : m ≠ .options) :
    handle auth st { method := m, auth := none, session := sess, rpc := rpc } =
      (st, .unauthorized .missing) := by
  unfold handle
  have : (m == HttpMethod.options) = false := by simpa using hm
  simp [this, hA]

/-! ## T6 — asker identity -/

theorem build_ok {args : ConnectorArgs} {a : Asker} {r : AskReq}
    (h : buildConnectorRequest args a = .ok r) :
    r.from = a.from ∧ r.slug = a.slug ∧ r.device = none := by
  unfold buildConnectorRequest at h
  by_cases h1 : args.extra = true
  · rw [if_pos h1] at h; cases h
  · rw [if_neg h1] at h
    simp only at h
    split at h
    · cases h
    · split at h
      · cases h
      · cases h; exact ⟨rfl, rfl, rfl⟩

/-- **T6a.** The `from` and thread slug of a connector `ask_clu` are fixed by
    the verified token's grant (`client_name`, `grant_id`) and NOTHING the
    caller sends: two served calls under one grant, with arbitrary arguments,
    carry the same `from` and slug, never a device, and that `from`/slug is
    `asker client_name grant_id`. -/
theorem T6_asker_fixed_by_token {g : Grant} {n1 n2 : String} {m1 m2 : Option String}
    {a1 a2 : ConnectorArgs} {r1 r2 : AskReq}
    (h1 : callTool g n1 m1 a1 = .servedAsk r1) (h2 : callTool g n2 m2 a2 = .servedAsk r2) :
    ∃ a, asker g.clientName g.grantId = some a ∧
      r1.from = a.from ∧ r1.slug = a.slug ∧ r2.from = a.from ∧ r2.slug = a.slug ∧
      r1.device = none ∧ r2.device = none := by
  obtain ⟨_, _, a, ha, hb1⟩ := (callTool_cases g n1 m1 a1).2.1 r1 h1
  obtain ⟨_, _, a', ha', hb2⟩ := (callTool_cases g n2 m2 a2).2.1 r2 h2
  rw [ha] at ha'; cases ha'
  obtain ⟨f1, s1, d1⟩ := build_ok hb1
  obtain ⟨f2, s2, d2⟩ := build_ok hb2
  exact ⟨a, ha, f1, s1, f2, s2, d1, d2⟩

theorem canonical_len {s : List Char} (h : isCanonicalUuid s = true) : s.length = 36 := by
  simp only [isCanonicalUuid, Bool.and_eq_true, beq_iff_eq] at h; exact h.1

theorem asker_slug_shape {n gid : String} {a : Asker} (h : asker n gid = some a) :
    gid.toList.length = 36 ∧ ∃ rest, a.slug = CONNECTOR_PREFIX ++ gid.toList ++ rest := by
  unfold asker at h
  split at h
  · cases h
  · rename_i hu
    simp only [Bool.not_eq_true', Bool.not_eq_false'] at hu
    refine ⟨canonical_len (by simpa using hu), ?_⟩
    split at h
    · cases h
    · cases h
      split
      · exact ⟨[], by simp⟩
      · exact ⟨['-'] ++ askerSlug (rustTrim n.toList), by simp⟩

theorem thread_shape (slug : List Char) (f : Option (List Char)) :
    ∃ rest, askThreadId slug f = ASK_PREFIX ++ slug ++ rest := by
  unfold askThreadId
  split
  · rename_i x; exact ⟨'-' :: x, by simp⟩
  · exact ⟨[], by simp⟩

/-- **T6b.** Distinct grants never share a thread — standing or fresh, any
    client names, any fresh suffixes. (Fails for the shipped
    `ConnectorAsker::new`; see `T6_orig_not_injective`.) -/
theorem T6_threads_injective_in_grant {n1 n2 g1 g2 : String} {a1 a2 : Asker}
    {f1 f2 : Option (List Char)}
    (h1 : asker n1 g1 = some a1) (h2 : asker n2 g2 = some a2)
    (heq : askThreadId a1.slug f1 = askThreadId a2.slug f2) : g1 = g2 := by
  obtain ⟨l1, r1, hs1⟩ := asker_slug_shape h1
  obtain ⟨l2, r2, hs2⟩ := asker_slug_shape h2
  obtain ⟨t1, ht1⟩ := thread_shape a1.slug f1
  obtain ⟨t2, ht2⟩ := thread_shape a2.slug f2
  rw [ht1, ht2, hs1, hs2] at heq
  simp only [List.append_assoc] at heq
  have k := List.append_cancel_left (List.append_cancel_left heq)
  have := congrArg (List.take 36) k
  rw [List.take_left' l1, List.take_left' l2] at this
  exact String.ext this

/-- **T6 finding (formal).** The SHIPPED thread namespace
    (`ask-connector-<first 8 of grant_id>-…`) is not injective: two different
    grants of the same client land on the SAME thread, so one grant's
    chatbot reads and continues another's conversation. -/
theorem T6_orig_not_injective :
    ∃ g1 g2 : String, g1 ≠ g2 ∧
      askerOrig "Claude" g1 = askerOrig "Claude" g2 ∧ (askerOrig "Claude" g1).isSome := by
  refine ⟨"6f1c2a9e-0000-4000-8000-000000000001", "6f1c2a9e-1111-4111-8111-111111111111",
    by decide, by decide +kernel, by decide +kernel⟩

/-- The same finding stated on thread ids. -/
theorem T6_orig_threads_collide :
    (askerOrig "Claude" "6f1c2a9e-0000-4000-8000-000000000001").map (askThreadId ·.slug none) =
    (askerOrig "Claude" "6f1c2a9e-1111-4111-8111-111111111111").map (askThreadId ·.slug none) := by
  decide +kernel

/-- Every position of `connector` before its dash holds a letter. -/
theorem connector_no_early_dash :
    ∀ k, k < 9 → (CONNECTOR_PREFIX.drop k).head?.isSome = true ∧
      (CONNECTOR_PREFIX.drop k).head? ≠ some '-' := by
  decide

/-- **T6c.** After the hardening, a LOCAL `ask_clu` thread never coincides
    with a connector thread: the local caller cannot name its way into a
    connector's conversation (standing or fresh, either side). -/
theorem T6_local_disjoint {fr : String} {s : List Char} {n gid : String} {a : Asker}
    {f1 f2 : Option (List Char)}
    (hl : localSlug fr = some s) (ha : asker n gid = some a) :
    askThreadId s f1 ≠ askThreadId a.slug f2 := by
  intro heq
  obtain ⟨_, rest, hs⟩ := asker_slug_shape ha
  obtain ⟨t2, ht2⟩ := thread_shape a.slug f2
  have hrefuse : s ≠ "connector".toList ∧ ¬ CONNECTOR_PREFIX <+: s := by
    unfold localSlug at hl
    simp only at hl
    split at hl
    · cases hl
    · split at hl
      · cases hl
      · rename_i h2
        split at hl
        · cases hl
        · cases hl
          simp only [Bool.or_eq_true, beq_iff_eq, not_or] at h2
          exact ⟨h2.1, fun hp => h2.2 ((List.isPrefixOf_iff_prefix).mpr hp)⟩
  obtain ⟨hne, hpre'⟩ := hrefuse
  -- Both threads start `ask-`; strip it.
  have key : ∃ t1, (t1 = [] ∨ ∃ x, t1 = '-' :: x) ∧
      s ++ t1 = CONNECTOR_PREFIX ++ (gid.toList ++ rest ++ t2) := by
    rw [ht2, hs] at heq
    unfold askThreadId at heq
    cases f1 with
    | none =>
      refine ⟨[], Or.inl rfl, ?_⟩
      simp only [List.append_nil, List.append_assoc] at heq ⊢
      exact List.append_cancel_left heq
    | some x =>
      refine ⟨'-' :: x, Or.inr ⟨x, rfl⟩, ?_⟩
      simp only [List.append_assoc, List.cons_append, List.nil_append] at heq ⊢
      exact List.append_cancel_left heq
  obtain ⟨t1, ht1, hk⟩ := key
  have hCl : CONNECTOR_PREFIX.length = 10 := by decide
  by_cases hlen : 10 ≤ s.length
  · apply hpre'
    rw [List.prefix_iff_eq_take, hCl]
    have := congrArg (List.take 10) hk
    rw [List.take_append_of_le_length hlen, List.take_left' hCl] at this
    exact this.symm
  · rcases ht1 with h0 | ⟨x, hx⟩
    · subst h0
      have := congrArg List.length hk
      simp [hCl] at this
      omega
    · subst hx
      by_cases h9 : s.length = 9
      · apply hne
        have := congrArg (List.take 9) hk
        rw [List.take_left' h9, List.take_append_of_le_length (by rw [hCl]; omega)] at this
        rw [this]; decide
      · have hk9 : s.length < 9 := by omega
        have := congrArg (List.drop s.length) hk
        rw [List.drop_left' rfl, List.drop_append_of_le_length (by rw [hCl]; omega)] at this
        obtain ⟨hsome, hnd⟩ := connector_no_early_dash s.length hk9
        revert hsome hnd this
        generalize CONNECTOR_PREFIX.drop s.length = d
        intro h1 h2 h3
        cases d with
        | nil => simp_all
        | cons c cs =>
          simp only [List.cons_append, List.cons.injEq] at h1 h2 h3
          simp_all [eq_comm]

/-! ## T12 — default-off -/

/-- **T12a.** The default (no env var, no config key) is OFF, and so is every
    malformed setting: only `true` in config or `1`/`true` in the env turns
    it on. -/
theorem T12_default_off : switchOn none .absent = false ∧ switchOn none .null = false ∧
    switchOn none .other = false ∧ switchOn none (.bool false) = false := by
  decide

/-- **T12b.** A device whose switch is off serves no connector request —
    there is no link, so nothing is handled at all. -/
theorem T12_off_serves_nothing {auth : Authority}
    {env : Option String} {flag : Flag} {st : SurfaceState} {req : Req}
    (hoff : switchOn env flag = false) : deliver auth env flag st req = none := by
  simp [deliver, hoff]

/-- **T12c.** Conversely: anything delivered was delivered with the switch
    on, i.e. `enabled_from` returned `Ok(true)`. -/
theorem T12_served_implies_on {auth : Authority}
    {env : Option String} {flag : Flag} {st : SurfaceState} {req : Req} {x : SurfaceState × Resp}
    (h : deliver auth env flag st req = some x) : enabledFrom env flag = some true := by
  unfold deliver at h
  split at h
  · rename_i hon; simpa [switchOn] using hon
  · cases h

end RemoteMcp
