/-
  Proofs/Assistant.lean — the assistant endpoint (`Assistant.lean`):

  AK1 the three credentials never cross (assistant key / connector token /
      loopback bearer);
  AK3 key soundness: an accepted key is one an owner surface minted past its
      gate, and a revoked key is refused from the next request on;
  AK4 a key's thread is its own: injective in the key id, disjoint from every
      local asker's and every connector grant's;
  AK5 an assistant-key turn never runs at Owner, never on an arm that could
      prompt the owner, and on a tool-capable harness only behind the gate;
  AK6 its gate asks nobody and allows only its own surface; AK7 that surface
      is the memory safe verbs;
  AK8 one turn per key; no result is lost (each is running, parked, delivered
      or withdrawn), none is delivered twice over any interleaving of
      concurrent claims, a withdrawn one is never delivered, and a mutation of
      the key's thread withdraws both the parked result and the running one.
-/
import RemoteMcp.Assistant
import RemoteMcp.Proofs.Agent

namespace RemoteMcp.Assistant

open RemoteMcp RemoteMcp.Consent

/-! ## AK1 — the three credentials never cross -/

theorem key_prefix_chars : KEY_PREFIX = ['c', 'a', 'k', '_'] := by decide
theorem access_prefix_chars : ACCESS_PREFIX = ['c', 'c', 'a', '_'] := by decide

theorem wellFormed_shape {cand : List Char} (h : wellFormed cand = true) :
    ∃ rest, cand = 'c' :: 'a' :: 'k' :: '_' :: rest := by
  simp only [wellFormed, Bool.and_eq_true] at h
  obtain ⟨⟨_, hp⟩, _⟩ := h
  obtain ⟨t, ht⟩ := (List.isPrefixOf_iff_prefix).mp hp
  exact ⟨t, by rw [← ht, key_prefix_chars]; rfl⟩

theorem authenticate_wellFormed {hash : List Char → Nat} {rows : List Row} {cand : List Char}
    {r : Row} (h : authenticate hash rows cand = some r) : wellFormed cand = true := by
  unfold authenticate at h
  split at h
  · assumption
  · cases h

/-- **AK1a.** A string an assistant key store accepts is refused by the
    connector's token authority, whatever that authority and its lookup:
    `cak_` is not `cca_`. -/
theorem AK1_key_is_not_a_connector_token {auth : Authority} {lookup : List Char → Option Nat}
    {hash : List Char → Nat} {rows : List Row} {cand : List Char} {r : Row}
    (h : authenticate hash rows cand = some r) : connectorAcceptsRaw auth lookup cand = false := by
  obtain ⟨rest, rfl⟩ := wellFormed_shape (authenticate_wellFormed h)
  simp [connectorAcceptsRaw, access_prefix_chars, List.isPrefixOf]

/-- **AK1b.** A connector token (`cca_…`) is never an assistant key. -/
theorem AK1_connector_token_is_not_a_key {auth : Authority} {lookup : List Char → Option Nat}
    {hash : List Char → Nat} {rows : List Row} {cand : List Char}
    (h : connectorAcceptsRaw auth lookup cand = true) : authenticate hash rows cand = none := by
  cases ha : authenticate hash rows cand with
  | none => rfl
  | some r =>
    have := AK1_key_is_not_a_connector_token (auth := auth) (lookup := lookup) ha
    rw [h] at this; cases this

/-- **AK1c.** The loopback MCP bearer (hex, so no `_`) is never an assistant
    key. -/
theorem AK1_loopback_bearer_is_not_a_key {hash : List Char → Nat} {rows : List Row}
    {stored cand : List Char}
    (hstored : loopbackTokenOk stored = true) (hloop : loopbackAccepts stored cand = true) :
    authenticate hash rows cand = none := by
  have heq : cand = stored := by simpa [loopbackAccepts] using hloop
  subst heq
  have hall : cand.all isHexDigit = true := by
    simp only [loopbackTokenOk, Bool.and_eq_true] at hstored; exact hstored.2
  have hu := hex_no_underscore hall
  cases ha : authenticate hash rows cand with
  | none => rfl
  | some r =>
    obtain ⟨rest, hc⟩ := wellFormed_shape (authenticate_wellFormed ha)
    exact absurd (by rw [hc]; simp) hu

/-! ## AK3 — key soundness and immediate revocation -/

/-- Every stored row is a key the store minted, under its own id, below the
    counter; every minted entry is `(n, mint n)` below the counter. -/
def Inv (mint : Nat → List Char) (hash : List Char → Nat) (st : St) : Prop :=
  (∀ r ∈ st.rows, (r.id, mint r.id) ∈ st.minted ∧ r.hash = hash (mint r.id) ∧ r.id < st.next) ∧
  (∀ p ∈ st.minted, p.2 = mint p.1 ∧ p.1 < st.next)

theorem inv_init (mint : Nat → List Char) (hash : List Char → Nat) : Inv mint hash init := by
  simp [Inv, init]

theorem inv_step {mint : Nat → List Char} {hash : List Char → Nat} {st : St} (a : Act)
    (h : Inv mint hash st) : Inv mint hash (step mint hash st a).1 := by
  obtain ⟨hr, hm⟩ := h
  cases a with
  | create g =>
    cases g with
    | false => exact ⟨hr, hm⟩
    | true =>
      refine ⟨?_, ?_⟩
      · intro r hrow
        simp only [step, if_true, List.mem_append, List.mem_singleton] at hrow ⊢
        rcases hrow with hrow | rfl
        · obtain ⟨h1, h2, h3⟩ := hr r hrow
          exact ⟨Or.inl h1, h2, by omega⟩
        · exact ⟨Or.inr rfl, rfl, by simp⟩
      · intro p hp
        simp only [step, if_true, List.mem_append, List.mem_singleton] at hp ⊢
        rcases hp with hp | rfl
        · obtain ⟨h1, h2⟩ := hm p hp; exact ⟨h1, by omega⟩
        · exact ⟨rfl, by omega⟩
  | revoke id =>
    refine ⟨fun r hrow => ?_, hm⟩
    simp only [step, List.mem_filter] at hrow
    exact hr r hrow.1
  | revokeAll => exact ⟨by simp [step], hm⟩
  | call c => exact ⟨hr, hm⟩

theorem inv_run {mint : Nat → List Char} {hash : List Char → Nat} :
    ∀ (acts : List Act) (st : St), Inv mint hash st → Inv mint hash (run mint hash st acts)
  | [], _, h => h
  | a :: as, st, h => inv_run as _ (inv_step a h)

theorem authenticate_mem {hash : List Char → Nat} {rows : List Row} {cand : List Char} {r : Row}
    (h : authenticate hash rows cand = some r) : r ∈ rows ∧ r.hash = hash cand := by
  unfold authenticate at h
  split at h
  · have hm := List.mem_of_find?_eq_some h
    have hp := List.find?_some h
    exact ⟨hm, by simpa using hp⟩
  · cases h

/-- **AK3a.** On every trace from an empty store, a call the store accepts
    presented a well-formed string whose hash is that of a key the store
    minted for the accepted row. -/
theorem AK3_key_soundness {mint : Nat → List Char} {hash : List Char → Nat} (acts : List Act)
    {cand : List Char} {r : Row}
    (h : authenticate hash (run mint hash init acts).rows cand = some r) :
    wellFormed cand = true ∧ (r.id, mint r.id) ∈ (run mint hash init acts).minted ∧
      hash cand = hash (mint r.id) := by
  obtain ⟨hr, _⟩ := inv_run acts init (inv_init mint hash)
  obtain ⟨hmem, hh⟩ := authenticate_mem h
  obtain ⟨h1, h2, _⟩ := hr r hmem
  exact ⟨authenticate_wellFormed h, h1, by rw [← hh, h2]⟩

/-- **AK3a′.** With the hash injective on keys (SHA-256 second preimages),
    the caller presented exactly the key the owner was shown. -/
theorem AK3_presented_the_minted_key {mint : Nat → List Char} {hash : List Char → Nat}
    (hinj : ∀ a b, hash a = hash b → a = b) (acts : List Act) {cand : List Char} {r : Row}
    (h : authenticate hash (run mint hash init acts).rows cand = some r) : cand = mint r.id :=
  hinj _ _ (AK3_key_soundness acts h).2.2

theorem minted_step {mint : Nat → List Char} {hash : List Char → Nat} (st : St) (a : Act) :
    (step mint hash st a).1.minted.length =
      st.minted.length + (if a = .create true then 1 else 0) := by
  cases a with
  | create g => cases g <;> simp [step]
  | revoke id => simp [step]
  | revokeAll => simp [step]
  | call c => simp [step]

/-- **AK3b.** Keys are minted ONLY by gated creates: an HTTP call — anyone,
    any string — and an ungated create mint nothing, so the store holds no
    key that did not pass an owner surface's gate. -/
theorem AK3_only_gated_creates_mint {mint : Nat → List Char} {hash : List Char → Nat} :
    ∀ (acts : List Act) (st : St),
      (run mint hash st acts).minted.length =
        st.minted.length + (acts.filter (· == .create true)).length
  | [], _ => by simp [run]
  | a :: as, st => by
    rw [run, AK3_only_gated_creates_mint as, minted_step]
    by_cases ha : a = .create true
    · subst ha; simp; omega
    · have : (a == Act.create true) = false := by simpa using ha
      simp [ha, this]

/-- A revoked id stays gone: no step brings a row with it back, because new
    rows take the counter, which is past every id ever issued. -/
def Gone (id : Nat) (st : St) : Prop := (∀ r ∈ st.rows, r.id ≠ id) ∧ id < st.next

theorem gone_step {mint : Nat → List Char} {hash : List Char → Nat} {id : Nat} {st : St}
    (a : Act) (h : Gone id st) : Gone id (step mint hash st a).1 := by
  obtain ⟨hr, hn⟩ := h
  cases a with
  | create g =>
    cases g with
    | false => exact ⟨hr, hn⟩
    | true =>
      refine ⟨?_, by simp [step]; omega⟩
      intro r hrow
      simp only [step, if_true, List.mem_append, List.mem_singleton] at hrow
      rcases hrow with hrow | rfl
      · exact hr r hrow
      · simp; omega
  | revoke i =>
    exact ⟨fun r hrow => hr r (by simp only [step, List.mem_filter] at hrow; exact hrow.1), hn⟩
  | revokeAll => exact ⟨by simp [step], hn⟩
  | call c => exact ⟨hr, hn⟩

theorem gone_run {mint : Nat → List Char} {hash : List Char → Nat} {id : Nat} :
    ∀ (acts : List Act) (st : St), Gone id st → Gone id (run mint hash st acts)
  | [], _, h => h
  | a :: as, _, h => gone_run as _ (gone_step a h)

/-- **AK3c.** Revocation is immediate and final: once the owner revokes a key
    that is in the store, no later request — whatever else happens, new keys
    included — is accepted as it. -/
theorem AK3_revocation_immediate {mint : Nat → List Char} {hash : List Char → Nat} {st : St}
    (hinv : Inv mint hash st) {victim : Row} (hin : victim ∈ st.rows) (later : List Act)
    {cand : List Char} {r : Row}
    (h : authenticate hash
      (run mint hash (step mint hash st (.revoke victim.id)).1 later).rows cand = some r) :
    r.id ≠ victim.id := by
  have hg : Gone victim.id (step mint hash st (.revoke victim.id)).1 := by
    refine ⟨fun r hr => ?_, (hinv.1 victim hin).2.2⟩
    simp only [step, List.mem_filter, bne_iff_ne, ne_eq, decide_eq_true_eq] at hr
    exact hr.2
  exact (gone_run later _ hg).1 r (authenticate_mem h).1

/-! ## AK4 — a key's thread is its own -/

theorem assistant_slug_shape {n kid : String} {a : Asker} (h : assistantAsker n kid = some a) :
    kid.toList.length = 36 ∧ ∃ rest, a.slug = ASSISTANT_PREFIX ++ kid.toList ++ rest := by
  unfold assistantAsker at h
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

/-- **AK4a.** Two keys never share a thread: the thread is injective in the
    WHOLE key id, whatever the labels. -/
theorem AK4_threads_injective_in_key {n1 n2 k1 k2 : String} {a1 a2 : Asker}
    {f1 f2 : Option (List Char)}
    (h1 : assistantAsker n1 k1 = some a1) (h2 : assistantAsker n2 k2 = some a2)
    (heq : askThreadId a1.slug f1 = askThreadId a2.slug f2) : k1 = k2 := by
  obtain ⟨l1, r1, hs1⟩ := assistant_slug_shape h1
  obtain ⟨l2, r2, hs2⟩ := assistant_slug_shape h2
  obtain ⟨t1, ht1⟩ := thread_shape a1.slug f1
  obtain ⟨t2, ht2⟩ := thread_shape a2.slug f2
  rw [ht1, ht2, hs1, hs2] at heq
  simp only [List.append_assoc] at heq
  have k := List.append_cancel_left (List.append_cancel_left heq)
  have := congrArg (List.take 36) k
  rw [List.take_left' l1, List.take_left' l2] at this
  exact String.ext this

/-- **AK4b.** A key's thread is never a connector grant's: after `ask-` one
    says `a`, the other `c`. -/
theorem AK4_not_a_connector_thread {n kid cn gid : String} {a c : Asker}
    {f1 f2 : Option (List Char)}
    (ha : assistantAsker n kid = some a) (hc : asker cn gid = some c) :
    askThreadId a.slug f1 ≠ askThreadId c.slug f2 := by
  intro heq
  obtain ⟨_, r1, hs1⟩ := assistant_slug_shape ha
  obtain ⟨_, r2, hs2⟩ := asker_slug_shape hc
  obtain ⟨t1, ht1⟩ := thread_shape a.slug f1
  obtain ⟨t2, ht2⟩ := thread_shape c.slug f2
  rw [ht1, ht2, hs1, hs2] at heq
  simp only [List.append_assoc] at heq
  have k := List.append_cancel_left heq
  have := congrArg List.head? k
  simp [ASSISTANT_PREFIX, CONNECTOR_PREFIX] at this

/-- Every position of `assistant` before its dash holds a letter. -/
theorem assistant_no_early_dash :
    ∀ k, k < 9 → (ASSISTANT_PREFIX.drop k).head?.isSome = true ∧
      (ASSISTANT_PREFIX.drop k).head? ≠ some '-' := by
  decide

/-- **AK4c.** A LOCAL `ask_clu` thread never coincides with a key's: the
    local caller cannot name its way into an assistant conversation
    (standing or fresh, either side). -/
theorem AK4_local_disjoint {fr : String} {s : List Char} {n kid : String} {a : Asker}
    {f1 f2 : Option (List Char)}
    (hl : localSlug fr = some s) (ha : assistantAsker n kid = some a) :
    askThreadId s f1 ≠ askThreadId a.slug f2 := by
  intro heq
  obtain ⟨_, rest, hs⟩ := assistant_slug_shape ha
  obtain ⟨t2, ht2⟩ := thread_shape a.slug f2
  have hrefuse : s ≠ "assistant".toList ∧ ¬ ASSISTANT_PREFIX <+: s := by
    unfold localSlug at hl
    simp only at hl
    split at hl
    · cases hl
    · split at hl
      · cases hl
      · split at hl
        · cases hl
        · rename_i h3; cases hl
          simp only [Bool.or_eq_true, beq_iff_eq, not_or] at h3
          exact ⟨h3.1, fun hp => h3.2 ((List.isPrefixOf_iff_prefix).mpr hp)⟩
  obtain ⟨hne, hpre'⟩ := hrefuse
  have key : ∃ t1, (t1 = [] ∨ ∃ x, t1 = '-' :: x) ∧
      s ++ t1 = ASSISTANT_PREFIX ++ (kid.toList ++ rest ++ t2) := by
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
  have hAl : ASSISTANT_PREFIX.length = 10 := by decide
  by_cases hlen : 10 ≤ s.length
  · apply hpre'
    rw [List.prefix_iff_eq_take, hAl]
    have := congrArg (List.take 10) hk
    rw [List.take_append_of_le_length hlen, List.take_left' hAl] at this
    exact this.symm
  · rcases ht1 with h0 | ⟨x, hx⟩
    · subst h0
      have := congrArg List.length hk
      simp [hAl] at this
      omega
    · subst hx
      by_cases h9 : s.length = 9
      · apply hne
        have := congrArg (List.take 9) hk
        rw [List.take_left' h9, List.take_append_of_le_length (by rw [hAl]; omega)] at this
        rw [this]; decide
      · have hk9 : s.length < 9 := by omega
        have := congrArg (List.drop s.length) hk
        rw [List.drop_left' rfl, List.drop_append_of_le_length (by rw [hAl]; omega)] at this
        obtain ⟨hsome, hnd⟩ := assistant_no_early_dash s.length hk9
        revert hsome hnd this
        generalize ASSISTANT_PREFIX.drop s.length = d
        intro h1 h2 h3
        cases d with
        | nil => simp_all
        | cons c cs =>
          simp only [List.cons_append, List.cons.injEq] at h1 h2 h3
          simp_all [eq_comm]

/-! ## AK5 — the tier and the arm of an assistant-key turn -/

/-- **AK5.** An assistant-key turn that runs at all runs at `Paired`, never
    with `--dangerously-skip-permissions`, never on the direct-API arm (which
    would prompt the owner) or a gateway (which would run it elsewhere), and
    on a tool-capable harness only on Claude Code WITH the gate and a strict
    MCP config. -/
theorem AK5_assistant_turn (b : Bucket) (dw bs : Bool) (b' : Bucket) (t : Tier) (g s k : Bool)
    (h : assistantTurn b dw bs = .run b' t g s k) :
    b' = b ∧ t = .paired ∧ k = false ∧ b ≠ .directApi ∧ b ≠ .none ∧
      (isRepl b = true → b = .claude ∧ g = true ∧ s = true) := by
  cases b <;> cases dw <;> cases bs <;>
    simp [assistantTurn, assistantRoute, checkConsentGate, PROMPT_TOOL, isRepl] at h ⊢ <;>
    (try decide) <;> (try (obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ := h; decide))

/-! ## AK6 / AK7 — the gate asks nobody; the surface is memory -/

/-- **AK6a.** The memory-only assistant's asker delivers no prompt to anyone.
    True by definition: `refusingAsk` returns an empty list. That the Rust
    asker behaves so is what its vectors check. -/
theorem AK6_asks_nobody (tool : String) : (refusingAsk tool).2 = [] := rfl

/-- **AK6b.** It allows exactly its own surface's tool, and refuses the rest. -/
theorem AK6_allows_only_its_surface (tool : String) :
    (refusingAsk tool).1 = .approved ↔ tool = "mcp__clu_approval__memory" := by
  have hs : surfaceNames = ["mcp__clu_approval__memory"] := by decide
  simp only [refusingAsk, hs]
  by_cases h : tool = "mcp__clu_approval__memory"
  · subst h; decide
  · have hb : (tool == "mcp__clu_approval__memory") = false := by simp [h]
    have hc : ["mcp__clu_approval__memory"].contains tool = false := by
      simp [List.contains, List.elem, hb]
    simp [hc, h]

/-- **AK6c** (true by definition of `surfaceNames`). Were a built-in or another Clu tool to reach the asker, it is
    refused. (On an assistant spawn none is offered at all — AK7b; this is the
    asker's own answer, behind that.) -/
theorem AK6_builtins_refused :
    ∀ t ∈ ["Bash", "Write", "Edit", "NotebookEdit", "WebFetch", "WebSearch", "Read", "Task",
            "mcp__clu_approval__approve", "mcp__cluterm__terminal", "mcp__cluterm__dashboard",
            "mcp__cluterm__memory"],
      (refusingAsk t).1 = .denied := by
  decide

/-- **AK6d.** On the endpoint, an `allow` verdict is given for the surface's
    own tool and nothing else. -/
theorem AK6_allow_only_the_surface {t i x : String}
    (h : assistantToolCall (some t) (some i) = .allow x) : t = "mcp__clu_approval__memory" := by
  apply (AK6_allows_only_its_surface t).mp
  simp only [assistantToolCall] at h
  by_cases he : t.isEmpty = true
  · simp [he] at h
  · simp only [he, Bool.false_eq_true, if_false] at h
    cases hr : (refusingAsk t).1 <;> simp [hr] at h ⊢

/-- **AK7** (true by definition of `registry`). The per-turn registry of a
    memory-only assistant turn is the prompt tool and `memory` (whose verbs are
    `MEMORY_SAFE`), and none of the owner's tools. A key the owner has allowed
    to ask Clu gets `ask_clu` as well, and the turn that starts can prompt the
    owner; that key is NOT modelled. -/
theorem AK7_surface :
    registry = ["approve", "memory"] ∧
    ∀ t ∈ ["terminal", "file", "file_read", "run_on_device", "dashboard", "ask_clu",
            "clu_subagent", "push_file", "pull_file", "cosign_peer", "http_request"],
      t ∉ registry := by
  decide

/-- **AK7b.** An assistant-key spawn carries `--tools ""` — no built-in tool
    loads, whatever the harness's built-in set — so the model, on a key without
    the `ask_clu` permission, is offered the memory tool and nothing else: not
    `Read` (which in the working directory never reaches the prompt tool), not
    `Agent`, `Skill` or `ToolSearch`. -/
theorem AK7b_only_memory_is_offered (builtins : List String) :
    spawnFlags.drop 8 = ["--tools", "", "--disable-slash-commands"] ∧
      offeredTools builtins .none = ["mcp__clu_approval__memory"] :=
  ⟨by decide, by simp only [offeredTools, List.nil_append]; decide⟩

/-! ## AK8 — one turn per key; no result lost, none delivered twice

The session is modelled with a `claim` event that may occur ANY number of
times at ANY point: it is every call waiting on one turn at once. The
endpoint's single-delivery rule — a result is parked before anyone is told
the turn ended, and a delivery is a claim that takes it under the session
lock — is what makes AK8c hold over every interleaving, not just a
sequential one. -/

theorem nodup_snoc {l : List Nat} {a : Nat} (h : l.Nodup) (ha : a ∉ l) : (l ++ [a]).Nodup := by
  rw [List.nodup_append]
  refine ⟨h, by simp, ?_⟩
  intro x hx y hy hxy
  simp at hy
  subst hy; subst hxy
  exact ha hx

/-- What every reachable session satisfies. -/
structure SessInv (s : Sess) : Prop where
  park : s.running ≠ none → s.undelivered = none
  mutd : s.withdraw = true → s.running ≠ none
  acc : ∀ id ∈ s.started,
    s.running = some id ∨ s.undelivered = some id ∨ id ∈ s.delivered ∨ id ∈ s.dropped
  nodup : s.delivered.Nodup
  disj : ∀ x ∈ s.delivered, x ∉ s.dropped
  und : ∀ u, s.undelivered = some u → u ∉ s.delivered ∧ u ∉ s.dropped ∧ u < s.next
  run : ∀ r, s.running = some r → r ∉ s.delivered ∧ r ∉ s.dropped ∧ r < s.next
  delLt : ∀ x ∈ s.delivered, x < s.next
  dropLt : ∀ x ∈ s.dropped, x < s.next

theorem sess_inv_init : SessInv Sess.init := by
  constructor <;> simp [Sess.init]

theorem sess_inv_endTurn {s : Sess} {r : Nat} (h : SessInv s) (hr : s.running = some r) :
    SessInv (endTurn s r) := by
  have hu : s.undelivered = none := h.park (by simp [hr])
  obtain ⟨hrd, hrp, hrn⟩ := h.run r hr
  unfold endTurn
  split
  · constructor
    · simp
    · simp
    · intro id hid
      rcases h.acc id hid with h1 | h1 | h1 | h1
      · rw [hr] at h1; cases h1; simp
      · rw [hu] at h1; cases h1
      · simp [h1]
      · simp [h1]
    · exact h.nodup
    · intro x hx
      have := h.disj x hx
      simp only [List.mem_append, List.mem_singleton, not_or]
      exact ⟨this, fun he => hrd (he ▸ hx)⟩
    · simp [hu]
    · simp
    · exact h.delLt
    · intro x hx
      simp only [List.mem_append, List.mem_singleton] at hx
      rcases hx with hx | rfl
      · exact h.dropLt x hx
      · exact hrn
  · rename_i hm0
    constructor
    · simp
    · intro hm; exact absurd hm hm0
    · intro id hid
      rcases h.acc id hid with h1 | h1 | h1 | h1
      · rw [hr] at h1; cases h1; simp
      · rw [hu] at h1; cases h1
      · simp [h1]
      · simp [h1]
    · exact h.nodup
    · exact h.disj
    · intro u hu'
      simp at hu'; subst hu'
      exact ⟨hrd, hrp, hrn⟩
    · simp
    · exact h.delLt
    · exact h.dropLt

theorem sess_inv_claim {s : Sess} (id : Nat) (h : SessInv s) : SessInv (claimS s id).1 := by
  unfold claimS
  split
  · rename_i hu
    obtain ⟨hd, hp, hn⟩ := h.und id hu
    have hr : s.running = none := by
      cases hr : s.running with
      | none => rfl
      | some x => have := h.park (by simp [hr]); rw [this] at hu; cases hu
    constructor
    · simp [hr]
    · intro hm; exact absurd hr (h.mutd hm)
    · intro x hx
      rcases h.acc x hx with h1 | h1 | h1 | h1
      · rw [hr] at h1; cases h1
      · rw [hu] at h1; cases h1; simp
      · simp [h1]
      · simp [h1]
    · exact nodup_snoc h.nodup hd
    · intro x hx
      simp only [List.mem_append, List.mem_singleton] at hx
      rcases hx with hx | rfl
      · exact h.disj x hx
      · exact hp
    · simp
    · intro r hr'; rw [hr] at hr'; cases hr'
    · intro x hx
      simp only [List.mem_append, List.mem_singleton] at hx
      rcases hx with hx | rfl
      · exact h.delLt x hx
      · exact hn
    · exact h.dropLt
  · exact h

theorem sess_inv_mutate {s : Sess} (h : SessInv s) : SessInv (stepS s .mutate).1 := by
  have hL : ∀ x ∈ s.undelivered.toList, x ∉ s.delivered ∧ x ∉ s.dropped ∧ x < s.next := by
    intro x hx
    cases hu : s.undelivered with
    | none => rw [hu] at hx; simp at hx
    | some u => rw [hu] at hx; simp at hx; subst hx; exact h.und x hu
  simp only [stepS]
  constructor
  all_goals (try dsimp only)
  · simp
  · intro hm; cases hr : s.running <;> simp_all
  · intro id hid
    rcases h.acc id hid with h1 | h1 | h1 | h1
    · exact Or.inl h1
    · right; right; right; simp [h1]
    · right; right; left; exact h1
    · right; right; right; simp [h1]
  · exact h.nodup
  · intro x hx
    simp only [List.mem_append, not_or]
    exact ⟨h.disj x hx, fun hm => (hL x hm).1 hx⟩
  · simp
  · intro r hr
    obtain ⟨hd, hp, hn⟩ := h.run r hr
    have hu : s.undelivered = none := h.park (by simp [hr])
    simp [hu, hd, hp, hn]
  · exact h.delLt
  · intro x hx
    simp only [List.mem_append] at hx
    rcases hx with hx | hx
    · exact h.dropLt x hx
    · exact (hL x hx).2.2

theorem sess_inv_stop {s : Sess} (h : SessInv s) : SessInv (stepS s .stop).1 := by
  simp only [stepS]
  constructor
  all_goals (try dsimp only)
  · exact h.park
  · intro hm; cases hr : s.running <;> simp_all
  · exact h.acc
  · exact h.nodup
  · exact h.disj
  · exact h.und
  · exact h.run
  · exact h.delLt
  · exact h.dropLt

theorem sess_inv_start {s : Sess} (t : Bool) (h : SessInv s) (hr : s.running = none) :
    SessInv (startS s t).1 := by
  have hL : ∀ x ∈ s.undelivered.toList, x ∉ s.delivered ∧ x ∉ s.dropped ∧ x < s.next := by
    intro x hx
    cases hu : s.undelivered with
    | none => rw [hu] at hx; simp at hx
    | some u => rw [hu] at hx; simp at hx; subst hx; exact h.und x hu
  have hnd : (s.delivered ++ s.undelivered.toList).Nodup := by
    rw [List.nodup_append]
    refine ⟨h.nodup, ?_, ?_⟩
    · cases s.undelivered <;> simp
    · intro a ha b hb hab; subst hab; exact (hL a hb).1 ha
  have hlt : ∀ x ∈ s.delivered ++ s.undelivered.toList, x < s.next := by
    intro x hx
    simp only [List.mem_append] at hx
    rcases hx with hx | hx
    · exact h.delLt x hx
    · exact (hL x hx).2.2
  have hnot : s.next ∉ s.delivered ++ s.undelivered.toList := fun hm => by
    have := hlt _ hm; omega
  have hdisj : ∀ x ∈ s.delivered ++ s.undelivered.toList, x ∉ s.dropped := by
    intro x hx
    simp only [List.mem_append] at hx
    rcases hx with hx | hx
    · exact h.disj x hx
    · exact (hL x hx).2.1
  have hdropn : s.next ∉ s.dropped := fun hm => by have := h.dropLt _ hm; omega
  have hacc : ∀ id ∈ s.started, id ∈ s.delivered ++ s.undelivered.toList ∨ id ∈ s.dropped := by
    intro id hid
    rcases h.acc id hid with h1 | h1 | h1 | h1
    · rw [hr] at h1; cases h1
    · left; simp [h1]
    · left; simp [h1]
    · right; exact h1
  unfold startS
  cases t with
  | true =>
    simp only [if_true]
    constructor
    all_goals (try dsimp only)
    · simp
    · simp
    · intro id hid
      simp only [List.mem_append, List.mem_singleton] at hid
      rcases hid with hid | rfl
      · rcases hacc id hid with h1 | h1
        · right; right; left; exact List.mem_append_left _ h1
        · right; right; right; exact h1
      · right; right; left; simp
    · exact nodup_snoc hnd hnot
    · intro x hx
      simp only [List.mem_append, List.mem_singleton] at hx
      rcases hx with (hx | hx) | rfl
      · exact hdisj x (List.mem_append_left _ hx)
      · exact hdisj x (List.mem_append_right _ hx)
      · exact hdropn
    · simp
    · intro r hr'; rw [hr] at hr'; cases hr'
    · intro x hx
      simp only [List.mem_append, List.mem_singleton] at hx
      rcases hx with (hx | hx) | rfl
      · have := hlt x (List.mem_append_left _ hx); omega
      · have := hlt x (List.mem_append_right _ hx); omega
      · omega
    · intro x hx; have := h.dropLt x hx; omega
  | false =>
    simp only [Bool.false_eq_true, if_false]
    constructor
    all_goals (try dsimp only)
    · simp
    · simp
    · intro id hid
      simp only [List.mem_append, List.mem_singleton] at hid
      rcases hid with hid | rfl
      · rcases hacc id hid with h1 | h1
        · right; right; left; exact h1
        · right; right; right; exact h1
      · left; rfl
    · exact hnd
    · exact hdisj
    · simp
    · intro r hr'
      simp at hr'; subst hr'
      exact ⟨hnot, hdropn, by omega⟩
    · intro x hx; have := hlt x hx; omega
    · intro x hx; have := h.dropLt x hx; omega

theorem sess_inv_step {s : Sess} (e : Ev) (h : SessInv s) : SessInv (stepS s e).1 := by
  cases e with
  | finish =>
    cases hr : s.running with
    | none => simp only [stepS, hr]; exact h
    | some r => simp only [stepS, hr]; exact sess_inv_endTurn h hr
  | mutate => exact sess_inv_mutate h
  | claim id => exact sess_inv_claim id h
  | stop => exact sess_inv_stop h
  | call r t =>
    cases hr : s.running with
    | some x =>
      cases r with
      | true =>
        cases t with
        | true => simp only [stepS, hr, if_true]; exact sess_inv_claim x (sess_inv_endTurn h hr)
        | false => simp only [stepS, hr]; exact h
      | false => simp only [stepS, hr]; exact h
    | none =>
      cases r with
      | true =>
        cases hu : s.undelivered with
        | some u => simp only [stepS, hr, hu]; exact sess_inv_claim u h
        | none => simp only [stepS, hr, hu]; exact sess_inv_start t h hr
      | false => simp only [stepS, hr]; exact sess_inv_start t h hr

theorem sess_inv_run : ∀ (es : List Ev) (s : Sess), SessInv s → SessInv (runS s es)
  | [], _, h => h
  | e :: es, _, h => sess_inv_run es _ (sess_inv_step e h)

/-- **AK8a.** A call starts a turn only when none is running. -/
theorem AK8_starts_only_when_idle (s : Sess) (e : Ev)
    (h : (stepS s e).1.started ≠ s.started) : s.running = none := by
  cases hr : s.running with
  | none => rfl
  | some x =>
    exfalso; apply h
    cases e with
    | finish => simp only [stepS, hr, endTurn]; split <;> rfl
    | mutate => rfl
    | stop => rfl
    | claim id => simp only [stepS, claimS]; split <;> rfl
    | call r t =>
      cases r <;> cases t <;> simp only [stepS, hr, if_true, Bool.false_eq_true, if_false] <;>
        (try rfl) <;> (simp only [claimS, endTurn]; split <;> split <;> rfl)

/-- **AK8b.** No result is lost: after any sequence of events, every turn
    ever started on a key is still running, parked for a call, delivered to
    a call, or withdrawn by a mutation of the key's thread. -/
theorem AK8_nothing_lost (es : List Ev) :
    ∀ id ∈ (runS Sess.init es).started,
      (runS Sess.init es).running = some id ∨ (runS Sess.init es).undelivered = some id ∨
        id ∈ (runS Sess.init es).delivered ∨ id ∈ (runS Sess.init es).dropped :=
  (sess_inv_run es _ sess_inv_init).acc

/-- **AK8c.** No result is delivered twice — over ANY interleaving of calls,
    finishes, mutations and `claim`s, i.e. however many calls wait on one turn
    at once: a delivery is a claim of the parked result, and a claim takes it. -/
theorem AK8_none_delivered_twice (es : List Ev) : (runS Sess.init es).delivered.Nodup :=
  (sess_inv_run es _ sess_inv_init).nodup

/-- **AK8d.** A withdrawn result is never delivered. -/
theorem AK8_withdrawn_never_delivered (es : List Ev) :
    ∀ x ∈ (runS Sess.init es).dropped, x ∉ (runS Sess.init es).delivered :=
  fun x hx hd => (sess_inv_run es _ sess_inv_init).disj x hd hx

/-- **AK8e.** A mutation of the key's thread leaves nothing parked, and the
    turn running through it is withdrawn, not parked, when it ends. -/
theorem AK8_mutation_withdraws (s : Sess) :
    (stepS s .mutate).1.undelivered = none ∧
      ∀ r, (stepS s .mutate).1.running = some r →
        (endTurn (stepS s .mutate).1 r).undelivered = none ∧
          r ∈ (endTurn (stepS s .mutate).1 r).dropped := by
  refine ⟨rfl, fun r hr => ?_⟩
  simp only [stepS] at hr ⊢
  simp [endTurn, hr]

/-- **AK8g.** A revoke or a switch-off reaching a running turn withdraws it:
    when it ends it is dropped, not parked — and, with AK8d, never
    delivered. -/
theorem AK8_stop_withdraws (s : Sess) :
    ∀ r, (stepS s .stop).1.running = some r →
      (endTurn (stepS s .stop).1 r).undelivered = s.undelivered ∧
        r ∈ (endTurn (stepS s .stop).1 r).dropped := by
  intro r hr
  simp only [stepS] at hr ⊢
  simp [endTurn, hr]

/-- **AK8f.** ...and a marked turn stays marked until it ends: whatever
    happens to the key meanwhile, a turn running through a mutation or a stop
    is still running and marked, or withdrawn. -/
theorem AK8_marked_stays_withdrawn {s : Sess} {r : Nat} (h : SessInv s) (hr : s.running = some r)
    (hm : s.withdraw = true) (e : Ev) :
    ((stepS s e).1.running = some r ∧ (stepS s e).1.withdraw = true) ∨ r ∈ (stepS s e).1.dropped := by
  have hu : s.undelivered = none := h.park (by simp [hr])
  cases e with
  | finish => right; simp [stepS, hr, endTurn, hm]
  | mutate => left; simp [stepS, hr]
  | stop => left; simp [stepS, hr]
  | claim id => left; simp [stepS, claimS, hu, hr, hm]
  | call c t =>
    cases c <;> cases t <;> simp [stepS, hr, hm, hu, claimS, endTurn]

end RemoteMcp.Assistant
