/-
  Nonvacuous.lean — V10: the theorems are not vacuous. A concrete trace on
  the concrete deployment of `Vectors/Common.lean` satisfies H1 and runs the
  whole dance — register → authorize (consent page) → owner-client approve
  → status (code) → token → `/mcp tools/list` served with both tools — and
  the adversary's attempts along the way change nothing. Plus V8 (thread
  namespacing over store grants) and the V9 observation that flipping
  entitlement answers IN PLACE is not monotone; the permission edit reaches a
  real grant (V6); and a trace on which the certificate theorems' premises
  (H2, no zone write, CAA) all hold while the device really gets its
  certificate.
-/
import RemoteMcp.Proofs.DeviceAS
import RemoteMcp.Transport
import RemoteMcp.Vectors.Common

namespace RemoteMcp.Nonvacuous

open RemoteMcp RemoteMcp.Dev RemoteMcp.Vectors

def C0 : Party := .client 0

def authz : AuthzReq :=
  { client := some 1, redirect := some R1, responseType := some "code", challenge := some "S256(v1)",
    method := some "S256", scope := none, resource := none, state := some "st" }

def NOARGS : ConnectorArgs :=
  { question := "", context := none, fresh := none, timeoutMs := none, extra := false }

def listReq (tok : Nat) : Req :=
  { method := .post, auth := some tok, session := none, rpc := .toolsList }

/-- The honest dance, with the adversary interleaved: it answers the prompt
    as the server and as a relay, polls a request id it never saw, presents
    the code before and after, and calls `/mcp` with the token's value. -/
def acts : List Act :=
  [ .allowNew 15,                                    -- the owner opens the window
    .http C0 (.register [R1] (some "Claude")),        -- client 1
    .http C0 (.authorize authz true),                 -- request 2, prompt corr 3, cookie 4
    .answer 3 true .server,                           -- ignored
    .answer 3 true .relay,                            -- ignored
    .relay, .acme,
    .answer 3 true .ownerClient,                      -- grant 5, code 6
    .http C0 (.status 2 (some 4)),                    -- code 6 to the page that holds the cookie
    .http C0 (.tokenCode (some 6) (some "v1") (some R1) (some 1) none),  -- tokens 7, 8
    .http C0 (.mcp (listReq 7)) ]

def final : State := run symP init acts

theorem acts_unguessable : TraceUnguessable symP init acts :=
  traceUnguessable_of_B symP init acts (by decide +kernel)

/-- **V10.** The last step is served: `tools/list` returns `memory` and
    `ask_clu`. -/
theorem served : (exec symP init acts).getLast?.map (·.2.2) =
    some (.mcp (.listed [.memory, .askClu])) := by
  decide +kernel

theorem token_accepted :
    (authority symP final (some 7)).toOption =
      some { clientName := "Claude", grantId := grantUuidOf 5, scopes := [SCOPE_MEMORY, SCOPE_ASK] } := by
  decide +kernel

/-- **V10 (non-vacuity).** H1 holds on the trace, and the premise of V1 /
    V1-caller (an accepted bearer) is met — so their conclusions are about a
    reachable state, not an empty one. -/
theorem nonvacuous :
    TraceUnguessable symP init acts ∧ ∃ G, authority symP (run symP init acts) (some 7) = .ok G :=
  ⟨acts_unguessable, by
    change ∃ G, authority symP final (some 7) = .ok G
    cases h : authority symP final (some 7) with
    | ok G => exact ⟨G, rfl⟩
    | error e =>
      have := token_accepted
      rw [h] at this
      cases this⟩

/-! ## V6 — an edited grant -/

def EDITED : Acl := { memRead := true, memWrite := false, ask := true, chat := false }

/-- **V6 (the edit is real).** The owner takes `save` away from the grant of
    the same trace: the grant is accepted as before, with the new permissions;
    `save` is refused and `search` still runs. So `Grant.Unedited` is a real
    condition in V6a / V6b, not a formality. -/
theorem V6_edit_reachable :
    let s := run symP init (acts ++ [.ownerSetAcl 5 EDITED])
    (authority symP s (some 7)).toOption.map (·.acl) = some EDITED ∧
    (step symP s (.http C0 (.mcp { listReq 7 with rpc := .toolsCall "memory" (some "save") NOARGS }))).2 =
      .mcp (.toolRefused "not permitted for this connection's ACL") ∧
    (step symP s (.http C0 (.mcp { listReq 7 with rpc := .toolsCall "memory" (some "search") NOARGS }))).2 =
      .mcp (.servedMemory "search") := by
  decide +kernel

/-! ## H2, CAA and `NoZone` hold together -/

section Certificates
open RemoteMcp.Transport

/-- A signature check that accepts exactly one thing: signature 9 over the
    device's own key authorization (1) with nonce 7. -/
def Pw : Transport.Params :=
  { ka := fun a => match a with | .device => 1 | .adv => 2 | .zone => 3,
    verify := fun m sig => m == { value := some 1, nonce := 7 } && sig == 9 }

/-- The device signs and publishes its challenge; the adversary replays the
    signed write, orders a certificate itself, tries the label's own ports, and
    takes the relay link. The device's order is issued. -/
def certTrace : List TAct :=
  [ .deviceAcme true 7 9, .acmeRoute { value := some 1, nonce := 7 } 9, .caIssue .adv, .caPort .adv,
    .caIssue .device, .dial .adv ]

/-- **V10 (non-vacuity of A1–A3b).** Every premise holds on one trace — H2,
    distinct key authorizations, nobody writing the zone, CAA in place — on
    which the device really obtains its certificate and the adversary, holding
    the link, is still nobody's TLS peer. -/
theorem certificates_nonvacuous :
    SigUnforgeable Pw (Transport.run Pw (Transport.init true) certTrace).signed ∧
    NoZone certTrace ∧ Pw.ka .adv ≠ Pw.ka .device ∧ Pw.ka .zone ≠ Pw.ka .device ∧
    (Transport.run Pw (Transport.init true) certTrace).certs = [.device] ∧
    connect (Transport.run Pw (Transport.init true) certTrace) = none := by
  refine ⟨?_, ⟨by simp [certTrace], by simp [certTrace]⟩, by decide, by decide, by decide, by decide⟩
  intro m sig h
  simp only [Pw, Bool.and_eq_true, beq_iff_eq] at h
  rw [h.1]; decide

/-- The SAME trace with no CAA record: H2 still holds and nobody wrote the
    zone, yet the adversary has a certificate and is the TLS peer. CAA is a
    premise in its own right, not a consequence of H2. -/
theorem certificates_need_caa :
    SigUnforgeable Pw (Transport.run Pw (Transport.init false) certTrace).signed ∧ NoZone certTrace ∧
    connect (Transport.run Pw (Transport.init false) certTrace) = some .adv := by
  refine ⟨?_, ⟨by simp [certTrace], by simp [certTrace]⟩, by decide⟩
  intro m sig h
  simp only [Pw, Bool.and_eq_true, beq_iff_eq] at h
  rw [h.1]; decide

end Certificates

/-- The adversary's tries in the same trace are all refused: its guess at
    the access token's value is H1-forbidden (it never observed it), and
    with a value the device never minted it gets `401`. -/
theorem adversary_refused :
    unguessableB final (.http .adv (.mcp (listReq 7))) = false ∧
    (step symP final (.http .adv (.mcp (listReq 999)))).2 = .mcp (.unauthorized .invalid) := by
  decide +kernel

/-! ## V8 — thread namespacing (T6) over store grants -/

/-- **V8.** Two connector `ask_clu` calls authorized by the store land on the
    same thread only if they ride the SAME grant (the whole grant UUID
    namespaces the thread — T6b; the v1 finding `T6_orig_not_injective`
    shows the 8-char prefix did not). -/
theorem V8_thread_namespacing (P : Params) (s : State) (b1 b2 : Option Nat) (G1 G2 : Grant)
    (h1 : authority P s b1 = .ok G1) (h2 : authority P s b2 = .ok G2)
    {n1 n2 : String} {m1 m2 : Option String} {a1 a2 : ConnectorArgs} {r1 r2 : AskReq}
    (c1 : callTool G1 n1 m1 a1 = .servedAsk r1) (c2 : callTool G2 n2 m2 a2 = .servedAsk r2)
    (f1 f2 : List Char) (heq : connectorThread r1 f1 = connectorThread r2 f2) :
    G1.grantId = G2.grantId ∧ ∃ g1 g2, G1.grantId = P.grantUuid g1 ∧ G2.grantId = P.grantUuid g2 := by
  obtain ⟨a, ha, -, hs1, -, -, -, -⟩ := T6_asker_fixed_by_token c1 c1
  obtain ⟨a', ha', -, hs2, -, -, -, -⟩ := T6_asker_fixed_by_token c2 c2
  unfold connectorThread at heq
  rw [hs1, hs2] at heq
  refine ⟨T6_threads_injective_in_grant ha ha' heq, ?_⟩
  obtain ⟨_, g, _, -, -, -, -, -, -, -, -, -, rfl⟩ := authority_ok h1
  obtain ⟨_, g', _, -, -, -, -, -, -, -, -, -, rfl⟩ := authority_ok h2
  exact ⟨g.id, g'.id, rfl, rfl⟩

/-- **V8 (local).** A local `ask_clu` whose `from` slugs to `connector` or
    `connector-*` is refused, so it never lands on a connector's thread
    (T6c). -/
theorem V8_local_refused :
    localSlug "connector" = none ∧ localSlug "Connector 6f1c2a9e" = none ∧
    localSlug "connector-6f1c2a9e-claude" = none := by
  decide +kernel

/-! ## V9 — flipping NO to YES in place is not monotone -/

def isOkB : Except Rejection Grant → Bool
  | .ok _ => true
  | .error _ => false

/-- A refresh the server refused (NO) and then allowed (YES): the grant
    survives and access token 7 is live. -/
def flipTrace : List Act :=
  [ .allowNew 15, .http C0 (.register [R1] (some "Claude")), .http C0 (.authorize authz true),
    .answer 3 true .ownerClient, .http C0 (.status 2 (some 4)),
    .http C0 (.tokenCode (some 6) (some "v1") (some R1) (some 1) none),
    .http C0 (.tokenRefresh (some 8) (some 1) false),
    .http C0 (.tokenRefresh (some 8) (some 1) true) ]

/-- **V9 (observation).** Forcing every answer to YES *in place* can LOSE a
    token: the first refresh then rotates token 6, the second presents a
    retired token and revokes the grant. This is why V9b is stated by
    deleting the refused steps, not by flipping them. -/
theorem V9_in_place_flip_is_not_monotone :
    isOkB (authority symP (run symP init flipTrace) (some 9)) = true ∧
    isOkB (authority symP (run symP init (flipTrace.map (Act.withEnt true))) (some 9)) = false := by
  decide +kernel

/-! ## B1 — the limits are reachable -/

/-- Four authorizations for one client within the hour: three consent pages,
    then `temporarily_unavailable` — and the device is left exactly as the
    third left it. -/
def budgetTrace : List Act :=
  [ .allowNew 15, .http C0 (.register [R1] (some "Claude")), .http C0 (.authorize authz true),
    .http C0 (.authorize authz true), .http C0 (.authorize authz true) ]

theorem B1_reachable :
    (step symP (run symP init budgetTrace) (.http C0 (.authorize authz true))).2 =
      .redirectError "temporarily_unavailable" none ∧
    (step symP (run symP init budgetTrace) (.http C0 (.authorize authz true))).1 =
      run symP init budgetTrace := by
  decide +kernel

end RemoteMcp.Nonvacuous
