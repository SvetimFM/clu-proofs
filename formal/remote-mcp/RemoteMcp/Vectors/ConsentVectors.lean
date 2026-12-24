/-
  ConsentVectors.lean — vectors for the approval bridge's pure decision
  points, computed by `RemoteMcp.Consent`:

  * `route`        → `channel::consent_route` (clud-bin channel.rs tests)
  * `confinement`  → `channel::confinement_reason` (same)
  * `gate_check`   → `check_consent_gate` + `build_args` gate flags
                      (clud-repl-manager)
  * `registry`     → `PermissionRegistry` + `ConsentBinding` over event
                      sequences (clud-bin approval_bridge.rs tests)
  * `verdict`      → `approval_bridge::verdict`
  * `bearer`       → the single-use, path-pinned `McpServer`
                      (clud-mcp-server-core tests/lean_conformance.rs)
-/
import Lean.Data.Json
import RemoteMcp.Consent

namespace RemoteMcp.Vectors

open Lean (Json)
open RemoteMcp.Consent

def buckets : List Bucket := [.claude, .codex, .aider, .opencode, .directApi, .local, .cluster, .none]

def bucketName : Bucket → String
  | .claude => "claude-code" | .codex => "codex" | .aider => "aider" | .opencode => "opencode"
  | .directApi => "direct-api" | .local => "local" | .cluster => "cluster" | .none => "none"

def routeName : Route → String
  | .ungated => "Ungated" | .bridged => "Bridged" | .paired => "Paired"

def tierName : Tier → String
  | .owner => "owner" | .paired => "paired" | .limited => "limited"

def routeVectors : Json := Json.arr <| Id.run do
  let mut out := #[]
  for g in [true, false] do
    for b in buckets do
      out := out.push (Json.mkObj [("gated", Json.bool g), ("bucket", Json.str (bucketName b)),
        ("expect", Json.str (routeName (consentRoute g b)))])
  return out

def confinementVectors : Json := Json.arr <| Id.run do
  let mut out := #[]
  for m in [Mode.thread, Mode.oneShot] do
    for t in [Tier.owner, Tier.paired, Tier.limited] do
      out := out.push (Json.mkObj [("mode", Json.str (match m with | .thread => "thread" | .oneShot => "one_shot")),
        ("tier", Json.str (tierName t)),
        ("expect", match confinementReason m t with
          | none => Json.null | some .oneShot => Json.str "OneShot" | some .nonOwnerChat => Json.str "NonOwnerChat")])
  return out

def gateVectors : Json := Json.arr <| Id.run do
  let mut out := #[]
  for b in [Bucket.claude, .codex, .aider, .opencode] do
    for skip in [false, true] do
      for mcp in [true, false] do
        for tool in [PROMPT_TOOL, "approve"] do
          let ok := checkConsentGate b skip mcp tool
          out := out.push (Json.mkObj [("backend", Json.str (bucketName b)), ("skip_permissions", Json.bool skip),
            ("has_mcp_config", Json.bool mcp), ("prompt_tool", Json.str tool), ("expect_ok", Json.bool ok)])
  return out

def flagVectors : Json := Json.arr #[
  Json.mkObj [("gate", Json.bool true), ("builtins", Json.str "asked"),
    ("flags", Json.arr ((gateFlags true .asked).map Json.str).toArray)],
  Json.mkObj [("gate", Json.bool true), ("builtins", Json.str "none"),
    ("flags", Json.arr ((gateFlags true .none).map Json.str).toArray)],
  Json.mkObj [("gate", Json.bool true), ("builtins", Json.str "prompted"),
    ("flags", Json.arr ((gateFlags true .prompted).map Json.str).toArray)],
  Json.mkObj [("gate", Json.bool false), ("builtins", Json.str "asked"),
    ("flags", Json.arr ((gateFlags false).map Json.str).toArray)]]

/-! ### Registry sequences -/

def ID : String := "connector-0001"
def PEER : String := "11111111-2222-3333-4444-555555555555"

def alphabetEv : List Ev :=
  [ .eb ID true .ownerClient, .eb ID false .ownerClient, .eb ID true (.device (some PEER)),
    .ack ID true .ownerClient, .ack ID false .ownerClient, .ack ID true (.device (some PEER)),
    .eb "connector-0002" true .ownerClient, .discard ID, .register ID (.device PEER) 2 ]

/-- `null` = an admitted owner client, a string = that verified peer. (The
    unadmitted / unverified responders are exercised by
    `device_consent_vectors.json`, replayed through real `HandlerContext`s.) -/
def consentRespJson : Principal → Json
  | .ownerClient => Json.null
  | .device (some d) => Json.str d
  | .device none => Json.mkObj [("unverified_peer", Json.bool true)]
  | .unadmitted => Json.str "unadmitted_client"

def evJson : Ev → Json
  | .eb id a r => Json.mkObj [("ev", Json.str "eb"), ("id", Json.str id), ("approved", Json.bool a), ("responder", consentRespJson r)]
  | .ack id a r => Json.mkObj [("ev", Json.str "ack"), ("id", Json.str id), ("approved", Json.bool a), ("responder", consentRespJson r)]
  | .discard id => Json.mkObj [("ev", Json.str "discard"), ("id", Json.str id)]
  | .register id _ _ => Json.mkObj [("ev", Json.str "register_device"), ("id", Json.str id), ("device", Json.str PEER)]
  | .route id => Json.mkObj [("ev", Json.str "route"), ("id", Json.str id)]

def answerName : Answer → String
  | .approved => "approved" | .denied => "denied" | .timedOut => "timed_out"

def registryVectors : Json := Json.arr <| Id.run do
  let r0 : Reg := { pending := [], routes := [], delivered := [], dropped := [] }
  let mut out := #[]
  let seqs : List (List Ev) :=
    [[]] ++ alphabetEv.map (fun e => [e]) ++
    (alphabetEv.flatMap fun e1 => alphabetEv.map fun e2 => [e1, e2])
  for s in seqs do
    let (a, _) := ask r0 ID 1 s
    out := out.push (Json.mkObj [("events", Json.arr (s.map evJson).toArray),
      ("expect", Json.str (answerName a))])
  return out

def verdictJson : Verdict → Json
  | .allow u => Json.mkObj [("behavior", Json.str "allow"), ("updatedInput", Json.str u)]
  | .deny m => Json.mkObj [("behavior", Json.str "deny"), ("message", Json.str m)]

def verdictVectors : Json := Json.arr <| #[Answer.approved, .denied, .timedOut].map fun a =>
  Json.mkObj [("answer", Json.str (answerName a)), ("input_command", Json.str "touch /tmp/x"),
    ("wait_secs", Json.num 60), ("expect", verdictJson (verdict a "touch /tmp/x" 60))]

/-! ### Single-use bearer sequences -/

inductive SessRef' where | none | minted (k : Nat) | bogus
  deriving DecidableEq

structure BStep where
  pathOk : Bool := true
  cred : Cred := .good
  sess : SessRef' := .none
  method : String := "initialize"

def credName : Cred → String | .none => "none" | .good => "good" | .bad => "bad"

def runBearer (steps : List BStep) : Json := Id.run do
  let mut st : SState := { spent := false, sessions := [], fails := 0, next := 0 }
  let mut minted : List String := []
  let mut out := #[]
  for s in steps do
    let sid := match s.sess with
      | .none => none | .minted k => minted[k]? | .bogus => some "00000000-0000-4000-8000-000000000000"
    let q : SReq := { pathOk := s.pathOk, cred := s.cred, session := sid,
                      rpcErrors := s.method == "server/discover" }
    let (st', r) := serve st q
    let expect := match r with
      | .notFound => Json.mkObj [("status", Json.num 404)]
      | .locked => Json.mkObj [("status", Json.num 429)]
      | .unauthorized => Json.mkObj [("status", Json.num 401)]
      | .staleSession => Json.mkObj [("status", Json.num 404)]
      | .served none => Json.mkObj [("status", Json.num 200), ("session", Json.str "none")]
      | .served (some _) =>
        if st'.sessions.length > st.sessions.length then
          Json.mkObj [("status", Json.num 200), ("session", Json.str "new")]
        else Json.mkObj [("status", Json.num 200), ("session", Json.str "echo")]
    match r with
    | .served (some x) => if st'.sessions.length > st.sessions.length then minted := minted ++ [x] else pure ()
    | _ => pure ()
    st := st'
    out := out.push (Json.mkObj [("path_ok", Json.bool s.pathOk), ("cred", Json.str (credName s.cred)),
      ("session", match s.sess with | .none => Json.null | .minted k => Json.num k | .bogus => Json.str "bogus"),
      ("method", Json.str s.method), ("expect", expect)])
  return Json.arr out

def bearerSeqs : List (String × List BStep) :=
  [ ("discover, then initialize, then the session", [{ method := "server/discover" }, {}, { sess := .minted 0, method := "tools/list" }]),
    ("a second bearer-only request is refused", [{}, { method := "tools/list" }, { cred := .bad, method := "tools/list" }]),
    ("the session alone keeps working", [{}, { cred := .none, sess := .minted 0, method := "tools/list" }]),
    ("wrong path never reaches auth", [{ pathOk := false }, {}]),
    ("no or bad bearer first does not spend", [{ cred := .none }, { cred := .bad }, {}, { method := "tools/list" }]),
    ("stale session + bad bearer is 404, + spent bearer is 401",
      [{}, { cred := .bad, sess := .bogus, method := "tools/list" }, { sess := .bogus, method := "tools/list" }]),
    ("stale session with an unspent bearer opens the session", [{ sess := .bogus }, { sess := .minted 0, cred := .none, method := "tools/list" }]),
    ("repeated discovery never spends", [{ method := "server/discover" }, { method := "server/discover" }, {}, { method := "server/discover" }]) ]

/-- `deliversTo` / `mirrorsTo` for both bindings × {client, the initiator,
    another peer}. Device ids are the test's `Uuid::from_u128(1|2)`. -/
def DEV1 : String := "00000000-0000-0000-0000-000000000001"
def DEV2 : String := "00000000-0000-0000-0000-000000000002"

def deliveryVectors : Json := Json.arr <| Id.run do
  let mut out := #[]
  for (bn, b) in [("owner_client", Binding.ownerClient), ("device_1", Binding.device DEV1)] do
    out := out.push (Json.mkObj [("binding", Json.str bn),
      ("client", Json.bool (deliversTo b (.client true))),
      ("peer_1", Json.bool (deliversTo b (.peer DEV1 true))),
      ("peer_2", Json.bool (deliversTo b (.peer DEV2 true))),
      ("mirror_client", Json.bool (mirrorsTo b (.client true))),
      ("mirror_peer_1", Json.bool (mirrorsTo b (.peer DEV1 true)))])
  return out

def consentVectorsJson : Json :=
  Json.mkObj [("version", Json.num 1), ("route", routeVectors), ("confinement", confinementVectors),
    ("gate_check", gateVectors), ("gate_flags", flagVectors), ("registry", registryVectors),
    ("verdict", verdictVectors), ("delivery", deliveryVectors),
    ("bearer", Json.arr (bearerSeqs.map fun (n, s) => Json.mkObj [("name", Json.str n), ("steps", runBearer s)]).toArray)]

end RemoteMcp.Vectors
