/-
  AssistantVectors.lean — vectors for the assistant endpoint, computed by
  `RemoteMcp.Assistant`:

  * `well_formed` → `assistant_keys::well_formed`
  * `route`       → `channel::assistant_route`
  * `refusing`    → `approval_bridge::RefusingAsker` + the assistant
                     endpoint's `ApprovalTool::call` verdicts
  * `asker`       → `AssistantAsker::new` (clud-mcp-tools-batch-2)
  * `sessions`    → `assistant_endpoint::AssistantEndpoint` over call /
                     finish / mutate sequences (one turn per key, delivery,
                     withdrawal). `claim` (concurrent waiters) and `stop` (a
                     revoke / switch-off, after which the key's calls are
                     401/503 rather than modelled answers) are the model's;
                     the endpoint's own tests drive them.

  Consumed by `agent-rs/crates/clud-bin/src/assistant_endpoint.rs`
  `lean_conformance` (and the batch-2 asker test). The local asker's
  namespace cases for the assistant prefix ride `agent_vectors.json`
  `local_asker`.
-/
import Lean.Data.Json
import RemoteMcp.Assistant
import RemoteMcp.Vectors.ConsentVectors

namespace RemoteMcp.Vectors

open Lean (Json)
open RemoteMcp RemoteMcp.Consent RemoteMcp.Assistant

def KEY_OK : String := "cak_" ++ String.ofList (List.replicate 43 'A')

def keyCandidates : List String :=
  [ KEY_OK,
    "cak_" ++ String.ofList (List.replicate 21 'a') ++ "-_" ++ String.ofList (List.replicate 20 '9'),
    "cak_" ++ String.ofList (List.replicate 42 'A'),
    "cak_" ++ String.ofList (List.replicate 44 'A'),
    "cca_" ++ String.ofList (List.replicate 43 'A'),
    "ccr_" ++ String.ofList (List.replicate 43 'A'),
    "CAK_" ++ String.ofList (List.replicate 43 'A'),
    "cak_" ++ String.ofList (List.replicate 42 'A') ++ "=",
    "cak_" ++ String.ofList (List.replicate 42 'A') ++ " ",
    "cak_" ++ String.ofList (List.replicate 42 'A') ++ "é",
    String.ofList (List.replicate 64 'a'),
    "", "cak_" ]

def wellFormedVectors : Json := Json.arr <| keyCandidates.toArray.map fun c =>
  Json.mkObj [("candidate", Json.str c), ("expect", Json.bool (wellFormed c.toList))]

def aRouteName : ARoute → String
  | .bridged => "Bridged" | .toolless => "Toolless" | .refused => "Refused"

def assistantRouteVectors : Json := Json.arr <| buckets.toArray.map fun b =>
  Json.mkObj [("bucket", Json.str (bucketName b)), ("expect", Json.str (aRouteName (assistantRoute b)))]

def refusingTools : List String :=
  [ "mcp__clu_approval__memory", "mcp__clu_approval__approve", "mcp__clu_approval__memoryx",
    "mcp__cluterm__memory", "mcp__cluterm__terminal", "mcp__cluterm__dashboard", "Bash", "Write",
    "Edit", "NotebookEdit", "WebFetch", "WebSearch", "Read", "Task", "memory", "" ]

def refusingVectors : Json := Json.arr <| refusingTools.toArray.map fun t =>
  Json.mkObj [("tool_name", Json.str t),
    ("expect", match assistantToolCall (some t) (some "{}") with
      | .allow _ => Json.mkObj [("behavior", Json.str "allow")]
      | .deny m => Json.mkObj [("behavior", Json.str "deny"), ("message", Json.str m)])]

def KEY_A : String := "0d1c2a9e-0000-4000-8000-000000000001"

def assistantAskerVectors : Json := Json.arr <| Id.run do
  let mut out := #[]
  for n in ["Even G2", "  Even G2  ", "***", "", "   ", String.ofList (List.replicate 108 'n'),
            String.ofList (List.replicate 109 'n'), "İstanbul"] do
    for k in [KEY_A, "0d1c2a9e-1111-4111-8111-111111111111", "0D1C2A9E-0000-4000-8000-000000000001",
              "0d1c2a9e", ""] do
      out := out.push (Json.mkObj [
        ("label", Json.str n), ("key_id", Json.str k),
        ("expect", match assistantAsker n k with
          | none => Json.null
          | some a => Json.mkObj [
              ("from", Json.str a.from), ("slug", Json.str (String.ofList a.slug)),
              ("thread", Json.str (String.ofList (askThreadId a.slug none)))])])
  return out

def outJson : Out → Json
  | .answered i => Json.mkObj [("kind", Json.str "answered"), ("turn", Json.num i)]
  | .stillWorking => Json.mkObj [("kind", Json.str "still_working")]
  | .busy => Json.mkObj [("kind", Json.str "busy")]
  | .delivered i => Json.mkObj [("kind", Json.str "delivered"), ("turn", Json.num i)]
  | .led p now => Json.mkObj [("kind", Json.str "led"), ("prev", Json.num p),
      ("now", match now with | some i => Json.num i | none => Json.null)]
  | .withdrawn => Json.mkObj [("kind", Json.str "withdrawn")]
  | .nothing => Json.mkObj [("kind", Json.str "nothing")]

def sessEvJson : Assistant.Ev → Json
  | .call r t => Json.mkObj [("ev", Json.str "call"), ("result", Json.bool r), ("in_time", Json.bool t)]
  | .finish => Json.mkObj [("ev", Json.str "finish")]
  | .mutate => Json.mkObj [("ev", Json.str "mutate")]
  | .claim id => Json.mkObj [("ev", Json.str "claim"), ("turn", Json.num id)]
  | .stop => Json.mkObj [("ev", Json.str "stop")]

def traceOuts : Sess → List Assistant.Ev → List Json
  | _, [] => []
  | s, e :: es => outJson (stepS s e).2 :: traceOuts (stepS s e).1 es

def traces : List (List Assistant.Ev) :=
  [ [.call false true],
    [.call false false, .finish, .call true true],
    [.call false false, .call true true],
    [.call false false, .call true false, .finish, .call true false],
    [.call false false, .call false true, .finish, .call false true],
    [.call false false, .finish, .call false false, .call true true],
    [.call true true],
    [.call false false, .finish, .call true true, .call true true],
    [.call false false, .call false false, .call true false, .finish, .call false true, .call true true],
    [.finish, .call false true, .finish],
    -- A mutation of the key's thread withdraws the parked result…
    [.call false false, .finish, .mutate, .call true true],
    [.call false false, .finish, .mutate, .call false true],
    -- …and the running one, whoever waits on it.
    [.call false false, .mutate, .call true true],
    [.call false false, .mutate, .finish, .call true true],
    [.call false false, .mutate, .call true false, .finish, .call false true],
    -- A lead delivered, then the new turn withdrawn.
    [.call false false, .finish, .call false false, .mutate, .finish, .call true true],
    -- A mutation with nothing pending changes nothing.
    [.mutate, .call false true, .call true true] ]

def sessionVectors : Json := Json.arr <| traces.toArray.map fun es =>
  Json.mkObj [("events", Json.arr (es.map sessEvJson).toArray),
    ("expect", Json.arr (traceOuts Sess.init es).toArray)]

def assistantVectorsJson : Json :=
  Json.mkObj [("version", Json.num 1), ("well_formed", wellFormedVectors),
    ("route", assistantRouteVectors), ("refusing", refusingVectors),
    ("asker", assistantAskerVectors), ("sessions", sessionVectors)]

end RemoteMcp.Vectors
