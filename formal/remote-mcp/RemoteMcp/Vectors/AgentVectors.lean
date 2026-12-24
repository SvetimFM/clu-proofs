/-
  AgentVectors.lean — vectors for the parts of the agent that live in
  clud-bin and the tool crates: the on/off switch (T12), the connector asker
  and thread naming (T6), the local asker's namespace rule (T6c), and every
  tool call a grant can make (T3).

  Consumed by `agent-rs/crates/clud-bin/src/mcp_connector.rs`
  `lean_conformance`.
-/
import Lean.Data.Json
import RemoteMcp.Surface

namespace RemoteMcp.Vectors

open Lean (Json)
open RemoteMcp

def GRANT_A : String := "6f1c2a9e-0000-4000-8000-000000000001"
def GRANT_B : String := "6f1c2a9e-1111-4111-8111-111111111111"

def envs : List (Option String) :=
  [none, some "", some "  ", some "1", some "0", some "true", some "TRUE", some "False",
   some " 1 ", some "on", some "yes", some "2"]
def flags : List Flag := [.absent, .null, .bool true, .bool false, .other]

def flagJson : Flag → Json
  | .absent => Json.str "absent" | .null => Json.null
  | .bool b => Json.bool b | .other => Json.str "yes"

def switchVectors : Json := Json.arr <| Id.run do
  let mut out := #[]
  for e in envs do
    for f in flags do
      out := out.push (Json.mkObj [
        ("env", match e with | some s => Json.str s | none => Json.null),
        ("flag", flagJson f),
        ("expect", match enabledFrom e f with
          | some b => Json.bool b | none => Json.str "error")])
  return out

def askerNames : List String :=
  ["Claude", "  ChatGPT  ", "***", "Claude Desktop (beta)", "", "   ",
   String.ofList (List.replicate 108 'n'), String.ofList (List.replicate 109 'n'),
   "Kelvin K", "İstanbul", "a--b__c", String.ofList (List.replicate 60 'x')]
def askerGrants : List String :=
  [GRANT_A, GRANT_B, "6F1C2A9E-0000-4000-8000-000000000001", "6f1c2a9e-0000-4000-8000-00000000000",
   "6f1c2a9e00004000800000000000000001", "6f1c2a9e", "short", ""]

def askerVectors : Json := Json.arr <| Id.run do
  let mut out := #[]
  for n in askerNames do
    for g in askerGrants do
      out := out.push (Json.mkObj [
        ("client_name", Json.str n), ("grant_id", Json.str g),
        ("expect", match asker n g with
          | none => Json.null
          | some a => Json.mkObj [
              ("from", Json.str a.from), ("slug", Json.str (String.ofList a.slug)),
              ("thread", Json.str (String.ofList (askThreadId a.slug none))),
              ("fresh_thread", Json.str (String.ofList (askThreadId a.slug (some "f1e2d3c4".toList))))])])
  return out

def localFroms : List String :=
  ["claude-code@puck: migrating agent.db", "connector", "Connector", "connector-6f1c2a9e-claude",
   "connector 6f1c2a9e claude", "connectors team", "my connector", "connectorx", "  ", "***",
   "CONNECTOR: 6f1c2a9e-0000-4000-8000-000000000001",
   -- The assistant keys' namespace (2026-10-02), refused the same way.
   "assistant", "Assistant", "assistant-0d1c2a9e-0000-4000-8000-000000000001-even-g2",
   "Assistant 0d1c2a9e", "assistants", "my assistant", "assistantx"]

def localVectors : Json := Json.arr <| localFroms.toArray.map fun f =>
  Json.mkObj [("from", Json.str f),
    ("expect", match localSlug f with
      | none => Json.null
      | some s => Json.str (String.ofList s))]

/-! ### Tool calls (T3): grants × calls → what ran -/

structure CallCase where
  name : String
  memAction : Option String := none
  args : ConnectorArgs := { question := "how is the build going?", context := none, fresh := none,
                            timeoutMs := none, extra := false }
  /-- The extra argument's JSON key when `args.extra` (`from`, `device`, junk). -/
  extraKey : String := ""

def callCases : List CallCase :=
  [ { name := "memory", memAction := some "save" }, { name := "memory", memAction := some "search" },
    { name := "memory", memAction := some "list" }, { name := "memory", memAction := some "get" },
    { name := "memory", memAction := some "delete" },
    { name := "memory", memAction := some "pin_core" }, { name := "memory", memAction := some "SAVE" },
    { name := "memory", memAction := none },
    { name := "ask_clu" },
    { name := "ask_clu", args := { question := "q", context := none, fresh := some true, timeoutMs := some 5000, extra := false } },
    { name := "ask_clu", args := { question := "q", context := none, fresh := none, timeoutMs := none, extra := true }, extraKey := "from" },
    { name := "ask_clu", args := { question := "q", context := none, fresh := none, timeoutMs := none, extra := true }, extraKey := "device" },
    { name := "ask_clu", args := { question := "q", context := none, fresh := none, timeoutMs := none, extra := true }, extraKey := "sudo" },
    { name := "ask_clu", args := { question := "   ", context := none, fresh := none, timeoutMs := none, extra := false } },
    { name := "memory_safe", memAction := some "list" }, { name := "run_on_device" },
    { name := "terminal" }, { name := "file" }, { name := "Memory", memAction := some "list" } ]

structure GrantCase where
  scope : String
  clientName : String
  grantId : String
  /-- The owner's edit; `none` = the permissions the scopes give. -/
  edited : Option Acl := none

def grantCases : List GrantCase :=
  [ ⟨"mcp:memory mcp:ask", "Claude", GRANT_A, none⟩, ⟨"mcp:memory", "Claude", GRANT_A, none⟩,
    ⟨"mcp:ask", "ChatGPT", GRANT_B, none⟩, ⟨"", "Claude", GRANT_A, none⟩,
    ⟨"mcp:admin", "Claude", GRANT_A, none⟩, ⟨"mcp:memory mcp:ask", "Claude", "not-a-uuid", none⟩,
    -- narrowed: read only, write only, nothing
    ⟨"mcp:memory mcp:ask", "Claude", GRANT_A, some ⟨true, false, false, false⟩⟩,
    ⟨"mcp:memory mcp:ask", "Claude", GRANT_A, some ⟨false, true, false, false⟩⟩,
    ⟨"mcp:memory mcp:ask", "Claude", GRANT_A, some ⟨false, false, false, false⟩⟩,
    -- widened past the scopes
    ⟨"mcp:memory", "Claude", GRANT_A, some ⟨true, true, true, false⟩⟩,
    ⟨"mcp:ask", "ChatGPT", GRANT_B, some ⟨true, false, true, false⟩⟩,
    -- widened, but the grant cannot name an asker: the tool stays withheld
    ⟨"mcp:memory", "Claude", "not-a-uuid", some ⟨true, true, true, false⟩⟩ ]

def grantOf (g : GrantCase) : Grant :=
  { clientName := g.clientName, grantId := g.grantId, scopes := parseScopes g.scope,
    acl := g.edited.getD (Acl.ofScopes (parseScopes g.scope)) }

def permsJson (a : Acl) : Json :=
  Json.mkObj [("memory_read", Json.bool a.memRead), ("memory_write", Json.bool a.memWrite),
    ("ask_clu", Json.bool a.ask), ("clu_chat", Json.bool a.chat)]

def callResultJson : Resp → Json
  | .servedMemory a => Json.mkObj [("kind", Json.str "served_memory"), ("action", Json.str a)]
  | .servedAsk r => Json.mkObj [("kind", Json.str "served_ask"), ("from", Json.str r.from),
      ("slug", Json.str (String.ofList r.slug)), ("fresh", Json.bool r.fresh)]
  | .toolRefused _ => Json.mkObj [("kind", Json.str "refused")]
  | .unknownTool => Json.mkObj [("kind", Json.str "unknown_tool")]
  | _ => Json.mkObj [("kind", Json.str "other")]

def callVectors : Json := Json.arr <| Id.run do
  let mut out := #[]
  for g in grantCases do
    for c in callCases do
      let args := Json.mkObj <|
        (match c.memAction with | some a => [("action", Json.str a)] | none => []) ++
        (if c.name == "memory" || c.name == "memory_safe" || c.name == "Memory" then
          (if c.memAction == some "save" then [("content", Json.str "prefers tabs")]
           else if c.memAction == some "search" then [("query", Json.str "tabs")]
           else if c.memAction == some "get" then [("id", Json.str "$memory")] else [])
         else [("question", Json.str c.args.question)] ++
          (match c.args.fresh with | some b => [("fresh", Json.bool b)] | none => []) ++
          (match c.args.timeoutMs with | some t => [("timeoutMs", Json.num t)] | none => []) ++
          (if c.args.extra then [(c.extraKey, Json.str "puck")] else []))
      out := out.push (Json.mkObj [
        ("scope", Json.str g.scope), ("client_name", Json.str g.clientName), ("grant_id", Json.str g.grantId),
        ("edited", Json.bool g.edited.isSome), ("acl", permsJson (grantOf g).acl),
        ("tool", Json.str c.name), ("args", args),
        ("tools", Json.arr ((toolsFor (grantOf g)).map (Json.str ∘ Tool.name)).toArray),
        ("expect", callResultJson (callTool (grantOf g) c.name c.memAction c.args))])
  return out

def agentVectorsJson : Json :=
  Json.mkObj [("version", Json.num 1), ("switch", switchVectors), ("asker", askerVectors),
              ("local_asker", localVectors), ("calls", callVectors)]

end RemoteMcp.Vectors
