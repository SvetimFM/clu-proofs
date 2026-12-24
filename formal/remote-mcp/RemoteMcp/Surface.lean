/-
  Surface.lean — the agent's connector MCP surface, the loopback bearer check,
  and the on/off switch.

  v2: the surface no longer verifies a JWT. It asks a TOKEN AUTHORITY
  (`auth`, below: the device AS's store lookup, `RemoteMcp.Dev.authority`)
  what a bearer means. Everything after that answer is the v1 surface,
  unchanged (spec v2 §3.2: "`ConnectorServer` (v1 surface unchanged) with a
  token authority that looks the bearer up in the local store").

  Mirrors:
  * `ConnectorServer::handle_inner` / `handle_post` / `touch_session` /
    `create_session` (clud-mcp-server-core/src/connector.rs);
  * `tools_for_grant` (clud-bin/src/mcp_connector.rs) with the memory tool
    registered by `register_external_memory` (the SAFE verbs: `save`,
    `search`, `list`, `get` — clud-mcp-tools-batch-1/src/memories.rs) and the
    connector `ask_clu` (batch-2);
  * `BearerToken::check` + `check_bearer` (clud-mcp-server-core/src/auth.rs,
    server.rs) — the loopback server's credential;
  * `enabled_from` (clud-bin/src/mcp_connector.rs) — the per-machine switch.

  Not modelled here (and not a decision point for any theorem): session idle
  expiry and the `MAX_SESSIONS` eviction (both only make MORE requests fail),
  body-size / JSON-RPC-version refusals, SSE framing.
-/
import RemoteMcp.Asker

namespace RemoteMcp

inductive Tool where
  | memory
  | askClu
  deriving DecidableEq, Repr

def Tool.name : Tool → String
  | .memory => "memory"
  | .askClu => "ask_clu"

/-- `MEMORY_SAFE_ACTIONS`. -/
def MEMORY_SAFE : List String := ["save", "search", "list", "get"]

/-- Whether a grant's permissions let `memory` run `action`: `save` is a
    write, the other three are reads (`MemoryTool::call`). -/
def Acl.permitsMemory (a : Acl) (action : String) : Bool :=
  if action == "save" then a.memWrite else a.memRead

/-- `tools_for_grant`: decided by the grant's PERMISSIONS as they stand now,
    never by its scopes (those only seed the permissions of a new grant).
    `memory` iff it may read or write memory; `ask_clu` iff it may ask AND the
    grant can name an asker (`ConnectorAsker::new` succeeds — otherwise the
    tool is withheld, never invented). Nothing else, ever. -/
def toolsFor (g : Grant) : List Tool :=
  (if g.acl.memRead || g.acl.memWrite then [Tool.memory] else []) ++
  (if g.acl.ask && (asker g.clientName g.grantId).isSome then [Tool.askClu] else [])

/-- The JSON-RPC call inside a POST. `toolsCall` carries the tool name as the
    caller wrote it (any string) and the argument features the handlers read. -/
inductive Rpc where
  | initialize
  | toolsList
  | toolsCall (name : String) (memAction : Option String) (askArgs : ConnectorArgs)
  | notification
  | other (method : String)
  deriving DecidableEq, Repr

inductive HttpMethod where
  | post | get | delete | options | other
  deriving DecidableEq, Repr

/-- A token authority: what the bearer (the opaque secret, `none` = no
    `Authorization` header) means on this device right now. -/
abbrev Authority := Option Nat → Except Rejection Grant

structure Req where
  method : HttpMethod
  /-- The bearer secret presented (the wire form is `cca_…`). -/
  auth : Option Nat
  session : Option String
  rpc : Rpc
  deriving DecidableEq, Repr

/-- What a request came to. `served` = the call reached the memory store or
    the ask runner — i.e. something happened on the machine. -/
inductive Resp where
  | noContent
  | unauthorized (why : Rejection)
  | sessionNotFound
  | methodNotAllowed
  | accepted
  | deleted
  | initialized (sid : String)
  | listed (tools : List Tool)
  | unknownTool
  | toolRefused (why : String)
  | servedMemory (action : String)
  | servedAsk (req : AskReq)
  | otherRpc
  deriving DecidableEq, Repr

/-- The surface's state: live sessions (id → grant id), and a counter for
    fresh ids (the real ones are v4 UUIDs). -/
structure SurfaceState where
  sessions : List (String × String)
  next : Nat
  deriving DecidableEq, Repr

/-- `touch_session`: live AND minted under this grant. -/
def sessionOk (st : SurfaceState) (sid grantId : String) : Bool :=
  match st.sessions.find? (·.1 == sid) with
  | some (_, g) => g == grantId
  | none => false

/-- `dispatch_rpc` over the grant's registry, for `tools/call`. -/
def callTool (g : Grant) (name : String) (memAction : Option String) (args : ConnectorArgs) : Resp :=
  let tools := toolsFor g
  if name == "memory" && tools.contains .memory then
    match memAction with
    | some a =>
      if !MEMORY_SAFE.contains a then .toolRefused "memory does not support this action"
      else if !g.acl.permitsMemory a then .toolRefused "not permitted for this connection's ACL"
      else .servedMemory a
    | none => .toolRefused "invalid arguments"
  else if name == "ask_clu" && tools.contains .askClu then
    match asker g.clientName g.grantId with
    | none => .unknownTool  -- unreachable: `toolsFor` only lists it when this is `some`
    | some a =>
      match buildConnectorRequest args a with
      | .ok r => .servedAsk r
      | .error e => .toolRefused e
  else .unknownTool

/-- `ConnectorServer::handle` over the token authority `auth`. -/
def handle (auth : Authority) (st : SurfaceState) (req : Req) : SurfaceState × Resp :=
  if req.method == .options then (st, .noContent) else
  match auth req.auth with
  | .error why => (st, .unauthorized why)
  | .ok g =>
  if (match req.session with | some sid => !sessionOk st sid g.grantId | none => false)
  then (st, .sessionNotFound) else
  match req.method with
  | .get => (st, .methodNotAllowed)
  | .delete =>
    ({ st with sessions := match req.session with
                | some sid => st.sessions.filter (·.1 != sid)
                | none => st.sessions }, .deleted)
  | .post =>
    match req.rpc with
    | .notification => (st, .accepted)
    | .initialize =>
      match req.session with
      | some sid => (st, .initialized sid)
      | none =>
        let sid := "s" ++ toString st.next
        ({ sessions := st.sessions ++ [(sid, g.grantId)], next := st.next + 1 }, .initialized sid)
    | .toolsList => (st, .listed (toolsFor g))
    | .toolsCall name a args => (st, callTool g name a args)
    | .other _ => (st, .otherRpc)
  | _ => (st, .methodNotAllowed)

def Resp.served : Resp → Bool
  | .servedMemory _ => true
  | .servedAsk _ => true
  | .listed _ => true
  | .initialized _ => true
  | _ => false

/-! ### The loopback bearer (auth.rs) -/

def isHexDigit (c : Char) : Bool :=
  ('0' ≤ c && c ≤ '9') || ('a' ≤ c && c ≤ 'f') || ('A' ≤ c && c ≤ 'F')

/-- A loopback token as `BearerToken::generate` / `parse` accept it: at least
    32 chars, all hex digits. -/
def loopbackTokenOk (stored : List Char) : Bool :=
  stored.length ≥ 32 && stored.all isHexDigit

/-- `BearerToken::check`: byte-equal (constant time). -/
def loopbackAccepts (stored cand : List Char) : Bool := cand == stored

/-- The access-token prefix (spec v2 §3.2: `cca_` + 43 base64url). -/
def ACCESS_PREFIX : List Char := "cca_".toList

/-- The connector's acceptance of a RAW bearer string: it must carry the
    `cca_` prefix; the rest is hashed and looked up (`lookup` — any function,
    since the hash is not the point) and the authority decides. -/
def connectorAcceptsRaw (auth : Authority) (lookup : List Char → Option Nat) (cand : List Char) :
    Bool :=
  if ACCESS_PREFIX.isPrefixOf cand then
    match auth (lookup (cand.drop ACCESS_PREFIX.length)) with
    | .ok _ => true
    | .error _ => false
  else false

/-! ### The switch (`enabled_from`) -/

/-- `config.mcpConnector` as JSON. -/
inductive Flag where
  | absent | null | bool (b : Bool) | other
  deriving DecidableEq, Repr

def lowerAscii (s : String) : String := String.ofList (s.toList.map Char.toLower)

/-- `enabled_from(env, flag)`; `none` = the `Err` arm. -/
def enabledFrom (env : Option String) (flag : Flag) : Option Bool :=
  let raw := env.map (fun e => String.ofList (rustTrim e.toList))
  match raw with
  | some v =>
    if v.isEmpty then
      match flag with
      | .absent | .null => some false
      | .bool b => some b
      | .other => none
    else if v == "1" then some true
    else if v == "0" then some false
    else if lowerAscii v == "true" then some true
    else if lowerAscii v == "false" then some false
    else none
  | none =>
    match flag with
    | .absent | .null => some false
    | .bool b => some b
    | .other => none

/-- What the supervisor does with the switch: an error is OFF. -/
def switchOn (env : Option String) (flag : Flag) : Bool :=
  enabledFrom env flag == some true

/-- Request delivery: the link exists only while the switch (as last polled)
    is on; with no link there is no stream, so no request reaches the AS or
    the surface at all. -/
def deliver (auth : Authority) (env : Option String) (flag : Flag) (st : SurfaceState)
    (req : Req) : Option (SurfaceState × Resp) :=
  if switchOn env flag then some (handle auth st req) else none

end RemoteMcp
