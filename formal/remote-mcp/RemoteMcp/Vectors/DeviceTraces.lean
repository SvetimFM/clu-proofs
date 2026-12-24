/-
  DeviceTraces.lean — implementation-neutral conformance vectors for the v2
  device authorization server, its consent channel and the `/mcp` token
  authority, computed by running `RemoteMcp.Dev.step` on the deployment of
  `Common.lean`.

  Every step is an HTTP request (method, path, query / form / JSON body,
  bearer) or a channel event (a consent answer from a named responder, a
  clock tick, a CLI revoke), with the HTTP status / OAuth error / body fields
  the device must produce, and after it what the store must then look like
  from the outside (how many grants `cluterm connector grants` lists, which
  access tokens `/mcp` accepts, which refresh tokens are still redeemable).
  Secrets are symbolic references (`$code[0]`, `$access[1]`, …: the k-th
  value of that kind the device minted in this trace, `$unknown` = a value
  it never minted); the harness keeps the real values it received and
  substitutes them. README.md documents the schema.
-/
import Lean.Data.Json
import RemoteMcp.Vectors.Common

namespace RemoteMcp.Vectors.Device

open Lean (Json)
open RemoteMcp RemoteMcp.Dev

/-! ## References -/

inductive Ref where
  | client (k : Nat)
  | request (k : Nat)
  | code (k : Nat)
  | access (k : Nat)
  | refresh (k : Nat)
  | grant (k : Nat)
  | corr (k : Nat)
  | cookie (k : Nat)
  | unknown
  deriving DecidableEq, Repr

def Ref.render : Ref → String
  | .client k => s!"$client[{k}]"
  | .request k => s!"$request[{k}]"
  | .code k => s!"$code[{k}]"
  | .access k => s!"$access[{k}]"
  | .refresh k => s!"$refresh[{k}]"
  | .grant k => s!"$grant[{k}]"
  | .corr k => s!"$corr[{k}]"
  | .cookie k => s!"$cookie[{k}]"
  | .unknown => "$unknown"

/-- What the device minted so far, by kind, in order. -/
structure Minted where
  clients : List Nat := []
  requests : List Nat := []
  codes : List Nat := []
  access : List Nat := []
  refresh : List Nat := []
  grants : List Nat := []
  corrs : List Nat := []
  cookies : List Nat := []
  sessions : List String := []

def UNKNOWN : Nat := 999999999

def Minted.value (m : Minted) : Ref → Nat
  | .client k => m.clients.getD k UNKNOWN
  | .request k => m.requests.getD k UNKNOWN
  | .code k => m.codes.getD k UNKNOWN
  | .access k => m.access.getD k UNKNOWN
  | .refresh k => m.refresh.getD k UNKNOWN
  | .grant k => m.grants.getD k UNKNOWN
  | .corr k => m.corrs.getD k UNKNOWN
  | .cookie k => m.cookies.getD k UNKNOWN
  | .unknown => UNKNOWN

def idxOf (xs : List Nat) (x : Nat) : Option Nat := xs.findIdx? (· == x)

/-- The reference a raw value renders as (whatever kind it really is). -/
def Minted.refOf (m : Minted) (x : Nat) : String :=
  match idxOf m.clients x with
  | some k => (Ref.client k).render
  | none => match idxOf m.requests x with
  | some k => (Ref.request k).render
  | none => match idxOf m.codes x with
  | some k => (Ref.code k).render
  | none => match idxOf m.access x with
  | some k => (Ref.access k).render
  | none => match idxOf m.refresh x with
  | some k => (Ref.refresh k).render
  | none => match idxOf m.grants x with
  | some k => (Ref.grant k).render
  | none => match idxOf m.corrs x with
  | some k => (Ref.corr k).render
  | none => match idxOf m.cookies x with
  | some k => (Ref.cookie k).render
  | none => Ref.unknown.render

/-- Record what a step minted (new rows between pre- and post-state). -/
def Minted.update (m : Minted) (s s' : State) (o : Outcome) : Minted :=
  let newIds {α} (f : State → List α) (id : α → Nat) : List Nat :=
    ((f s').map id).filter (fun x => !((f s).map id).contains x)
  let toks (k : Kind) : List Nat :=
    ((s'.tokens.filter (·.kind == k)).map (·.tok)).filter
      (fun x => !((s.tokens.filter (·.kind == k)).map (·.tok)).contains x)
  { clients := m.clients ++ newIds (·.clients) (·.id),
    requests := m.requests ++ newIds (·.pending) (·.id),
    codes := m.codes ++ newIds (·.codes) (·.code),
    access := m.access ++ toks .access,
    refresh := m.refresh ++ toks .refresh,
    grants := m.grants ++ newIds (·.grants) (·.id),
    corrs := m.corrs ++ newIds (·.pending) (·.corr),
    cookies := m.cookies ++ newIds (·.pending) (·.cookie),
    sessions := m.sessions ++ (match o with
      | .mcp (.initialized sid) => if s'.sessions.length > s.sessions.length then [sid] else []
      | _ => []) }

/-! ## Step specifications -/

inductive Who where
  | client (n : Nat)
  | adv
  deriving DecidableEq, Repr

def Who.party : Who → Party
  | .client n => .client n
  | .adv => .adv

def Who.name : Who → String
  | .client n => s!"client:{n}"
  | .adv => "adversary"

inductive SessRef where
  | none
  | minted (k : Nat)
  | bogus
  deriving DecidableEq, Repr

structure AuthzSpec where
  client : Option Ref := some (.client 0)
  redirect : Option String := some R1
  responseType : Option String := some "code"
  challenge : Option String := some "S256(v1)"
  method : Option String := some "S256"
  scope : Option String := none
  resource : Option String := none
  state : Option String := some "st1"

inductive Spec where
  | register (who : Who) (redirects : List String) (name : Option String)
  | authorize (who : Who) (a : AuthzSpec) (entitled : Bool)
  | status (who : Who) (req : Ref) (cookie : Option Ref)
  | tokenCode (who : Who) (code : Option Ref) (verifier redirect : Option String) (client : Option Ref)
      (resource : Option String)
  | tokenRefresh (who : Who) (rt : Option Ref) (client : Option Ref) (entitled : Bool)
  | revoke (who : Who) (tok : Ref)
  | mcp (who : Who) (method : HttpMethod) (bearer : Option Ref) (session : SessRef) (rpc : Rpc)
  | answer (corr : Ref) (approve : Bool) (by_ : Responder)
  | cliRevoke (grant : Ref)
  | setAcl (grant : Ref) (acl : Acl)
  | allowNew (minutes : Nat)
  | closeWindow
  | sweep
  | tick (dt : Nat)
  | relay
  | acme

def sessionId (m : Minted) : SessRef → Option String
  | .none => none
  | .minted k => m.sessions[k]?
  | .bogus => some "not-a-session"

def Spec.act (m : Minted) : Spec → Act
  | .register w rs n => .http w.party (.register rs n)
  | .authorize w a e => .http w.party (.authorize
      { client := a.client.map m.value, redirect := a.redirect, responseType := a.responseType,
        challenge := a.challenge, method := a.method, scope := a.scope, resource := a.resource,
        state := a.state } e)
  | .status w r c => .http w.party (.status (m.value r) (c.map m.value))
  | .tokenCode w c v r cl res => .http w.party (.tokenCode (c.map m.value) v r (cl.map m.value) res)
  | .tokenRefresh w t cl e => .http w.party (.tokenRefresh (t.map m.value) (cl.map m.value) e)
  | .revoke w t => .http w.party (.revoke (m.value t))
  | .mcp w meth b sess rpc => .http w.party (.mcp
      { method := meth, auth := b.map m.value, session := sessionId m sess, rpc := rpc })
  | .answer r ap by_ => .answer (m.value r) ap by_
  | .cliRevoke g => .ownerRevoke (m.value g)
  | .setAcl g acl => .ownerSetAcl (m.value g) acl
  | .tick dt => .tick dt
  | .relay => .relay
  | .acme => .acme
  | .allowNew n => .allowNew n
  | .closeWindow => .closeWindow
  | .sweep => .sweep

/-! ## JSON of requests -/

def optS (o : Option String) : Json := match o with | some s => Json.str s | none => Json.null

def obj (fields : List (String × Option Json)) : Json :=
  Json.mkObj (fields.filterMap fun (k, v) => v.map (k, ·))

def some' (s : Option String) : Option Json := s.map Json.str
def refJ (r : Option Ref) : Option Json := r.map (Json.str ∘ Ref.render)

def responderName : Responder → String
  | .ownerClient => "owner_client"
  | .peer d => s!"peer:{d}"
  | .unadmittedClient => "unadmitted_client"
  | .unverifiedPeer d => s!"unverified_peer:{d}"
  | .deviceBoundClient => "device_bound_client"
  | .server => "server"
  | .relay => "relay"

def methodName : HttpMethod → String
  | .post => "POST" | .get => "GET" | .delete => "DELETE" | .options => "OPTIONS" | .other => "PUT"

def rpcJson : Rpc → Json
  | .initialize => Json.mkObj [("method", Json.str "initialize")]
  | .toolsList => Json.mkObj [("method", Json.str "tools/list")]
  | .notification => Json.mkObj [("method", Json.str "notifications/initialized")]
  | .other meth => Json.mkObj [("method", Json.str meth)]
  | .toolsCall n ma args =>
    let a : List (String × Json) :=
      (match ma with | some x => [("action", Json.str x)] | none => []) ++
      (if n == "ask_clu" then [("question", Json.str args.question)] else
        if ma == some "save" then [("content", Json.str "prefers tabs")]
        else if ma == some "search" then [("query", Json.str "tabs")]
        -- `$memory`: a memory the device holds (the harness knows its id)
        else if ma == some "get" then [("id", Json.str "$memory")] else [])
    Json.mkObj [("method", Json.str "tools/call"),
      ("params", Json.mkObj [("name", Json.str n), ("arguments", Json.mkObj a)])]

def sessJ : SessRef → Option Json
  | .none => none
  | .minted k => some (Json.str s!"$session[{k}]")
  | .bogus => some (Json.str "bogus")

def Spec.actor : Spec → String
  | .register w _ _ | .authorize w _ _ | .status w _ _ | .tokenCode w _ _ _ _ _
  | .tokenRefresh w _ _ _ | .revoke w _ | .mcp w _ _ _ _ => w.name
  | .answer _ _ r => responderName r
  | .cliRevoke _ | .setAcl _ _ | .allowNew _ | .closeWindow => "owner_cli"
  | .sweep => "sweep_timer"
  | .tick _ => "clock"
  | .relay => "relay"
  | .acme => "server"

def aclJson (a : Acl) : Json :=
  Json.mkObj [("memory_read", Json.bool a.memRead), ("memory_write", Json.bool a.memWrite),
    ("ask_clu", Json.bool a.ask), ("clu_chat", Json.bool a.chat)]

def Spec.request : Spec → Json
  | .register _ rs n => obj [("kind", some' "http"), ("method", some' "POST"),
      ("path", some' "/oauth/register"),
      ("json", some (obj [("redirect_uris", some (Json.arr (rs.map Json.str).toArray)),
                          ("client_name", some' n)]))]
  | .authorize _ a e => obj [("kind", some' "http"), ("method", some' "GET"),
      ("path", some' "/oauth/authorize"),
      ("query", some (obj [("response_type", some' a.responseType), ("client_id", refJ a.client),
        ("redirect_uri", some' a.redirect), ("code_challenge", some' a.challenge),
        ("code_challenge_method", some' a.method), ("scope", some' a.scope),
        ("resource", some' a.resource), ("state", some' a.state)])),
      ("entitlement", some (Json.bool e))]
  | .status _ r c => obj [("kind", some' "http"), ("method", some' "GET"),
      ("path", some' "/oauth/authorize/status"),
      ("query", some (obj [("request", some (Json.str r.render))])), ("cookie", refJ c)]
  | .tokenCode _ c v r cl res => obj [("kind", some' "http"), ("method", some' "POST"),
      ("path", some' "/oauth/token"),
      ("form", some (obj [("grant_type", some' (some "authorization_code")), ("code", refJ c),
        ("code_verifier", some' v), ("redirect_uri", some' r), ("client_id", refJ cl),
        ("resource", some' res)]))]
  | .tokenRefresh _ t cl e => obj [("kind", some' "http"), ("method", some' "POST"),
      ("path", some' "/oauth/token"),
      ("form", some (obj [("grant_type", some' (some "refresh_token")), ("refresh_token", refJ t),
        ("client_id", refJ cl)])),
      ("entitlement", some (Json.bool e))]
  | .revoke _ t => obj [("kind", some' "http"), ("method", some' "POST"), ("path", some' "/oauth/revoke"),
      ("form", some (obj [("token", some (Json.str t.render))]))]
  | .mcp _ meth b sess rpc => obj [("kind", some' "http"), ("method", some' (some (methodName meth))),
      ("path", some' "/mcp"), ("bearer", refJ b), ("session", sessJ sess),
      ("rpc", if meth == .post then some (rpcJson rpc) else none)]
  | .answer r ap _ => obj [("kind", some' "consent"), ("correlation", some (Json.str r.render)),
      ("approve", some (Json.bool ap))]
  | .cliRevoke g => obj [("kind", some' "cli_revoke"), ("grant", some (Json.str g.render))]
  | .setAcl g acl => obj [("kind", some' "set_permissions"), ("grant", some (Json.str g.render)),
      ("acl", some (aclJson acl))]
  | .tick dt => obj [("kind", some' "tick"), ("seconds", some (Json.num dt))]
  | .relay => obj [("kind", some' "relay")]
  | .acme => obj [("kind", some' "acme")]
  | .allowNew n => obj [("kind", some' "cli_allow_new"), ("minutes", some (Json.num n))]
  | .closeWindow => obj [("kind", some' "cli_close_window")]
  | .sweep => obj [("kind", some' "sweep")]

/-! ## JSON of outcomes -/

def toolName : Tool → String := Tool.name

def respJson : Resp → Json
  | .noContent => Json.mkObj [("status", Json.num 204)]
  | .unauthorized _ => Json.mkObj [("status", Json.num 401), ("www_authenticate", Json.bool true)]
  | .sessionNotFound => Json.mkObj [("status", Json.num 404)]
  | .methodNotAllowed => Json.mkObj [("status", Json.num 405)]
  | .accepted => Json.mkObj [("status", Json.num 202)]
  | .deleted => Json.mkObj [("status", Json.num 200), ("kind", Json.str "deleted")]
  | .initialized _ => Json.mkObj [("status", Json.num 200), ("kind", Json.str "initialized")]
  | .listed ts => Json.mkObj [("status", Json.num 200), ("kind", Json.str "listed"),
      ("tools", Json.arr (ts.map (Json.str ∘ toolName)).toArray)]
  | .unknownTool => Json.mkObj [("status", Json.num 200), ("kind", Json.str "unknown_tool")]
  | .toolRefused _ => Json.mkObj [("status", Json.num 200), ("kind", Json.str "tool_refused")]
  | .servedMemory a => Json.mkObj [("status", Json.num 200), ("kind", Json.str "served_memory"),
      ("action", Json.str a)]
  | .servedAsk r => Json.mkObj [("status", Json.num 200), ("kind", Json.str "served_ask"),
      ("from", Json.str r.from), ("thread", Json.str (String.ofList (askThreadId r.slug none)))]
  | .otherRpc => Json.mkObj [("status", Json.num 200), ("kind", Json.str "other")]

/-- The redirect a pending request resolves to. -/
def pendingOf (s : State) (id : Nat) : Option PendingRow := s.pending.find? (·.id == id)

/-- §8.2: the push leg (APNs, only when no client is attached) is generic;
    `<device name>` is the device's name. -/
def PUSH_TITLE : String := "A chatbot wants to connect"
def PUSH_BODY : String := "Open CluTerm to review a connection request for <device name>."

def outcomeJson (s s' : State) (m' : Minted) (a : Act) : Outcome → Json
  | .registered c => Json.mkObj [("status", Json.num 201), ("client_id", Json.str (m'.refOf c))]
  | .registerError st e => Json.mkObj [("status", Json.num st), ("error", Json.str e)]
  | .pageError => Json.mkObj [("status", Json.num 400), ("redirect", Json.bool false)]
  | .redirectError e d =>
    let (base, st) := match a with
      | .http _ (.authorize q _) => (q.redirect.getD "", q.state)
      | _ => ("", none)
    Json.mkObj [("status", Json.num 302), ("location", obj [("base", some (Json.str base)),
      ("error", some (Json.str e)), ("error_description", some' d), ("state", some' st)])]
  | .consentPage id =>
    match pendingOf s' id with
    | none => Json.mkObj [("status", Json.num 200)]
    | some pr =>
      let name := ((findClient s' pr.client).map (·.name)).getD ""
      Json.mkObj [("status", Json.num 200), ("request", Json.str (m'.refOf id)),
        ("set_cookie", Json.str (m'.refOf pr.cookie)),
        ("prompt", Json.mkObj [("to", Json.str "owner_clients"), ("correlation", Json.str (m'.refOf pr.corr)),
          ("push", Json.mkObj [("title", Json.str PUSH_TITLE), ("body", Json.str PUSH_BODY)]),
          ("client_name", Json.str name),
          ("redirect_host", Json.str (hostOf pr.redirect)),
          ("scopes", Json.arr (pr.scopes.map Json.str).toArray)])]
  | .stPending => Json.mkObj [("status", Json.num 200), ("state", Json.str "pending")]
  | .stDenied =>
    let (base, st) := match a with
      | .http _ (.status id _) => match pendingOf s id with
        | some pr => (pr.redirect, pr.state) | none => ("", none)
      | _ => ("", none)
    Json.mkObj [("status", Json.num 200), ("state", Json.str "denied"),
      ("redirect", obj [("base", some (Json.str base)), ("error", some (Json.str "access_denied")),
        ("state", some' st)])]
  | .stExpired => Json.mkObj [("status", Json.num 200), ("state", Json.str "expired")]
  | .stApproved c =>
    let (base, st) := match a with
      | .http _ (.status id _) => match pendingOf s id with
        | some pr => (pr.redirect, pr.state) | none => ("", none)
      | _ => ("", none)
    Json.mkObj [("status", Json.num 200), ("state", Json.str "approved"),
      ("redirect", obj [("base", some (Json.str base)), ("code", some (Json.str (m'.refOf c))),
        ("state", some' st)])]
  | .tokens at_ rt =>
    let scope := match s'.tokens.find? (·.tok == at_) with
      | some t => (((findGrant s' t.grant).map (formatScope ·.scopes))).getD ""
      | none => ""
    Json.mkObj [("status", Json.num 200), ("access_token", Json.str (m'.refOf at_)),
      ("refresh_token", Json.str (m'.refOf rt)), ("token_type", Json.str "Bearer"),
      ("expires_in", Json.num ACCESS_TTL), ("scope", Json.str scope)]
  | .tokenError e => Json.mkObj [("status", Json.num 400), ("error", Json.str e)]
  | .revoked => Json.mkObj [("status", Json.num 200)]
  | .mcp (.servedAsk r) =>
    let thread := m'.grants.zipIdx.foldl (fun (acc : String) (g, k) =>
      acc.replace (grantUuidOf g) (Ref.grant k).render) (String.ofList (askThreadId r.slug none))
    Json.mkObj [("status", Json.num 200), ("kind", Json.str "served_ask"),
      ("from", Json.str r.from), ("thread", Json.str thread)]
  | .mcp r => respJson r
  | .answered true => Json.mkObj [("effect", Json.str "approved")]
  | .answered false => Json.mkObj [("effect", Json.str "denied")]
  | .aclSet => Json.mkObj [("effect", Json.str "written")]
  | .aclRefused => Json.mkObj [("effect", Json.str "refused")]
  | .ignored => Json.mkObj [("effect", Json.str "ignored")]
  | .notFound => Json.mkObj [("effect", Json.str "not_found")]
  | .unit => Json.mkObj [("effect", Json.str "none")]

/-- Observable store after a step. -/
def storeJson (s : State) (m : Minted) : Json :=
  let accessOk := m.access.filter fun x =>
    match authority symP s (some x) with | .ok _ => true | .error _ => false
  let refreshLive := m.refresh.filter fun x =>
    match s.tokens.find? (fun r => r.tok == x && r.kind == .refresh) with
    | some r => !r.retired && decide (s.now < r.expires) && (findGrant s r.grant).isSome
    | none => false
  Json.mkObj [("grants", Json.num s.grants.length),
    ("access_ok", Json.arr (accessOk.map (Json.str ∘ m.refOf)).toArray),
    ("refresh_live", Json.arr (refreshLive.map (Json.str ∘ m.refOf)).toArray)]

def runTrace (name : String) (specs : List Spec) : Json := Id.run do
  let mut s := init
  let mut m : Minted := {}
  let mut steps := #[]
  let mut h1 := true
  for sp in specs do
    let a := sp.act m
    h1 := h1 && unguessableB s a
    let (s', o) := step symP s a
    let m' := m.update s s' o
    steps := steps.push (Json.mkObj [("actor", Json.str sp.actor), ("request", sp.request),
      ("expect", outcomeJson s s' m' a o), ("store", storeJson s' m')])
    s := s'
    m := m'
  return Json.mkObj [("name", Json.str name), ("h1", Json.bool h1), ("steps", Json.arr steps)]

/-! ## Scenarios -/

def C0 : Who := .client 0
def C1 : Who := .client 1
def PEER : Responder := .peer "11111111-2222-4333-8444-555555555555"
/-- A peer CLAIMING the verified peer's id without it being bound to its key. -/
def UNVERIFIED : Responder := .unverifiedPeer "11111111-2222-4333-8444-555555555555"

def reg (w : Who := C0) (rs : List String := [R1]) (n : Option String := some "Claude") : Spec :=
  .register w rs n
def authz (w : Who := C0) (a : AuthzSpec := {}) (e : Bool := true) : Spec := .authorize w a e
def approve (k : Nat := 0) : Spec := .answer (.corr k) true .ownerClient
def poll (w : Who := C0) (k : Nat := 0) : Spec := .status w (.request k) (some (.cookie k))
def exch (w : Who := C0) (code : Nat := 0) (v : String := "v1") (r : String := R1) (cl : Nat := 0)
    (res : Option String := none) : Spec :=
  .tokenCode w (some (.code code)) (some v) (some r) (some (.client cl)) res
def refr (w : Who := C0) (k : Nat) (cl : Option Ref := some (.client 0)) (e : Bool := true) : Spec :=
  .tokenRefresh w (some (.refresh k)) cl e
def call (w : Who := C0) (b : Ref) (rpc : Rpc := .toolsList) (sess : SessRef := .none) : Spec :=
  .mcp w .post (some b) sess rpc
def ask (q : String := "how is the build going?") : Rpc :=
  .toolsCall "ask_clu" none { question := q, context := none, fresh := none, timeoutMs := none, extra := false }
def mem (a : String) : Rpc :=
  .toolsCall "memory" (some a) { question := "", context := none, fresh := none, timeoutMs := none, extra := false }

/-- register → authorize → owner approves → poll → exchange. -/
def connect : List Spec := [reg, authz, approve, poll, exch]

def advAuthz : AuthzSpec :=
  { client := some (.client 1), redirect := some R_EVIL, challenge := some "S256(va)", state := some "sa" }

/-- Redirect URIs one step away from the registered `R1`. The check is string
    equality, so each is somebody else's address. -/
def nearMisses : List (String × String) :=
  [ ("suffix", R1 ++ "2"), ("trailing slash", R1 ++ "/"),
    ("added query", R1 ++ "?next=https://evil.example/cb"), ("added fragment", R1 ++ "#x"),
    ("other port", "https://claude.ai:8443/api/mcp/auth_callback"),
    ("default port spelled out", "https://claude.ai:443/api/mcp/auth_callback"),
    ("path letter case", "https://claude.ai/api/mcp/Auth_Callback"),
    ("host letter case", "https://Claude.ai/api/mcp/auth_callback"),
    ("scheme", "http://claude.ai/api/mcp/auth_callback"),
    ("host suffix", "https://claude.ai.evil.example/api/mcp/auth_callback"),
    ("shorter path", "https://claude.ai/api/mcp/") ]

def nearMissScenarios : List (String × List Spec) :=
  [ ("V5 near-miss redirects are refused at authorize, with no redirect and no prompt",
      [reg] ++ nearMisses.map (fun (_, r) => authz (a := { redirect := some r })) ++ [authz]),
    ("V5 near-miss loopback redirect: another port is another address",
      [reg (rs := [R_LOCAL]) (n := some "Local"),
       authz (a := { redirect := some "http://127.0.0.1:33419/callback" }),
       authz (a := { redirect := some "http://localhost:33418/callback" }),
       authz (a := { redirect := some R_LOCAL })]) ] ++
  nearMisses.map fun (n, r) =>
    (s!"V5 near-miss redirect at the exchange ({n}): refused, and the code is spent",
      [reg, authz, approve, poll, exch (r := r), exch])

/-! ### Permission edits (V6) -/

def perms (r w a : Bool) (chat : Bool := false) : Acl := { memRead := r, memWrite := w, ask := a, chat := chat }

/-- List the tools, then try every verb. -/
def probe (b : Ref := .access 0) : List Spec :=
  [call (b := b), call (b := b) (rpc := mem "save"), call (b := b) (rpc := mem "search"),
   call (b := b) (rpc := mem "list"), call (b := b) (rpc := mem "get"), call (b := b) (rpc := mem "delete"),
   call (b := b) (rpc := ask)]

def connectScoped (sc : String) : List Spec :=
  [reg, authz (a := { scope := some sc }), approve, poll, exch]

def permissionScenarios : List (String × List Spec) :=
  -- every one of the eight permission sets, set on a full grant and on each
  -- one-scope grant: narrowed, widened, or both
  let all : List (Bool × Bool × Bool) :=
    [true, false].flatMap fun r => [true, false].flatMap fun w => [true, false].map fun a => (r, w, a)
  let bit (b : Bool) (n : String) : String := if b then n else "-"
  (["mcp:memory mcp:ask", "mcp:memory", "mcp:ask"].flatMap fun sc => all.map fun (r, w, a) =>
    (s!"V6 edited grant ({sc}) set to {bit r "read"} {bit w "write"} {bit a "ask"}",
      connectScoped sc ++ probe ++ [.setAcl (.grant 0) (perms r w a)] ++ probe)) ++
  [ ("V6 an edit outlives a refresh, and can be undone",
      connect ++ [.setAcl (.grant 0) (perms true false false), refr (k := 0)] ++ probe (b := .access 1) ++
        [.setAcl (.grant 0) (perms true true true)] ++ probe (b := .access 1)),
    ("V6 an edit reaches one grant, not another", connect ++
      [authz (a := { challenge := some "S256(v2)", state := some "st2" }), approve (k := 1), poll (k := 1),
       exch (code := 1) (v := "v2"), .setAcl (.grant 0) (perms false false false),
       call (b := .access 0), call (b := .access 1), call (b := .access 0) (rpc := ask),
       call (b := .access 1) (rpc := ask)]),
    ("V6 the chat tier is refused on a grant, and nothing changes", connect ++
      [.setAcl (.grant 0) (perms true true true true), call (b := .access 0),
       .setAcl (.grant 0) (perms false false false true), call (b := .access 0)]),
    ("V6 a revoked grant cannot be edited back to life", connect ++
      [.cliRevoke (.grant 0), .setAcl (.grant 0) (perms true true true), call (b := .access 0), refr (k := 0)]),
    ("V6 an unknown grant is not found", connect ++ [.setAcl .unknown (perms true true true), call (b := .access 0)]) ]

def scenarios : List (String × List Spec) :=
  [ ("V10 happy path: approve, token, initialize, list, call, rotate twice, revoke",
      connect ++ [call (b := .access 0) (rpc := .initialize), call (b := .access 0) (sess := .minted 0),
        call (b := .access 0) (rpc := mem "save"), call (b := .access 0) (rpc := ask),
        refr (k := 0), refr (k := 1), call (b := .access 2), .revoke C0 (.refresh 2),
        call (b := .access 2), refr (k := 2)]),
    ("consent: owner denies", [reg, authz, poll, .answer (.corr 0) false .ownerClient, poll,
      approve, poll, exch]),
    ("consent: timeout at 5 min denies, a late approval is ignored",
      [reg, authz, .tick 299, poll, .tick 1, poll, approve, poll]),
    ("consent: approval at 299 s still counts", [reg, authz, .tick 299, approve, poll, exch]),
    ("consent: server, relay and peer answers are ignored; the owner's is not",
      [reg, authz, .answer (.corr 0) true .server, .answer (.corr 0) true .relay,
       .answer (.corr 0) true PEER, poll, .relay, .acme, approve, poll, exch]),
    ("consent: an unadmitted client and a peer claiming a verified id are ignored; the owner is not",
      [reg, authz, .answer (.corr 0) true .unadmittedClient, .answer (.corr 0) true UNVERIFIED,
       .answer (.corr 0) false .unadmittedClient, .answer (.corr 0) false UNVERIFIED, poll, approve, poll, exch]),
    ("consent: a client session with a 0xDF device bind is not the owner; the owner is",
      [reg, authz, .answer (.corr 0) true .deviceBoundClient, .answer (.corr 0) false .deviceBoundClient,
       poll, approve, poll, exch]),
    ("consent: a second answer after the first changes nothing",
      [reg, authz, approve, .answer (.corr 0) false .ownerClient, approve, poll, exch]),
    ("consent: an answer for an unknown request is ignored", [reg, authz, .answer .unknown true .ownerClient,
      poll]),
    ("V3 code reuse revokes the grant", connect ++ [exch, call (b := .access 0), refr (k := 0)]),
    ("V5 wrong verifier burns the code; the right one then revokes",
      [reg, authz, approve, poll, exch (v := "v2"), exch]),
    ("V5 invalid verifier syntax", [reg, authz, approve, poll, exch (v := "short")]),
    ("V5 wrong client", [reg, reg (w := C1) (n := some "Other"), authz, approve, poll, exch (cl := 1)]),
    ("V5 wrong redirect (registered, not the code's)",
      [reg (rs := [R1, R2]), authz, approve, poll, exch (r := R2)]),
    ("V5 resource: exact ok", [reg, authz, approve, poll, exch (res := some (BASE ++ "/mcp"))]),
    ("V5 resource: other refused", [reg, authz, approve, poll, exch (res := some "https://evil.example/mcp")]),
    ("code expires at 60 s", [reg, authz, approve, poll, .tick 60, exch]),
    ("code alive at 59 s", [reg, authz, approve, poll, .tick 59, exch]),
    ("unknown code / missing parameters",
      [reg, authz, approve, poll, .tokenCode C0 (some .unknown) (some "v1") (some R1) (some (.client 0)) none,
       .tokenCode C0 (some (.code 0)) none (some R1) (some (.client 0)) none,
       .tokenCode C0 none (some "v1") (some R1) (some (.client 0)) none, exch]),
    ("V4 refresh reuse revokes the live successor", connect ++ [refr (k := 0), refr (k := 0),
      refr (k := 1), call (b := .access 1)]),
    ("V4 refresh with the wrong client", connect ++ [reg (w := C1) (n := some "Other"),
      refr (k := 0) (cl := some (.client 1)), refr (k := 0) (cl := none)]),
    ("V4 an access token is not a refresh token", connect ++
      [.tokenRefresh C0 (some (.access 0)) (some (.client 0)) true, .tokenRefresh C0 none none true]),
    ("V9 refresh with entitlement NO: refused, not spent", connect ++
      [refr (k := 0) (e := false), refr (k := 0), refr (k := 0) (e := false), refr (k := 1)]),
    ("V9 authorize with entitlement NO: no prompt", [reg, authz (e := false), poll,
      approve, poll]),
    ("V7 owner CLI revoke", connect ++ [.cliRevoke (.grant 0), call (b := .access 0), refr (k := 0),
      .cliRevoke (.grant 0)]),
    ("V7 RFC 7009 with the access token", connect ++ [.revoke C0 (.access 0), call (b := .access 0),
      refr (k := 0)]),
    ("V7 RFC 7009 with a retired refresh token still revokes", connect ++ [refr (k := 0),
      .revoke C0 (.refresh 0), call (b := .access 1)]),
    ("V7 RFC 7009 with junk", connect ++ [.revoke C0 .unknown, call (b := .access 0)]),
    ("access token expires at 1 h", connect ++ [.tick 3599, call (b := .access 0), .tick 1,
      call (b := .access 0), refr (k := 0), call (b := .access 1)]),
    ("refresh token expires at 30 d", connect ++ [.tick 2592000, refr (k := 0)]),
    ("a refresh token is not a bearer", connect ++ [call (b := .refresh 0), call (b := .unknown),
      .mcp C0 .post none .none .toolsList]),
    ("two grants are independent", connect ++
      [authz (a := { challenge := some "S256(v2)", state := some "st2" }), approve (k := 1), poll (k := 1),
       exch (code := 1) (v := "v2"), .cliRevoke (.grant 0), call (b := .access 0), call (b := .access 1),
       refr (k := 1)]),
    ("V6 scope mcp:memory lists and serves only memory",
      [reg, authz (a := { scope := some "mcp:memory" }), approve, poll, exch, call (b := .access 0),
       call (b := .access 0) (rpc := mem "list"), call (b := .access 0) (rpc := ask),
       call (b := .access 0) (rpc := mem "delete")]),
    ("V6 scope mcp:ask lists and serves only ask_clu",
      [reg, authz (a := { scope := some "mcp:ask" }), approve, poll, exch, call (b := .access 0),
       call (b := .access 0) (rpc := mem "list"), call (b := .access 0) (rpc := ask)]),
    ("sessions: bound to the grant, a session alone is not a credential", connect ++
      [authz (a := { challenge := some "S256(v2)", state := some "st2" }), approve (k := 1), poll (k := 1),
       exch (code := 1) (v := "v2"),
       call (b := .access 0) (rpc := .initialize), .mcp C0 .post none (.minted 0) .toolsList,
       call (b := .access 1) (sess := .minted 0), call (b := .access 0) (sess := .minted 0),
       .mcp C0 .delete (some (.access 0)) (.minted 0) .toolsList,
       call (b := .access 0) (sess := .minted 0), call (b := .access 0) (sess := .bogus),
       .mcp C0 .options none .none .toolsList, .mcp C0 .get (some (.access 0)) .none .toolsList,
       .mcp C0 .post (some (.access 0)) .none .notification]),
    ("authorize refusals",
      [reg, authz (a := { client := none }), authz (a := { client := some .unknown }),
       authz (a := { redirect := some R2 }), authz (a := { redirect := none }),
       authz (a := { responseType := some "token" }), authz (a := { method := some "plain" }),
       authz (a := { method := none }), authz (a := { challenge := some "badchallenge" }),
       authz (a := { challenge := none }), authz (a := { scope := some "mcp:admin" }),
       authz (a := { scope := some "mcp:memory mcp:exec" }),
       authz (a := { resource := some "https://evil.example/mcp" }),
       authz (a := { resource := some BASE }), authz (a := { scope := some "" }),
       authz (a := { scope := some "mcp:ask mcp:memory mcp:ask" }),
       authz (a := { state := none }),
       -- three prompts for client 0 this hour: roll the budget window over
       .tick PROMPT_WINDOW, .allowNew 60, authz (a := { resource := some (BASE ++ "/mcp") })]),
    ("register refusals and normalisation",
      [reg (rs := []), reg (rs := ["http://evil.example/cb"]), reg (rs := ["javascript:alert(1)"]),
       reg (rs := List.replicate 11 R1), reg (n := some "\x07\x08"), reg (n := some "   "),
       reg (n := none), reg (rs := [R1, R1]) (n := some "  Chat GPT  "), reg (rs := [R_LOCAL]) (n := some "Local"),
       reg (rs := ["http://localhost:8080/cb"]) (n := some "Localhost"),
       reg (n := some (String.ofList (List.replicate 90 'x')))]),
    ("adversary: guesses and non-owner answers get nothing", connect ++
      [.status .adv .unknown none, .tokenCode .adv (some .unknown) (some "v1") (some R1) (some (.client 0)) none,
       .tokenRefresh .adv (some .unknown) none true, .mcp .adv .post (some .unknown) .none .toolsList,
       .revoke .adv .unknown, .answer (.corr 0) true .server, call (b := .access 0)]),
    ("adversary: its own request, approved by the owner, yields a grant of its own",
      connect ++ [reg (w := .adv) (rs := [R_EVIL]) (n := some "Claude"),
       authz (w := .adv) (a := advAuthz),
       .answer (.corr 1) true .ownerClient, poll (w := .adv) (k := 1),
       exch (w := .adv) (code := 1) (v := "va") (r := R_EVIL) (cl := 1), call (w := .adv) (b := .access 1),
       .cliRevoke (.grant 1), call (w := .adv) (b := .access 1), call (b := .access 0)]),
    ("H1 broken on purpose: a leaked request id alone yields nothing without the page cookie",
      [reg, authz, approve, .status .adv (.request 0) none,
       authz (w := .adv) (a := { challenge := some "S256(va)", state := some "sa" }),
       .status .adv (.request 0) (some (.cookie 1)), poll, exch]),
    ("H1 broken on purpose: request id AND cookie leaked: the code, but PKCE still refuses it",
      [reg, authz, approve, .status .adv (.request 0) (some (.cookie 0)),
       .tokenCode .adv (some (.code 0)) (some "va") (some R1) (some (.client 0)) none, exch]),
    ("residual: an owner who approves a request they did not start",
      [reg, authz (w := .adv) (a := { challenge := some "S256(va)", state := some "sa" }),
       approve, poll (w := .adv), exch (w := .adv) (v := "va"), call (w := .adv) (b := .access 0)]) ]

/-- The client cap: 100 kept; the 101st evicts the oldest client with no
    grant; with every client holding a grant the 101st is `429`. -/
def capScenarios : List (String × List Spec) :=
  let regN (n : Nat) : List Spec := (List.range n).map fun i => reg (n := some s!"c{i}")
  -- ten new prompts per hour on the device: an hour passes after every ten
  let consentAll : List Spec := (List.range 100).flatMap fun i =>
    [authz (a := { client := some (.client i) }), approve (k := i)] ++
      (if i % 10 == 9 then [.tick PROMPT_WINDOW, .allowNew 60] else [])
  [ ("client cap: the 101st evicts the oldest client without a grant",
      [reg (n := some "keep")] ++ [authz, approve] ++ regN 100 ++
      [authz (a := { client := some (.client 1) }), authz (a := { client := some (.client 0) })]),
    ("client cap: every client holds a grant ⇒ 429",
      regN 100 ++ consentAll ++ [reg (n := some "one too many")]) ]

/-- The admission limits (B1): per client, per device, concurrent. -/
def limitScenarios : List (String × List Spec) :=
  let regN (n : Nat) : List Spec := (List.range n).map fun i => reg (n := some s!"c{i}")
  let ask1 (i : Nat) (st : String := "st1") : Spec := authz (a := { client := some (.client i), state := some st })
  [ ("B1 per-client budget: a 4th prompt for one client within the hour is refused; another client is not",
      regN 2 ++ [ask1 0, approve (k := 0), ask1 0, .answer (.corr 1) false .ownerClient, ask1 0,
        ask1 0 "st4", poll (k := 2), ask1 1, approve (k := 3),
        .tick 3599, ask1 0 "st5", .tick 1, .allowNew 60, ask1 0 "st6"]),
    ("B1 per-client budget: ended prompts still count, refused attempts do not",
      regN 1 ++ [ask1 0, .tick 300, ask1 0, .tick 300, ask1 0, .tick 300, ask1 0, ask1 0, ask1 0,
        .tick 2700, .allowNew 60, ask1 0, .tick 300, ask1 0]),
    ("B1 device budget: an 11th prompt within the hour is refused, for any client",
      regN 12 ++ ((List.range 10).flatMap fun i => [ask1 i, approve (k := i)]) ++
        [ask1 10, ask1 11, ask1 0, .tick 1800, ask1 10, .tick 1800, .allowNew 60, ask1 10, ask1 11]),
    ("B1 concurrent cap: 8 requests waiting for the owner, a 9th is refused until one is answered or expires",
      regN 10 ++ ((List.range 8).map fun i => ask1 i) ++
        [ask1 8, .answer (.corr 0) false .ownerClient, ask1 8, ask1 9, .tick 300, ask1 9, poll (k := 8)]),
    ("B1 order: an earlier refusal wins over the limit; entitlement NO is answered first",
      regN 1 ++ [ask1 0, ask1 0, ask1 0,
        authz (a := { scope := some "mcp:admin" }), authz (e := false), authz (a := { redirect := some R2 }),
        authz]),
    ("B1 an over-limit request raises no prompt: the owner cannot approve what was never asked",
      regN 1 ++ [ask1 0, ask1 0, ask1 0, ask1 0, .answer .unknown true .ownerClient, .status C0 .unknown none]) ]

/-- Bounded-exhaustive: after `connect`, EVERY 3-step sequence over this
    alphabet. -/
def alphabet : List (String × Spec) :=
  [ ("exchange-again", exch), ("exchange-bad-verifier", exch (v := "v2")),
    ("refresh-rt0", refr (k := 0)), ("refresh-rt1", refr (k := 1)),
    ("refresh-rt0-entitlement-no", refr (k := 0) (e := false)),
    ("revoke-rt0", .revoke C0 (.refresh 0)), ("tick-3600", .tick 3600),
    ("list-at0", call (b := .access 0)) ]

def enumerated : List (String × List Spec) := Id.run do
  let mut out := []
  for (na, a) in alphabet do
    for (nb, b) in alphabet do
      for (nc, c) in alphabet do
        out := out ++ [(s!"enum {na} {nb} {nc}", connect ++ [a, b, c])]
  return out

/-- §8.3: every pre-round-2 trace starts with the owner opening the window
    for an hour (`cluterm connector allow-new --minutes 60`). -/
def opened (x : String × List Spec) : String × List Spec := (x.1, .allowNew 60 :: x.2)

/-- §8 round-2 rules: the window, the page cookie, eviction protection,
    refresh without `client_id`, the grant sweep. -/
def hardeningScenarios : List (String × List Spec) :=
  let regN (n : Nat) : List Spec := (List.range n).map fun i => reg (n := some s!"c{i}")
  [ ("W window: closed by default; opened, closed, reopened; minutes outside 1–60 are refused",
      [reg, authz, .allowNew 0, .allowNew 61, authz, .allowNew 15, authz (a := { state := some "st2" }),
       .closeWindow, authz (a := { state := some "st3" }), .allowNew 1, .tick 59,
       authz (a := { state := some "st4" }), .tick 1, authz (a := { state := some "st5" })]),
    ("W window: a closed window refuses before entitlement and spends no budget",
      [reg, authz (e := false), .allowNew 60, authz, authz, authz, .closeWindow, authz, authz,
       .allowNew 60, authz]),
    ("W window: closing it does not touch existing grants (refresh, /mcp)",
      [.allowNew 15] ++ connect ++ [.closeWindow, call (b := .access 0), refr (k := 0),
       call (b := .access 1), .tick 3600, refr (k := 1)]),
    ("K cookie: the status poll needs the page's own cookie",
      [.allowNew 60, reg, authz, authz (a := { challenge := some "S256(v2)", state := some "st2" }), approve,
       .status C0 (.request 0) none, .status C0 (.request 0) (some (.cookie 1)),
       .status C0 (.request 0) (some .unknown), poll, poll (k := 1)]),
    ("K cookie: the prompt carries a correlation id; answering with the request id does nothing",
      [.allowNew 60, reg, authz, .answer (.request 0) true .ownerClient, poll, approve, poll]),
    ("E eviction: a client with a live request is not evicted; after it expires it is",
      [.allowNew 60] ++ regN 100 ++ [authz (a := { client := some (.client 0) })] ++
      [reg (n := some "new1"), authz (a := { client := some (.client 1) }), poll,
       authz (a := { client := some (.client 0), state := some "st2" }),
       .tick 300, reg (n := some "new2"), authz (a := { client := some (.client 0), state := some "st3" })]),
    ("R refresh without client_id is invalid_request and runs no reuse detection",
      [.allowNew 60] ++ connect ++ [refr (k := 0) (cl := none), refr (k := 0), refr (k := 0) (cl := none),
       call (b := .access 1), refr (k := 0), call (b := .access 1)]),
    ("S sweep: a live grant stays; one whose refresh tokens expired goes",
      [.allowNew 60] ++ connect ++ [.sweep, call (b := .access 0), .tick 2592000, .sweep,
       refr (k := 0)]),
    ("S sweep: an approved grant whose code was never redeemed goes once the code expires",
      [.allowNew 60, reg, authz, approve, .sweep, poll, .tick 60, .sweep, poll, exch]),
    ("S sweep: a grant whose code was burned without tokens goes; its client becomes evictable",
      [.allowNew 60, reg, authz, approve, poll, exch (v := "v2"), .sweep]),
    ("G grace: approved at 299 s, still readable at 330 s, expired at decided + 61 s",
      [.allowNew 60, reg, authz, .tick 299, approve, .tick 31, poll, exch, .tick 28, poll, .tick 2, poll]),
    ("G grace: denied at 299 s, readable at 358 s, expired at 360 s",
      [.allowNew 60, reg, authz, .tick 299, .answer (.corr 0) false .ownerClient, .tick 59, poll, .tick 1,
       poll]),
    ("G grace: an early decision still reads until created + 300 s",
      [.allowNew 60, reg, authz, .tick 10, approve, .tick 289, poll, .tick 1, poll]),
    ("G grace: the grace is still bound to the page cookie",
      [.allowNew 60, reg, authz, .tick 299, approve, .tick 31, .status C0 (.request 0) none, poll]),
    ("register: format characters are stripped and whitespace collapsed",
      [reg (n := some "Cl\u202Eaude\u200B  Desktop"), reg (n := some "\u2066\u2069"),
       reg (n := some "a\t\n b"), .allowNew 60, authz, authz (a := { client := some (.client 1) })]) ]

def deviceTracesJson : Json :=
  Json.mkObj [
    ("version", Json.num 2),
    ("deployment", Json.mkObj [("base", Json.str BASE), ("resource", Json.str (BASE ++ "/mcp")),
      ("label", Json.str LABEL), ("device_id", Json.str "00000000-0000-4000-8000-000000000000"),
      ("ttl", Json.mkObj [("pending", Json.num PENDING_TTL), ("code", Json.num CODE_TTL),
        ("access", Json.num ACCESS_TTL), ("refresh", Json.num REFRESH_TTL)]),
      ("max_clients", Json.num MAX_CLIENTS),
      ("limits", Json.mkObj [("max_pending", Json.num MAX_PENDING), ("prompt_window", Json.num PROMPT_WINDOW),
        ("device_prompts", Json.num DEVICE_PROMPTS), ("client_prompts", Json.num CLIENT_PROMPTS)])]),
    ("traces", Json.arr ((((scenarios ++ nearMissScenarios ++ permissionScenarios ++ capScenarios ++ limitScenarios ++ enumerated).map opened) ++
      hardeningScenarios).map fun (n, sp) => runTrace n sp).toArray) ]

/-! ## Consent matrix -/

/-- For every responder × {inside the window, after it} × {approve, deny} ×
    the request's state (waiting / already approved / already denied /
    unknown id): the answer's effect and what the page polls next. -/
def consentMatrixJson : Json := Json.arr <| Id.run do
  let mut out := #[]
  let responders : List Responder :=
    [.ownerClient, PEER, .server, .relay, .unadmittedClient, UNVERIFIED, .deviceBoundClient]
  let states : List (String × List Spec) :=
    [("waiting", []), ("approved", [approve]), ("denied", [.answer (.corr 0) false .ownerClient])]
  for r in responders do
    for (late, pre) in [(false, ([] : List Spec)), (true, [.tick 300])] do
      for ap in [true, false] do
        for (stName, stSpecs) in states do
          let specs := [.allowNew 60, reg, authz] ++ stSpecs ++ pre ++ [.answer (.corr 0) ap r, poll]
          let when := if late then "late" else "in-window"
          out := out.push (Json.mkObj [("responder", Json.str (responderName r)),
            ("late", Json.bool late), ("approve", Json.bool ap), ("request_state", Json.str stName),
            ("trace", runTrace s!"{responderName r} {when} {ap} {stName}" specs)])
        let specs := [.allowNew 60, reg, authz] ++ pre ++ [.answer .unknown ap r]
        out := out.push (Json.mkObj [("responder", Json.str (responderName r)),
          ("late", Json.bool late), ("approve", Json.bool ap), ("request_state", Json.str "unknown"),
          ("trace", runTrace s!"{responderName r} unknown" specs)])
  return out

/-! ## Scope matrix -/

def scopeParams : List (Option String) :=
  [none, some "", some "mcp:memory", some "mcp:ask", some "mcp:memory mcp:ask", some "mcp:ask mcp:memory",
   some "  mcp:ask  ", some "mcp:admin", some "mcp:memory mcp:admin", some "MCP:MEMORY",
   some "offline_access", some "mcp:memory offline_access", some "openid mcp:ask offline_access"]

def scopeCalls : List Rpc :=
  [.toolsList, mem "save", mem "search", mem "list", mem "get", mem "delete", mem "pin_core", ask,
   .toolsCall "run_on_device" none { question := "", context := none, fresh := none, timeoutMs := none, extra := false },
   .toolsCall "terminal" none { question := "", context := none, fresh := none, timeoutMs := none, extra := false }]

/-- Each `scope` sent to `/oauth/authorize`, taken through the whole dance,
    then every call against the resulting token. -/
def scopeMatrixJson : Json := Json.arr <| scopeParams.toArray.map fun sc =>
  let specs := [.allowNew 60, reg, authz (a := { scope := sc }), approve, poll, exch] ++
    scopeCalls.map fun rpc => call (b := .access 0) (rpc := rpc)
  let nm := sc.getD "<absent>"
  Json.mkObj [("scope", optS sc), ("trace", runTrace s!"scope {nm}" specs)]

def deviceVectorsFiles : List (String × Json) :=
  [ ("device_as_traces.json", deviceTracesJson),
    ("device_consent_vectors.json", Json.mkObj [("version", Json.num 2), ("cases", consentMatrixJson)]),
    ("device_scope_vectors.json", Json.mkObj [("version", Json.num 2), ("cases", scopeMatrixJson)]) ]

end RemoteMcp.Vectors.Device
