/-
  Consent.lean — the owner-approval bridge for connector `ask_clu` turns:
  who may answer a connector permission prompt, what
  the approval tool tells Claude Code, which arm a consent-gated turn runs
  on and at what tier, and the per-turn endpoint's single-use bearer.

  Mirrors:
  * `ConsentBinding::{admits, admits_ack}`, `PermissionRegistry::{register_bound,
    resolve_with, discard}` (clud-bin/src/llm_backend.rs), the
    `ProxyAwareStore` / boot `permission_resolver` precedence of proxy routes
    (proxy_permissions.rs, boot.rs), the 0xEB handler's and NOTIFICATION_ACK
    handler's responder (`HandlerContext::principal`, clud-handler-api), and
    what makes a session the owner's (`OwnerProofMode`, `proven`:
    clud-bin/src/client_cosign.rs; `owner_class`, `admits_owner_consent`:
    trust_gate.rs);
  * `LiveConsentAsker::ask` + `DiscardOnDrop`, `verdict`, `ApprovalTool::call`
    (clud-bin/src/approval_bridge.rs);
  * `consent_route`, `confinement_reason`, `confinement_for`,
    `start_approval_bridge`, `dispatch_repl`, the backend `match`
    (clud-bin/src/channel.rs); `check_consent_gate` (clud-repl-manager
    lib.rs) and the gate flags of `build_args` (backend/claude.rs);
  * `ServerConfig::{required_path, single_use_bearer}` in `handle_request` /
    `authenticate` (clud-mcp-server-core/src/server.rs).
-/
import RemoteMcp.Axioms

namespace RemoteMcp.Consent

/-! ## Who may answer (T13, T14) -/

/-- The two bindings of `ConsentBinding` a connector turn can meet. (The Rust
    has a third, `OwnerConnection`, for the owner's own chat cards: only the
    one connection that started the turn may answer. It is narrower than
    `ownerClient`, no connector prompt uses it, and it is not modelled.)
    `ConsentBinding::for_prompt`: requester `None` ⇒ `ownerClient`,
    `Some id` ⇒ `device id`. -/
inductive Binding where
  /-- This device's own owner asked (chat, sub-agent, scheduled runs, and the
      connector's consent-gated `ask_clu`): only an owner CLIENT connection
      (no verified peer id) may answer. -/
  | ownerClient
  /-- A peer device initiated the turn: only that device may answer. -/
  | device (d : String)
  deriving DecidableEq, Repr

def forPrompt (requester : Option String) : Binding :=
  match requester with
  | some d => .device d
  | none => .ownerClient

/-- Who answered, as `HandlerContext::principal` (clud-handler-api) decides
    it — never from whether the handshake carried an id, never from a CLAIMED
    id:
    * `ownerClient` — a client session this machine takes as its owner's
      (`admitsOwner` below);
    * `unadmitted` — every other client session (no owner proof, quarantined,
      Limited, a device-kind bind presenting the nil sentinel): it gets client
      fan-out but consents for nobody;
    * `device (some d)` — a peer device whose id `d` the establisher VERIFIED
      as bound to the key it presented (ladder `PairedDevice`, or a membership
      cert binding id ↔ identity_pub); `device none` — a peer with no verified
      id (a claimed id on another key, the nil id, a session this agent dialed). -/
inductive Principal where
  | ownerClient
  | unadmitted
  | device (d : Option String)
  deriving DecidableEq, Repr

/-- `SessionKind` of a connection. -/
inductive SessionKind where
  | client
  | peerDevice
  deriving DecidableEq, Repr

def NIL_ID : String := "00000000-0000-0000-0000-000000000000"

/-- The strongest P2 COSIGN_BIND verified on the connection (`CosignBoundKind`). -/
inductive BindKind where
  | none
  /-- A 0xDF device bind: the far end proved it is a mesh DEVICE. -/
  | device
  /-- A verified relay session token. cluterm.com mints those, so by itself it
      says "the web site calls this session the owner's". -/
  | webOwner
  deriving DecidableEq, Repr

/-- `OwnerProofMode` (clud-bin/src/client_cosign.rs): what a machine takes as
    proof that a remote session is its owner's. -/
inductive OwnerProofMode where
  /-- The shipped default, when the owner has stated nothing: only this
      machine's own sync PIN, proven on the session's own connection. -/
  | pinOnly
  /-- Stated `password`: the sync PIN, or an approved client key. -/
  | passwordOrKey
  /-- Stated on: approved client keys only. -/
  | keysOnly
  /-- Stated off (`cluterm client-keys enforce off`): the label the web site
      or the relay attaches is enough. -/
  | off
  deriving DecidableEq, Repr

/-- `OWNER_PROOF_BY_DEFAULT`. -/
def OWNER_PROOF_BY_DEFAULT : OwnerProofMode := .pinOnly

/-- What the gate knows about a client session. The first two fields are
    claims a server can make for anyone; the last three it cannot. -/
structure ClientSess where
  bind : BindKind := .none
  /-- The relay's owner label passes the admission floor
      (`check(ExecCommand) == Allow` with no proof asked for). -/
  label : Bool := false
  /-- The session signed its own connection with this machine's sync-PIN owner
      credential, or with a passkey / trusted device the owner registered on a
      connection that had (0xDF `ownerPassword`), and that still counts. -/
  pin : Bool := false
  /-- The session proved a client key the owner's root approved, unexpired and
      unrevoked (0xDF `ownerClient`). -/
  key : Bool := false
  /-- A surface no remote party controls: this agent's loopback dashboard, the
      pairing context, an in-process owner surface (`az1_exempt`). -/
  local_ : Bool := false
  deriving DecidableEq, Repr

/-- `ClientCosignPolicy::proven`: the owner proof `m` accepts. -/
def proven : OwnerProofMode → ClientSess → Bool
  | .pinOnly, s => s.pin
  | .passwordOrKey, s => s.pin || s.key
  | .keysOnly, s => s.key
  | .off, _ => false

/-- `HandlerContext::admits_owner_consent` over the gate's `owner_bind_holds`
    and `admits_owner_consent`. With enforcement on (every mode but `off`): an
    accepted proof admits; a DEVICE bind never does; otherwise only a local
    surface. With it off: a relay session token admits, a DEVICE bind never
    does, otherwise the label or a local surface. -/
def admitsOwner (m : OwnerProofMode) (s : ClientSess) : Bool :=
  match m with
  | .off => s.bind == .webOwner || (s.bind != .device && (s.label || s.local_))
  | _ => proven m s || (s.bind != .device && s.local_)

/-- `HandlerContext::principal`: session kind, the claimed id, whether the
    gate verifies it LIVE as bound to the presented key (registry key match,
    root-cosigned under zero-trust; a 0xDF device bind; a key-bound
    membership cert), and, for a client, the machine's owner-proof mode and
    what the session proved. -/
def principalOf (m : OwnerProofMode) : SessionKind → Option String → (verified : Bool) → ClientSess →
    Principal
  | .client, _, _, s => if admitsOwner m s then .ownerClient else .unadmitted
  | .peerDevice, id, v, _ => .device (if v then id.filter (· != NIL_ID) else none)

/-- `ConsentBinding::admits` — the 0xEB path. -/
def admits : Binding → Principal → Bool
  | .device d, r => r == .device (some d)
  | .ownerClient, r => r == .ownerClient

/-- `ConsentBinding::admits_ack` — the NOTIFICATION_ACK path. -/
def admitsAck : Binding → Principal → Bool
  | .device _, _ => false
  | .ownerClient, r => r == .ownerClient

/-- `Principal::requester_device_id`: the binding a turn this principal
    asked for carries. Anyone no device can answer for is bound to the
    `unverified-peer` sentinel, so its prompts deny at their timeout rather
    than falling to this device's owner. -/
def UNVERIFIED_PEER_REQUESTER : String := "unverified-peer"

def requesterOf : Principal → Option String
  | .ownerClient => none
  | .device (some d) => some d
  | .device none => some UNVERIFIED_PEER_REQUESTER
  | .unadmitted => some UNVERIFIED_PEER_REQUESTER

/-- A turn bound to the sentinel is denied AT ONCE and its prompt is never
    emitted (`request_permission`): no responder could satisfy it. -/
def deniedAtOnce : Binding → Bool
  | .device d => d == UNVERIFIED_PEER_REQUESTER
  | .ownerClient => false

/-- A live connection: a client (admitted by the floor or not), or a peer
    device with the id it claimed and whether that id was verified. -/
inductive Conn where
  | client (admitted : Bool)
  | peer (d : String) (verified : Bool)
  deriving DecidableEq, Repr

/-- Where the 0xEA frame goes (boot.rs `permission_emit` /
    the approval bridge's deliver): `broadcast_to_clients` for an owner-client
    prompt, `broadcast_to_clients_and_device(d)` for a device-bound one — the
    frame loop hands the broadcast registry a device id only when it was
    verified, so a device-addressed frame reaches only the VERIFIED peer.
    Client fan-out does not look at admission (an unadmitted client sees the
    prompt; it cannot answer it). -/
def deliversTo : Binding → Conn → Bool
  | .ownerClient, .client _ => true
  | .ownerClient, .peer _ _ => false
  | .device d, .client _ => d != UNVERIFIED_PEER_REQUESTER
  | .device d, .peer d' v => v && d == d' && d != UNVERIFIED_PEER_REQUESTER

/-- The `kind:"permission"` notification mirror (published to clients, parked
    for replay to newly attached connections — never replayed to a mesh peer):
    only owner-client prompts carry one. -/
def mirrorsTo : Binding → Conn → Bool
  | .ownerClient, .client _ => true
  | _, _ => false

structure Pending where
  id : String
  binding : Binding
  /-- The parked `oneshot::Sender`'s identity. -/
  waiter : Nat
  deriving DecidableEq, Repr

/-- The registry plus what reached waiters. -/
structure Reg where
  pending : List Pending
  /-- `ProxyPermissions` routes (prompts a chat gateway raised). -/
  routes : List String
  /-- Values delivered to waiters, and waiters dropped without a value. -/
  delivered : List (Nat × Bool)
  dropped : List Nat
  deriving DecidableEq, Repr

/-- Everything that can happen to the registry. There is no other writer:
    the connector surface exposes only `memory` / `ask_clu` (T3) and the
    connector asker consults no delegation grant — those are absences, and
    the event type is closed. -/
inductive Ev where
  | register (id : String) (b : Binding) (w : Nat)
  /-- 0xEB REPL_PERMISSION_RESPONSE from a connection (`resp` = its principal). -/
  | eb (id : String) (approved : Bool) (resp : Principal)
  /-- NOTIFICATION_ACK with `approved` from a connection. -/
  | ack (id : String) (approved : Bool) (resp : Principal)
  /-- The waiter's owner stopped waiting (timeout, or the tool call dropped). -/
  | discard (id : String)
  /-- A chat gateway's prompt was relayed here under `id`. -/
  | route (id : String)
  deriving DecidableEq, Repr

def resolveWith (r : Reg) (id : String) (approved : Bool) (ok : Binding → Bool) : Reg :=
  match r.pending.find? (·.id == id) with
  | none => r
  | some p =>
    if ok p.binding then
      { r with pending := r.pending.filter (·.id != id),
               delivered := r.delivered ++ [(p.waiter, approved)] }
    else r

/-- `ProxyPermissions::answer`: an owner client's answer for a routed id goes
    back to the gateway (consuming the route); nobody else's does. -/
def routeTakes (r : Reg) (id : String) (resp : Principal) : Bool :=
  resp == .ownerClient && r.routes.contains id

def applyEv (r : Reg) : Ev → Reg
  | .register id b w =>
    let old := (r.pending.filter (·.id == id)).map (·.waiter)
    { r with pending := r.pending.filter (·.id != id) ++ [⟨id, b, w⟩], dropped := r.dropped ++ old }
  | .eb id a resp =>
    if routeTakes r id resp then { r with routes := r.routes.filter (· != id) }
    else resolveWith r id a (admits · resp)
  | .ack id a resp =>
    if routeTakes r id resp then { r with routes := r.routes.filter (· != id) }
    else resolveWith r id a (admitsAck · resp)
  | .discard id => { r with pending := r.pending.filter (·.id != id) }
  | .route id => { r with routes := r.routes ++ [id] }

def applyAll (r : Reg) (evs : List Ev) : Reg := evs.foldl applyEv r

/-- `ConsentAnswer`. -/
inductive Answer where
  | approved | denied | timedOut
  deriving DecidableEq, Repr

/-- What `LiveConsentAsker::ask` returns for the waiter `w` it parked under
    `id` (bound `OwnerClient`), given everything that happened before its
    timer fired: the first value delivered to `w`; `Denied` if `w` was dropped
    without one (`Ok(Err(_))`); else the timer wins — `TimedOut`, and
    `DiscardOnDrop` removes the waiter. -/
def outcomeOf (r : Reg) (w : Nat) : Answer :=
  match r.delivered.find? (·.1 == w) with
  | some (_, true) => .approved
  | some (_, false) => .denied
  | none => if r.dropped.contains w then .denied else .timedOut

/-- One connector ask: park `w` under `id`, then `before` happens inside the
    window; returns the answer and the registry after the ask ended (a
    timed-out ask discards its waiter). -/
def ask (r0 : Reg) (id : String) (w : Nat) (before : List Ev) : Answer × Reg :=
  let r := applyAll (applyEv r0 (.register id .ownerClient w)) before
  match outcomeOf r w with
  | .timedOut => (.timedOut, applyEv r (.discard id))
  | a => (a, r)

/-- `verdict` — what the approval tool returns to Claude Code. `allow`
    carries the EXACT input that was asked about as `updatedInput`. -/
inductive Verdict where
  | allow (updatedInput : String)
  | deny (message : String)
  deriving DecidableEq, Repr

def verdict (a : Answer) (input : String) (waitSecs : Nat) : Verdict :=
  match a with
  | .approved => .allow input
  | .denied => .deny "The owner denied this action. Do not retry it; say what you needed instead."
  | .timedOut => .deny s!"The owner did not approve this action within {waitSecs}s, so it was denied. Do not retry it; say what you needed instead."

/-- `ApprovalTool::call`: a question it cannot read is DENIED without asking. -/
def toolCall (toolName : Option String) (input : Option String) (answer : Answer) (waitSecs : Nat) :
    Verdict :=
  match toolName, input with
  | some t, some i => if t.isEmpty then .deny "permission request refused: expected {tool_name, input}"
                      else verdict answer i waitSecs
  | _, _ => .deny "permission request refused: expected {tool_name, input}"

/-! ## Which arm, which tier (T15) -/

inductive Bucket where
  | claude | codex | aider | opencode | directApi | local | cluster | none
  deriving DecidableEq, Repr

inductive Tier where | owner | paired | limited
  deriving DecidableEq, Repr

inductive Mode where | thread | oneShot
  deriving DecidableEq, Repr

inductive Route where | ungated | bridged | paired
  deriving DecidableEq, Repr

/-- `consent_route`. `none` bucket = `classify_backend` found nothing. -/
def consentRoute (gated : Bool) (b : Bucket) : Route :=
  match gated, b with
  | false, _ => .ungated
  | true, .claude => .bridged
  | true, _ => .paired

inductive Confine where | oneShot | nonOwnerChat
  deriving DecidableEq, Repr

/-- `confinement_reason`. -/
def confinementReason (m : Mode) (t : Tier) : Option Confine :=
  match m with
  | .oneShot => some .oneShot
  | .thread => if t != .owner then some .nonOwnerChat else none

def isRepl : Bucket → Bool
  | .claude | .codex | .aider | .opencode => true
  | _ => false

/-- What the spawn / arm ends up as. -/
inductive TurnOut where
  | refused
  /-- ran on `b` at `t`; `gate` = the approval bridge's flags are on the
      spawn; `strictMcp` = `--mcp-config … --strict-mcp-config`; `skip` =
      `--dangerously-skip-permissions`. -/
  | run (b : Bucket) (t : Tier) (gate strictMcp skip : Bool)
  deriving DecidableEq, Repr

/-- `check_consent_gate` (clud-repl-manager): the last line of defence. -/
def checkConsentGate (b : Bucket) (skip : Bool) (hasMcp : Bool) (promptTool : String) : Bool :=
  b == .claude && !skip && hasMcp && "mcp__".toList.isPrefixOf promptTool.toList

def PROMPT_TOOL : String := "mcp__clu_approval__approve"

/-- The dispatcher for one turn. `gated` = `owner_consent.is_some()`;
    `depsWired` = `ChannelDispatchImpl::consent` is `Some`; `bridgeStarts` =
    `ApprovalEndpoint::start` succeeds. Chat turns never set
    `skip_permissions`. -/
def routeTurn (gated : Bool) (tier : Tier) (b : Bucket) (m : Mode) (depsWired bridgeStarts : Bool) :
    TurnOut :=
  let (tier, gated) := match consentRoute gated b with
    | .paired => (Tier.paired, false)
    | _ => (tier, gated)
  if isRepl b then
    if gated then
      -- `start_approval_bridge`
      if b != .claude then .refused
      else if !depsWired then .refused
      else if !bridgeStarts then .refused
      else if !checkConsentGate b false true PROMPT_TOOL then .refused
      else .run b tier true true false
    else
      match confinementReason m tier, b with
      | none, _ => .run b tier false false false
      | some _, .claude => .run b tier false true false
      | some .oneShot, _ => .run b tier false false false
      | some .nonOwnerChat, _ => .refused
  else .run b tier false false false

/-- The built-ins a `.prompted` gate loads (`PROMPTED_BUILTINS`): each use
    of one reaches the prompt tool, a `Read` inside the working directory
    aside — measured against the real `claude` (`clud-bin`
    `real_claude_connector_builtins_each_reach_the_owner`). -/
def PROMPTED_BUILTINS : List String := ["Bash", "Read", "Write", "Edit", "WebFetch", "WebSearch"]

/-- `GateBuiltins`. `.asked` loads Claude Code's whole built-in set, and
    several of those never ask the prompt tool (a durable `CronCreate`,
    `Agent`, `Skill`, `SendMessage`, …), so no surface spawns with it any
    more. The connector's gate loads `.prompted` — only
    `PROMPTED_BUILTINS`, each of which asks the owner; an assistant key's gate
    loads none (`--tools ""`), because its asker says yes to nothing and a
    built-in that never asks (`Read` in the working directory) would still run. -/
inductive Builtins where
  | asked
  | none
  | prompted
  deriving DecidableEq, Repr

/-- The gate flags `build_args` adds, in order, iff there is a gate — the
    spawn's last arguments. -/
def gateFlags (gate : Bool) (bi : Builtins := .prompted) : List String :=
  if gate then ["--permission-prompt-tool", PROMPT_TOOL, "--setting-sources", "", "--settings",
    "{\"permissions\":{\"ask\":[\"Bash\",\"Edit\",\"Write\",\"NotebookEdit\",\"WebFetch\",\"WebSearch\"]}}",
    "--permission-mode", "manual"] ++
    (match bi with
     | .asked => []
     | .none => ["--tools", "", "--disable-slash-commands"]
     | .prompted => ["--tools", ",".intercalate PROMPTED_BUILTINS, "--disable-slash-commands"])
  else []

/-! ## The single-use bearer (T16) -/

inductive Cred where | none | good | bad
  deriving DecidableEq, Repr

structure SReq where
  pathOk : Bool
  cred : Cred
  /-- `Mcp-Session-Id` presented: `some sid`. -/
  session : Option String
  /-- The JSON-RPC call errors (`server/discover` is method-not-found). -/
  rpcErrors : Bool
  deriving DecidableEq, Repr

structure SState where
  spent : Bool
  sessions : List String
  fails : Nat
  next : Nat
  deriving DecidableEq, Repr

/-- `MAX_AUTH_FAILS_PER_MINUTE`. -/
def MAX_FAILS : Nat := 10

inductive SResp where
  | notFound | locked | unauthorized | staleSession | served (minted : Option String)
  deriving DecidableEq, Repr

/-- Phase 1 of `handle_request` for a single-use, path-pinned endpoint:
    path pin, lockout, `authenticate`. `ok (canCreate)` or a refusal. -/
def authPhase (st : SState) (q : SReq) : SState × Except SResp Bool :=
  if !q.pathOk then (st, .error .notFound) else
  if st.fails ≥ MAX_FAILS then (st, .error .locked) else
  let found := match q.session with | some sid => st.sessions.contains sid | none => false
  if found then ({ st with fails := 0 }, .ok false)
  else if q.cred != .good then
    -- `stale-session-and-bearer-invalid` ⇒ 404, `bearer-invalid` ⇒ 401
    ({ st with fails := st.fails + 1 }, .error (if q.session.isSome then .staleSession else .unauthorized))
  else if st.spent then
    -- `bearer-spent` ⇒ 401, whatever session was named
    ({ st with fails := st.fails + 1 }, .error .unauthorized)
  else ({ st with fails := 0 }, .ok true)

/-- Phase 2: dispatch, then the mint — only the request whose atomic
    `bearer_spent.swap(true)` returned `false` mints. -/
def finishPhase (st : SState) (q : SReq) (canCreate : Bool) : SState × SResp :=
  match q.session with
  | some sid =>
    if st.sessions.contains sid then (st, .served (some sid))
    else if canCreate && !q.rpcErrors && !st.spent then
      let s := "sess" ++ toString st.next
      ({ st with spent := true, sessions := st.sessions ++ [s], next := st.next + 1 }, .served (some s))
    else (st, .served none)
  | none =>
    if canCreate && !q.rpcErrors && !st.spent then
      let s := "sess" ++ toString st.next
      ({ st with spent := true, sessions := st.sessions ++ [s], next := st.next + 1 }, .served (some s))
    else (st, .served none)

/-- One request, start to finish, with nothing in between. -/
def serve (st : SState) (q : SReq) : SState × SResp :=
  match authPhase st q with
  | (st', .error e) => (st', e)
  | (st', .ok c) => finishPhase st' q c

/-- Interleaved execution: requests authenticate, then finish, in any order. -/
inductive SStep where
  | auth (q : SReq)
  | finish (q : SReq) (canCreate : Bool)
  deriving DecidableEq, Repr

def sstep (st : SState) : SStep → SState
  | .auth q => (authPhase st q).1
  | .finish q c => (finishPhase st q c).1

end RemoteMcp.Consent
