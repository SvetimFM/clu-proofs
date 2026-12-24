/-
  Assistant.lean — the assistant endpoint (`POST /v1/chat/completions`,
  `docs/specs/2026-10-02-assistant-endpoint-even-g2.md`): an OpenAI-shaped
  chat call on the connector's own host, behind a key class of its own.

  Mirrors, in `agent-rs/crates/clud-bin/src/`:
  * `assistant_keys.rs` — the key's shape (`well_formed`), `authenticate`,
    and the store's create / revoke / call steps;
  * `channel.rs` `assistant_route` and the dispatch an assistant-key turn
    takes (`ConsentPolicy::RefuseAll`);
  * `approval_bridge.rs` `RefusingAsker` and the per-turn registry
    (`turn_registry`, `TurnSurface::Assistant`);
  * `assistant_endpoint.rs` `converse` — one turn per key, the deadline, and
    the delivery of a result that finished after its call answered.

  The adversary here is anyone who can open a TLS stream to the device (the
  connector relay routes by SNI to it; spec v2 §2): every HTTP call is a
  `call cand` with ANY string. Creating a key is not an HTTP step at all — it
  is an owner surface's (the dashboard's owner session with enrolled 2FA and
  the dispatcher's step-up; the CLI only through an approval on that
  dashboard), modelled as `create` gated on that surface's check.
-/
import RemoteMcp.Surface
import RemoteMcp.Consent

namespace RemoteMcp.Assistant

open RemoteMcp
open RemoteMcp.Consent

/-! ## The key class (`assistant_keys.rs`) -/

/-- `KEY_PREFIX`. -/
def KEY_PREFIX : List Char := "cak_".toList
/-- `KEY_LEN`: `cak_` + 43 base64url characters (32 random bytes). -/
def KEY_LEN : Nat := 47

def isB64url (c : Char) : Bool := isAsciiAlnum c || c == '-' || c == '_'

/-- `well_formed`. -/
def wellFormed (s : List Char) : Bool :=
  s.length == KEY_LEN && KEY_PREFIX.isPrefixOf s && (s.drop KEY_PREFIX.length).all isB64url

/-- A stored key: its id and the hash of the key. Never the key. -/
structure Row where
  id : Nat
  hash : Nat
  deriving DecidableEq, Repr

/-- `authenticate`: a well-formed string whose hash a row holds. The hash is
    ANY function; only the theorems that conclude "the caller presented the
    very key the owner was shown" assume it injective (on keys, the SHA-256
    preimage assumption). -/
def authenticate (hash : List Char → Nat) (rows : List Row) (cand : List Char) : Option Row :=
  if wellFormed cand then rows.find? (fun r => r.hash == hash cand) else none

/-! ## The key store as a state machine -/

structure St where
  rows : List Row
  /-- The next id; ids are never reused (a fresh UUID in the real store). -/
  next : Nat
  /-- Ghost: every key minted, with its row id — what the owner was shown. -/
  minted : List (Nat × List Char)
  deriving Repr

inductive Act where
  /-- `create`, run by the owner on an owner surface. `gated` = that
      surface's check passed (the dashboard's owner proof, enrolled 2FA and
      `admit_privileged`; the CLI's single approval gate, which defers to
      that dashboard). -/
  | create (gated : Bool)
  | revoke (id : Nat)
  | revokeAll
  /-- An HTTP request presenting `cand` as its bearer: anyone, any string. -/
  | call (cand : List Char)
  deriving DecidableEq, Repr

def init : St := { rows := [], next := 0, minted := [] }

/-- One step. `mint n` is the key minted at counter `n`; the second component
    is the row a `call` was authenticated as. A `call` changes nothing in the
    store (`mark_used` updates bookkeeping columns this model does not keep). -/
def step (mint : Nat → List Char) (hash : List Char → Nat) (st : St) : Act → St × Option Row
  | .create gated =>
    if gated then
      ({ rows := st.rows ++ [⟨st.next, hash (mint st.next)⟩], next := st.next + 1,
         minted := st.minted ++ [(st.next, mint st.next)] }, none)
    else (st, none)
  | .revoke id => ({ st with rows := st.rows.filter (fun r => r.id != id) }, none)
  | .revokeAll => ({ st with rows := [] }, none)
  | .call cand => (st, authenticate hash st.rows cand)

def run (mint : Nat → List Char) (hash : List Char → Nat) : St → List Act → St
  | st, [] => st
  | st, a :: as => run mint hash (step mint hash st a).1 as

/-! ## Which arm an assistant-key turn runs on (`channel.rs`) -/

inductive ARoute where
  | bridged | toolless | refused
  deriving DecidableEq, Repr

/-- `assistant_route`. -/
def assistantRoute : Bucket → ARoute
  | .claude => .bridged
  | .local | .cluster => .toolless
  | _ => .refused

/-- The dispatcher for one assistant-key turn (`route` → `dispatch_repl` →
    `start_approval_bridge`). `depsWired` = the consent deps are wired;
    `bridgeStarts` = the per-turn endpoint stands up. The tier is always
    `Paired`; the tool-less arms drop the gate (nothing to stand in front of). -/
def assistantTurn (b : Bucket) (depsWired bridgeStarts : Bool) : TurnOut :=
  match assistantRoute b with
  | .refused => .refused
  | .toolless => .run b .paired false false false
  | .bridged =>
    if !depsWired then .refused
    else if !bridgeStarts then .refused
    else if !checkConsentGate b false true PROMPT_TOOL then .refused
    else .run b .paired true true false

/-! ## The per-turn surface and its asker (`approval_bridge.rs`) -/

/-- `APPROVAL_SERVER_NAME`. -/
def SERVER : String := "clu_approval"
/-- `ASSISTANT_SURFACE_TOOLS`. -/
def SURFACE_TOOLS : List String := ["memory"]
/-- The per-turn registry of an assistant turn: the prompt tool and the
    surface (`turn_registry(TurnSurface::Assistant)`). -/
def registry : List String := "approve" :: SURFACE_TOOLS
/-- `assistant_surface_tool_names`: what Claude Code asks about when the model
    calls the surface. -/
def surfaceNames : List String := SURFACE_TOOLS.map (fun t => "mcp__" ++ SERVER ++ "__" ++ t)

/-- The gate flags of an assistant-key spawn (`ApprovalEndpoint::gate` for
    `TurnSurface::Assistant`): the connector's isolation, and no built-ins. -/
def spawnFlags : List String := gateFlags true .none

/-- The tools Claude Code offers the model on a gated spawn: the built-ins
    `--tools` leaves loaded — `builtins` is the harness's own set, whatever a
    given version ships — then every tool of the strict MCP config except the
    one named as `--permission-prompt-tool` (measured on 2.1.280: the prompt
    tool is not offered). -/
def offeredTools (builtins : List String) (bi : Builtins) : List String :=
  (match bi with
   | .asked => builtins
   | .none => []
   | .prompted => builtins.filter PROMPTED_BUILTINS.contains) ++
  ((registry.filter (fun t => t != "approve")).map (fun t => "mcp__" ++ SERVER ++ "__" ++ t))

/-- `RefusingAsker::ask`: the answer, and the prompts it delivered to anyone
    (0xEA frames, notifications, pushes). The second component is the
    contract: it is always empty. -/
def refusingAsk (tool : String) : Answer × List String :=
  (if surfaceNames.contains tool then .approved else .denied, [])

/-- The deny text of an assistant turn (`ASSISTANT_REFUSED`). -/
def ASSISTANT_REFUSED : String :=
  "Not available from this assistant: running commands, changing or reading files, and going online all need the owner's approval on the CluTerm dashboard, and this assistant has no way to ask for it. Do not retry. Tell the user in one short sentence that this needs approval on the CluTerm dashboard."

/-- `ApprovalTool::call` on an assistant turn's endpoint. -/
def assistantToolCall (toolName : Option String) (input : Option String) : Verdict :=
  match toolName, input with
  | some t, some i =>
    if t.isEmpty then .deny "permission request refused: expected {tool_name, input}"
    else match (refusingAsk t).1 with
      | .approved => .allow i
      | _ => .deny ASSISTANT_REFUSED
  | _, _ => .deny "permission request refused: expected {tool_name, input}"

/-! ## One key's turns (`assistant_endpoint.rs` `converse`) -/

structure Sess where
  /-- The turn running now, if any. -/
  running : Option Nat
  /-- `running` is to be withdrawn when it ends, not parked: the key's thread
      was mutated while it ran (`transcript_mutated` → `Ending::Mutated`), or
      the key was revoked / the connector switched off (`stop_reason` →
      `Ending::Stopped`, the turn cancelled). -/
  withdraw : Bool
  /-- A turn that finished and has not been claimed (`KeySession::parked`). -/
  undelivered : Option Nat
  /-- The next turn id. -/
  next : Nat
  /-- Ghost: every turn started, in order. -/
  started : List Nat
  /-- Ghost: every delivery made, in order (a turn id per delivery). -/
  delivered : List Nat
  /-- Ghost: every turn whose result was withdrawn — dropped by a mutation of
      the key's thread (parked or still running), or stopped. -/
  dropped : List Nat
  deriving DecidableEq, Repr

def Sess.init : Sess :=
  { running := none, withdraw := false, undelivered := none, next := 0, started := [],
    delivered := [], dropped := [] }

inductive Ev where
  /-- A call. `result` = its text is a result request (`is_result_request`);
      `inTime` = the turn it waits on — the one it starts, or the running one
      a result request waits for — ends inside the deadline. -/
  | call (result inTime : Bool)
  /-- The running turn ends after its call answered. -/
  | finish
  /-- A `turnOp` edit/delete or a 0xF8 clear lands on the key's thread
      (`transcript_mutated`). -/
  | mutate
  /-- A waiter that waited on turn `id` wakes and claims it — ANY number of
      these, at any point: the calls a real endpoint runs concurrently. -/
  | claim (id : Nat)
  /-- The running turn's re-check finds its key revoked or the connector
      off: the turn is cancelled (`spawn_turn`). -/
  | stop
  deriving DecidableEq, Repr

/-- What a call answers. `led p now` = an unseen result `p` leads this call's
    answer: the new turn's id, or `none` for "still working". `withdrawn` =
    the result it would have delivered was dropped or already claimed. -/
inductive Out where
  | answered (id : Nat)
  | stillWorking
  | busy
  | delivered (id : Nat)
  | led (prev : Nat) (now : Option Nat)
  | withdrawn
  | nothing
  deriving DecidableEq, Repr

def startOut (lead : Option Nat) (now : Option Nat) : Out :=
  match lead with
  | some p => .led p now
  | none => match now with
    | some i => .answered i
    | none => .stillWorking

/-- The running turn ends: parked, or — marked to be withdrawn while it ran
    (its thread mutated, its key revoked, the connector off) — dropped. -/
def endTurn (s : Sess) (id : Nat) : Sess :=
  if s.withdraw then { s with running := none, withdraw := false, dropped := s.dropped ++ [id] }
  else { s with running := none, undelivered := some id }

/-- A waiter claims turn `id`: delivered iff it is the parked result. -/
def claimS (s : Sess) (id : Nat) : Sess × Out :=
  if s.undelivered = some id then
    ({ s with undelivered := none, delivered := s.delivered ++ [id] }, .delivered id)
  else (s, .withdrawn)

/-- A call that finds nothing running starts a turn; a parked result leads
    its answer (taken under the same lock — nothing is parked while a turn
    runs). -/
def startS (s : Sess) (inTime : Bool) : Sess × Out :=
  let id := s.next
  let base := { s with next := s.next + 1, undelivered := none, started := s.started ++ [id],
                       delivered := s.delivered ++ s.undelivered.toList, withdraw := false }
  if inTime then ({ base with delivered := base.delivered ++ [id] }, startOut s.undelivered (some id))
  else ({ base with running := some id }, startOut s.undelivered none)

/-- One event on one key's session. Every delivery but the lead is a claim. -/
def stepS (s : Sess) : Ev → Sess × Out
  | .finish =>
    match s.running with
    | some id => (endTurn s id, .nothing)
    | none => (s, .nothing)
  | .mutate =>
    ({ s with undelivered := none, dropped := s.dropped ++ s.undelivered.toList,
              withdraw := s.running.isSome }, .nothing)
  | .claim id => claimS s id
  | .stop => ({ s with withdraw := s.running.isSome }, .nothing)
  | .call result inTime =>
    match s.running, result, s.undelivered with
    | some id, true, _ => if inTime then claimS (endTurn s id) id else (s, .stillWorking)
    | some _, false, _ => (s, .busy)
    | none, true, some u => claimS s u
    | none, _, _ => startS s inTime

def runS : Sess → List Ev → Sess
  | s, [] => s
  | s, e :: es => runS (stepS s e).1 es

end RemoteMcp.Assistant
