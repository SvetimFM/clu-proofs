/-
  DeviceAS.lean — the v2 connector as ONE state machine on the device: its
  own OAuth 2.1 authorization server (spec v2 §3.2), the owner-client consent
  channel (§3.3), the entitlement oracle (§3.4), the `/mcp` surface behind a
  store-backed token authority, and the adversary of §5 as an explicit set of
  actions.

  One `Act` = one route invocation / one channel event, executed atomically
  (A-ATOMIC). Every HTTP request is made by a `Party`: an honest chatbot
  client, or `adv` — the network, the terminal relay, the connector relay and
  cluterm.com without the power to change DNS, colluding, and holding the
  device relay JWT (spec §8.1: the JWT is no AS credential here; what it buys
  at the ACME route and the relay link is `Transport.lean`). Whoever controls
  the PRODUCTION cluterm.com deployment can change DNS and is outside `adv`:
  see `Transport.A3_zone_owner_can`. What the adversary can do is exactly:

  * everything any HTTP client can do (`http .adv _`): register, start an
    authorization, poll, present codes / tokens, call `/mcp` — the device's
    endpoints are public;
  * answer the entitlement query (the `entitled` bit on every `authorize` /
    `tokenRefresh`, which the SERVER chooses, even on honest requests);
  * try to answer a consent prompt (`answer _ _ r` with `r ≠ ownerClient`:
    as the server, the relay, or a peer device);
  * route / refuse / observe metadata (`relay`) and write the device's ACME
    TXT record (`acme`) — neither touches the AS; refusing a stream is a
    trace that omits the step.

  It is ASSUMED not to answer as an owner client (A-CONSENT: the owner's app
  runs honest code) and not to read or alter another party's request or
  response (A-TLS, derived in `Transport.lean`): responses are observed only
  by the party that made the request (the `knows` ghost), which is what H1
  `Unguessable` speaks about.

  Store semantics mirror `connector_store.rs`: every lookup by primary key is
  the FIRST matching row (`find?`); the two conditional UPDATEs (burn a code,
  retire a refresh token) touch exactly the rows that still match; deleting a
  grant deletes its codes, tokens and connector sessions. Sweeping expired
  rows is not modelled: it deletes only rows every check already refuses
  (the one visible difference — a retired refresh token presented after it
  was swept is `invalid_grant` without revoking — only revokes LESS).

  Ghost state (never on the wire, only for statements): `knows`, `owners`,
  `answers`, and the pending rows' `requester`.
-/
import RemoteMcp.Surface
import RemoteMcp.Consent

namespace RemoteMcp.Dev

open RemoteMcp

/-! ## Parties, responders, parameters -/

/-- Who makes an HTTP request. `adv` is the whole §5 adversary. -/
inductive Party where
  | client (n : Nat)
  | adv
  deriving DecidableEq, Repr

/-- Who a consent answer (0xEB / notification ack) came from, as the control
    channel authenticated it. Only an owner client is admitted. -/
inductive Responder where
  /-- An ADMITTED owner client session (passes the admission floor). -/
  | ownerClient
  /-- A VERIFIED peer device (its id bound to the key it presented). -/
  | peer (d : String)
  /-- A client session the admission floor refuses. -/
  | unadmittedClient
  /-- A peer device claiming `d` without that id being verified. -/
  | unverifiedPeer (d : String)
  /-- A client session carrying a verified 0xDF DEVICE bind. -/
  | deviceBoundClient
  | server
  | relay
  deriving DecidableEq, Repr

/-- The consent admission rule: `ConsentBinding::OwnerClient`. -/
def admitsR : Responder → Bool
  | .ownerClient => true
  | _ => false

/-- The responder as the 0xEB handler sees it (`HandlerContext::principal`,
    `Consent.Principal`). The server and the relays have no E2E session, so
    they have no representation there at all (`none` = cannot reach the
    registry). -/
def Responder.principal? : Responder → Option Consent.Principal
  | .ownerClient => some .ownerClient
  | .peer d => some (.device (some d))
  | .unadmittedClient => some .unadmitted
  | .unverifiedPeer _ => some (.device none)
  | .deviceBoundClient => some .unadmitted
  | _ => none

inductive Kind where
  | access
  | refresh
  deriving DecidableEq, Repr

/-- `PENDING_TTL`, `CODE_TTL`, `ACCESS_TTL`, `REFRESH_TTL` (seconds). -/
def PENDING_TTL : Nat := 300
/-- After a decision the status poll keeps reading it at least this long
    (so an approval near the end of the 5 minutes still reaches the page). -/
def DECIDED_GRACE : Nat := 60
def CODE_TTL : Nat := 60
def ACCESS_TTL : Nat := 3600
def REFRESH_TTL : Nat := 30 * 24 * 60 * 60
def MAX_CLIENTS : Nat := 100
def MAX_REDIRECT_URIS : Nat := 10
/-- Admission limits on `/oauth/authorize` (a new consent prompt):
    `MAX_PENDING` requests waiting for the owner at once, and a rolling
    `PROMPT_WINDOW` in which at most `DEVICE_PROMPTS` prompts may be raised
    on the device and at most `CLIENT_PROMPTS` for one `client_id`. -/
def MAX_PENDING : Nat := 8
def PROMPT_WINDOW : Nat := 3600
def DEVICE_PROMPTS : Nat := 10
def CLIENT_PROMPTS : Nat := 3

/-- Deployment parameters and the pure helpers whose internals are not the
    point (their behaviour is still pinned by the vectors). -/
structure Params where
  /-- `base64url(sha256(verifier))` — A-PKCE. -/
  s256 : String → String
  /-- RFC 7636 verifier syntax (43–128 unreserved chars). -/
  verifierOk : String → Bool
  /-- 43 base64url chars. -/
  challengeOk : String → Bool
  /-- `https://…` or `http://localhost|127.0.0.1|[::1][:port]…`. -/
  redirectOk : String → Bool
  /-- `client_name` sanitation (`none` = nothing printable left). -/
  sanitize : String → Option String
  /-- The redirect URI's host — shown in the prompt, the default name. -/
  redirectHost : String → String
  /-- `<base>` = `https://<label>.<CONNECTOR_DOMAIN>[:port]`. -/
  base : String
  /-- How a grant id is rendered (`connector_grants.grant_id`, a v4 UUID). -/
  grantUuid : Nat → String
  /-- The admission limits (`MAX_PENDING` + the prompt budget) are on. Every
      theorem is proved for both values; `B2`/`B3` relate the two. -/
  limits : Bool := true

def Params.resource (P : Params) : String := P.base ++ "/mcp"

/-! ## Rows -/

structure ClientRow where
  id : Nat
  name : String
  redirects : List String
  deriving DecidableEq, Repr

inductive PStatus where
  | waiting
  | approved (code : Nat)
  | denied
  deriving DecidableEq, Repr

/-- A pending authorization request (in memory, 5 min). `requester` is
    ghost: the party whose `/oauth/authorize` created it. -/
structure PendingRow where
  /-- The request id: the consent page's poll bearer. Never leaves the device
      except in the page returned to the requester (§8.2). -/
  id : Nat
  /-- The correlation id the owner-client prompt carries instead (§8.2). -/
  corr : Nat
  /-- The `__Host-cc_consent` cookie set on the page; the status poll needs it. -/
  cookie : Nat
  client : Nat
  redirect : String
  challenge : String
  scopes : List String
  state : Option String
  /-- When the prompt was raised (the budget's clock). -/
  created : Nat
  expires : Nat
  requester : Party
  status : PStatus
  /-- When the owner's answer was recorded (`none` while undecided). -/
  decidedAt : Option Nat := none
  deriving DecidableEq, Repr

/-- `connector_grants`. `requester` / `req` are ghost: which party's
    request the owner approved, and that request's id. -/
structure GrantRow where
  id : Nat
  client : Nat
  scopes : List String
  requester : Party
  req : Nat
  deriving DecidableEq, Repr

/-- `connector_codes`. -/
structure CodeRow where
  code : Nat
  grant : Nat
  client : Nat
  redirect : String
  challenge : String
  expires : Nat
  used : Bool
  deriving DecidableEq, Repr

/-- `connector_tokens`. -/
structure TokRow where
  tok : Nat
  kind : Kind
  grant : Nat
  expires : Nat
  retired : Bool
  deriving DecidableEq, Repr

/-- An ADMITTED consent answer (ghost log): for which request, from whom,
    which way, when. -/
structure Answered where
  req : Nat
  corr : Nat
  by_ : Responder
  approve : Bool
  time : Nat
  deriving DecidableEq, Repr

structure State where
  now : Nat
  /-- Fresh-value counter: every id / secret the device mints is `next`. -/
  next : Nat
  clients : List ClientRow
  pending : List PendingRow
  grants : List GrantRow
  codes : List CodeRow
  tokens : List TokRow
  /-- The surface's live sessions (id, grant UUID) and id counter. -/
  sessions : List (String × String)
  nextSid : Nat
  /-- ghost: which party observed which secret. -/
  knows : List (Party × Nat)
  /-- ghost: every minted secret, with the party it was minted FOR. -/
  owners : List (Nat × Party)
  /-- ghost: every admitted consent answer. -/
  answers : List Answered
  /-- The owner's permission edits, newest first: `(grant id, permissions)`.
      A grant with none here has the permissions its scopes gave it. (The Rust
      keeps them as columns of the grant row; ids are never reused, so an
      entry never outlives its meaning.) -/
  edits : List (Nat × Acl)
  /-- The owner-opened window for NEW connections (§8.3): `/oauth/authorize`
      raises a prompt only while `now < windowUntil`. Written by the CLI or
      the owner's dashboard. -/
  windowUntil : Nat
  deriving DecidableEq, Repr

def init : State :=
  { now := 0, next := 1, clients := [], pending := [], grants := [], codes := [], tokens := [],
    sessions := [], nextSid := 0, knows := [], owners := [], answers := [], edits := [], windowUntil := 0 }

/-! ## Operations -/

structure AuthzReq where
  client : Option Nat
  redirect : Option String
  responseType : Option String
  challenge : Option String
  method : Option String
  scope : Option String
  resource : Option String
  state : Option String
  deriving DecidableEq, Repr

inductive Http where
  | register (redirects : List String) (name : Option String)
  /-- `GET /oauth/authorize`; `entitled` = cluterm.com's answer (§3.4). -/
  | authorize (a : AuthzReq) (entitled : Bool)
  /-- `GET /oauth/authorize/status?request=` with the `__Host-cc_consent`
      cookie (`none` = no cookie). -/
  | status (req : Nat) (cookie : Option Nat)
  /-- `POST /oauth/token grant_type=authorization_code`. -/
  | tokenCode (code : Option Nat) (verifier redirect : Option String) (client : Option Nat)
      (resource : Option String)
  /-- `POST /oauth/token grant_type=refresh_token`; `entitled` as above. -/
  | tokenRefresh (rt : Option Nat) (client : Option Nat) (entitled : Bool)
  /-- `POST /oauth/revoke` (RFC 7009) with `token`. -/
  | revoke (tok : Nat)
  /-- `POST/GET/DELETE /mcp`. -/
  | mcp (req : Req)
  deriving DecidableEq, Repr

inductive Act where
  | http (p : Party) (h : Http)
  /-- A consent answer for the prompt with correlation id `corr`. -/
  | answer (corr : Nat) (approve : Bool) (by_ : Responder)
  /-- `cluterm connector revoke <grant>` (the connector's own database, the
      machine's owner). -/
  | ownerRevoke (grant : Nat)
  /-- The owner edits a grant's permissions (the dashboard's Permissions panel,
      `cluterm connector grants set`): narrower at once, wider after a
      confirmation on this machine. The confirmation itself is not modelled;
      that only the owner reaches this step is `V6_only_the_owner_edits`. -/
  | ownerSetAcl (grant : Nat) (acl : Acl)
  | tick (dt : Nat)
  /-- The relay routes / refuses / observes metadata. -/
  | relay
  /-- An ACME TXT write reaching cluterm.com. The AS state has no DNS in it;
      what such a write can achieve is `RemoteMcp/Transport.lean`. -/
  | acme
  /-- `cluterm connector enable` / `allow-new [--minutes N]` (1–60). -/
  | allowNew (minutes : Nat)
  /-- `cluterm connector allow-new --close`. -/
  | closeWindow
  /-- The 5-minute sweep: deletes every grant with no live refresh token and
      no live unused code (§8.5). -/
  | sweep
  deriving DecidableEq, Repr

inductive Outcome where
  | registered (client : Nat)
  | registerError (status : Nat) (err : String)
  /-- 400 HTML, no redirect: unknown client / unregistered redirect. -/
  | pageError
  /-- 302 to `redirect_uri?error=…[&error_description=…]&state=…`. -/
  | redirectError (err : String) (desc : Option String)
  /-- 200 consent page; a consent prompt was raised for request `req`. -/
  | consentPage (req : Nat)
  | stPending
  | stApproved (code : Nat)
  | stDenied
  | stExpired
  /-- 200 `{access_token, token_type:"Bearer", expires_in:3600, refresh_token, scope}`. -/
  | tokens (access refresh : Nat)
  /-- 400 `{error}`. -/
  | tokenError (err : String)
  | revoked
  | mcp (r : Resp)
  | answered (approve : Bool)
  /-- The owner's permission edit was written / refused (nothing changed). -/
  | aclSet
  | aclRefused
  | ignored
  | notFound
  | unit
  deriving DecidableEq, Repr

def isTokens : Outcome → Bool
  | .tokens _ _ => true
  | _ => false

/-! ## Store helpers -/

def findClient (s : State) (id : Nat) : Option ClientRow := s.clients.find? (·.id == id)
def findGrant (s : State) (g : Nat) : Option GrantRow := s.grants.find? (·.id == g)

/-- A grant's permissions right now: the owner's newest edit, or what its
    scopes gave it. -/
def aclOf (s : State) (g : GrantRow) : Acl :=
  match s.edits.find? (·.1 == g.id) with
  | some e => e.2
  | none => Acl.ofScopes g.scopes

/-- Delete a grant with its codes, tokens and connector sessions. -/
def deleteGrant (P : Params) (s : State) (g : Nat) : State :=
  { s with grants := s.grants.filter (·.id != g),
           codes := s.codes.filter (·.grant != g),
           tokens := s.tokens.filter (·.grant != g),
           sessions := s.sessions.filter (·.2 != P.grantUuid g) }

/-- Record a decision (and when it was made). -/
def setStatus (s : State) (id : Nat) (st : PStatus) : State :=
  { s with pending := s.pending.map fun r =>
      if r.id == id then { r with status := st, decidedAt := some s.now } else r }

/-- Whether the status poll still reads a request: an undecided one until
    `created + 300`, a decided one until `max(created + 300, decided + 60)`. -/
def readable (s : State) (pr : PendingRow) : Bool :=
  decide (s.now < pr.expires) ||
    (match pr.decidedAt with
     | some d => pr.status != .waiting && decide (s.now < d + DECIDED_GRACE)
     | none => false)

/-- Burn a code (the conditional UPDATE `… WHERE used_at IS NULL`). -/
def burn (s : State) (c : Nat) : State :=
  { s with codes := s.codes.map fun r => if r.code == c then { r with used := true } else r }

/-- Retire a refresh token. -/
def retire (s : State) (t : Nat) : State :=
  { s with tokens := s.tokens.map fun r =>
      if r.tok == t && r.kind == .refresh then { r with retired := true } else r }

/-- Mint an access + refresh token pair for grant `g`, returned to `p`. -/
def issue (s : State) (p : Party) (g : GrantRow) : State × Outcome :=
  let a := s.next
  let r := s.next + 1
  ({ s with next := s.next + 2,
            tokens := s.tokens ++ [⟨a, .access, g.id, s.now + ACCESS_TTL, false⟩,
                                   ⟨r, .refresh, g.id, s.now + REFRESH_TTL, false⟩],
            knows := s.knows ++ [(p, a), (p, r)],
            owners := s.owners ++ [(a, g.requester), (r, g.requester)] },
   .tokens a r)

/-! ## The token authority (`/mcp`) -/

/-- The live access-token row a bearer names, and its grant. -/
def authorityRow (s : State) (b : Option Nat) : Option (TokRow × GrantRow) :=
  match b with
  | none => none
  | some x =>
    match s.tokens.find? (fun r => r.tok == x && r.kind == .access) with
    | none => none
    | some t =>
      if t.expires ≤ s.now || t.retired then none else
      match findGrant s t.grant with
      | none => none
      | some g => some (t, g)

/-- The store-backed token authority `ConnectorServer` asks. -/
def authority (P : Params) (s : State) : Authority := fun b =>
  match b with
  | none => .error .missing
  | some x =>
    match s.tokens.find? (fun r => r.tok == x && r.kind == .access) with
    | none => .error .invalid
    | some t =>
      if t.expires ≤ s.now then .error .expired else
      if t.retired then .error .invalid else
      match findGrant s t.grant with
      | none => .error .invalid
      | some g =>
        match findClient s g.client with
        | none => .error .invalid
        | some c => .ok { clientName := c.name, grantId := P.grantUuid g.id, scopes := g.scopes,
                          acl := aclOf s g }

/-! ## Routes -/

/-- A request that can still be answered: undecided and inside its window. -/
def liveWaiting (s : State) (r : PendingRow) : Bool := r.status == .waiting && decide (s.now < r.expires)

def register (P : Params) (s : State) (redirects : List String) (name : Option String) :
    State × Outcome :=
  if redirects.isEmpty || decide (redirects.length > MAX_REDIRECT_URIS) || !redirects.all P.redirectOk
  then (s, .registerError 400 "invalid_redirect_uri") else
  let uris := redirects.eraseDups
  match (match name with | none => some (P.redirectHost uris.head!) | some n => P.sanitize n) with
  | none => (s, .registerError 400 "invalid_client_metadata")
  | some n =>
    let room : Option (List ClientRow) :=
      if s.clients.length < MAX_CLIENTS then some s.clients
      else match s.clients.find? (fun c => !s.grants.any (·.client == c.id) &&
                                             !s.pending.any (fun r => r.client == c.id && liveWaiting s r)) with
        | none => none
        | some v => some (s.clients.filter (·.id != v.id))
    match room with
    | none => (s, .registerError 429 "too_many_clients")
    | some cs =>
      ({ s with next := s.next + 1, clients := cs ++ [⟨s.next, n, uris⟩] }, .registered s.next)

/-- Requests still waiting for the owner (live, undecided). -/
def waitingCount (s : State) : Nat :=
  (s.pending.filter fun r => liveWaiting s r).length

/-- Prompts raised in the rolling window, optionally for one client. A
    prompt raised at `t` counts while `now < t + PROMPT_WINDOW`. -/
def promptsInWindow (s : State) (forClient : Option Nat) : Nat :=
  (s.pending.filter fun r => decide (s.now < r.created + PROMPT_WINDOW) &&
    (match forClient with | some c => r.client == c | none => true)).length

/-- An authorize that would raise a prompt is refused (`temporarily_unavailable`,
    nothing else changes) when any limit is reached. -/
def overLimit (s : State) (cid : Nat) : Bool :=
  decide (waitingCount s ≥ MAX_PENDING) || decide (promptsInWindow s none ≥ DEVICE_PROMPTS) ||
    decide (promptsInWindow s (some cid) ≥ CLIENT_PROMPTS)

def authorize (P : Params) (s : State) (p : Party) (a : AuthzReq) (entitled : Bool) :
    State × Outcome :=
  match a.client with
  | none => (s, .pageError)
  | some cid =>
  match findClient s cid with
  | none => (s, .pageError)
  | some c =>
  match a.redirect with
  | none => (s, .pageError)
  | some r =>
  if !c.redirects.contains r then (s, .pageError) else
  if a.responseType != some "code" then (s, .redirectError "unsupported_response_type" none) else
  if a.method != some "S256" then (s, .redirectError "invalid_request" none) else
  match a.challenge with
  | none => (s, .redirectError "invalid_request" none)
  | some ch =>
  if !P.challengeOk ch then (s, .redirectError "invalid_request" none) else
  match parseScopeParam a.scope with
  | none => (s, .redirectError "invalid_scope" none)
  | some sc =>
  if !(a.resource.isNone || a.resource == some P.resource) then
    (s, .redirectError "invalid_target" none) else
  if !decide (s.now < s.windowUntil) then
    (s, .redirectError "access_denied" (some "not_accepting_new_connections")) else
  if !entitled then (s, .redirectError "access_denied" (some "plan")) else
  if P.limits && overLimit s cid then (s, .redirectError "temporarily_unavailable" none) else
  let row : PendingRow := { id := s.next, corr := s.next + 1, cookie := s.next + 2, client := cid,
                            redirect := r, challenge := ch, scopes := sc,
                            state := a.state, created := s.now, expires := s.now + PENDING_TTL,
                            requester := p,
                            status := .waiting }
  -- The page (request id + cookie) goes to the requester; the prompt, with
  -- only the correlation id, goes to owner clients.
  ({ s with next := s.next + 3, pending := s.pending ++ [row],
            knows := s.knows ++ [(p, s.next), (p, s.next + 2)],
            owners := s.owners ++ [(s.next, p), (s.next + 2, p)] },
   .consentPage s.next)

def status (s : State) (p : Party) (req : Nat) (cookie : Option Nat) : State × Outcome :=
  match s.pending.find? (·.id == req) with
  | none => (s, .stExpired)
  | some pr =>
    if cookie != some pr.cookie then (s, .stExpired) else
    if !readable s pr then (s, .stExpired) else
    match pr.status with
    | .waiting => (s, .stPending)
    | .denied => (s, .stDenied)
    | .approved c => ({ s with knows := s.knows ++ [(p, c)] }, .stApproved c)

/-- A consent answer. Admitted only from an owner client, only for a live
    waiting request. Approve ⇒ the grant row and the request's code, once. -/
def answer (s : State) (corr : Nat) (approve : Bool) (r : Responder) : State × Outcome :=
  if !admitsR r then (s, .ignored) else
  match s.pending.find? (·.corr == corr) with
  | none => (s, .ignored)
  | some pr =>
    if pr.expires ≤ s.now then (s, .ignored) else
    if pr.status != .waiting then (s, .ignored) else
    let log := s.answers ++ [⟨pr.id, corr, r, approve, s.now⟩]
    if !approve then ({ setStatus s pr.id .denied with answers := log }, .answered false) else
    match findClient s pr.client with
    | none => ({ setStatus s pr.id .denied with answers := log }, .answered false)
    | some _ =>
      let g := s.next
      let c := s.next + 1
      ({ setStatus s pr.id (.approved c) with
           next := s.next + 2,
           grants := s.grants ++ [⟨g, pr.client, pr.scopes, pr.requester, pr.id⟩],
           codes := s.codes ++ [⟨c, g, pr.client, pr.redirect, pr.challenge, s.now + CODE_TTL, false⟩],
           owners := s.owners ++ [(c, pr.requester)],
           answers := log },
       .answered true)

def tokenCode (P : Params) (s : State) (p : Party) (code : Option Nat) (verifier redirect : Option String)
    (client : Option Nat) (resource : Option String) : State × Outcome :=
  match code, verifier, redirect, client with
  | some c, some v, some r, some cl =>
    match s.codes.find? (·.code == c) with
    | none => (s, .tokenError "invalid_grant")
    | some row =>
      if row.used then (deleteGrant P s row.grant, .tokenError "invalid_grant") else
      -- From here on the code is burned, whatever the verdict.
      if row.expires ≤ s.now then (burn s c, .tokenError "invalid_grant") else
      if row.client != cl then (burn s c, .tokenError "invalid_grant") else
      if row.redirect != r then (burn s c, .tokenError "invalid_grant") else
      if !(resource.isNone || resource == some P.resource) then
        (burn s c, .tokenError "invalid_target") else
      if !(P.verifierOk v && P.s256 v == row.challenge) then
        (burn s c, .tokenError "invalid_grant") else
      match findGrant s row.grant with
      | none => (burn s c, .tokenError "invalid_grant")
      | some g => issue (burn s c) p g
  | _, _, _, _ => (s, .tokenError "invalid_request")

def tokenRefresh (P : Params) (s : State) (p : Party) (rt : Option Nat) (client : Option Nat)
    (entitled : Bool) : State × Outcome :=
  match rt, client with
  | none, _ => (s, .tokenError "invalid_request")
  | _, none => (s, .tokenError "invalid_request")
  | some t, some cl =>
  match s.tokens.find? (fun r => r.tok == t && r.kind == .refresh) with
  | none => (s, .tokenError "invalid_grant")
  | some row =>
  if row.retired then (deleteGrant P s row.grant, .tokenError "invalid_grant") else
  if row.expires ≤ s.now then (s, .tokenError "invalid_grant") else
  match findGrant s row.grant with
  | none => (s, .tokenError "invalid_grant")
  | some g =>
  if cl != g.client then (s, .tokenError "invalid_grant") else
  if !entitled then (s, .tokenError "invalid_grant") else
  issue (retire s t) p g

/-- RFC 7009: a known token (either kind, any state) ends its grant. -/
def revoke (P : Params) (s : State) (t : Nat) : State × Outcome :=
  match s.tokens.find? (·.tok == t) with
  | none => (s, .revoked)
  | some row => (deleteGrant P s row.grant, .revoked)

/-- A grant the sweep keeps: it has a live refresh token or a live unused code. -/
def liveGrant (s : State) (g : GrantRow) : Bool :=
  s.tokens.any (fun t => t.grant == g.id && t.kind == .refresh && !t.retired && decide (s.now < t.expires)) ||
  s.codes.any (fun c => c.grant == g.id && !c.used && decide (s.now < c.expires))

/-- The sweep: every other grant is deleted with its codes, tokens and
    sessions. -/
def sweep (P : Params) (s : State) : State :=
  let dead := (s.grants.filter (fun g => !liveGrant s g)).map (·.id)
  { s with grants := s.grants.filter (liveGrant s),
           codes := s.codes.filter (fun c => !dead.contains c.grant),
           tokens := s.tokens.filter (fun t => !dead.contains t.grant),
           sessions := s.sessions.filter (fun x => !(dead.map P.grantUuid).contains x.2) }

def mcp (P : Params) (s : State) (req : Req) : State × Outcome :=
  let (st', r) := handle (authority P s) { sessions := s.sessions, next := s.nextSid } req
  ({ s with sessions := st'.sessions, nextSid := st'.next }, .mcp r)

def stepHttp (P : Params) (s : State) (p : Party) : Http → State × Outcome
  | .register rs n => register P s rs n
  | .authorize a e => authorize P s p a e
  | .status r c => status s p r c
  | .tokenCode c v r cl res => tokenCode P s p c v r cl res
  | .tokenRefresh t cl e => tokenRefresh P s p t cl e
  | .revoke t => revoke P s t
  | .mcp q => mcp P s q

def step (P : Params) (s : State) : Act → State × Outcome
  | .http p h => stepHttp P s p h
  | .answer id a r => answer s id a r
  | .ownerRevoke g =>
    if s.grants.any (·.id == g) then (deleteGrant P s g, .revoked) else (s, .notFound)
  | .ownerSetAcl g acl =>
    if acl.chat then (s, .aclRefused) else
    if s.grants.any (·.id == g) then ({ s with edits := (g, acl) :: s.edits }, .aclSet)
    else (s, .notFound)
  | .tick dt => ({ s with now := s.now + dt }, .unit)
  | .relay => (s, .unit)
  | .acme => (s, .unit)
  | .allowNew m =>
    if 1 ≤ m && m ≤ 60 then ({ s with windowUntil := s.now + m * 60 }, .unit) else (s, .notFound)
  | .closeWindow => ({ s with windowUntil := s.now }, .unit)
  | .sweep => (sweep P s, .unit)

/-- The execution of a trace: every (pre-state, act, outcome). -/
def exec (P : Params) : State → List Act → List (State × Act × Outcome)
  | _, [] => []
  | s, a :: as => (s, a, (step P s a).2) :: exec P (step P s a).1 as

def run (P : Params) : State → List Act → State
  | s, [] => s
  | s, a :: as => run P (step P s a).1 as

/-! ## The adversary (§5) -/

/-- The adversary's actions: any HTTP request made as `adv`, a consent answer
    from anyone but an owner client, relay routing / refusal / observation,
    and the ACME TXT write. (Its third capability — answering the
    entitlement query — is the `entitled` bit carried by every
    `authorize`/`tokenRefresh`, honest or not; V9 is about it.) -/
def AdvAct : Act → Prop
  | .http .adv _ => True
  | .answer _ _ r => r ≠ .ownerClient
  | .relay => True
  | .acme => True
  | _ => False

/-- The §5 PRIVILEGED capabilities — what the relays and cluterm.com can do
    beyond being an HTTP client. -/
def PrivAct : Act → Prop
  | .answer _ _ r => r ≠ .ownerClient
  | .relay => True
  | .acme => True
  | _ => False

/-! ## H1 — unguessable secrets -/

/-- The secrets an HTTP request presents. -/
def presented : Http → List Nat
  | .status r c => r :: c.toList
  | .tokenCode (some c) _ _ _ _ => [c]
  | .tokenRefresh (some t) _ _ => [t]
  | .revoke t => [t]
  | .mcp q => q.auth.toList
  | _ => []

/-- **H1.** A party presents a secret the device minted only if it observed
    it. (A value the device never minted may be presented freely.) -/
def Unguessable (s : State) : Act → Prop
  | .http p h => ∀ x ∈ presented h, (∃ q, (x, q) ∈ s.owners) → (p, x) ∈ s.knows
  | _ => True

def TraceUnguessable (P : Params) : State → List Act → Prop
  | _, [] => True
  | s, a :: as => Unguessable s a ∧ TraceUnguessable P (step P s a).1 as

/-! ## Entitlement (V9) -/

def Http.withEnt (b : Bool) : Http → Http
  | .authorize a _ => .authorize a b
  | .tokenRefresh t cl _ => .tokenRefresh t cl b
  | h => h

def Act.withEnt (b : Bool) : Act → Act
  | .http p h => .http p (h.withEnt b)
  | a => a

/-- The server said NO on this step. -/
def Act.entFalse : Act → Bool
  | .http _ (.authorize _ false) => true
  | .http _ (.tokenRefresh _ _ false) => true
  | _ => false

end RemoteMcp.Dev
