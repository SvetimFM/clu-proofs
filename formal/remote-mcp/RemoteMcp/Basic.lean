/-
  Basic.lean — vocabulary shared by the device AS, the connector surface and
  the asker: scopes, Rust's whitespace/control classes, the grant view the
  `/mcp` surface works from, and the token authority's refusals.
-/
namespace RemoteMcp

/-- The only scopes that mean anything (`SCOPE_MEMORY`, `SCOPE_ASK`). -/
def SCOPE_MEMORY : String := "mcp:memory"
def SCOPE_ASK : String := "mcp:ask"
def SCOPES : List String := [SCOPE_MEMORY, SCOPE_ASK]

/-- Unicode `White_Space`, which is what Rust's `str::trim` strips. -/
def isRustWs (c : Char) : Bool :=
  let n := c.toNat
  (9 ≤ n && n ≤ 13) || n == 32 || n == 0x85 || n == 0xA0 || n == 0x1680 ||
  (0x2000 ≤ n && n ≤ 0x200A) || n == 0x2028 || n == 0x2029 || n == 0x202F ||
  n == 0x205F || n == 0x3000

/-- Unicode general category `Cc` — Rust's `char::is_control`. -/
def isControl (c : Char) : Bool :=
  let n := c.toNat
  n ≤ 0x1F || (0x7F ≤ n && n ≤ 0x9F)

def rustTrim (s : List Char) : List Char :=
  ((s.dropWhile isRustWs).reverse.dropWhile isRustWs).reverse

/-- `scope.split(' ').filter(|s| !s.is_empty())`. -/
def splitSpaces : List Char → List (List Char)
  | [] => [[]]
  | c :: cs =>
    match splitSpaces cs with
    | [] => [[c]]  -- unreachable: splitSpaces never returns []
    | w :: ws => if c == ' ' then [] :: w :: ws else (c :: w) :: ws

def parseScopes (s : String) : List String :=
  ((splitSpaces s.toList).filter (fun w => !w.isEmpty)).map String.ofList

/-- The `/oauth/authorize` scope rule (spec §3.2, RFC 6749 §3.3): space-
    separated; words that are not supported scopes are dropped (never
    granted); nothing left ⇒ both. The result is in canonical order,
    duplicates dropped. Total: no scope request is refused (`none` is kept in
    the type for the refusal arm of `DeviceAS`, now unreachable). -/
def parseScopeParam (raw : Option String) : Option (List String) :=
  let known := SCOPES.filter ((parseScopes (raw.getD "")).contains ·)
  if known.isEmpty then some SCOPES else some known

def formatScope (xs : List String) : String := " ".intercalate xs

/-- What a grant may do (`clud_mcp_server_core::Acl`), its four permission
    bits. The owner can edit them after the consent. NOT modelled: the ACL's
    memory category scopes and its own expiry date, both of which only
    refuse more. -/
structure Acl where
  /-- `memory` with `search` / `list` / `get`. -/
  memRead : Bool
  /-- `memory` with `save`. -/
  memWrite : Bool
  /-- `ask_clu`. -/
  ask : Bool
  /-- The Clu chat tier. Assistant keys only; the store refuses it on a grant. -/
  chat : Bool
  deriving DecidableEq, Repr

/-- `Acl::default_for_grant`: a fresh grant may do what its scopes say. -/
def Acl.ofScopes (scopes : List String) : Acl :=
  { memRead := scopes.contains SCOPE_MEMORY, memWrite := scopes.contains SCOPE_MEMORY,
    ask := scopes.contains SCOPE_ASK, chat := false }

/-- What an accepted connector bearer means to the `/mcp` surface — the v2
    successor of v1's JWT-derived `ConnectorGrant`: the registered client's
    name, the grant's UUID, the scopes the owner consented to and the grant's
    permissions as they stand now, read from the device's own store. -/
structure Grant where
  clientName : String
  grantId : String
  scopes : List String
  acl : Acl := Acl.ofScopes scopes
  deriving DecidableEq, Repr

def Grant.hasScope (g : Grant) (s : String) : Bool := g.scopes.contains s

/-- A grant whose permissions are still the ones its consent gave it. -/
def Grant.Unedited (g : Grant) : Prop := g.acl = Acl.ofScopes g.scopes

instance (g : Grant) : Decidable g.Unedited := inferInstanceAs (Decidable (_ = _))

/-- Why the token authority refused a bearer. All three are `401` +
    `WWW-Authenticate: Bearer resource_metadata=…` on the wire. -/
inductive Rejection where
  /-- no `Authorization: Bearer`. -/
  | missing
  /-- not a live access token of this device (unknown, a refresh token, or
      its grant is gone). -/
  | invalid
  /-- a known access token past `expires_at`. -/
  | expired
  deriving DecidableEq, Repr

end RemoteMcp
