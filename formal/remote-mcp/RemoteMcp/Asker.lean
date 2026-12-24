/-
  Asker.lean — who a connector `ask_clu` asks AS, and which thread it lands on.

  Mirrors `agent-rs/crates/clud-mcp-tools-batch-2/src/ask_clu.rs`:
  `asker_slug`, `ask_thread_id`, `ConnectorAsker::new`,
  `build_connector_request`, and the local tool's `build_request` namespace
  rule.

  Two versions of `ConnectorAsker::new` are modelled:
  * `askerOrig` — the first version of the code, before this proof: the thread
    namespace is the FIRST 8 letters/digits of `grant_id`. The theorem
    `T6_orig_not_injective` proves two distinct grants share a thread.
  * `asker` — the fix: `grant_id` must be a canonical lowercase UUID (what the
    device AS mints: `connector_grants.grant_id`, a v4 UUID), and the whole of it is
    the namespace. T6 is proved for this one.
-/
import RemoteMcp.Basic

namespace RemoteMcp

/-- `FROM_MAX_CHARS`. -/
def FROM_MAX : Nat := 120
/-- `SLUG_MAX_CHARS`. -/
def SLUG_MAX : Nat := 48

/-- `char::to_lowercase`, as far as it can produce ASCII: ASCII letters, plus
    the two non-ASCII code points whose lowercase contains an ASCII letter
    (U+0130 → "i̇", U+212A KELVIN SIGN → "k"). Every other non-ASCII
    char lowercases to non-ASCII chars only, and `asker_slug` treats every
    non-ASCII char the same way (a separator), so the rest are left as-is. -/
def rustLower (c : Char) : List Char :=
  if c.toNat = 0x130 then ['i', Char.ofNat 0x307]
  else if c.toNat = 0x212A then ['k']
  else [c.toLower]

def isAsciiAlnum (c : Char) : Bool :=
  ('a' ≤ c && c ≤ 'z') || ('A' ≤ c && c ≤ 'Z') || ('0' ≤ c && c ≤ '9')

/-- The loop body of `asker_slug` over the lowercased chars: `slug` is built
    reversed; stops once it holds `SLUG_MAX` chars. -/
def slugLoop : List Char → List Char → Bool → List Char
  | [], acc, _ => acc
  | c :: cs, acc, pending =>
    let (acc', pending') :=
      if isAsciiAlnum c then
        ((c :: (if pending && !acc.isEmpty then '-' :: acc else acc)), false)
      else (acc, true)
    if acc'.length ≥ SLUG_MAX then acc' else slugLoop cs acc' pending'

/-- `asker_slug`. -/
def askerSlug (s : List Char) : List Char :=
  let raw := (slugLoop (s.flatMap rustLower) [] false).reverse
  (raw.take SLUG_MAX).reverse.dropWhile (· == '-') |>.reverse

def ASK_PREFIX : List Char := "ask-".toList
def CONNECTOR_PREFIX : List Char := "connector-".toList

/-- `ask_thread_id(slug, fresh_suffix)`. -/
def askThreadId (slug : List Char) (fresh : Option (List Char)) : List Char :=
  match fresh with
  | some s => ASK_PREFIX ++ slug ++ ['-'] ++ s
  | none => ASK_PREFIX ++ slug

/-- A connector asker: the forced `from` and the thread slug. -/
structure Asker where
  «from» : String
  slug : List Char
  deriving DecidableEq, Repr

/-- The `from` / name rule shared by both versions. -/
def askerFrom (clientName : String) : Option String :=
  let name := String.ofList (rustTrim clientName.toList)
  let f := name ++ " (connector)"
  if name.isEmpty || f.length > FROM_MAX then none else some f

/-- `ConnectorAsker::new` before the fix (the finding; it no longer exists in
    the code). -/
def askerOrig (clientName grantId : String) : Option Asker :=
  let grant8 := ((grantId.toList.filter isAsciiAlnum).take 8).flatMap rustLower
  if grant8.length < 8 then none else
  match askerFrom clientName with
  | none => none
  | some f =>
    let client := askerSlug (rustTrim clientName.toList)
    some { «from» := f,
           slug := if client.isEmpty then CONNECTOR_PREFIX ++ grant8
                   else CONNECTOR_PREFIX ++ grant8 ++ ['-'] ++ client }

def isLowerHex (c : Char) : Bool := ('0' ≤ c && c ≤ '9') || ('a' ≤ c && c ≤ 'f')

/-- A canonical lowercase UUID: `8-4-4-4-12` lowercase hex digits. -/
def isCanonicalUuid (s : List Char) : Bool :=
  s.length == 36 &&
  (List.range 36).all fun i =>
    let c := s.getD i ' '
    if i == 8 || i == 13 || i == 18 || i == 23 then c == '-' else isLowerHex c

/-- `ConnectorAsker::new` AFTER the fix: the grant id must be a canonical
    lowercase UUID and the WHOLE id namespaces the thread. -/
def asker (clientName grantId : String) : Option Asker :=
  if !isCanonicalUuid grantId.toList then none else
  match askerFrom clientName with
  | none => none
  | some f =>
    let client := askerSlug (rustTrim clientName.toList)
    some { «from» := f,
           slug := if client.isEmpty then CONNECTOR_PREFIX ++ grantId.toList
                   else CONNECTOR_PREFIX ++ grantId.toList ++ ['-'] ++ client }

/-- The connector tool's arguments (`ConnectorAskArgs`, `deny_unknown_fields`).
    `extra` = the caller sent any other field — `from`, `device`, or junk. -/
structure ConnectorArgs where
  question : String
  context : Option String
  fresh : Option Bool
  timeoutMs : Option Nat
  extra : Bool
  deriving DecidableEq, Repr

/-- `AskCluRequest`'s identity-bearing fields (the rest are the question). -/
structure AskReq where
  «from» : String
  slug : List Char
  fresh : Bool
  device : Option String
  question : String
  deriving DecidableEq, Repr

def QUESTION_MAX : Nat := 8000

/-- `ConnectorAskCluTool::call` → `build_connector_request`: unknown fields
    are refused; the shared validation runs on the FORCED `from`; the slug is
    replaced by the asker's; `device` is always `None`. Only the question-shape
    rules that can refuse are modelled — none of them read `from`. -/
def buildConnectorRequest (args : ConnectorArgs) (a : Asker) : Except String AskReq :=
  if args.extra then .error "invalid arguments: unknown field" else
  let q := String.ofList (rustTrim args.question.toList)
  if q.isEmpty then .error "question is required" else
  if q.length > QUESTION_MAX then .error "question is too long" else
  .ok { «from» := a.from, slug := a.slug, fresh := args.fresh.getD false,
        device := none, question := q }

/-- `run_connector_ask`'s thread: the asker's standing thread, or with
    `fresh` a suffixed one (the suffix is the runner's randomness). -/
def connectorThread (r : AskReq) (suffix : List Char) : List Char :=
  askThreadId r.slug (if r.fresh then some suffix else none)

/-! ### Assistant keys (2026-10-02)

`AssistantAsker::new` — who a `POST /v1/chat/completions` call asks AS: the
key's label as `"<label> (assistant)"`, and a thread namespaced by the WHOLE
key id (a canonical v4 UUID, minted by the key store), exactly as the
connector's grant id namespaces its threads. -/

def ASSISTANT_PREFIX : List Char := "assistant-".toList

def assistantFrom (label : String) : Option String :=
  let name := String.ofList (rustTrim label.toList)
  let f := name ++ " (assistant)"
  if name.isEmpty || f.length > FROM_MAX then none else some f

/-- `AssistantAsker::new`. -/
def assistantAsker (label keyId : String) : Option Asker :=
  if !isCanonicalUuid keyId.toList then none else
  match assistantFrom label with
  | none => none
  | some f =>
    let l := askerSlug (rustTrim label.toList)
    some { «from» := f,
           slug := if l.isEmpty then ASSISTANT_PREFIX ++ keyId.toList
                   else ASSISTANT_PREFIX ++ keyId.toList ++ ['-'] ++ l }

/-- The LOCAL `ask_clu`'s slug rule after the hardening: a `from` whose slug
    lands in the connector namespace, or (since 2026-10-02) the assistant
    keys' namespace, is refused, so a local asker cannot write into (or read)
    a connector's or a key's thread. `none` = refused. -/
def localSlug (fromField : String) : Option (List Char) :=
  let s := askerSlug (rustTrim fromField.toList)
  if s.isEmpty then none
  else if s == "connector".toList || CONNECTOR_PREFIX.isPrefixOf s then none
  else if s == "assistant".toList || ASSISTANT_PREFIX.isPrefixOf s then none
  else some s

end RemoteMcp
