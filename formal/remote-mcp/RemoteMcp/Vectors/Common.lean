/-
  Common.lean — the concrete deployment the vectors and the non-vacuity
  witnesses run on: symbolic PKCE (`S256(vK)`), a label-derived base URL
  (the spec's shared label vector), canonical-UUID grant ids.
-/
import RemoteMcp.DeviceAS

namespace RemoteMcp.Vectors

open RemoteMcp RemoteMcp.Dev

/-- Spec v2 §1's shared label vector: device
    `00000000-0000-4000-8000-000000000000` → this label. -/
def LABEL : String := "77fb2ff5259b14e7fbb1e95c0a548383"
def BASE : String := "https://" ++ LABEL ++ ".mcp.cluterm.com"
def R1 : String := "https://claude.ai/api/mcp/auth_callback"
def R2 : String := "https://chatgpt.com/connector_platform_oauth_redirect"
def R_LOCAL : String := "http://127.0.0.1:33418/callback"
def R_EVIL : String := "https://evil.example/cb"

def pad (w : Nat) (s : String) : String := String.ofList (List.replicate (w - s.length) '0') ++ s

/-- Grant ids: canonical lowercase v4-shaped UUIDs (the harness never
    compares them; it resolves grants by ordinal). -/
def grantUuidOf (n : Nat) : String := "00000000-0000-4000-8000-" ++ pad 12 (toString n)

def hostOf (u : String) : String :=
  let l := u.toList
  let rest := if "https://".toList.isPrefixOf l then l.drop 8
    else if "http://".toList.isPrefixOf l then l.drop 7 else l
  String.ofList (rest.takeWhile (· != '/'))

/-- Unicode general category `Cf` (format characters: soft hyphen, bidi
    controls, zero-width characters, …). -/
def isFormat (c : Char) : Bool :=
  let n := c.toNat
  n == 0xAD || (0x600 ≤ n && n ≤ 0x605) || n == 0x61C || n == 0x6DD || n == 0x70F || n == 0x180E ||
  (0x200B ≤ n && n ≤ 0x200F) || (0x202A ≤ n && n ≤ 0x202E) || (0x2060 ≤ n && n ≤ 0x2064) ||
  (0x2066 ≤ n && n ≤ 0x206F) || n == 0xFEFF || (0xFFF9 ≤ n && n ≤ 0xFFFB)

/-- Collapse runs of whitespace to one space. -/
def collapseWs : List Char → List Char
  | [] => []
  | c :: cs =>
    let rest := collapseWs cs
    if isRustWs c then
      match rest with
      | ' ' :: _ => rest
      | _ => ' ' :: rest
    else c :: rest

/-- `client_name` sanitation (§3.2 + §8.3): whitespace runs collapsed to one
    space, control and format (`Cf`) characters stripped, trimmed, at most 80
    chars; nothing left ⇒ `invalid_client_metadata`. -/
def sanitizeName (raw : String) : Option String :=
  let t := rustTrim (collapseWs (raw.toList.filter (fun c => isRustWs c || !(isControl c || isFormat c))))
  if t.isEmpty then none else some (String.ofList (rustTrim (t.take 80)))

def redirectOkSym (u : String) : Bool :=
  let l := u.toList
  "https://".toList.isPrefixOf l || "http://localhost".toList.isPrefixOf l ||
    "http://127.0.0.1".toList.isPrefixOf l || "http://[::1]".toList.isPrefixOf l

def symP : Params :=
  { s256 := fun v => "S256(" ++ v ++ ")",
    verifierOk := fun v => v != "short",
    challengeOk := fun c => c != "badchallenge",
    redirectOk := redirectOkSym,
    sanitize := sanitizeName,
    redirectHost := hostOf,
    base := BASE,
    grantUuid := grantUuidOf }

/-- A Bool check of H1 for one step (sound: `unguessable_of_B`). -/
def unguessableB (s : State) : Act → Bool
  | .http p h => (presented h).all fun x => !(s.owners.any (·.1 == x)) || s.knows.contains (p, x)
  | _ => true

def traceUnguessableB (P : Params) : State → List Act → Bool
  | _, [] => true
  | s, a :: as => unguessableB s a && traceUnguessableB P (step P s a).1 as

theorem unguessable_of_B {s : State} {a : Act} (h : unguessableB s a = true) : Unguessable s a := by
  cases a with
  | http p hh =>
    intro x hx ⟨q, hq⟩
    simp only [unguessableB, List.all_eq_true] at h
    have := h x hx
    have hany : s.owners.any (·.1 == x) = true := List.any_eq_true.mpr ⟨(x, q), hq, by simp⟩
    simp [hany] at this
    exact this
  | _ => trivial

theorem traceUnguessable_of_B (P : Params) (s : State) (acts : List Act)
    (h : traceUnguessableB P s acts = true) : TraceUnguessable P s acts := by
  induction acts generalizing s with
  | nil => trivial
  | cons a as ih =>
    simp only [traceUnguessableB, Bool.and_eq_true] at h
    exact ⟨unguessable_of_B h.1, ih _ h.2⟩

end RemoteMcp.Vectors
