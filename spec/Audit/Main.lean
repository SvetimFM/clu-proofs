import Lean

/-!
# clu-audit

The dependency, initializer and registry gate over `spec/`. Exits 1 when any of
these fails:

1. every obligation in `theorems.txt` exists, is a theorem declared in
   `CluSpec` or `KernelVectors`, and passes the check of item 2;
2. every theorem in `CluSpec` and `KernelVectors` depends only on `propext`,
   `Classical.choice` and `Quot.sound`, plus the names in `trusted-native.txt`;
3. neither library postulates a constant (an `axiomInfo`), imports anything but
   `Init` and itself, or declares an initializer: no constant carries `[init]`
   or `[builtin_init]`, the attributes `initialize` and `builtin_initialize`
   add, whatever spelling added them;
4. every divergence-ledger entry names an audited theorem and an issue;
5. `surfaces.json` is consistent: a known status per surface; a specified
   surface's module exists and its obligations are in `theorems.txt`; a bound
   or converged surface's fixture exists and each binding test exists and
   names the fixture; a converged surface has no pending binding and nothing
   `outstanding`;
6. nothing but the two libraries is audited or built as spec: every module
   in the environment is `Init` or theirs, and every Lean source under
   `spec/` is a module of one of them that the environment contains, or one
   of the gate roots `Audit/Main.lean` and `Vectors/Main.lean`. A source
   anywhere else (another library, a relocated source directory) fails, and
   so does a symlink;
7. `statements.txt` is byte for byte what this build says: for every
   obligation its statement, printed, and a digest of the statement and of
   every definition of the two libraries it rests on. `--bless` writes the
   file, so a changed meaning is a change in a tracked file. Whether the new
   meaning is the right one is for whoever reads that diff.

This executable links none of the spec, and never runs spec code. A linked
module's initializers run when the executable starts, before `main`, so one of
them could print a passing summary and exit 0. It loads both libraries with
`importModules`, which runs no initializer, and reads the ledger from its
definition instead of evaluating it. Importing `Init` alone does not keep
initializers out: they need no `import Lean`.

Initializers also run at build time. The Lean frontend runs those of every
module a file imports, so `lake build` has already run them when this gate
starts. The grep fence in CI runs before the build and is what keeps them out;
item 3 is the same check by attribute instead of spelling.

It reads the environment as elaborated, so a declaration added without a kernel
check passes it. `lake env leanchecker CluSpec KernelVectors` is the gate for
that, and CI runs both.

This file is pinned by sha256 in `quality.yml` (job `spec`, the fence step),
like `lakefile.toml`: it imports `Lean` and the build compiles it, so the fence
cannot hold it to the spec's rules and pins it instead. A change here updates
the pin in the same PR.

Run from `spec/`.
-/

open Lean Std

instance : MonadEnv (StateRefT Environment IO) where
  getEnv := get
  modifyEnv f := modify f

def kernelAxioms : List Name := [``propext, ``Classical.choice, ``Quot.sound]

def auditedLibs : List Name := [`CluSpec, `KernelVectors]

def statuses : List String := ["planned", "specified", "bound", "converged", "excluded"]

/-- Non-blank lines that are not `#` comments. -/
def listFile (path : System.FilePath) : IO (List String) := do
  let lines := (← IO.FS.readFile path).splitOn "\n" |>.map (·.trimAscii.toString)
  return lines.filter fun l => !l.isEmpty && !l.startsWith "#"

def moduleOf (env : Environment) (n : Name) : Option Name :=
  env.getModuleIdxFor? n |>.map fun i => env.header.moduleNames[i.toNat]!

def inAuditedLib (env : Environment) (n : Name) : Bool :=
  match moduleOf env n with
  | some m => auditedLibs.any (·.isPrefixOf m)
  | none => false

/-- Modules the audited libraries may import: `Init` and their own. -/
def importAllowed (m : Name) : Bool :=
  (`Init :: auditedLibs).any (·.isPrefixOf m)

def axiomsOf (env : Environment) (n : Name) : IO (Array Name) :=
  (collectAxioms n : StateRefT Environment IO (Array Name)).run' env

/-! ## Initializers -/

/-- `[init]` and `[builtin_init]`: what `initialize` and `builtin_initialize`
add, and what a `@[init]` or `attribute [init]` spelling adds directly. -/
def initAttrs : List (ParametricAttribute Name) := [regularInitAttr, builtinInitAttr]

/-- Every constant module `idx` declared with an initializer attribute. Lean
keeps the entries in a table per olean level and one with the IR, and under the
module system a non-`meta` `initialize` is left out of the exported level, so
every table is read. -/
def initDeclsOf (env : Environment) (idx : ModuleIdx) : Array Name := Id.run do
  let mut out := #[]
  for attr in initAttrs do
    let tables := [OLeanLevel.exported, .server, .private].map
      (attr.ext.getModuleEntries env idx ·) ++ [attr.ext.getModuleIREntries env idx]
    for table in tables do
      for (n, _) in table do
        unless out.contains n do out := out.push n
  return out

/-! ## Sources -/

/-- The gate roots: the only Lean sources under `spec/` outside the libraries. -/
def gateRoots : List String := ["Audit/Main.lean", "Vectors/Main.lean"]

/-- Every file under `dir`, as path components relative to `spec/`, and every
symlink. `.lake` is skipped; a symlink is listed, never followed. -/
partial def specFiles (dir : System.FilePath := ".") (rel : List String := []) :
    IO (Array (List String) × Array String) := do
  let mut files := #[]
  let mut links := #[]
  for e in ← dir.readDir do
    let path := rel ++ [e.fileName]
    if path == [".lake"] then continue
    match (← e.path.symlinkMetadata).type with
    | .symlink => links := links.push ("/".intercalate path)
    | .dir =>
      let (f, l) ← specFiles e.path path
      files := files ++ f
      links := links ++ l
    | _ => files := files.push path
  return (files, links)

/-- The module a source path names: `CluSpec/Wire/Frame.lean` is
`CluSpec.Wire.Frame`. -/
def moduleOfPath (path : List String) : Name :=
  let stem := (path.getLast?.bind (System.FilePath.mk · |>.fileStem)).getD ""
  (path.dropLast ++ [stem]).foldl Name.mkStr .anonymous

/-- Lean sources that are neither a module of the audited environment nor a
gate root, and symlinks. -/
def auditSources (env : Environment) : IO (List String × Nat) := do
  let (files, links) ← specFiles
  let mut errs := links.toList.map (s!"{·} is a symlink; spec/ holds none, since Lake follows one out of what the fence reads")
  let mut sources := 0
  for path in files do
    -- Case-insensitively: a case-folding file system resolves `Foo.LEAN` for `Foo`.
    unless path.getLast?.any (·.toLower.endsWith ".lean") do continue
    sources := sources + 1
    let rel := "/".intercalate path
    if gateRoots.contains rel then continue
    let m := moduleOfPath path
    if !auditedLibs.any (·.isPrefixOf m) then
      errs := errs ++ [s!"{rel} is in neither audited library: spec/ holds CluSpec, KernelVectors and the gate roots {gateRoots} only"]
    else unless env.header.moduleNames.contains m do
      errs := errs ++ [s!"{rel} is not imported from its library's root, so it is neither built nor audited"]
  return (errs, sources)

/-! ## Ledger -/

def ledgerName : Name := `Clu.Conformance.Divergence.ledger

def entryCtor : Name := `Clu.Conformance.Divergence.Entry.mk

/-- The fields of `Clu.Conformance.Divergence.Entry`, read back from its value. -/
structure LedgerEntry where
  stack : String
  surface : String
  characterization : String
  issue : String

def strLit? (e : Expr) : Option String :=
  match e.consumeMData with
  | .lit (.strVal s) => some s
  | _ => none

/-- The ledger's entries, read from the value of its definition: clu-audit
never evaluates spec code. The value has to stay what a list literal of
`⟨"…", "…", "…", "…"⟩` entries elaborates to; anything else fails the audit. -/
partial def decodeLedger (e : Expr) : Except String (List LedgerEntry) :=
  let shape := s!"{ledgerName} must be a list literal of Entry values with string-literal fields"
  match e.consumeMData.getAppFnArgs with
  | (``List.nil, #[_]) => pure []
  | (``List.cons, #[_, hd, tl]) => do
    let entry ← match hd.consumeMData.getAppFnArgs with
      | (ctor, #[a, b, c, d]) =>
        match ctor == entryCtor, strLit? a, strLit? b, strLit? c, strLit? d with
        | true, some a, some b, some c, some d => pure (LedgerEntry.mk a b c d)
        | _, _, _, _, _ => throw shape
      | _ => throw shape
    return entry :: (← decodeLedger tl)
  | _ => throw shape

def readLedger (env : Environment) : Except String (List LedgerEntry) :=
  match env.find? ledgerName with
  | some (.defnInfo d) => decodeLedger d.value
  | some _ => throw s!"{ledgerName} is not a definition"
  | none => throw s!"{ledgerName} is missing"

def str? (j : Json) (k : String) : Option String := (j.getObjVal? k).toOption >>= (·.getStr?.toOption)

def auditSurfaces (env : Environment) (obligations : List String) : IO (List String) := do
  let raw ← IO.FS.readFile "surfaces.json"
  let json ← IO.ofExcept (Json.parse raw)
  let surfaces ← IO.ofExcept (json.getObjValAs? (Array Json) "surfaces")
  let mut errs : List String := []
  let mut ids : List String := []
  for s in surfaces do
    let id := (str? s "id").getD "<no id>"
    if ids.contains id then errs := errs ++ [s!"surfaces.json: duplicate id {id}"]
    ids := ids ++ [id]
    let status := (str? s "status").getD ""
    unless statuses.contains status do
      errs := errs ++ [s!"{id}: unknown status '{status}'"]
    if status == "excluded" && (str? s "reason").isNone then
      errs := errs ++ [s!"{id}: excluded without a reason"]
    unless ["specified", "bound", "converged"].contains status do continue
    let specMod := (str? s "spec").getD ""
    unless env.header.moduleNames.contains specMod.toName do
      errs := errs ++ [s!"{id}: spec module '{specMod}' is not part of CluSpec"]
    let obls := ((s.getObjValAs? (Array String) "obligations").toOption.getD #[]).toList
    if obls.isEmpty then errs := errs ++ [s!"{id}: {status} surface lists no obligations"]
    for o in obls do
      unless obligations.contains o do
        errs := errs ++ [s!"{id}: obligation {o} is not in theorems.txt"]
    unless status == "bound" || status == "converged" do continue
    let fixture := (str? s "fixture").getD ""
    let fixtureName := (System.FilePath.mk fixture).fileName.getD ""
    unless ← (System.FilePath.mk ".." / fixture).pathExists do
      errs := errs ++ [s!"{id}: fixture '{fixture}' does not exist"]
    let bindings ← match (s.getObjVal? "bindings").toOption >>= (·.getObj?.toOption) with
      | some b => pure b.toArray
      | none => pure #[]
    let mut tests := 0
    for ⟨stack, b⟩ in bindings do
      match b.getStr?.toOption with
      | some path =>
        tests := tests + 1
        let file := System.FilePath.mk ".." / path
        if ← file.pathExists then
          unless ((← IO.FS.readFile file).splitOn fixtureName).length > 1 do
            errs := errs ++ [s!"{id}: {stack} binding {path} never names {fixtureName}"]
        else
          errs := errs ++ [s!"{id}: {stack} binding {path} does not exist"]
      | none =>
        if (str? b "na").isSome then pure ()
        else if (str? b "pending").isSome then
          if status == "converged" then
            errs := errs ++ [s!"{id}: converged with {stack} still pending"]
        else errs := errs ++ [s!"{id}: {stack} binding is neither a path, na nor pending"]
    if tests == 0 then errs := errs ++ [s!"{id}: {status} surface has no binding test"]
    let outstanding := (s.getObjValAs? (Array String) "outstanding").toOption.getD #[]
    if status == "converged" && !outstanding.isEmpty then
      errs := errs ++ [s!"{id}: converged with {outstanding.size} item(s) outstanding"]
  return errs

/-! ## Statements

`statements.txt` holds, for every obligation, its statement as this file prints
it and a digest of what the statement means. Names alone say nothing about
either: `theorem parse_encode : True := trivial` is still called
`parse_encode`. -/

/-- FIPS 180-4 SHA-256 round constants. -/
def shaK : Array UInt32 := #[
  0x428a2f98, 0x71374491, 0xb5c0fbcf, 0xe9b5dba5, 0x3956c25b, 0x59f111f1, 0x923f82a4, 0xab1c5ed5,
  0xd807aa98, 0x12835b01, 0x243185be, 0x550c7dc3, 0x72be5d74, 0x80deb1fe, 0x9bdc06a7, 0xc19bf174,
  0xe49b69c1, 0xefbe4786, 0x0fc19dc6, 0x240ca1cc, 0x2de92c6f, 0x4a7484aa, 0x5cb0a9dc, 0x76f988da,
  0x983e5152, 0xa831c66d, 0xb00327c8, 0xbf597fc7, 0xc6e00bf3, 0xd5a79147, 0x06ca6351, 0x14292967,
  0x27b70a85, 0x2e1b2138, 0x4d2c6dfc, 0x53380d13, 0x650a7354, 0x766a0abb, 0x81c2c92e, 0x92722c85,
  0xa2bfe8a1, 0xa81a664b, 0xc24b8b70, 0xc76c51a3, 0xd192e819, 0xd6990624, 0xf40e3585, 0x106aa070,
  0x19a4c116, 0x1e376c08, 0x2748774c, 0x34b0bcb5, 0x391c0cb3, 0x4ed8aa4a, 0x5b9cca4f, 0x682e6ff3,
  0x748f82ee, 0x78a5636f, 0x84c87814, 0x8cc70208, 0x90befffa, 0xa4506ceb, 0xbef9a3f7, 0xc67178f2]

def rotr (x : UInt32) (n : UInt32) : UInt32 := (x >>> n) ||| (x <<< (32 - n))

/-- SHA-256 of a string's UTF-8 bytes, in lower-case hex. Lean's own `hash` is
64 bits and not collision resistant. -/
def sha256Hex (s : String) : String := Id.run do
  let msg := s.toUTF8
  let mut m := msg.push 0x80
  while m.size % 64 != 56 do m := m.push 0
  let bits := msg.size * 8
  for i in [0:8] do m := m.push (UInt8.ofNat (bits >>> (8 * (7 - i))))
  let mut h : Array UInt32 := #[0x6a09e667, 0xbb67ae85, 0x3c6ef372, 0xa54ff53a,
    0x510e527f, 0x9b05688c, 0x1f83d9ab, 0x5be0cd19]
  for block in [0:m.size / 64] do
    let mut w : Array UInt32 := Array.emptyWithCapacity 64
    for i in [0:16] do
      let at_ (k : Nat) : UInt32 := (m.get! (block * 64 + i * 4 + k)).toUInt32
      w := w.push ((at_ 0 <<< 24) ||| (at_ 1 <<< 16) ||| (at_ 2 <<< 8) ||| at_ 3)
    for i in [16:64] do
      let a := w[i - 15]!
      let b := w[i - 2]!
      w := w.push (w[i - 16]! + (rotr a 7 ^^^ rotr a 18 ^^^ (a >>> 3)) + w[i - 7]! +
        (rotr b 17 ^^^ rotr b 19 ^^^ (b >>> 10)))
    let mut v := h
    for i in [0:64] do
      let e := v[4]!
      let a := v[0]!
      let t1 := v[7]! + (rotr e 6 ^^^ rotr e 11 ^^^ rotr e 25) +
        ((e &&& v[5]!) ^^^ ((~~~ e) &&& v[6]!)) + shaK[i]! + w[i]!
      let t2 := (rotr a 2 ^^^ rotr a 13 ^^^ rotr a 22) +
        ((a &&& v[1]!) ^^^ (a &&& v[2]!) ^^^ (v[1]! &&& v[2]!))
      v := #[t1 + t2, a, v[1]!, v[2]!, v[3]! + t1, e, v[5]!, v[6]!]
    h := (h.zip v).map fun (x, y) => x + y
  let digits := "0123456789abcdef".toList.toArray
  return String.ofList (h.toList.flatMap fun x =>
    (List.range 8).map fun i => digits[((x >>> UInt32.ofNat (28 - 4 * i)) &&& 15).toNat]!)

/-- The digests found so far, and the constants whose digest is being computed
(an inductive type's constructors mention the type). -/
structure Digests where
  done : NameMap String := {}
  busy : NameSet := {}

abbrev DigestM := StateM Digests

/-- The distinct subterms of one constant or statement, numbered in the order
they are finished, so a term with sharing is written once. -/
structure Nodes where
  ids : Std.HashMap Expr Nat := {}
  text : String := ""

def levelText (params : List Name) : Level → String
  | .zero => "0"
  | .succ l => s!"(S {levelText params l})"
  | .max a b => s!"(max {levelText params a} {levelText params b})"
  | .imax a b => s!"(imax {levelText params a} {levelText params b})"
  | .param n => s!"p{params.idxOf n}"
  | .mvar _ => "?"

def isProof (env : Environment) (e : Expr) : Bool :=
  match e.getAppFn with
  | .const n _ => match env.find? n with
    | some (.thmInfo _) => true
    | _ => false
  | _ => false

mutual

/-- Number `e` and its subterms. Bound names are left out, since renaming a
variable changes nothing; so is every proof, which cannot change what a
statement says; a constant of the audited libraries stands as its digest, and
one of Lean's own as its name, which `lean-toolchain` pins. -/
partial def nodeOf (env : Environment) (params : List Name) (e : Expr) :
    StateT Nodes DigestM Nat := do
  if let .mdata _ e := e then return ← nodeOf env params e
  if let some i := (← get).ids[e]? then return i
  let line ← if isProof env e then pure "proof" else match e with
    | .bvar i => pure s!"var {i}"
    | .sort l => pure s!"sort {levelText params l}"
    | .const n ls =>
      let r ← if inAuditedLib env n then digestOf env n else pure n.toString
      pure s!"const {r} {ls.map (levelText params)}"
    | .app f a => do pure s!"app {← nodeOf env params f} {← nodeOf env params a}"
    | .lam _ t b _ => do pure s!"fun {← nodeOf env params t} {← nodeOf env params b}"
    | .forallE _ t b _ => do pure s!"all {← nodeOf env params t} {← nodeOf env params b}"
    | .letE _ t v b _ => do
      pure s!"let {← nodeOf env params t} {← nodeOf env params v} {← nodeOf env params b}"
    | .lit (.natVal n) => pure s!"nat {n}"
    | .lit (.strVal s) => pure s!"str {s.quote}"
    | .proj s i b => do
      let r ← if inAuditedLib env s then digestOf env s else pure s.toString
      pure s!"proj {r} {i} {← nodeOf env params b}"
    | .fvar _ | .mvar _ | .mdata .. => pure "open"
  modifyGet fun s => (s.ids.size,
    { ids := s.ids.insert e s.ids.size, text := s.text ++ line ++ "\n" })

/-- The digest of one constant of the audited libraries: its type, and its
value if it is a definition, with every such constant it mentions standing as
its own digest. An inductive type is its constructors' names and types. -/
partial def digestOf (env : Environment) (n : Name) : DigestM String := do
  if let some d := (← get).done.find? n then return d
  if (← get).busy.contains n then return s!"itself {n}"
  modify fun s => { s with busy := s.busy.insert n }
  let of (params : List Name) (es : List Expr) : DigestM String := do
    let (roots, nodes) ← (es.mapM (nodeOf env params)).run {}
    return s!"{nodes.text}{roots}"
  let text ← match env.find? n with
    | some (.defnInfo d) => return ← finish s!"def\n{← of d.levelParams [d.type, d.value]}"
    | some (.opaqueInfo d) => pure s!"opaque\n{← of d.levelParams [d.type, d.value]}"
    | some (.inductInfo d) => do
      -- A mutual block's types mention each other: each is digested with the
      -- whole block, and a mention inside it stands as a name.
      let before := (← get).busy
      modify fun s => { s with busy := d.all.foldl (·.insert ·) s.busy }
      let mut out := s!"inductive {n}"
      for i in d.all do
        let some (.inductInfo b) := env.find? i | continue
        out := out ++ s!"\n{i} {b.numParams} {b.numIndices}\n{← of b.levelParams [b.type]}"
        for c in b.ctors do
          if let some ci := env.find? c then
            out := out ++ s!"\n{c}\n{← of ci.levelParams [ci.type]}"
      modify fun s => { s with busy := before }
      pure out
    | some (.ctorInfo d) => pure s!"constructor {d.cidx} {← digestOf env d.induct}"
    | some (.recInfo d) => do
      let mut out := s!"recursor {n}"
      for i in d.all do out := out ++ s!" {← digestOf env i}"
      pure out
    | some ci => pure s!"other {n}\n{← of ci.levelParams [ci.type]}"
    | none => pure s!"missing {n}"
  finish text
where
  finish (text : String) : DigestM String := do
    let d := sha256Hex text
    modify fun s => { done := s.done.insert n d, busy := s.busy.erase n }
    return d

end

/-- The digest of a statement: the statement itself and, through the constants
it mentions, every definition of the audited libraries it rests on. -/
def statementDigest (env : Environment) (ci : ConstantInfo) : DigestM String := do
  let (root, nodes) ← (nodeOf env ci.levelParams ci.type).run {}
  return sha256Hex s!"statement\n{nodes.text}{root}"

/-! ### Printing a statement

Lean's own pretty printer is not used here: it prints through unexpanders,
which are code that a source file can add and that would have to run in this
process. This printer reads the elaborated term, knows the operators listed
below, and knows nothing a spec file defines. -/

/-- The namespaces a name is looked up in from inside `ns`, innermost first. -/
def enclosing : Name → List Name
  | .str p s => .str p s :: enclosing p
  | _ => []

/-- `n` as it reads inside namespace `ns`: the enclosing namespace is left out,
unless what remains would also name another constant. So a constant that shadows
one of Lean's own (say `Clu.Wire.Frame.True`) is printed in full. -/
def shortName (env : Environment) (ns n : Name) : String :=
  let n := (privateToUserName? n).getD n
  if [``Option.some, ``Option.none, ``Bool.true, ``Bool.false].contains n then n.getString! else
  let rec go : List Name → List Name → String
    | p :: ps, inner =>
      let s := n.replacePrefix p .anonymous
      if p != n && p.isPrefixOf n && !env.contains s && !inner.any (fun q => env.contains (q ++ s)) then
        s.toString
      else go ps (p :: inner)
    | [], _ => n.toString
  go (enclosing ns) []

/-- Binary operators: the constant, its argument count, the positions of the
left and right operands, the symbol, and the binding powers `Init` gives the
whole, the left and the right. -/
def operators : List (Name × Nat × Nat × Nat × String × Nat × Nat × Nat) := [
  (``Iff, 2, 0, 1, "↔", 20, 21, 21), (``Or, 2, 0, 1, "∨", 30, 31, 30), (``And, 2, 0, 1, "∧", 35, 36, 35),
  (``Prod, 2, 0, 1, "×", 35, 36, 35),
  (``Eq, 3, 1, 2, "=", 50, 51, 51), (``Ne, 3, 1, 2, "≠", 50, 51, 51),
  (``LT.lt, 4, 2, 3, "<", 50, 51, 51), (``LE.le, 4, 2, 3, "≤", 50, 51, 51),
  (``GT.gt, 4, 2, 3, ">", 50, 51, 51), (``GE.ge, 4, 2, 3, "≥", 50, 51, 51),
  (``BEq.beq, 4, 2, 3, "==", 50, 51, 51), (``bne, 4, 2, 3, "!=", 50, 51, 51),
  (``Membership.mem, 5, 4, 3, "∈", 50, 51, 51),
  (``or, 2, 0, 1, "||", 30, 30, 31), (``and, 2, 0, 1, "&&", 35, 35, 36),
  (``HAppend.hAppend, 6, 4, 5, "++", 65, 65, 66), (``List.cons, 3, 1, 2, "::", 67, 68, 67),
  (``HAdd.hAdd, 6, 4, 5, "+", 65, 65, 66), (``HSub.hSub, 6, 4, 5, "-", 65, 65, 66),
  (``HMul.hMul, 6, 4, 5, "*", 70, 70, 71), (``HDiv.hDiv, 6, 4, 5, "/", 70, 70, 71),
  (``HMod.hMod, 6, 4, 5, "%", 70, 70, 71), (``HPow.hPow, 6, 4, 5, "^", 75, 76, 75)]

/-- Each argument with its binder's type and kind. Past the binders the
constant's type shows, an argument counts as explicit. -/
def withBinders : Expr → List Expr → List (Expr × Expr × BinderInfo)
  | .forallE _ t b bi, a :: as => (a, t, bi) :: withBinders b as
  | _, as => as.map (·, .sort .zero, .default)

def isDecidable (type : Expr) : Bool :=
  type.getForallBody.getAppFn.constName?.any [``Decidable, ``DecidableEq].contains

/-- Does an instance argument come from the audited libraries? A `Decidable`
instance does not count: its type already says what it decides. -/
def specInstance (env : Environment) (args : List (Expr × Expr × BinderInfo)) : Bool :=
  args.any fun (a, t, bi) => bi.isInstImplicit && !isDecidable t && (a.find? fun
    | .const n _ => inAuditedLib env n && match env.find? n with
      | some (.defnInfo d) => !d.type.getForallBody.isSort && !isDecidable d.type
      | _ => false
    | _ => false).isSome

partial def listLiteral? (e : Expr) : Option (List Expr) :=
  if e.isAppOfArity ``List.nil 1 then some []
  else if e.isAppOfArity ``List.cons 3 then (e.getArg! 1 :: ·) <$> listLiteral? (e.getArg! 2)
  else none

partial def tupleParts (e : Expr) : List Expr :=
  if e.isAppOfArity ``Prod.mk 4 then e.getArg! 2 :: tupleParts (e.getArg! 3) else [e]

/-- A name for a bound variable that no variable in scope has. -/
def freshName (vars : List String) (n : Name) : String := Id.run do
  let base := if n.isAnonymous then "x" else n.eraseMacroScopes.toString
  let mut s := base
  let mut i := 1
  while vars.contains s do
    s := s!"{base}_{i}"
    i := i + 1
  return s

/-- One bound variable: its name, its kind and its type as printed. -/
structure Binder where
  name : String
  kind : BinderInfo
  type : Format

/-- The binders in brackets, neighbours of one kind and type sharing one. No two
variables in scope have one name, so types that print alike are alike. -/
def binderText (bs : List Binder) : Format :=
  let groups := bs.foldr (init := ([] : List (List String × Binder))) fun b groups => match groups with
    | (names, c) :: rest =>
      if b.kind == c.kind && b.type.pretty 1000000 == c.type.pretty 1000000 then
        (b.name :: names, c) :: rest
      else ([b.name], b) :: (names, c) :: rest
    | [] => [([b.name], b)]
  .group (.join (groups.map fun (names, b) =>
    let (l, r) := match b.kind with
      | .implicit => ("{", "}")
      | .strictImplicit => ("⦃", "⦄")
      | .instImplicit => ("[", "]")
      | .default => ("(", ")")
    .line ++ .group (.nest 2 (f!"{l}{" ".intercalate names} :" ++ .line ++ b.type ++ r))))

mutual

/-- `e` with the bound variables named by `vars` (innermost first), in
parentheses if it binds looser than `prec`. -/
partial def render (env : Environment) (ns : Name) (vars : List String) (prec : Nat) (e : Expr) :
    Format :=
  let sub := render env ns vars
  let paren (p : Nat) (f : Format) : Format := if p < prec then f.paren else f
  match e with
  | .mdata _ e => sub prec e
  | .bvar i => vars.getD i s!"#{i}"
  | .fvar _ | .mvar _ => "?"
  | .lit (.natVal n) => toString n
  | .lit (.strVal s) => s.quote
  | .sort .zero => "Prop"
  | .sort (.succ .zero) => "Type"
  | .sort _ => "Sort _"
  | .proj s i b => f!"{sub 1024 b}.{shortName env ns s}#{i}"
  | .letE n t v b _ =>
    let x := freshName vars n
    paren 0 (.group (f!"let {x} : {sub 0 t} := {sub 0 v};" ++ .line ++ render env ns (x :: vars) 0 b))
  | .forallE _ t b bi =>
    if bi.isExplicit && !b.hasLooseBVar 0 then
      -- Nothing follows a top-level arrow, so what it ends in needs no bracket.
      paren 25 (.group (sub 26 t ++ " →" ++ .line ++ render env ns ("_" :: vars) (min prec 25) b))
    else
      let (binders, vars, body) := foralls env ns vars e
      paren 24 (.group (.nest 2 ("∀" ++ binderText binders ++ "," ++ .line ++ render env ns vars 0 body)))
  | .lam .. =>
    let (names, vars, body) := lambdas vars e
    paren 0 (.group (.nest 2 (f!"fun{names} =>" ++ .line ++ render env ns vars 0 body)))
  | .const .. | .app .. =>
    let args := e.getAppArgs.toList
    let typed := match e.getAppFn with
      | .const n _ => withBinders ((env.find? n).elim (.sort .zero) (·.type)) args
      | _ => args.map (·, .sort .zero, .default)
    match e.getAppFn.constName? with
    | none => application env ns vars prec e typed false
    | some n =>
      let arg (i : Nat) : Expr := args.getD i e
      if specInstance env typed then application env ns vars prec e typed true
      else if n == ``OfNat.ofNat && args.length == 3 && (arg 1).isRawNatLit then sub prec (arg 1)
      else if n == ``Not && args.length == 1 then paren 40 ("¬" ++ sub 40 (arg 0))
      else if n == ``Exists && args.length == 2 && (arg 1).isLambda then
        let (binders, vars, body) := existss env ns vars e
        paren 24 (.group (.nest 2 ("∃" ++ binderText binders ++ "," ++ .line ++ render env ns vars 0 body)))
      else if n == ``ite && args.length == 5 then
        paren 0 (.group (f!"if {sub 0 (arg 1)} then" ++ .nest 2 (.line ++ sub 0 (arg 3)) ++ .line ++
          "else" ++ .nest 2 (.line ++ sub 0 (arg 4))))
      else if n == ``dite && args.length == 5 && (arg 3).isLambda && (arg 4).isLambda then
        let branch (e : Expr) : String × Format :=
          let h := if e.bindingBody!.hasLooseBVar 0 then freshName vars e.bindingName! else "_"
          (h, .nest 2 (.line ++ render env ns (h :: vars) 0 e.bindingBody!))
        let (h, yes) := branch (arg 3)
        let (h', no) := branch (arg 4)
        let h := if h == "_" then h' else h
        paren 0 (.group (f!"if {h} : {sub 0 (arg 1)} then" ++ yes ++ .line ++ "else" ++ no))
      else if n == ``GetElem.getElem && args.length == 8 then
        f!"{sub 1024 (arg 5)}[{sub 0 (arg 6)}]"
      else if n == ``GetElem?.getElem? && args.length == 7 then
        f!"{sub 1024 (arg 5)}[{sub 0 (arg 6)}]?"
      else if n == ``Prod.mk && args.length == 4 then
        .paren (.group (.nest 1 (.joinSep ((tupleParts e).map (sub 0)) ("," ++ .line))))
      else if let some xs := listLiteral? e then
        .sbracket (.group (.nest 1 (.joinSep (xs.map (sub 0)) ("," ++ .line))))
      else match operators.find? (·.1 == n) with
        | some (_, size, l, r, symbol, p, pl, pr) =>
          if args.length == size then
            paren p (.group (sub pl (arg l) ++ s!" {symbol}" ++ .line ++ sub pr (arg r)))
          else application env ns vars prec e typed false
        | none => application env ns vars prec e typed false

/-- `f a b`, implicit arguments left out unless `all`. A function whose first
written argument is of the type it is named under reads `a.f b`. -/
partial def application (env : Environment) (ns : Name) (vars : List String) (prec : Nat) (e : Expr)
    (typed : List (Expr × Expr × BinderInfo)) (all : Bool) : Format :=
  let sub (e : Expr) : Format := if isProof env e then "_" else render env ns vars 1024 e
  let written := if all then typed else typed.filter fun (_, _, bi) => bi.isExplicit
  let (head, rest) := match e.getAppFn, written with
    | .const n _, (a, t, _) :: rest =>
      if !all && !n.getPrefix.isAnonymous && t.getAppFn.constName? == some n.getPrefix then
        (sub a ++ "." ++ n.getString!, rest)
      else (.text ((if all then "@" else "") ++ shortName env ns n), written)
    | .const n _, [] => (.text (shortName env ns n), [])
    | f, _ => (render env ns vars 1024 f, written)
  if rest.isEmpty then head
  else
    let f := .group (.nest 2 (head ++ .join (rest.map fun (a, _, _) => .line ++ sub a)))
    if 1023 < prec then f.paren else f

/-- The binders at the head of a `∀`. An unnamed hypothesis is an arrow, and
ends the run. -/
partial def foralls (env : Environment) (ns : Name) (vars : List String) (e : Expr) :
    List Binder × List String × Expr :=
  match e with
  | .forallE n t b bi =>
    if bi.isExplicit && !b.hasLooseBVar 0 then ([], vars, e)
    else
      let x := freshName vars n
      let (more, vars', body) := foralls env ns (x :: vars) b
      (⟨x, bi, render env ns vars 0 t⟩ :: more, vars', body)
  | _ => ([], vars, e)

/-- The binders at the head of an `∃`. -/
partial def existss (env : Environment) (ns : Name) (vars : List String) (e : Expr) :
    List Binder × List String × Expr :=
  if e.isAppOfArity ``Exists 2 then
    match e.getArg! 1 with
    | .lam n t b _ =>
      let x := freshName vars n
      let (more, vars', body) := existss env ns (x :: vars) b
      (⟨x, .default, render env ns vars 0 t⟩ :: more, vars', body)
    | _ => ([], vars, e)
  else ([], vars, e)

partial def lambdas (vars : List String) (e : Expr) : String × List String × Expr :=
  match e with
  | .lam n _ b _ =>
    let x := if b.hasLooseBVar 0 then freshName vars n else "_"
    let (more, vars, body) := lambdas (x :: vars) b
    (s!" {x}{more}", vars, body)
  | _ => ("", vars, e)

end

/-! ### The file -/

def statementsFile : System.FilePath := "statements.txt"

def statementsHeader : String :=
"# GENERATED by `lake exe clu-audit --bless`; never edited by hand. For every
# obligation in theorems.txt, in its order: the statement, printed from the term
# Lean elaborated (not from the source text), and a digest (SHA-256) of the
# statement together with every CluSpec and KernelVectors definition it rests
# on, however deep. Proofs, docstrings and the names of variables and of
# definitions are not in the digest. `clu-audit` fails when this file is not
# what it would write.
#
# How to read it: a name is short inside the theorem's own namespace; implicit
# arguments and proofs (`_`) are left out of the text, not out of the digest; an
# operator is written as a symbol only when its instance is Lean's own;
# `f.match_1 (fun _ => T) x a b` is `match x with`, its branches in order.
"

def statementEntry (env : Environment) (o : String) : DigestM String := do
  let some ci := env.find? o.toName | return s!"{o}\n  missing\n"
  let digest ← statementDigest env ci
  let text := (render env o.toName.getPrefix [] 0 ci.type).nest 2
  return s!"{o}\n  sha256 {digest}\n  {text.pretty 100 2 2}\n"

def statementsText (env : Environment) (obligations : List String) : String :=
  let (entries, _) := (obligations.mapM (statementEntry env)).run {}
  statementsHeader ++ String.join (entries.map ("\n" ++ ·))

/-- The entries of a statements file, by obligation. -/
def splitEntries (text : String) : List (String × String) :=
  (text.splitOn "\n\n").drop 1 |>.map fun e => (((e.splitOn "\n").headD ""), e.trimAsciiEnd.toString)

/-- What differs between the committed file and what this build says. -/
def auditStatements (env : Environment) (obligations : List String) : IO (List String) := do
  let now := statementsText env obligations
  let hint := "if the change is meant, `lake exe clu-audit --bless` writes the new statements, and the pull request shows them"
  unless ← statementsFile.pathExists do
    return [s!"{statementsFile} is missing: {hint}"]
  let committed ← IO.FS.readFile statementsFile
  if committed == now then return []
  let old := splitEntries committed
  let new := splitEntries now
  let mut errs := []
  let mut under := []
  for (o, e) in new do
    match old.lookup o with
    | none => errs := errs ++ [s!"{statementsFile} has no entry for {o}"]
    | some was =>
      if was != e then
        let committed := (was.splitOn "\n").drop 2
        let built := (e.splitOn "\n").drop 2
        if committed == built then under := under ++ [o]
        else errs := errs ++ [s!"the statement of {o} changed\n    committed:\n  {"\n  ".intercalate committed}\n    this build:\n  {"\n  ".intercalate built}"]
  unless under.isEmpty do
    errs := errs ++ [s!"{under.length} obligations read the same, but a definition they rest on changed: {", ".intercalate under}"]
  for (o, _) in old do
    if (new.lookup o).isNone then errs := errs ++ [s!"{statementsFile} has an entry for {o}, which theorems.txt does not list"]
  if errs.isEmpty then errs := [s!"{statementsFile} is not byte for byte what clu-audit writes"]
  return errs ++ [hint]

def main (args : List String) : IO UInt32 := do
  unless ← System.FilePath.pathExists "lakefile.toml" do
    IO.eprintln "clu-audit: run from spec/"
    return 2
  unless args.isEmpty || args == ["--bless"] do
    IO.eprintln "usage: lake exe clu-audit [--bless]"
    return 2
  -- The standard's one-block and two-block examples: a digest is SHA-256, or
  -- nothing is written or compared.
  unless sha256Hex "abc" == "ba7816bf8f01cfea414140de5dae2223b00361a396177a9cb410ff61f20015ad" &&
      sha256Hex "abcdbcdecdefdefgefghfghighijhijkijkljklmklmnlmnomnopnopq" ==
        "248d6a61d20638b8e5c026930c3e6039a33ce45964ff2167f6ecedd419db06c1" do
    IO.eprintln "clu-audit: sha256Hex is not SHA-256"
    return 2
  initSearchPath (← findSysroot)
  -- `loadExts := false`, and initializer execution is never enabled here, so
  -- importing runs none of the libraries' initializers.
  let env ← importModules (auditedLibs.map ({ module := · })).toArray {} (trustLevel := 0)
    (loadExts := false)
  let obligations ← listFile "theorems.txt"
  let allowed := kernelAxioms ++ (← listFile "trusted-native.txt").map String.toName
  let mut errs : List String := []

  for m in env.header.moduleNames do
    unless importAllowed m do
      errs := errs ++ [s!"{m} is in the audited environment but is neither Init nor a module of {auditedLibs}"]
  let (sourceErrs, sources) ← auditSources env
  errs := errs ++ sourceErrs

  let mut inits := 0
  for ((m, data), idx) in (env.header.moduleNames.zip env.header.moduleData).zipIdx do
    unless auditedLibs.any (·.isPrefixOf m) do continue
    for i in data.imports do
      unless importAllowed i.module do
        errs := errs ++ [s!"{m} imports {i.module}; CluSpec and KernelVectors import only Init and themselves"]
    for n in initDeclsOf env idx do
      inits := inits + 1
      errs := errs ++ [s!"{n} (in {m}) carries an initializer attribute: it runs as code wherever {m} is imported or linked"]

  for o in obligations do
    match env.find? o.toName with
    | some (.thmInfo _) =>
      let axioms := (← axiomsOf env o.toName).toList
      IO.println s!"{o}: {axioms}"
      unless inAuditedLib env o.toName do
        errs := errs ++ [s!"obligation {o} is not declared in {auditedLibs}"]
      let extra := axioms.filter (!allowed.contains ·)
      unless extra.isEmpty do errs := errs ++ [s!"obligation {o} depends on {extra}"]
    | some _ => errs := errs ++ [s!"obligation {o} is not a theorem"]
    | none => errs := errs ++ [s!"obligation {o} is missing"]

  if args == ["--bless"] then
    IO.FS.writeFile statementsFile (statementsText env obligations)
    IO.println s!"clu-audit: wrote {statementsFile}"
  errs := errs ++ (← auditStatements env obligations)

  let mut audited := 0
  for (n, ci) in env.constants.toList do
    unless inAuditedLib env n do continue
    -- The attribute's own lookup, as well as the module tables above. For the
    -- spec as written either finds every initializer; this reports one only
    -- if the tables missed it.
    if hasInitAttr env n || isIOUnitInitFn env n then
      if let some idx := env.getModuleIdxFor? n then
        unless (initDeclsOf env idx).contains n do
          inits := inits + 1
          errs := errs ++ [s!"{n} carries an initializer attribute: it runs as code wherever its module is imported or linked"]
    match ci with
    | .axiomInfo _ => errs := errs ++ [s!"{n} is postulated (an axiomInfo constant), not defined or proved"]
    | .thmInfo _ =>
      audited := audited + 1
      let extra := (← axiomsOf env n).toList.filter (!allowed.contains ·)
      unless extra.isEmpty do errs := errs ++ [s!"{n} depends on {extra}"]
    | _ => pure ()

  let ledger ← match readLedger env with
    | .ok ledger => pure ledger
    | .error e =>
      errs := errs ++ [s!"ledger: {e}"]
      pure []
  for e in ledger do
    match env.find? e.characterization.toName with
    | some (.thmInfo _) =>
      unless inAuditedLib env e.characterization.toName do
        errs := errs ++ [s!"ledger: {e.stack}/{e.surface} names {e.characterization}, which is not declared in {auditedLibs}"]
    | _ => errs := errs ++ [s!"ledger: {e.stack}/{e.surface} names no theorem {e.characterization}"]
    if e.issue.isEmpty then errs := errs ++ [s!"ledger: {e.stack}/{e.surface} has no issue"]

  errs := errs ++ (← auditSurfaces env obligations)

  IO.println s!"clu-audit: {obligations.length} obligations, {audited} theorems audited, {inits} initializers, {ledger.length} ledger entries, {sources} Lean sources"
  if errs.isEmpty then return 0
  for e in errs do IO.eprintln s!"FAIL {e}"
  return 1
