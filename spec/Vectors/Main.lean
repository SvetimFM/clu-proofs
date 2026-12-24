import Lean.Data.Json
import CluSpec

/-!
# clu-vectors

Emits every spec fixture and the kernel re-derivation of its pinned vectors:

* `agent-rs/fixtures/wire/spec/frame.json`
* `KernelVectors/Frame.lean`
* `agent-rs/fixtures/wire/spec/mux_proto.json`
* `KernelVectors/Mux.lean`
* `agent-rs/fixtures/wire/spec/mux_arbiter.json`
* `KernelVectors/MuxArbiter.lean`
* `agent-rs/fixtures/wire/spec/mux_exec.json`
* `KernelVectors/MuxExec.lean`
* `agent-rs/fixtures/wire/spec/mux_spool.json`
* `KernelVectors/MuxSpool.lean`
* `agent-rs/fixtures/wire/spec/mux_capture.json`
* `KernelVectors/MuxCapture.lean`
* `agent-rs/fixtures/wire/spec/mux_stall.json`
* `KernelVectors/MuxStall.lean`

`--bless` writes them; `--check` exits 1 unless each is byte-identical to what
the spec produces now, and unless every other file in their directories (bar a
`README.md`) is gone. Run from `spec/`.

This is the one gate that links and runs spec code. A linked module's
initializers run when the executable starts, before `main`, so no check in here
could refuse a spec that declares one: CI runs `clu-audit`, which links no spec
code and fails on any initializer, before this.

This file is pinned by sha256 in `quality.yml` (job `spec`, the fence step): it
imports `Lean` and the build compiles it, so the fence cannot hold it to the
spec's rules and pins it instead. Adding cases here updates the pin in the same
PR.
-/

open Lean (Json JsonNumber)
open Clu Clu.Wire.Frame Clu.Conformance.Frame

def fixtureDir : System.FilePath := "../agent-rs/fixtures/wire/spec"
def kernelDir : System.FilePath := "KernelVectors"
def fixturePath : System.FilePath := fixtureDir / "frame.json"
def kernelPath : System.FilePath := kernelDir / "Frame.lean"

def blessCommand : String := "cd spec && lake exe clu-vectors --bless"

/-! ## Inputs -/

def fromHex (s : String) : Option Bytes :=
  let digit (c : Char) : Option Nat :=
    if c.isDigit then some (c.toNat - '0'.toNat)
    else if 'a' ≤ c ∧ c ≤ 'f' then some (c.toNat - 'a'.toNat + 10)
    else none
  let rec go : List Char → Option Bytes
    | a :: b :: r => do pure (((← digit a) * 16 + (← digit b)).toUInt8 :: (← go r))
    | [] => some []
    | [_] => none
  go s.toList

/-- `0, 1, …, 255, 0, 1, …`: shows byte order in a long payload. -/
def counting (n : Nat) : Bytes := (List.range n).map (·.toUInt8)

structure ParseCase where
  name : String
  input : Bytes

/-- Positive, negative and boundary inputs, plus every counterexample found. -/
def parseCases : List ParseCase := [
  ⟨"empty", []⟩,
  ⟨"three_bytes", [0x00, 0x00, 0x00]⟩,
  -- Counterexample to an unrestricted `incomplete_is_live`: see `doomed_prefix`.
  ⟨"doomed_prefix", [0x07]⟩,
  ⟨"header_only", [0x00, 0x00, 0x00, 0x05]⟩,
  ⟨"len_zero", [0x00, 0x00, 0x00, 0x00]⟩,
  ⟨"len_zero_then_frame", [0x00, 0x00, 0x00, 0x00] ++ encode 0x10 [0x01]⟩,
  ⟨"len_max_incomplete", u32be rsMax⟩,
  ⟨"len_max_plus_one", u32be (rsMax + 1)⟩,
  ⟨"len_u32_max", [0xff, 0xff, 0xff, 0xff]⟩,
  ⟨"len_16mib_plus_one", u32be (16 * 1024 * 1024 + 1) ++ [0x59]⟩,
  ⟨"truncated_body", [0x00, 0x00, 0x00, 0x04, 0x59, 0xaa]⟩,
  ⟨"short_by_one", [0x00, 0x00, 0x00, 0x04, 0x59, 0xaa, 0xbb]⟩,
  ⟨"type_only", encode 0x42 []⟩,
  ⟨"exact", encode 0x59 [0xaa, 0xbb, 0xcc]⟩,
  ⟨"trailing_bytes", encode 0x59 [0xaa] ++ [0x00, 0x00]⟩,
  ⟨"back_to_back", encode 0x01 [0x10] ++ encode 0x02 [0x20, 0x21]⟩,
  ⟨"type_255", encode 0xff [0x01]⟩
]

structure EncodeCase where
  name : String
  type : UInt8
  payload : Bytes

/-- The six frames of `agent-rs/fixtures/wire/vectors.json`: name, type, payload hex. -/
def goldenFrames : List (String × UInt8 × String) := [
  ("data_hello", 0x00, "68656c6c6f206d657368"),
  ("session_data_raw_output", 0x59, "03301b5b33316d68656c6c6f1b5b306d"),
  ("session_data_cwd_update", 0x59, "0233000c2f686f6d652f752f70726f6a046d61696e01"),
  ("handshake_challenge", 0x01, "028520f0098930a754748b7ddcb43ef75a0dbf3a0d26381af4eba4a98eaa9b4e6a" ++
    "c1c1c1c1c1c1c1c1c1c1c1c17c4d587fa61241c16fe6f3c39238184969279cf261fa4a060b2efbd2b1531232" ++
    "9a2d255a56a49dd44f004f42e2dd398ef0817f18e57ee6088ff17f2910e3ac1cf30fc8b661ea5f4bf605a227" ++
    "5e43de6ac9fe607ef0b8cece3abe8a53d68c7eb62247975898bb978b8faf383e5e8de2b97bf6892ab6015e6d" ++
    "b52c9e6abbd40ace"),
  ("handshake_response", 0x02, "c2c2c2c2c2c2c2c2c2c2c2c2cdcfb887f3f1e0f109482efe03ecaae76296c5d2" ++
    "4655f06262fb45f317b8df9492035b54cb7673fd90b2f726061f4ea518c68f9053e5e769a1e125ca67c97289" ++
    "615d34cec1ae792deb4ee611cae7de2cb34473931ac49f01f7a6d73bd8f0941810c895a1f5623d6b451648bd" ++
    "736bbc40"),
  ("handshake_complete", 0x03, "c3c3c3c3c3c3c3c3c3c3c3c351c2e19dff59806e545e8c131e6360ddd0a2e248" ++
    "82a6aac80a0bf63df9209f7e75584dbd388e7d01731466cfe42040ae")
]

/-- The golden frames and the length boundaries. -/
def namedEncodeCases : Except String (List EncodeCase) := do
  let golden ← goldenFrames.mapM fun (name, t, h) =>
    match fromHex h with
    | some p => pure (EncodeCase.mk name t p)
    | none => throw s!"{name}: payload is not lowercase hex"
  return golden ++ [
    ⟨"empty_payload", 0x88, []⟩,
    ⟨"payload_300", 0x01, counting 300⟩,
    ⟨"payload_258", 0x00, counting 258⟩
  ]

/-- Every type byte: the whole finite domain of the type field. -/
def typeSweep : List EncodeCase :=
  (List.range 256).map fun t => ⟨s!"type_{t}", t.toUInt8, [0xab]⟩

/-- A payload too long to carry in the fixture: `counting payloadLen`, which each
binding builds itself. -/
structure LongCase where
  name : String
  type : UInt8
  payloadLen : Nat

/-- Lengths that set the header's top two bytes: `0x00010000`, `0x01000000`, and
`0x01020304` with every byte distinct. All are under `rsMax`. -/
def longCases : List LongCase := [
  ⟨"payload_65535", 0x01, 65535⟩,
  ⟨"payload_16777215", 0x59, 16777215⟩,
  ⟨"payload_16909059", 0xfe, 16909059⟩
]

/-- The first five bytes of the frame: `(encode t p).take 5` for any `p` of
that length (`encode_head`), so the payload itself is never built. -/
def longHead (c : LongCase) : Bytes := u32be (c.payloadLen + 1) ++ [c.type]

/-- JS numbers `encodeFrame` must refuse: `alphaTsType` maps each to `none`. -/
def rejectTypes : List JsNumber := [⟨256, 0⟩, ⟨-1, 0⟩, ⟨15, 1⟩]

/-! ## JSON -/

def natJson (n : Nat) : Json := .num (JsonNumber.fromNat n)

def verdictFields (v : Verdict) : List (String × Json) :=
  [("verdict", Json.str v.tag)] ++
    (v.type.map fun t => ("type", natJson t)).toList ++
    (v.payload.map fun p => ("payload", Json.str (hex p))).toList ++
    (v.consumed.map fun c => ("consumed", natJson c)).toList ++
    (v.len.map fun l => ("len", natJson l)).toList

def parseJson (c : ParseCase) : Json :=
  Json.mkObj ([("name", Json.str c.name), ("input", Json.str (hex c.input))] ++
    verdictFields (Verdict.ofParse (parse rsMax c.input)))

def encodeJson (c : EncodeCase) : Json :=
  Json.mkObj [("name", Json.str c.name), ("type", natJson c.type.toNat),
    ("payload", Json.str (hex c.payload)), ("frame", Json.str (hex (encode c.type c.payload)))]

def longJson (c : LongCase) : Json :=
  Json.mkObj [("name", Json.str c.name), ("type", natJson c.type.toNat),
    ("payloadLen", natJson c.payloadLen), ("head", Json.str (hex (longHead c)))]

/-- One case per line, keys sorted, so a regenerated fixture diffs by case. -/
def array (key : String) (items : List Json) (last : Bool) : String :=
  s!"  \"{key}\": [\n" ++ ",\n".intercalate (items.map fun j => "    " ++ j.compress) ++
    "\n  ]" ++ (if last then "\n" else ",\n")

def fixtureComment : String :=
  s!"GENERATED from CluSpec.Wire.Frame by `{blessCommand}`. Do not hand-edit. " ++
    "encodeLong carries no payload: byte i of it is i mod 256, and the frame is head " ++
    "followed by the payload."

def fixture (named : List EncodeCase) : String :=
  "{\n" ++
    s!"  \"_comment\": {(Json.str fixtureComment).compress},\n" ++
    s!"  \"max\": {rsMax},\n" ++
    array "parse" (parseCases.map parseJson) false ++
    array "encode" ((named ++ typeSweep).map encodeJson) false ++
    array "encodeLong" (longCases.map longJson) false ++
    array "encodeRejectType" (rejectTypes.map fun n => Json.num ⟨n.mantissa, n.exponent⟩) true ++
    "}\n"

/-! ## Kernel vectors -/

def bytesLit (b : Bytes) : String :=
  "[" ++ ", ".intercalate (b.map fun x => s!"0x{hex [x]}") ++ "]"

def parseLit : Parse → String
  | .incomplete => ".incomplete"
  | .error (.oversized l) => s!"(.error (.oversized {l}))"
  | .error .emptyFrame => "(.error .emptyFrame)"
  | .frame t p c => s!"(.frame 0x{hex [t]} {bytesLit p} {c})"

def kernelVectors (named : List EncodeCase) : String :=
  let parses := parseCases.map fun c =>
    s!"theorem parse_{c.name} :\n    parse rsMax {bytesLit c.input} = {parseLit (parse rsMax c.input)} := by\n  decide +kernel\n"
  let encodes := named.map fun c =>
    s!"theorem encode_{c.name} :\n    encode 0x{hex [c.type]} {bytesLit c.payload} =\n      {bytesLit (encode c.type c.payload)} := by\n  decide +kernel\n"
  let sweepLit := "[" ++ ",\n      ".intercalate (typeSweep.map fun c => bytesLit (encode c.type c.payload)) ++ "]"
  let longs := longCases.map fun c =>
    s!"theorem encode_long_{c.name} (p : Bytes) (hp : p.length = {c.payloadLen}) :\n" ++
      s!"    (encode 0x{hex [c.type]} p).take 5 = {bytesLit (longHead c)} := by\n" ++
      "  rw [encode_head, hp]\n  decide +kernel\n"
  let rejects := rejectTypes.zipIdx.map fun (n, i) =>
    s!"theorem reject_type_{i} : alphaTsType ⟨{n.mantissa}, {n.exponent}⟩ = none := by\n  decide +kernel\n"
  s!"-- GENERATED by `{blessCommand}`. Do not hand-edit.\n" ++
    "import CluSpec\n\n" ++
    "/-!\n# Frame vectors, re-derived by the kernel\n\n" ++
    "The pinned vectors of `agent-rs/fixtures/wire/spec/frame.json`. The fixture\n" ++
    "comes from the compiled spec; these theorems check the same values with the\n" ++
    "kernel alone.\n-/\n\n" ++
    "namespace Clu.KernelVectors.Frame\n\n" ++
    "open Clu.Wire.Frame Clu.Conformance.Frame\n\n" ++
    s!"theorem max_is_rs : rsMax = {rsMax} := by\n  decide +kernel\n\n" ++
    "\n".intercalate parses ++ "\n" ++
    "\n".intercalate encodes ++ "\n" ++
    "theorem encode_type_sweep :\n    (List.range 256).map (fun t => encode t.toUInt8 [0xab]) =\n" ++
    s!"      {sweepLit} := by\n  decide +kernel\n\n" ++
    "\n".intercalate longs ++ "\n" ++
    "\n".intercalate rejects ++ "\n" ++
    "end Clu.KernelVectors.Frame\n"


/-! ## sessiond (CluSpec.Mux.Proto) -/

namespace Mux

open Clu.Mux.Proto
open Clu.Conformance.Mux (RVal render)

def fixturePath : System.FilePath := fixtureDir / "mux_proto.json"
def kernelPath : System.FilePath := kernelDir / "Mux.lean"

/-- UTF-8 bytes of a string literal (the generator's own convenience; the
kernel file carries the bytes). -/
def u (s : String) : Bytes := s.toUTF8.toList

/-- A frame body, framed by its length: `[len][body]`. -/
def env (body : Bytes) : Bytes := u32be body.length ++ body

/-- One well-formed frame of every kind, and the variants a contract names. -/
def samples : List (String × Frame) := [
  ("hello", .hello 1 6),
  ("create", .create 2 (u "cc-spec-create") (u "/") 120 40),
  ("create_nonascii_cwd", .create 2 (u "cc-dev-1") (u "/home/у juzер") 120 40),
  ("attach", .attach 3 (u "cc-dev-1") 7 213 57 (u "conn-abc") false),
  ("attach_binding", .attach 3 (u "cc-dev-1") 1 80 24 (u "conn-abc") true),
  ("write", .write (u "cc-dev-1") [0x00, 0xff, 0x1b, 0x5b, 0x41] []),
  ("write_attr", .write (u "cc-dev-1") [0x00, 0xff, 0x1b, 0x5b, 0x41] (u "conn-abc")),
  ("write_empty", .write (u "cc-dev-1") [] []),
  ("resize", .resize (u "cc-dev-1") 80 24 (u "conn-abc")),
  ("set_colors", .setColors (u "cc-dev-1") 250 249 245 13 13 12),
  ("list_pids", .listPids 24),
  ("detach", .detach (u "cc-dev-1")),
  ("detach_viewer", .detachViewer (u "cc-dev-1") (u "conn-abc")),
  ("list", .list 5),
  ("capture", .capture 6 (u "cc-dev-1")),
  ("has", .has 7 (u "cc-dev-1")),
  ("is_attached", .isAttached 8 (u "cc-dev-1")),
  ("drain_ring", .drainRing 9 (u "cc-dev-1")),
  ("create_env", .createEnv 12 (u "cc-spec-env") (u "/") 120 40
    [(u "DISPLAY", u ":99"), (u "XAUTHORITY", u "/home/user/.Xauthority")]),
  ("create_env_empty", .createEnv 13 (u "cc-spec-env-bare") (u "/") 0 0 []),
  ("upgrade", .upgrade 11),
  ("kill", .kill 4 (u "cc-spec-create")),
  ("kill_env", .kill 14 (u "cc-spec-env")),
  ("kill_env_bare", .kill 15 (u "cc-spec-env-bare")),
  ("shutdown", .shutdown 10),
  ("hello_ok", .helloOk 1 6 4242 3 (some (u "0.12.22"))),
  ("hello_ok_v4", .helloOk 1 4 4242 0 none),
  ("hello_ok_empty_build", .helloOk 1 6 4242 0 (some [])),
  ("upgrade_result_ok", .upgradeResult 11 true []),
  ("upgrade_result_refused",
    .upgradeResult 11 false (u "target is group/world-writable (mode 775)")),
  ("bool", .bool 3 true),
  ("bool_false", .bool 3 false),
  ("bytes_absent", .bytes 6 false []),
  ("bytes", .bytes 6 true ([0x1b] ++ u "[2Jscreen")),
  ("entries", .entries 5 [⟨u "cc-a", true, 1751400000000, u "/home/dev/repo"⟩,
    ⟨u "cc-b", false, 0, []⟩]
    (some [⟨u "claude", 1751400123456, u "/home/dev/repo/wt"⟩, ⟨u "zsh", 0, []⟩])
    (some [7250, 0])),
  ("entries_v8", .entries 5 [⟨u "cc-a", true, 1751400000000, u "/home/dev/repo"⟩,
    ⟨u "cc-b", false, 0, []⟩]
    (some [⟨u "claude", 1751400123456, u "/home/dev/repo/wt"⟩, ⟨u "zsh", 0, []⟩]) none),
  ("entries_v6", .entries 5 [⟨u "cc-a", true, 1751400000000, u "/home/dev/repo"⟩,
    ⟨u "cc-b", false, 0, []⟩] none none),
  ("entries_empty", .entries 5 [] (some []) (some [])),
  ("entries_empty_v8", .entries 5 [] (some []) none),
  ("entries_empty_v6", .entries 5 [] none none),
  ("ok", .ok 4),
  ("data", .data 2 [0xf0, 0x9f]),
  ("exit", .exit (u "cc-dev-1") 2 none),
  ("exit_signal", .exit (u "cc-dev-1") 2 (some 4294967287)),
  ("size", .size 1 (u "cc-dev-1") 120 40 2),
  -- v8: the exec op.
  ("exec_start", .execStart 16 (u "x-spec") 0 0 0 0 30000 2000 500 (u "/bin/sh") [u "-c", u "true"]
    (u "/") []),
  ("exec_start_pty", .execStart 17 (u "x-spec-pty") 1 1 120 40 30000 2000 500 (u "/bin/sh")
    [u "-c", u "printf ok"] (u "/") [(u "LANG", u "C.UTF-8")]),
  ("exec_page", .execPage 18 (u "x-spec") 0 4096),
  ("exec_watch", .execWatch 19 (u "x-spec")),
  ("exec_unwatch", .execUnwatch (u "x-spec")),
  ("exec_cancel", .execCancel 20 (u "x-spec")),
  ("exec_list", .execList 21),
  ("exec_text", .execText 22 (u "x-spec-pty") 100 true),
  ("exec_text_rows", .execText 23 (u "x-spec-pty") 5 false),
  ("exec_started", .execStarted 16 true []),
  ("exec_started_refused", .execStarted 16 false (u "an exec named \"x-spec\" already exists")),
  ("exec_page_data", .execPageData 18 true 0 11 true 0 (u "hello\nworld")),
  ("exec_page_data_gap", .execPageData 18 true 16777216 20000000 false 16777216 [0x00, 0xff]),
  ("exec_page_data_absent", .execPageData 18 false 0 0 false 0 []),
  ("exec_watching", .execWatching 19 true 42 ([0x1b] ++ u "[2Jhi")),
  ("exec_watching_absent", .execWatching 19 false 0 []),
  ("exec_entries", .execEntries 21 [⟨u "x-a", u "/bin/sh", 0, 0, 1751400000000, 11, 0, 1, 0, 0⟩,
    ⟨u "x-b", u "/bin/sh", 1, 1, 1751400000001, 20000000, 16777216, 0, 1, 9⟩]),
  ("exec_entries_empty", .execEntries 21 []),
  -- v11: LIST_PIDS/PID_ENTRIES.
  ("pid_entries", .pidEntries 24 [(u "cc-a", 4242), (u "cc-b", 0)] [(u "x-a", 5151)]),
  ("pid_entries_empty", .pidEntries 24 [] []),
  ("exec_chunk", .execChunk (u "x-spec") 5 [0xf0, 0x9f]),
  ("exec_end", .execEnd (u "x-spec") 0 3 11 true []),
  ("exec_end_spawn_failed", .execEnd (u "x-spec") 4 0 0 true (u "/no/such: not found"))
]

def sample (name : String) : Frame := ((samples.find? (·.1 == name)).map (·.2)).getD (.list 0)

def enc (f : Frame) : Bytes := encode f

/-- The body of `f` with `extra` inside its length. -/
def withTrailing (f : Frame) (extra : Bytes) : Bytes := env (f.body ++ extra)

/-- Decode inputs: the envelope's boundaries, every error class, the trailing
policy, and every counterexample found. -/
def decodeCases : List (String × Bytes) := [
  ("empty", []),
  ("three_bytes", [0, 0, 0]),
  ("header_only", [0, 0, 0, 5]),
  -- Incomplete, yet every completion is oversized: see `Clu.Wire.Frame.doomed_prefix`.
  ("doomed_prefix", [0x00, 0x81]),
  ("len_zero", [0, 0, 0, 0]),
  ("len_four", [0, 0, 0, 4, 0x09, 0, 0, 0]),
  ("len_max_header", u32be maxFrame),
  ("len_max_plus_one", u32be (maxFrame + 1)),
  ("len_u32_max", [0xff, 0xff, 0xff, 0xff]),
  ("back_to_back", enc (.has 1 (u "a")) ++ enc (.bool 1 true)),
  ("partial_second_frame", enc (.ok 4) ++ [0, 0, 0, 6, 0x82]),
  ("list_trailing_byte", withTrailing (.list 1) [0xff]),
  ("write_tail_absorbs", withTrailing (sample "write") [0x0a, 0x0d]),
  ("hello_ok_v5_trailing_ignored", withTrailing (.helloOk 1 6 4242 3 (some (u "0.1"))) [0xaa, 0xbb]),
  ("hello_ok_v4_stray_byte", withTrailing (.helloOk 1 4 4242 0 none) [0x00]),
  ("hello_ok_short_build_version", withTrailing (.helloOk 1 4 4242 0 none) [0x00, 0x05, 0x30, 0x2e]),
  ("bool_two", env [0x82, 0, 0, 0, 1, 2]),
  ("attach_binding_two", env ([0x03, 0, 0, 0, 1, 1, 0, 80, 0, 24, 2] ++ wrStr (u "a") ++ wrStr (u "c"))),
  ("bytes_ok_ff", env [0x83, 0, 0, 0, 6, 0xff, 0x61]),
  ("upgrade_result_ok_seven", env ([0x86, 0, 0, 0, 11, 7] ++ wrStr [])),
  ("entries_attached_two", env ([0x84, 0, 0, 0, 5, 0, 1] ++ wrStr (u "cc-a") ++
    [2, 0, 0, 0, 0, 0, 0, 0, 9] ++ wrStr [])),
  -- v7: after the rows, bytes are the extension block, not trailing junk.
  ("entries_v6_then_empty_block", withTrailing (.entries 5 [] none none) [0, 0]),
  -- v9: after a whole extension block, bytes are the stall block; after a
  -- whole stall block, they are ignored.
  ("entries_v8_then_empty_stall_block", withTrailing (.entries 5 [] (some []) none) [0, 0]),
  ("entries_v8_then_stray_bytes",
    withTrailing (.entries 5 [] (some [⟨u "sh", 7, u "/"⟩]) none) [0xaa, 0xbb]),
  ("entries_v9_trailing_ignored",
    withTrailing (.entries 5 [] (some [⟨u "sh", 7, u "/"⟩]) (some [9])) [0xaa, 0xbb]),
  ("entries_block_count_mismatch", enc (.entries 5 [⟨u "cc-a", false, 1, []⟩, ⟨u "cc-b", false, 2, []⟩]
    (some [⟨u "sleep", 3, u "/tmp"⟩]) none)),
  ("entries_stall_count_mismatch", enc (.entries 5 [⟨u "cc-a", false, 1, []⟩, ⟨u "cc-b", false, 2, []⟩]
    (some [⟨u "sleep", 3, u "/tmp"⟩, ⟨u "sh", 4, []⟩]) (some [6000]))),
  ("data_req_nine", env [0xe0, 0, 0, 0, 9, 2, 0x68, 0x69]),
  ("exit_req_nine", env ([0xe1, 0, 0, 0, 9, 2, 0] ++ wrStr (u "a"))),
  ("size_req_nine", env ([0xe2, 0, 0, 0, 9, 1, 0, 120, 0, 40, 0, 0, 0, 2] ++ wrStr (u "a"))),
  ("detach_req_five", env ([0x06, 0, 0, 0, 5] ++ wrStr (u "a"))),
  ("write_attr_empty_conn", env ([0x0f, 0, 0, 0, 0] ++ wrStr [] ++ wrStr (u "a") ++ [0x6c, 0x73])),
  ("exit_flag_seven", env ([0xe1, 0, 0, 0, 0, 2, 7, 0xff, 0xff, 0xff, 0xf7] ++ wrStr (u "a"))),
  ("hello_cut", env [0x01, 0, 0, 0, 1, 0, 0]),
  ("attach_cut", env [0x03, 0, 0, 0, 1, 9]),
  ("kill_string_cut", env [0x08, 0, 0, 0, 1, 0, 5, 0x61, 0x62]),
  ("kill_utf8_cut_short", env [0x08, 0, 0, 0, 1, 0, 3, 0xe2, 0x82]),
  ("exit_code_cut", env [0xe1, 0, 0, 0, 0, 2, 1, 0xff, 0xff]),
  ("entries_cut", env ([0x84, 0, 0, 0, 5, 0, 2] ++ wrStr (u "cc-a") ++ [1, 0, 0])),
  ("entries_block_stray_byte", withTrailing (.entries 5 [] none none) [0x00]),
  ("entries_block_count_cut", withTrailing (.entries 5 [] none none) [0x00, 0x01]),
  ("entries_block_record_cut",
    withTrailing (.entries 5 [] none none) ([0x00, 0x01] ++ wrStr (u "sh") ++ [0, 0, 0])),
  ("entries_stall_stray_byte", withTrailing (.entries 5 [] (some []) none) [0x00]),
  ("entries_stall_value_cut",
    withTrailing (.entries 5 [] (some []) none) [0x00, 0x01, 0, 0, 0, 0x13, 0x88]),
  ("create_env_pairs_cut", env ([0x11, 0, 0, 0, 1, 0, 0, 0, 0] ++ wrStr (u "x") ++ wrStr (u "/") ++
    [0, 1] ++ wrStr (u "K"))),
  ("kill_bad_utf8", env [0x08, 0, 0, 0, 1, 0, 2, 0xff, 0xfe]),
  ("kill_overlong", env [0x08, 0, 0, 0, 1, 0, 2, 0xc0, 0x80]),
  ("kill_surrogate", env [0x08, 0, 0, 0, 1, 0, 3, 0xed, 0xa0, 0x80]),
  ("kill_above_max", env [0x08, 0, 0, 0, 1, 0, 4, 0xf4, 0x90, 0x80, 0x80]),
  ("kill_cut_sequence", env [0x08, 0, 0, 0, 1, 0, 2, 0xe2, 0x82]),
  ("attach_bad_conn", env ([0x03, 0, 0, 0, 1, 1, 0, 80, 0, 24, 1] ++ wrStr (u "a") ++ [0, 1, 0x80])),
  ("create_env_bad_value", env ([0x11, 0, 0, 0, 1, 0, 0, 0, 0] ++ wrStr (u "x") ++ wrStr (u "/") ++
    [0, 1] ++ wrStr (u "K") ++ [0, 1, 0xff])),
  ("entries_bad_cwd", env ([0x84, 0, 0, 0, 5, 0, 1] ++ wrStr (u "cc-a") ++ [1, 0, 0, 0, 0, 0, 0, 0, 0] ++
    [0, 1, 0xc1])),
  ("entries_block_bad_fg", withTrailing (.entries 5 [] none none) [0, 1, 0, 1, 0xff]),
  ("entries_block_bad_fg_cwd",
    withTrailing (.entries 5 [] none none) ([0, 1] ++ wrStr (u "sh") ++ [0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0xc0])),
  ("hello_ok_bad_build_version", withTrailing (.helloOk 1 4 4242 0 none) [0, 1, 0xff]),
  ("bad_string_before_cut", env [0x07, 0, 0, 0, 0, 0, 1, 0xff, 0, 9]),
  ("unknown_op_00", env [0x00, 0, 0, 0, 1]),
  -- v8 took 0x12, 0x87 and 0xe3: each is now a frame cut after `req`.
  ("exec_start_req_only", env [0x12, 0, 0, 0, 1]),
  ("set_colors_req_only", env [0x19, 0, 0, 0, 1]),
  ("unknown_op_7f", env [0x7f, 0, 0, 0, 1]),
  ("exec_started_req_only", env [0x87, 0, 0, 0, 1]),
  ("unknown_op_8b", env [0x8b, 0, 0, 0, 1]),
  ("exec_chunk_req_only", env [0xe3, 0, 0, 0, 1]),
  ("unknown_op_e5", env [0xe5, 0, 0, 0, 1]),
  ("unknown_op_ff", env [0xff, 0, 0, 0, 1]),
  -- v8: the exec op's frames.
  ("exec_page_data_tail_absorbs", withTrailing (sample "exec_page_data") [0x0a]),
  ("exec_watching_tail_absorbs", withTrailing (sample "exec_watching") [0x21]),
  ("exec_chunk_req_nine", env ([0xe3, 0, 0, 0, 9] ++ wrStr (u "x") ++ u64be 0 ++ [0x68])),
  ("exec_unwatch_req_five", env ([0x15, 0, 0, 0, 5] ++ wrStr (u "x"))),
  ("exec_text_join_seven", env ([0x18, 0, 0, 0, 1] ++ wrStr (u "x") ++ u32be 5 ++ [7])),
  ("exec_end_complete_two",
    env ([0xe4, 0, 0, 0, 0] ++ wrStr (u "x") ++ [0] ++ u32be 3 ++ u64be 11 ++ [2] ++ wrStr [])),
  ("exec_list_trailing_ignored", withTrailing (sample "exec_entries_empty") [0xaa]),
  ("exec_entries_fixed_cut",
    env ([0x8a, 0, 0, 0, 21, 0, 1] ++ wrStr (u "x") ++ wrStr (u "p") ++ [0, 1, 0, 0])),
  ("exec_entries_bad_program", env ([0x8a, 0, 0, 0, 21, 0, 1] ++ wrStr (u "x") ++ [0, 1, 0xc0])),
  ("exec_start_args_cut", env ([0x12, 0, 0, 0, 1] ++ wrStr (u "x") ++ [0, 0, 0, 0, 0, 0] ++
    u64be 1 ++ u64be 1 ++ u64be 1 ++ wrStr (u "/bin/sh") ++ [0, 2] ++ wrStr (u "-c"))),
  ("exec_start_bad_arg", env ([0x12, 0, 0, 0, 1] ++ wrStr (u "x") ++ [0, 0, 0, 0, 0, 0] ++
    u64be 1 ++ u64be 1 ++ u64be 1 ++ wrStr (u "/bin/sh") ++ [0, 1, 0, 1, 0xff])),
  ("exec_page_cut", env ([0x13, 0, 0, 0, 1] ++ wrStr (u "x") ++ [0, 0, 0])),
  -- Every bool of the exec replies: 2 is as true as 1.
  ("exec_started_ok_two", env ([0x87, 0, 0, 0, 1, 2] ++ wrStr [])),
  ("exec_page_data_found_two",
    env ([0x88, 0, 0, 0, 1, 2] ++ u64be 0 ++ u64be 1 ++ [0] ++ u64be 0 ++ [0x68])),
  ("exec_page_data_ended_two",
    env ([0x88, 0, 0, 0, 1, 1] ++ u64be 0 ++ u64be 1 ++ [2] ++ u64be 0 ++ [0x68])),
  ("exec_watching_ok_two", env ([0x89, 0, 0, 0, 1, 2] ++ u64be 42 ++ [0x68])),
  -- PID_ENTRIES: two counted lists, one after the other.
  ("pid_entries_many",
    enc (.pidEntries 24 ((List.range 40).map fun i => (u s!"cc-{i}", (1000 + i).toUInt32))
      ((List.range 30).map fun i => (u s!"x-{i}", (2000 + i).toUInt32)))),
  ("pid_entries_trailing_ignored", withTrailing (sample "pid_entries_empty") [0xaa]),
  ("pid_entries_count_cut", env [0x8c, 0, 0, 0, 24, 0]),
  ("pid_entries_name_cut", env [0x8c, 0, 0, 0, 24, 0, 1, 0, 2, 0x61]),
  ("pid_entries_pid_cut", env ([0x8c, 0, 0, 0, 24, 0, 1] ++ wrStr (u "a") ++ [0, 0])),
  ("pid_entries_count_past_rows",
    env ([0x8c, 0, 0, 0, 24, 0, 2] ++ wrStr (u "a") ++ [0, 0, 0, 1])),
  ("pid_entries_second_count_cut", env [0x8c, 0, 0, 0, 24, 0, 0, 0]),
  -- The second list is not optional, unlike LIST's blocks: a body that ends
  -- after the first is cut, and so is a second count its rows fall short of.
  ("pid_entries_first_list_only", env [0x8c, 0, 0, 0, 24, 0, 0]),
  ("pid_entries_exec_count_past_rows",
    env ([0x8c, 0, 0, 0, 24, 0, 0, 0, 2] ++ wrStr (u "a") ++ [0, 0, 0, 1])),
  ("pid_entries_bad_name", env [0x8c, 0, 0, 0, 24, 0, 1, 0, 1, 0xff, 0, 0, 0, 1, 0, 0]),
  ("pid_entries_exec_bad_name", env [0x8c, 0, 0, 0, 24, 0, 0, 0, 1, 0, 1, 0xff, 0, 0, 0, 1])
]

/-- The minimal body of every op byte: op and `req = 1`, nothing else. -/
def sweepInput (op : Nat) : Bytes := [0, 0, 0, 5, op.toUInt8, 0, 0, 0, 1]

def versions : List Nat := [3, 4, 5, 6, 7, 8, 9, 10, 11]

/-- The versions `frame_for` is tabled at: the window, one below and one above. -/
def forVersions : List Nat := [2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12]

/-- The gates' table: below the floor, the window, and past this build. -/
def gateVersions : List Nat := [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12]

/-- Frames a client sends, for `frame_for` and the daemon's replies. -/
def clientSamples : List (String × Frame) := samples.filter (·.2.fromClient)

/-- The v8 frames: a v7 peer knows none of their ops. -/
def execSamples : List (String × Frame) :=
  samples.filter fun (_, f) => ((opInfo f.op).map (·.since)) == some 8

/-- UTF-8 cases: every single byte, the edge of every lead byte's second
byte, cut sequences, and a few whole strings. -/
def utf8Cases : List Bytes :=
  (List.range 256).map (fun b => [b.toUInt8]) ++
  ((List.range 32).flatMap fun i =>
    [0x7f, 0x80, 0xbf, 0xc0].map fun c => [(0xc0 + i).toUInt8, c.toUInt8]) ++
  ((List.range 16).flatMap fun i =>
    [0x7f, 0x80, 0x9f, 0xa0, 0xbf, 0xc0].map fun c => [(0xe0 + i).toUInt8, c.toUInt8, 0x80]) ++
  ((List.range 8).flatMap fun i =>
    [0x7f, 0x80, 0x8f, 0x90, 0xbf, 0xc0].map fun c => [(0xf0 + i).toUInt8, c.toUInt8, 0x80, 0x80]) ++
  [[0xe2, 0x82], [0xf0, 0x9f, 0x98], [0xe2, 0x82, 0xac, 0x80], u "héllo", u "€", u "😀", []]

/-- Frames too long to carry. The binding builds each from its shape:
`kill_name` = KILL `req` 1 with a name of `n` bytes `a`; `write_data` = WRITE to
`x` of `n` bytes `i mod 256`, unattributed; `env_pairs` = CREATE_ENV `req` 1 to
`x` in `/` at 0×0 with `n` empty pairs; `entry_rows` = ENTRIES `req` 1 with `n`
rows `("", false, 0, "")` and no extension block; `ext_rows` = ENTRIES `req` 1
with no rows and an extension block of `n` records `("", 0, "")`, no stall
block; `stall_rows` = ENTRIES `req` 1 with no rows, an empty extension block
and a stall block of `n` zeros; `pid_rows` = PID_ENTRIES `req` 1 with `n`
sessions `("", 0)` and no execs. -/
inductive LongShape | killName | writeData | envPairs | entryRows | extRows | stallRows | pidRows

def LongShape.name : LongShape → String
  | .killName => "kill_name" | .writeData => "write_data" | .envPairs => "env_pairs"
  | .entryRows => "entry_rows" | .extRows => "ext_rows" | .stallRows => "stall_rows"
  | .pidRows => "pid_rows"

structure LongCase where
  name : String
  shape : LongShape
  n : Nat
  /-- `encodeChecked`'s verdict, each re-derived by a kernel theorem. -/
  result : Except EncErr (Nat × Bytes)

/-- The length boundaries: the longest string and the most pairs a `u16`
carries and one past, the largest body and one past. `result` is the wire
length and first bytes, or the refusal. -/
def longCases : List LongCase := [
  ⟨"kill_name_65535", .killName, 65535, .ok (65546, u32be 65542 ++ [0x08, 0, 0, 0, 1, 0xff, 0xff])⟩,
  ⟨"kill_name_65536", .killName, 65536, .error (.strTooLong 65536)⟩,
  ⟨"write_data_max", .writeData, maxFrame - 8,
    .ok (maxFrame + 4, u32be maxFrame ++ [0x04, 0, 0, 0, 0, 0, 1, 0x78])⟩,
  ⟨"write_data_over", .writeData, maxFrame - 7, .error (.oversized (maxFrame + 1))⟩,
  ⟨"env_pairs_65535", .envPairs, 65535,
    .ok (4 * 65535 + 21, u32be (4 * 65535 + 17) ++ [0x11, 0, 0, 0, 1, 0, 0, 0, 0, 0, 1, 0x78, 0, 1,
      0x2f, 0xff, 0xff])⟩,
  ⟨"env_pairs_65536", .envPairs, 65536, .error (.tooMany 65536)⟩,
  ⟨"entry_rows_65535", .entryRows, 65535,
    .ok (13 * 65535 + 11, u32be (13 * 65535 + 7) ++ [0x84, 0, 0, 0, 1, 0xff, 0xff])⟩,
  ⟨"entry_rows_65536", .entryRows, 65536, .error (.tooMany 65536)⟩,
  ⟨"ext_rows_65535", .extRows, 65535,
    .ok (12 * 65535 + 13, u32be (12 * 65535 + 9) ++ [0x84, 0, 0, 0, 1, 0, 0, 0xff, 0xff])⟩,
  ⟨"ext_rows_65536", .extRows, 65536, .error (.tooMany 65536)⟩,
  ⟨"stall_rows_65535", .stallRows, 65535,
    .ok (8 * 65535 + 15, u32be (8 * 65535 + 11) ++ [0x84, 0, 0, 0, 1, 0, 0, 0, 0, 0xff, 0xff])⟩,
  ⟨"stall_rows_65536", .stallRows, 65536, .error (.tooMany 65536)⟩,
  ⟨"pid_rows_65535", .pidRows, 65535,
    .ok (6 * 65535 + 13, u32be (6 * 65535 + 9) ++ [0x8c, 0, 0, 0, 1, 0xff, 0xff])⟩,
  ⟨"pid_rows_65536", .pidRows, 65536, .error (.tooMany 65536)⟩
]

/-- Frames the checked encoder refuses whatever their size: a stall block with
no extension block before it. -/
def refusedCases : List (String × Frame) := [
  ("entries_stall_without_ext", .entries 5 [] none (some [1])),
  ("entries_rows_empty_stall_without_ext", .entries 5 [⟨u "cc-a", true, 1, u "/r"⟩] none (some []))
]

/-- `pair_ext` inputs: a matched block, no block (a daemon before v7), a block
whose count is not the rows', and no rows at all. -/
def pairCases : List (String × List Entry × Option (List Ext)) := [
  ("paired", [⟨u "cc-a", true, 1, u "/r"⟩, ⟨u "cc-b", false, 2, []⟩],
    some [⟨u "claude", 5, u "/r/wt"⟩, ⟨u "bash", 6, []⟩]),
  ("absent", [⟨u "cc-a", true, 1, u "/r"⟩, ⟨u "cc-b", false, 2, []⟩], none),
  ("count_mismatch", [⟨u "cc-a", true, 1, u "/r"⟩, ⟨u "cc-b", false, 2, []⟩],
    some [⟨u "claude", 5, u "/r/wt"⟩]),
  ("empty", [], some [])
]

/-- `pair_stall` inputs: a matched stall block, no block (a daemon before v9),
a block whose count is not the rows', and no rows at all. -/
def stallPairCases : List (String × List Entry × Option (List UInt64)) := [
  ("paired", [⟨u "cc-a", true, 1, u "/r"⟩, ⟨u "cc-b", false, 2, []⟩], some [7250, 0]),
  ("absent", [⟨u "cc-a", true, 1, u "/r"⟩, ⟨u "cc-b", false, 2, []⟩], none),
  ("count_mismatch", [⟨u "cc-a", true, 1, u "/r"⟩, ⟨u "cc-b", false, 2, []⟩], some [7250]),
  ("empty", [], some [])
]

/-! ### JSON -/

def rowJson (e : Entry) : Json :=
  Json.mkObj [("name", Json.str (hex e.name)), ("attached", Json.bool e.attached),
    ("created_ms", natJson e.createdMs.toNat), ("cwd", Json.str (hex e.cwd))]

def extJson (x : Ext) : Json :=
  Json.mkObj [("fg", Json.str (hex x.fg)), ("activity_at", natJson x.activityAt.toNat),
    ("fg_cwd", Json.str (hex x.fgCwd))]

def execRowJson (x : ExecRow) : Json :=
  Json.mkObj [("id", Json.str (hex x.id)), ("program", Json.str (hex x.program)),
    ("mode", natJson x.mode.toNat), ("state", natJson x.state.toNat),
    ("started_ms", natJson x.startedMs.toNat), ("emitted", natJson x.emitted.toNat),
    ("first", natJson x.first.toNat), ("watchers", natJson x.watchers.toNat),
    ("outcome", natJson x.outcome.toNat), ("code", natJson x.code.toNat)]

def rvalJson : RVal → Json
  | .num n => natJson n
  | .hex b => Json.str (hex b)
  | .bool b => Json.bool b
  | .optHex none => Json.null
  | .optHex (some b) => Json.str (hex b)
  | .optInt none => Json.null
  | .optInt (some i) => Json.num ⟨i, 0⟩
  | .pairs ps => Json.arr (ps.map fun (k, v) => Json.arr #[Json.str (hex k), Json.str (hex v)]).toArray
  | .rows es => Json.arr (es.map rowJson).toArray
  | .exts none => Json.null
  | .exts (some xs) => Json.arr (xs.map extJson).toArray
  | .stalls none => Json.null
  | .stalls (some ss) => Json.arr (ss.map fun x => natJson x.toNat).toArray
  | .strs ss => Json.arr (ss.map fun s => Json.str (hex s)).toArray
  | .execs xs => Json.arr (xs.map execRowJson).toArray
  | .pidPairs ps =>
    Json.arr (ps.map fun (name, pid) => Json.arr #[Json.str (hex name), natJson pid.toNat]).toArray

def frameJson (f : Frame) : Json :=
  let (kind, fields) := render f
  Json.mkObj ((("kind", Json.str kind)) :: fields.map fun (k, v) => (k, rvalJson v))

def verdictFields (v : Clu.Conformance.Mux.Verdict) : List (String × Json) :=
  [("verdict", Json.str v.tag)] ++
    (v.frame.map fun (kind, fields) => ("frame",
      Json.mkObj ((("kind", Json.str kind)) :: fields.map fun (k, x) => (k, rvalJson x)))).toList ++
    (v.consumed.map fun c => ("consumed", natJson c)).toList ++
    (v.len.map fun l => ("len", natJson l)).toList ++
    (v.op.map fun o => ("op", natJson o)).toList

def decodeJson (name : String) (input : Bytes) : Json :=
  Json.mkObj ([("name", Json.str name), ("input", Json.str (hex input))] ++
    verdictFields (Clu.Conformance.Mux.Verdict.ofDecode (decode input)))

def sweepJson (op : Nat) : Json :=
  Json.mkObj ([("byte", natJson op),
    ("known", Json.arr (versions.map fun v => Json.bool (op.toUInt8 ∈ knownOps v)).toArray)] ++
    verdictFields (Clu.Conformance.Mux.Verdict.ofDecode (decode (sweepInput op))))

def encErrJson : EncErr → Json
  | .strTooLong n => Json.mkObj [("string_too_long", natJson n)]
  | .tooMany n => Json.mkObj [("too_many_items", natJson n)]
  | .oversized n => Json.mkObj [("oversized", natJson n)]
  | .stallWithoutExt => Json.mkObj [("stall_without_ext", Json.null)]

def encodeJson (name : String) (f : Frame) : Json :=
  match encodeChecked f with
  | .ok b => Json.mkObj [("name", Json.str name), ("frame", frameJson f), ("wire", Json.str (hex b))]
  | .error e => Json.mkObj [("name", Json.str name), ("frame", frameJson f), ("refused", encErrJson e)]

def longJson (c : LongCase) : Json :=
  let base := [("name", Json.str c.name), ("shape", Json.str c.shape.name), ("n", natJson c.n)]
  match c.result with
  | .ok (len, head) => Json.mkObj (base ++ [("len", natJson len), ("head", Json.str (hex head))])
  | .error e => Json.mkObj (base ++ [("refused", encErrJson e)])

def gateJson (v : Nat) : Json :=
  Json.mkObj [("v", natJson v), ("compatible", Json.bool (isCompatible v)),
    ("attributed_write", Json.bool (supportsAttributedWrite v)),
    ("upgrade", Json.bool (supportsUpgrade v)), ("create_env", Json.bool (supportsCreateEnv v)),
    ("list_ext", Json.bool (supportsListExt v)), ("exec", Json.bool (supportsExec v)),
    ("list_stall", Json.bool (supportsListStall v)),
    ("viewer_colors", Json.bool (supportsViewerColors v)),
    ("task_pids", Json.bool (supportsTaskPids v)),
    ("negotiated", natJson (negotiated v))]

def frameForJson (name : String) (f : Frame) : Json :=
  Json.mkObj [("name", Json.str name), ("frame", frameJson f),
    ("out", Json.arr (forVersions.map fun v =>
      match frameFor f v with
      | some g => Json.mkObj [("v", natJson v), ("frame", frameJson g), ("op", natJson g.op.toNat)]
      | none => Json.mkObj [("v", natJson v), ("frame", Json.null)]).toArray)]

def optNatJson : Option Nat → Json
  | some n => natJson n
  | none => Json.null

def reqOfJson (name : String) (f : Frame) : Json :=
  Json.mkObj [("name", Json.str name), ("frame", frameJson f),
    ("req", optNatJson ((reqOf f).map (·.toNat))),
    ("reply_class", Json.bool (f.cls == some .reply))]

def replyJson (name : String) (f : Frame) : Json :=
  Json.mkObj [("name", Json.str name), ("frame", frameJson f), ("wire", Json.str (hex (encode f))),
    ("reply_op", optNatJson ((expectedReply f.op).map (·.toNat)))]

def pairJson (name : String) (es : List Entry) (x : Option (List Ext)) : Json :=
  Json.mkObj [("name", Json.str name), ("entries", Json.arr (es.map rowJson).toArray),
    ("ext", rvalJson (.exts x)),
    ("listing", Json.arr ((pairExt es x).map fun (e, o) =>
      Json.mkObj [("entry", rowJson e), ("ext", (o.map extJson).getD Json.null)]).toArray)]

def stallPairJson (name : String) (es : List Entry) (s : Option (List UInt64)) : Json :=
  Json.mkObj [("name", Json.str name), ("entries", Json.arr (es.map rowJson).toArray),
    ("stall", rvalJson (.stalls s)),
    ("stalls", Json.arr ((pairStall es s).map fun o => optNatJson (o.map (·.toNat))).toArray)]

def utf8Json (b : Bytes) : Json :=
  Json.mkObj [("bytes", Json.str (hex b)), ("valid", Json.bool (validUtf8 b))]

def fixtureComment : String :=
  s!"GENERATED from CluSpec.Mux.Proto by `{blessCommand}`. Do not hand-edit. Strings are hex. " ++
    "encodeLong carries no frame: `shape` and `n` say how the binding builds it (see " ++
    "Vectors/Main.lean LongShape); `head` is the wire's first bytes. opSweep decodes " ++
    "[0,0,0,5,byte,0,0,0,1]; `known` is membership in knownOps for each of `versions`. " ++
    "encodeRefused are frames encodeChecked refuses at any size. " ++
    "pairExt is `pair_ext`: each LIST row with its v7 extension, or null. " ++
    "pairStall is `pair_stall`: each LIST row's v9 stall, or null."

def fixture : String :=
  "{\n" ++
    s!"  \"_comment\": {(Json.str fixtureComment).compress},\n" ++
    s!"  \"max\": {maxFrame},\n" ++
    s!"  \"proto\": {protoVersion},\n" ++
    s!"  \"minCompat\": {minCompat},\n" ++
    s!"  \"stallUnknown\": {stallUnknown.toNat},\n" ++
    s!"  \"versions\": {(Json.arr (versions.map natJson).toArray).compress},\n" ++
    array "decode" (decodeCases.map fun (n, b) => decodeJson n b) false ++
    array "opSweep" ((List.range 256).map sweepJson) false ++
    array "encode" (samples.map fun (n, f) => encodeJson n f) false ++
    array "encodeLong" (longCases.map longJson) false ++
    array "encodeRefused" (refusedCases.map fun (n, f) => encodeJson n f) false ++
    array "gates" (gateVersions.map gateJson) false ++
    array "frameFor" (clientSamples.map fun (n, f) => frameForJson n f) false ++
    array "reqOf" (samples.map fun (n, f) => reqOfJson n f) false ++
    array "replies" (clientSamples.map fun (n, f) => replyJson n f) false ++
    array "pairExt" (pairCases.map fun (n, es, x) => pairJson n es x) false ++
    array "pairStall" (stallPairCases.map fun (n, es, st) => stallPairJson n es st) false ++
    array "utf8" (utf8Cases.map utf8Json) true ++
    "}\n"

/-! ### Kernel vectors -/

def optLit {α : Type} (f : α → String) : Option α → String
  | none => "none"
  | some a => s!"(some {f a})"

def boolLit (b : Bool) : String := if b then "true" else "false"

def pairsLit (ps : List (Bytes × Bytes)) : String :=
  "[" ++ ", ".intercalate (ps.map fun (k, v) => s!"({bytesLit k}, {bytesLit v})") ++ "]"

def entryLit (e : Entry) : String :=
  s!"⟨{bytesLit e.name}, {boolLit e.attached}, {e.createdMs}, {bytesLit e.cwd}⟩"

def extLit (x : Ext) : String :=
  s!"⟨{bytesLit x.fg}, {x.activityAt}, {bytesLit x.fgCwd}⟩"

def extsLit (xs : List Ext) : String := "[" ++ ", ".intercalate (xs.map extLit) ++ "]"

def entriesLit (es : List Entry) : String := "[" ++ ", ".intercalate (es.map entryLit) ++ "]"

def stallsLit (ss : List UInt64) : String := "[" ++ ", ".intercalate (ss.map toString) ++ "]"

def strsLit (ss : List Bytes) : String := "[" ++ ", ".intercalate (ss.map bytesLit) ++ "]"

def execRowLit (x : ExecRow) : String :=
  s!"⟨{bytesLit x.id}, {bytesLit x.program}, {x.mode}, {x.state}, {x.startedMs}, {x.emitted}, " ++
    s!"{x.first}, {x.watchers}, {x.outcome}, {x.code}⟩"

def execRowsLit (xs : List ExecRow) : String := "[" ++ ", ".intercalate (xs.map execRowLit) ++ "]"

def pidPairsLit (ps : List (Bytes × UInt32)) : String :=
  "[" ++ ", ".intercalate (ps.map fun (n, p) => s!"({bytesLit n}, {p})") ++ "]"

def frameLit : Frame → String
  | .hello q v => s!"(Frame.hello {q} {v})"
  | .create q n c co ro => s!"(Frame.create {q} {bytesLit n} {bytesLit c} {co} {ro})"
  | .attach q n i co ro cid b =>
    s!"(Frame.attach {q} {bytesLit n} {i} {co} {ro} {bytesLit cid} {boolLit b})"
  | .write n d c => s!"(Frame.write {bytesLit n} {bytesLit d} {bytesLit c})"
  | .resize n co ro c => s!"(Frame.resize {bytesLit n} {co} {ro} {bytesLit c})"
  | .setColors n fgR fgG fgB bgR bgG bgB =>
    s!"(Frame.setColors {bytesLit n} {fgR} {fgG} {fgB} {bgR} {bgG} {bgB})"
  | .listPids q => s!"(Frame.listPids {q})"
  | .detach n => s!"(Frame.detach {bytesLit n})"
  | .detachViewer n c => s!"(Frame.detachViewer {bytesLit n} {bytesLit c})"
  | .kill q n => s!"(Frame.kill {q} {bytesLit n})"
  | .list q => s!"(Frame.list {q})"
  | .capture q n => s!"(Frame.capture {q} {bytesLit n})"
  | .has q n => s!"(Frame.has {q} {bytesLit n})"
  | .isAttached q n => s!"(Frame.isAttached {q} {bytesLit n})"
  | .drainRing q n => s!"(Frame.drainRing {q} {bytesLit n})"
  | .shutdown q => s!"(Frame.shutdown {q})"
  | .helloOk q v p s bv => s!"(Frame.helloOk {q} {v} {p} {s} {optLit bytesLit bv})"
  | .createEnv q n c co ro e =>
    s!"(Frame.createEnv {q} {bytesLit n} {bytesLit c} {co} {ro} {pairsLit e})"
  | .upgrade q => s!"(Frame.upgrade {q})"
  | .upgradeResult q b e => s!"(Frame.upgradeResult {q} {boolLit b} {bytesLit e})"
  | .bool q b => s!"(Frame.bool {q} {boolLit b})"
  | .bytes q b d => s!"(Frame.bytes {q} {boolLit b} {bytesLit d})"
  | .entries q es x st =>
    s!"(Frame.entries {q} {entriesLit es} {optLit extsLit x} {optLit stallsLit st})"
  | .ok q => s!"(Frame.ok {q})"
  | .data i d => s!"(Frame.data {i} {bytesLit d})"
  | .exit n i c => s!"(Frame.exit {bytesLit n} {i} {optLit toString c})"
  | .size i n co ro v => s!"(Frame.size {i} {bytesLit n} {co} {ro} {v})"
  | .execStart q i m fl co ro t k d p a c e =>
    s!"(Frame.execStart {q} {bytesLit i} {m} {fl} {co} {ro} {t} {k} {d} {bytesLit p} " ++
      s!"{strsLit a} {bytesLit c} {pairsLit e})"
  | .execPage q i o mx => s!"(Frame.execPage {q} {bytesLit i} {o} {mx})"
  | .execWatch q i => s!"(Frame.execWatch {q} {bytesLit i})"
  | .execUnwatch i => s!"(Frame.execUnwatch {bytesLit i})"
  | .execCancel q i => s!"(Frame.execCancel {q} {bytesLit i})"
  | .execList q => s!"(Frame.execList {q})"
  | .execText q i l j => s!"(Frame.execText {q} {bytesLit i} {l} {boolLit j})"
  | .execStarted q b e => s!"(Frame.execStarted {q} {boolLit b} {bytesLit e})"
  | .execPageData q b f em en st d =>
    s!"(Frame.execPageData {q} {boolLit b} {f} {em} {boolLit en} {st} {bytesLit d})"
  | .execWatching q b f r => s!"(Frame.execWatching {q} {boolLit b} {f} {bytesLit r})"
  | .execEntries q xs => s!"(Frame.execEntries {q} {execRowsLit xs})"
  | .pidEntries q ss es => s!"(Frame.pidEntries {q} {pidPairsLit ss} {pidPairsLit es})"
  | .execChunk i o d => s!"(Frame.execChunk {bytesLit i} {o} {bytesLit d})"
  | .execEnd i k c t b e =>
    s!"(Frame.execEnd {bytesLit i} {k} {c} {t} {boolLit b} {bytesLit e})"

def decodeLit : Decode → String
  | .incomplete => "Decode.incomplete"
  | .frame f c => s!"(Decode.frame {frameLit f} {c})"
  | .error (.oversized n) => s!"(Decode.error (Err.oversized {n}))"
  | .error (.unknownOp op) => s!"(Decode.error (Err.unknownOp {op}))"
  | .error (.truncated op) => s!"(Decode.error (Err.truncated {op}))"
  | .error (.badString op) => s!"(Decode.error (Err.badString {op}))"

def encErrLit : EncErr → String
  | .strTooLong n => s!"(EncErr.strTooLong {n})"
  | .tooMany n => s!"(EncErr.tooMany {n})"
  | .oversized n => s!"(EncErr.oversized {n})"
  | .stallWithoutExt => "EncErr.stallWithoutExt"

def listLit (xs : List String) (sep : String := ",\n      ") : String := "[" ++ sep.intercalate xs ++ "]"

def longTheorem (c : LongCase) : String :=
  let hdr := s!"theorem long_{c.name} "
  match c.shape, c.result with
  | .killName, .ok (len, head) =>
    hdr ++ s!"(name : Bytes) (h : name.length = {c.n}) :\n" ++
      "    encodeChecked (Frame.kill 1 name) = .ok (encode (Frame.kill 1 name)) ∧\n" ++
      s!"      (encode (Frame.kill 1 name)).length = {len} ∧\n" ++
      s!"      (encode (Frame.kill 1 name)).take 11 = {bytesLit head} := by\n" ++
      "  refine ⟨?_, ?_, ?_⟩\n" ++
      "  · rw [encodeChecked_kill, h]; simp [maxFrame]\n" ++
      "  · rw [encode_length, bodyLen_kill, h]\n" ++
      "  · rw [encode_kill_head, h]; decide +kernel\n"
  | .killName, .error e =>
    hdr ++ s!"(name : Bytes) (h : name.length = {c.n}) :\n" ++
      s!"    encodeChecked (Frame.kill 1 name) = .error {encErrLit e} := by\n" ++
      "  rw [encodeChecked_kill, h]; simp\n"
  | .writeData, .ok (len, head) =>
    hdr ++ s!"(data : Bytes) (h : data.length = {c.n}) :\n" ++
      "    encodeChecked (Frame.write [0x78] data []) = .ok (encode (Frame.write [0x78] data [])) ∧\n" ++
      s!"      (encode (Frame.write [0x78] data [])).length = {len} ∧\n" ++
      s!"      (encode (Frame.write [0x78] data [])).take 12 = {bytesLit head} := by\n" ++
      "  refine ⟨?_, ?_, ?_⟩\n" ++
      "  · rw [encodeChecked_write_plain _ _ (by decide), h]; simp [maxFrame]\n" ++
      "  · rw [encode_length, bodyLen_write_plain, h]; rfl\n" ++
      "  · rw [show (12 : Nat) = 11 + [(0x78 : UInt8)].length from rfl, encode_write_plain_head, h]\n" ++
      "    decide +kernel\n"
  | .writeData, .error e =>
    hdr ++ s!"(data : Bytes) (h : data.length = {c.n}) :\n" ++
      s!"    encodeChecked (Frame.write [0x78] data []) = .error {encErrLit e} := by\n" ++
      "  rw [encodeChecked_write_plain _ _ (by decide), h]; simp [maxFrame]\n"
  | .envPairs, .ok (len, head) =>
    let f := s!"(Frame.createEnv 1 [0x78] [0x2f] 0 0 (List.replicate {c.n} ([], [])))"
    hdr ++ ":\n" ++
      s!"    encodeChecked {f} = .ok (encode {f}) ∧\n" ++
      s!"      (encode {f}).length = {len} ∧\n" ++
      s!"      (encode {f}).take 21 = {bytesLit head} := by\n" ++
      "  have h := encodeChecked_createEnv_empties 1 [0x78] [0x2f] 0 0 " ++ s!"{c.n}" ++
        " (by decide) (by decide)\n    (by decide) (by decide)\n" ++
      "  refine ⟨h.1, h.2, ?_⟩\n" ++
      s!"  have hl : (encode {f}).length = {len} := h.2\n" ++
      "  have hb := encode_length " ++ f ++ "\n" ++
      "  rw [hl] at hb\n" ++
      s!"  have hbody : {f}.bodyLen = {len - 4} := by omega\n" ++
      "  have hh := encode_createEnv_head 1 [0x78] [0x2f] 0 0 " ++ s!"(List.replicate {c.n} ([], []))\n" ++
      "  simp only [List.length_cons, List.length_nil, Nat.reduceAdd, hbody, List.length_replicate] at hh\n" ++
      "  rw [hh]\n" ++
      "  decide +kernel\n"
  | .envPairs, .error e =>
    hdr ++ s!"(e : List (Bytes × Bytes)) (h : e.length = {c.n}) :\n" ++
      s!"    encodeChecked (Frame.createEnv 1 [0x78] [0x2f] 0 0 e) = .error {encErrLit e} := by\n" ++
      "  rw [encodeChecked_createEnv_many _ _ _ _ _ _ (by decide) (by decide) (by omega), h]\n"
  | .entryRows, .error e =>
    hdr ++ s!"(es : List Entry) (h : es.length = {c.n}) :\n" ++
      s!"    encodeChecked (Frame.entries 1 es none none) = .error {encErrLit e} := by\n" ++
      "  rw [encodeChecked_entries_many _ _ _ _ (by omega), h]\n"
  | .entryRows, .ok (len, head) =>
    let f := s!"(Frame.entries 1 (List.replicate {c.n} ⟨[], false, 0, []⟩) none none)"
    hdr ++ ":\n" ++
      s!"    encodeChecked {f} = .ok (encode {f}) ∧\n" ++
      s!"      (encode {f}).length = {len} ∧\n" ++
      s!"      (encode {f}).take 11 = {bytesLit head} := by\n" ++
      s!"  have h := encodeChecked_entries_empties 1 {c.n} (by decide) (by decide)\n" ++
      "  refine ⟨h.1, h.2, ?_⟩\n" ++
      s!"  have hl : (encode {f}).length = {len} := h.2\n" ++
      "  have hb := encode_length " ++ f ++ "\n" ++
      "  rw [hl] at hb\n" ++
      s!"  have hbody : {f}.bodyLen = {len - 4} := by omega\n" ++
      "  rw [encode_entries_head, hbody, List.length_replicate]\n" ++
      "  decide +kernel\n"
  | .pidRows, .error e =>
    hdr ++ s!"(ss : List (Bytes × UInt32)) (h : ss.length = {c.n}) :\n" ++
      s!"    encodeChecked (Frame.pidEntries 1 ss []) = .error {encErrLit e} := by\n" ++
      "  rw [encodeChecked_pidEntries_many _ _ _ (by omega), h]\n"
  | .pidRows, .ok (len, head) =>
    let f := s!"(Frame.pidEntries 1 (List.replicate {c.n} ([], 0)) [])"
    hdr ++ ":\n" ++
      s!"    encodeChecked {f} = .ok (encode {f}) ∧\n" ++
      s!"      (encode {f}).length = {len} ∧\n" ++
      s!"      (encode {f}).take 11 = {bytesLit head} := by\n" ++
      s!"  have h := encodeChecked_pidEntries_empties 1 {c.n} (by decide) (by decide)\n" ++
      "  refine ⟨h.1, h.2, ?_⟩\n" ++
      s!"  have hl : (encode {f}).length = {len} := h.2\n" ++
      "  have hb := encode_length " ++ f ++ "\n" ++
      "  rw [hl] at hb\n" ++
      s!"  have hbody : {f}.bodyLen = {len - 4} := by omega\n" ++
      "  rw [encode_pidEntries_head, hbody, List.length_replicate]\n" ++
      "  decide +kernel\n"
  | .extRows, .error e =>
    hdr ++ s!"(xs : List Ext) (h : xs.length = {c.n}) :\n" ++
      s!"    encodeChecked (Frame.entries 1 [] (some xs) none) = .error {encErrLit e} := by\n" ++
      "  rw [encodeChecked_ext_many 1 [] xs none (by decide) rfl (by omega), h]\n"
  | .extRows, .ok (len, head) =>
    let f := s!"(Frame.entries 1 [] (some (List.replicate {c.n} ⟨[], 0, []⟩)) none)"
    hdr ++ ":\n" ++
      s!"    encodeChecked {f} = .ok (encode {f}) ∧\n" ++
      s!"      (encode {f}).length = {len} ∧\n" ++
      s!"      (encode {f}).take 13 = {bytesLit head} := by\n" ++
      s!"  have h := encodeChecked_ext_empties 1 {c.n} (by decide) (by decide)\n" ++
      "  refine ⟨h.1, h.2, ?_⟩\n" ++
      s!"  have hl : (encode {f}).length = {len} := h.2\n" ++
      "  have hb := encode_length " ++ f ++ "\n" ++
      "  rw [hl] at hb\n" ++
      s!"  have hbody : {f}.bodyLen = {len - 4} := by omega\n" ++
      "  rw [encode_ext_head, hbody, List.length_replicate]\n" ++
      "  decide +kernel\n"
  | .stallRows, .error e =>
    hdr ++ s!"(ss : List UInt64) (h : ss.length = {c.n}) :\n" ++
      s!"    encodeChecked (Frame.entries 1 [] (some []) (some ss)) = .error {encErrLit e} := by\n" ++
      "  rw [encodeChecked_stall_many 1 [] [] ss (by decide) rfl (by decide) rfl (by omega), h]\n"
  | .stallRows, .ok (len, head) =>
    let f := s!"(Frame.entries 1 [] (some []) (some (List.replicate {c.n} 0)))"
    hdr ++ ":\n" ++
      s!"    encodeChecked {f} = .ok (encode {f}) ∧\n" ++
      s!"      (encode {f}).length = {len} ∧\n" ++
      s!"      (encode {f}).take 15 = {bytesLit head} := by\n" ++
      s!"  have h := encodeChecked_stall_zeros 1 {c.n} (by decide) (by decide)\n" ++
      "  refine ⟨h.1, h.2, ?_⟩\n" ++
      s!"  have hl : (encode {f}).length = {len} := h.2\n" ++
      "  have hb := encode_length " ++ f ++ "\n" ++
      "  rw [hl] at hb\n" ++
      s!"  have hbody : {f}.bodyLen = {len - 4} := by omega\n" ++
      "  rw [encode_stall_head, hbody, List.length_replicate]\n" ++
      "  decide +kernel\n"

def kernelVectors : String :=
  let decodes := decodeCases.map fun (n, b) =>
    s!"theorem decode_{n} :\n    decode {bytesLit b} =\n      {decodeLit (decode b)} := by\n  decide +kernel\n"
  let encodes := samples.map fun (n, f) =>
    match encodeChecked f with
    | .ok b => s!"theorem encode_{n} :\n    encodeChecked {frameLit f} =\n      .ok {bytesLit b} := by\n  decide +kernel\n"
    | .error e => s!"theorem encode_{n} :\n    encodeChecked {frameLit f} = .error {encErrLit e} := by\n  decide +kernel\n"
  let refusals := refusedCases.map fun (n, f) =>
    match encodeChecked f with
    | .ok b => s!"theorem refused_{n} :\n    encodeChecked {frameLit f} =\n      .ok {bytesLit b} := by\n  decide +kernel\n"
    | .error e => s!"theorem refused_{n} :\n    encodeChecked {frameLit f} = .error {encErrLit e} := by\n  decide +kernel\n"
  let roundtrips := samples.map fun (n, f) =>
    s!"theorem roundtrip_{n} :\n    decode (encode {frameLit f}) = Decode.frame {frameLit f} {(encode f).length} := by\n  decide +kernel\n"
  let sweep := (List.range 256).map fun op => decodeLit (decode (sweepInput op))
  let known := (List.range 256).map fun op =>
    "[" ++ ", ".intercalate (versions.map fun v => boolLit (op.toUInt8 ∈ knownOps v)) ++ "]"
  let forTables := clientSamples.map fun (n, f) =>
    s!"theorem frameFor_{n} :\n    {forVersions}.map (frameFor {frameLit f}) =\n      " ++
      listLit (forVersions.map fun v => optLit frameLit (frameFor f v)) ++ " := by\n  decide +kernel\n"
  let frames := listLit (samples.map fun (_, f) => frameLit f)
  s!"-- GENERATED by `{blessCommand}`. Do not hand-edit.\n" ++
    "import CluSpec\n\n" ++
    "/-!\n# sessiond vectors, re-derived by the kernel\n\n" ++
    "The pinned vectors of `agent-rs/fixtures/wire/spec/mux_proto.json`. The fixture\n" ++
    "comes from the compiled spec; these theorems check the same values with the\n" ++
    "kernel alone. Long frames are stated for any payload of the pinned length.\n-/\n\n" ++
    "namespace Clu.KernelVectors.Mux\n\n" ++
    "open Clu Clu.Mux.Proto\n\n" ++
    s!"theorem constants : maxFrame = {maxFrame} ∧ protoVersion = {protoVersion} ∧ minCompat = {minCompat} ∧\n    stallUnknown.toNat = {stallUnknown.toNat} := by\n  decide +kernel\n\n" ++
    "\n".intercalate decodes ++ "\n" ++
    "\n".intercalate encodes ++ "\n" ++
    "\n".intercalate refusals ++ "\n" ++
    "\n".intercalate roundtrips ++ "\n" ++
    "theorem op_sweep :\n    (List.range 256).map (fun op => decode [0, 0, 0, 5, op.toUInt8, 0, 0, 0, 1]) =\n      " ++
      listLit sweep ++ " := by\n  decide +kernel\n\n" ++
    s!"theorem known_ops_table :\n    (List.range 256).map (fun op => {versions}.map (fun v => decide (op.toUInt8 ∈ knownOps v))) =\n      " ++
      listLit known ++ " := by\n  decide +kernel\n\n" ++
    s!"theorem gates_table :\n    {gateVersions}.map (fun v =>\n" ++
      "      (isCompatible v, supportsAttributedWrite v, supportsUpgrade v, supportsCreateEnv v,\n" ++
      "        supportsListExt v, negotiated v)) =\n      " ++
      listLit (gateVersions.map fun v =>
        s!"({boolLit (isCompatible v)}, {boolLit (supportsAttributedWrite v)}, {boolLit (supportsUpgrade v)}, {boolLit (supportsCreateEnv v)}, {boolLit (supportsListExt v)}, {negotiated v})") ++
      " := by\n  decide +kernel\n\n" ++
    s!"theorem exec_gate_table :\n    {gateVersions}.map supportsExec =\n      " ++
      listLit (gateVersions.map fun v => boolLit (supportsExec v)) (sep := ", ") ++
      " := by\n  decide +kernel\n\n" ++
    s!"theorem list_stall_gate_table :\n    {gateVersions}.map supportsListStall =\n      " ++
      listLit (gateVersions.map fun v => boolLit (supportsListStall v)) (sep := ", ") ++
      " := by\n  decide +kernel\n\n" ++
    s!"theorem exec_frames_unknown_at_v7 :\n    {listLit (execSamples.map fun (_, f) => frameLit f)}.map\n" ++
      "      (fun f => decodeAt 7 (encode f)) =\n      " ++
      listLit (execSamples.map fun (_, f) => decodeLit (decodeAt 7 (encode f))) ++
      " := by\n  decide +kernel\n\n" ++
    "\n".intercalate forTables ++ "\n" ++
    s!"theorem req_of_table :\n    {frames}.map reqOf =\n      " ++
      listLit (samples.map fun (_, f) => optLit toString (reqOf f)) ++ " := by\n  decide +kernel\n\n" ++
    s!"theorem expected_reply_table :\n    {listLit (clientSamples.map fun (_, f) => frameLit f)}.map (fun f => expectedReply f.op) =\n      " ++
      listLit (clientSamples.map fun (_, f) => optLit toString (expectedReply f.op)) ++ " := by\n  decide +kernel\n\n" ++
    s!"theorem pair_ext_table :\n    {listLit (pairCases.map fun (_, es, x) => s!"({entriesLit es}, {optLit extsLit x})")}.map\n" ++
      "      (fun (p : List Entry × Option (List Ext)) => pairExt p.1 p.2) =\n      " ++
      listLit (pairCases.map fun (_, es, x) =>
        "[" ++ ", ".intercalate ((pairExt es x).map fun (e, o) => s!"({entryLit e}, {optLit extLit o})") ++ "]") ++
      " := by\n  decide +kernel\n\n" ++
    s!"theorem pair_stall_table :\n    {listLit (stallPairCases.map fun (_, es, st) => s!"({entriesLit es}, {optLit stallsLit st})")}.map\n" ++
      "      (fun (p : List Entry × Option (List UInt64)) => pairStall p.1 p.2) =\n      " ++
      listLit (stallPairCases.map fun (_, es, st) =>
        "[" ++ ", ".intercalate ((pairStall es st).map fun o => optLit toString o) ++ "]") ++
      " := by\n  decide +kernel\n\n" ++
    s!"theorem utf8_table :\n    {listLit (utf8Cases.map bytesLit)}.map validUtf8 =\n      " ++
      listLit (utf8Cases.map fun b => boolLit (validUtf8 b)) (sep := ", ") ++ " := by\n  decide +kernel\n\n" ++
    "\n".intercalate (longCases.map longTheorem) ++ "\n" ++
    "end Clu.KernelVectors.Mux\n"

end Mux

/-! ## sessiond arbiter, slot and rings (CluSpec.Mux.Arbiter, .Slot, .Ring) -/

namespace MuxArbiter

open Clu.Mux.Arbiter Clu.Mux.Slot Clu.Mux.Ring

def fixturePath : System.FilePath := fixtureDir / "mux_arbiter.json"
def kernelPath : System.FilePath := kernelDir / "MuxArbiter.lean"

def u (s : String) : Bytes := s.toUTF8.toList

def vw (cols rows joinedAt : Nat) (binding : Bool) (lastInput : Nat) : Viewer :=
  ⟨cols, rows, joinedAt, binding, lastInput⟩

/-! ### Inputs -/

/-- The lease's boundary partition: owner or not, the join grace's edges and a
clock stepped back, and the lease cold, expiring, warm and saturated. -/
def classifyCases : List (Bool × Nat × Nat × Nat) :=
  let joined := 10000
  [true, false].flatMap fun owner =>
    [9000, 10000, 10799, 10800, 10801, 20000].flatMap fun now =>
      [0, now - 1, now, now + 1, u64Max].map fun lease => (owner, now, joined, lease)

def clampCases : List (Nat × Nat) := [(0, 0), (1, 1), (1, 24), (80, 1), (2, 2), (3, 2), (80, 24), (65535, 65535)]

def admitsCases : List (Nat × Nat × Nat) :=
  [(0, 0, 2), (1, 0, 2), (2, 0, 2), (1, 1, 2), (0, 0, 0), (63, 0, 64), (64, 0, 64), (62, 1, 64),
   (18446744073709551615, 1, 2)]

/-- Viewer maps: every branch of the keyboard rule, the MIN and the next
owner, the grid floor, the grace edges, a clock stepped back, ties, and
ids whose byte order differs from their character order. -/
def mapCases : List (String × Viewers × Bytes × Nat) := [
  ("empty", [], [], 10000),
  ("lone_owner", [(u "o", vw 120 40 0 true 0)], u "o", 10000),
  ("settled_follower_clamps", [(u "o", vw 120 40 0 true 0), (u "f", vw 80 24 0 true 0)], u "o", 10000),
  ("per_axis_min", [(u "o", vw 120 20 0 true 0), (u "f", vw 80 40 0 true 0)], u "o", 10000),
  ("in_grace_follower_waits", [(u "o", vw 120 40 0 true 0), (u "f", vw 80 24 9900 true 0)], u "o", 10000),
  ("grace_edge_799", [(u "o", vw 120 40 0 true 0), (u "f", vw 80 24 9201 true 0)], u "o", 10000),
  ("grace_edge_800", [(u "o", vw 120 40 0 true 0), (u "f", vw 80 24 9200 true 0)], u "o", 10000),
  ("clock_stepped_back", [(u "o", vw 120 40 0 true 0), (u "f", vw 80 24 20000 true 0)], u "o", 10000),
  ("owner_in_grace_counts", [(u "o", vw 120 40 9999 true 0)], u "o", 10000),
  ("sizeless_follower_never_clamps", [(u "o", vw 120 40 0 true 0), (u "p", vw 80 24 0 false 0)], u "o", 10000),
  ("sizeless_owner_no_grid", [(u "p", vw 80 24 0 false 0)], u "p", 10000),
  ("owner_absent_no_grid", [(u "f", vw 80 24 0 true 0)], u "ghost", 10000),
  ("typist_wins", [(u "desktop", vw 200 50 0 true 9000), (u "phone", vw 55 24 0 true 0)], u "phone", 10000),
  ("later_typist_wins", [(u "big", vw 200 50 0 true 9000), (u "small", vw 80 24 0 true 9500)], u "big", 10000),
  ("typist_tie_larger_id", [(u "aaa", vw 100 30 0 true 9000), (u "bbb", vw 120 40 0 true 9000)], u "aaa", 10000),
  ("typist_tie_utf8_order", [(u "z", vw 100 30 0 true 9000), (u "é", vw 120 40 0 true 9000)], u "z", 10000),
  ("typist_tie_prefix", [(u "ab", vw 100 30 0 true 9000), (u "a", vw 120 40 0 true 9000)], u "a", 10000),
  ("sizeless_typist_ignored", [(u "o", vw 120 40 0 true 0), (u "p", vw 80 24 0 false 9999)], u "o", 10000),
  ("typing_in_grace_takes_grid", [(u "o", vw 200 50 0 true 0), (u "j", vw 90 30 9900 true 9950)], u "o", 10000),
  ("typist_with_stale_owner", [(u "t", vw 90 30 0 true 5)], u "ghost", 10000),
  ("floor_one_by_one", [(u "o", vw 1 1 0 true 0)], u "o", 10000),
  ("floor_zero_follower", [(u "o", vw 80 24 0 true 0), (u "f", vw 0 0 0 true 0)], u "o", 10000),
  ("floor_typist_one_row", [(u "o", vw 80 24 0 true 0), (u "t", vw 80 1 0 true 7)], u "o", 10000),
  ("largest_binding_beats_bigger_sizeless", [(u "real", vw 80 24 0 true 0), (u "peek", vw 200 60 0 false 0)],
    u "real", 10000),
  ("largest_area_tie_larger_id", [(u "aaa", vw 80 24 0 true 0), (u "bbb", vw 40 48 0 true 0),
    (u "ccc", vw 20 24 0 true 0)], u "aaa", 10000),
  ("largest_all_sizeless", [(u "p1", vw 80 24 0 false 0), (u "p2", vw 100 24 0 false 0)], u "p1", 10000),
  ("largest_tie_utf8_order", [(u "z", vw 80 24 0 true 0), (u "é", vw 80 24 0 true 0)], u "z", 10000)
]

def ev (e : Event) (now : Nat) : Event × Nat := (e, now)

/-- Event traces: bugs that were fixed (the `b…` cases are named after them),
the ownership rules, size-less viewers, the floor, and the saturating clock
arithmetic. -/
def traceCases : List (String × (Nat × Nat) × List (Event × Nat)) := [
  ("b13_follower_settles", (80, 24), [
    ev (.attach (u "desktop") 120 40 true) 1000,
    ev (.attach (u "phone") 80 24 true) 1100,
    ev .settle 1899,
    ev .settle 1900]),
  ("b14_suppressed_then_lease", (80, 24), [
    ev (.attach (u "owner") 120 40 true) 0,
    ev (.attach (u "follower") 100 30 true) 0,
    ev .settle 800,
    ev (.resize (u "owner") 110 35) 1000,
    ev (.resize (u "follower") 90 25) 1100,
    ev .settle 1399,
    ev .settle 1400]),
  ("b14_typing_clears_the_deferral", (80, 24), [
    ev (.attach (u "owner") 120 40 true) 0,
    ev (.attach (u "follower") 100 30 true) 0,
    ev .settle 800,
    ev (.resize (u "owner") 110 35) 1000,
    ev (.resize (u "follower") 90 25) 1100,
    ev (.write (u "owner")) 1200,
    ev .settle 1400]),
  ("zero_size_is_no_opinion", (100, 30), [
    ev (.attach (u "zero") 0 0 true) 0,
    ev (.attach (u "real") 90 25 true) 10,
    ev (.resize (u "real") 90 0) 20,
    ev (.resize (u "zero") 0 5) 30,
    ev (.attach (u "zero") 70 0 true) 40,
    ev (.resize (u "zero") 70 20) 900,
    ev .settle 1000]),
  ("keyboard", (80, 24), [
    ev (.attach (u "a") 200 50 true) 0,
    ev (.attach (u "b") 80 24 true) 0,
    ev .settle 800,
    ev (.write (u "b")) 900,
    ev (.write (u "a")) 1000,
    ev (.write (u "a")) 1001,
    ev (.resize (u "b") 70 20) 1100,
    ev (.detachViewer (u "a")) 1200,
    ev (.write (u "b")) 1300]),
  ("sizeless_peek", (100, 30), [
    ev (.attach (u "peek") 80 24 false) 0,
    ev (.attach (u "real") 120 40 true) 10,
    ev (.detachViewer (u "real")) 20,
    ev (.resize (u "peek") 80 24) 25,
    ev (.resize (u "peek") 90 30) 30]),
  ("owner_reattach_renews_lease", (80, 24), [
    ev (.attach (u "a") 100 30 true) 0,
    ev (.attach (u "a") 110 35 true) 50,
    ev (.attach (u "b") 80 24 true) 60,
    ev (.resize (u "b") 70 20) 300,
    ev (.resize (u "b") 60 20) 900,
    ev .settle 1000]),
  ("detach_all_then_again", (80, 24), [
    ev (.attach (u "a") 100 30 true) 0,
    ev (.attach (u "b") 90 30 true) 0,
    ev .detach 100,
    ev (.attach (u "b") 90 30 true) 200,
    ev (.detachViewer (u "b")) 300,
    ev (.detachViewer (u "b")) 400]),
  ("floor", (1, 1), [
    ev (.attach (u "a") 10 1 true) 0,
    ev (.resize (u "a") 0 0) 10,
    ev (.resize (u "a") 1 1) 20]),
  ("non_viewers", (80, 24), [
    ev (.resize (u "ghost") 50 20) 0,
    ev (.write (u "ghost")) 0,
    ev (.detachViewer (u "ghost")) 0,
    ev (.attach (u "a") 100 30 true) 10,
    ev (.resize (u "ghost") 50 20) 20,
    ev (.write []) 30,
    ev (.detachViewer (u "ghost")) 40,
    ev (.resize (u "a") 100 30) 50]),
  ("clock_zero_write", (80, 24), [
    ev (.attach (u "a") 100 30 true) 0,
    ev (.attach (u "b") 90 20 true) 0,
    ev (.write (u "a")) 0]),
  ("in_grace_resize", (80, 24), [
    ev (.attach (u "a") 100 30 true) 0,
    ev (.attach (u "b") 90 20 true) 500,
    ev (.resize (u "b") 80 20) 600,
    ev .settle 1300]),
  ("saturating_clock", (80, 24), [
    ev (.attach (u "a") 100 30 true) (u64Max - 100),
    ev (.attach (u "b") 90 20 true) (u64Max - 10),
    ev (.resize (u "a") 110 30) (u64Max - 5)]),
  ("prefit_follower_under_sizeless_owner", (100, 30), [
    ev (.attach (u "peek") 0 0 false) 0,
    ev (.attach (u "phone") 0 0 false) 10,
    ev (.resize (u "phone") 60 20) 60,
    ev .settle 900,
    ev .settle 5000]),
  ("write_skip_while_deferred", (80, 24), [
    ev (.attach (u "o") 100 30 true) 0,
    ev (.attach (u "f") 90 25 true) 0,
    ev .settle 800,
    ev (.write (u "o")) 900,
    ev (.resize (u "o") 110 35) 1000,
    ev (.resize (u "f") 80 20) 1100,
    ev (.write (u "o")) 1500,
    ev .settle 1525]),
  ("settle_on_empty", (80, 24), [
    ev .settle 0,
    ev (.attach (u "a") 100 30 true) 10,
    ev .detach 20,
    ev .settle 30]),
  ("sizeless_writer", (80, 24), [
    ev (.attach (u "real") 100 30 true) 0,
    ev (.attach (u "peek") 80 24 false) 5,
    ev (.write (u "peek")) 10,
    ev (.write (u "peek")) 11]),
  ("sized_owner_reattaches_sizeless", (80, 24), [
    ev (.attach (u "a") 100 30 true) 0,
    ev (.attach (u "b") 90 20 true) 0,
    ev (.attach (u "a") 0 0 true) 900]),
  ("binding_takeover", (80, 24), [
    ev (.attach (u "peek") 80 24 false) 0,
    ev (.attach (u "real") 100 30 true) 5,
    ev (.attach (u "peek2") 200 60 false) 6,
    ev (.detachViewer (u "real")) 7]),
  ("b16_empty_id_refused", (80, 24), [
    ev (.attach [] 100 30 true) 0,
    ev (.attach (u "a") 80 24 true) 0,
    ev .settle 800,
    ev (.write []) 900]),
  ("b16_empty_id_among_viewers", (80, 24), [
    ev (.attach (u "real") 80 24 true) 0,
    ev (.attach [] 120 40 true) 10,
    ev (.write []) 20,
    ev (.attach [] 0 0 false) 30,
    ev (.resize [] 120 40) 40,
    ev (.detachViewer []) 50,
    ev (.write (u "real")) 60,
    ev (.write []) 70]),
  -- A size-less attach is given a default size. A viewer that really is that
  -- size says so by RESIZE, and is sized from then on.
  ("sizeless_attach_then_resize_to_the_default", (120, 40), [
    ev (.attach (u "a") 80 24 false) 0,
    ev (.resize (u "a") 80 24) 10,
    ev (.resize (u "a") 80 24) 20,
    ev (.write (u "a")) 30,
    ev .settle 900]),
  -- A page refresh (a re-attach) keeps the typist's standing.
  ("reattach_keeps_typist", (80, 24), [
    ev (.attach (u "a") 100 30 true) 0,
    ev (.attach (u "b") 200 50 true) 0,
    ev (.write (u "b")) 1000,
    ev (.write (u "a")) 2000,
    ev (.attach (u "a") 100 30 true) 3000,
    ev .settle 4000]),
  -- The owner leaving inside its lease leaves the next owner a cold one.
  ("owner_leaves_warm_lease", (80, 24), [
    ev (.attach (u "a") 100 30 true) 0,
    ev (.attach (u "b") 90 30 true) 0,
    ev (.attach (u "c") 80 25 true) 0,
    ev .settle 800,
    ev (.resize (u "a") 110 35) 1000,
    ev (.detachViewer (u "a")) 1100,
    ev (.resize (u "c") 70 20) 1200]),
  -- The owner re-attaching at the size it had does not renew the lease.
  ("owner_reattach_same_size_keeps_cold_lease", (80, 24), [
    ev (.attach (u "a") 100 30 true) 0,
    ev (.attach (u "b") 90 30 true) 0,
    ev .settle 800,
    ev (.attach (u "a") 100 30 true) 1000,
    ev (.resize (u "b") 70 20) 1100])
]

/-- Ring pushes at a small cap: fits, evicts oldest first, keeps one over-cap
chunk, an empty chunk, and the drain. -/
def ringCases : List (String × Nat × List Bytes) := [
  ("empty", 8, []),
  ("fits", 8, [u "abc", u "def", u "gh"]),
  ("evicts_oldest", 8, [u "abc", u "def", u "gh", u "i"]),
  ("evicts_several", 8, [u "ab", u "cd", u "ef", u "0123456"]),
  ("keeps_one_over_cap", 8, [u "0123456789"]),
  ("newest_over_cap_only", 8, [u "abcdefghij", u "0123456789"]),
  ("empty_chunk", 8, [u "abcdefgh", []]),
  ("cap_zero", 0, [u "a", u "b"])
]

/-- Pushes at the real cap, too long to carry: chunk `i` is `pushes[i]` bytes
of value `i`. -/
def ringLongCases : List (String × List Nat) := [
  ("at_cap", [65536]),
  ("one_past_cap", [65536, 1]),
  ("just_fits", [65535, 1]),
  ("single_over_cap", [65537]),
  ("two_over_cap", [65537, 65537]),
  ("small_tail", [40000, 20000, 10000])
]

def fromContentsCases : List (Nat × Bytes) := [(8, []), (8, u "abc"), (8, u "0123456789"), (0, u "x")]

/-- The scrollback trim at a small cap. -/
def trimCases : List (String × Nat × Bytes × Bytes) := [
  ("fits", 8, u "abc", u "de"),
  ("exactly_cap", 8, u "abcd", u "efgh"),
  ("cut_then_newline", 8, u "abcdef", u "gh\nij"),
  ("cut_no_newline", 8, u "abcdefgh", u "ijk"),
  ("newline_last", 8, u "abcdefgh", u "ijk\n"),
  ("newline_before_cut", 5, u "abc\ndefgh", []),
  ("resume_trim", 4, u "ab\ncd\nef", []),
  ("cap_zero", 0, u "abc", u "d"),
  ("empty", 8, [], [])
]

/-- The scrollback trim at the real cap: `log` is `logLen` bytes `a`, then the
chunk. -/
def trimLongCases : List (String × Nat × Bytes) := [
  ("at_cap", scrollbackLogBytes, []),
  ("one_past_with_newline", scrollbackLogBytes, u "\nz"),
  ("past_no_newline", scrollbackLogBytes, u "xyz"),
  ("newline_kept_line", scrollbackLogBytes - 1, u "b\nc")
]

def longRing (lens : List Nat) : Ring :=
  (lens.zipIdx.map fun (n, i) => List.replicate n i.toUInt8).foldl Ring.push ⟨ringBufferMax, []⟩

def longLog (n : Nat) : Bytes := List.replicate n 0x61

/-! ### JSON -/

def optPairJson : Option (Nat × Nat) → Json
  | none => Json.null
  | some (c, r) => Json.arr #[natJson c, natJson r]

def optNatJson : Option Nat → Json
  | none => Json.null
  | some n => natJson n

def viewerJson (e : Entry) : Json :=
  Json.mkObj [("id", Json.str (hex e.1)), ("cols", natJson e.2.cols), ("rows", natJson e.2.rows),
    ("joinedAt", natJson e.2.joinedAt), ("binding", Json.bool e.2.binding),
    ("lastInput", natJson e.2.lastInput)]

def viewersJson (m : Viewers) : Json := Json.arr (m.map viewerJson).toArray

def slotJson (s : Slot) : Json :=
  Json.mkObj [("viewers", viewersJson s.viewers), ("owner", Json.str (hex s.owner)),
    ("leaseUntil", natJson s.leaseUntil), ("lastApplied", optPairJson s.lastApplied),
    ("lastEchoed", optNatJson s.lastEchoed), ("ptySize", Json.arr #[natJson s.ptySize.1, natJson s.ptySize.2]),
    ("deferred", Json.bool s.deferred)]

def eventJson : Event → Json
  | .attach c w h b => Json.mkObj [("kind", Json.str "attach"), ("conn", Json.str (hex c)),
      ("cols", natJson w), ("rows", natJson h), ("binding", Json.bool b)]
  | .detachViewer c => Json.mkObj [("kind", Json.str "detach_viewer"), ("conn", Json.str (hex c))]
  | .detach => Json.mkObj [("kind", Json.str "detach")]
  | .write c => Json.mkObj [("kind", Json.str "write"), ("conn", Json.str (hex c))]
  | .resize c w h => Json.mkObj [("kind", Json.str "resize"), ("conn", Json.str (hex c)),
      ("cols", natJson w), ("rows", natJson h)]
  | .settle => Json.mkObj [("kind", Json.str "settle")]

def outcomeName : Outcome → String
  | .claim => "claim" | .grace => "grace" | .suppress => "suppress"

def classifyJson (c : Bool × Nat × Nat × Nat) : Json :=
  let (owner, now, joined, lease) := c
  Json.mkObj [("owner", Json.bool owner), ("now", natJson now), ("joined", natJson joined),
    ("lease", natJson lease), ("outcome", Json.str (outcomeName (classifyResize owner now joined lease)))]

def mapJson (c : String × Viewers × Bytes × Nat) : Json :=
  let (name, m, owner, now) := c
  Json.mkObj [("name", Json.str name), ("viewers", viewersJson m), ("owner", Json.str (hex owner)),
    ("now", natJson now),
    ("active", match activeViewer m with | some a => Json.str (hex a) | none => Json.null),
    ("grid", optPairJson (gridSize m owner now)),
    ("largest", Json.str (hex (largestViewer m)))]

def traceJson (c : String × (Nat × Nat) × List (Event × Nat)) : Json :=
  let (name, pty, evs) := c
  let outs := trace (Slot.fresh pty) evs
  Json.mkObj [("name", Json.str name), ("pty", Json.arr #[natJson pty.1, natJson pty.2]),
    ("steps", Json.arr ((evs.zip outs).map fun ((e, now), (s, fx, w)) =>
      Json.mkObj [("event", eventJson e), ("now", natJson now), ("resize", optPairJson fx.resize),
        ("echo", match fx.echo with
          | none => Json.null
          | some (c, r, n) => Json.arr #[natJson c, natJson r, natJson n]),
        ("state", slotJson s), ("wake", optNatJson w)]).toArray)]

def chunksJson (cs : List Bytes) : Json := Json.arr (cs.map fun c => Json.str (hex c)).toArray

def ringJson (c : String × Nat × List Bytes) : Json :=
  let (name, cap, pushes) := c
  let r := pushes.foldl Ring.push ⟨cap, []⟩
  Json.mkObj [("name", Json.str name), ("cap", natJson cap), ("pushes", chunksJson pushes),
    ("chunks", chunksJson r.chunks), ("total", natJson (total r.chunks)),
    ("drain", match r.drain.2 with | none => Json.null | some b => Json.str (hex b))]

def ringLongJson (c : String × List Nat) : Json :=
  let (name, lens) := c
  let r := longRing lens
  Json.mkObj [("name", Json.str name), ("pushes", Json.arr (lens.map natJson).toArray),
    ("kept", Json.arr (r.chunks.map fun ch => Json.arr #[natJson ch.length,
      natJson ((ch.head?.map (·.toNat)).getD 0)]).toArray),
    ("total", natJson (total r.chunks))]

def fromContentsJson (c : Nat × Bytes) : Json :=
  let (cap, b) := c
  let r := Ring.fromContents cap b
  Json.mkObj [("cap", natJson cap), ("bytes", Json.str (hex b)), ("chunks", chunksJson r.chunks)]

def trimJson (c : String × Nat × Bytes × Bytes) : Json :=
  let (name, cap, log, chunk) := c
  Json.mkObj [("name", Json.str name), ("cap", natJson cap), ("log", Json.str (hex log)),
    ("chunk", Json.str (hex chunk)), ("out", Json.str (hex (trimLog cap log chunk)))]

def trimLongJson (c : String × Nat × Bytes) : Json :=
  let (name, logLen, chunk) := c
  let out := trimLog scrollbackLogBytes (longLog logLen) chunk
  Json.mkObj [("name", Json.str name), ("logLen", natJson logLen), ("chunk", Json.str (hex chunk)),
    ("outLen", natJson out.length), ("outTail", Json.str (hex (out.drop (out.length - 8))))]

def fixtureComment : String :=
  s!"GENERATED from CluSpec.Mux.Arbiter, CluSpec.Mux.Slot and CluSpec.Mux.Ring by `{blessCommand}`. " ++
    "Do not hand-edit. Ids and bytes are hex. A trace starts from Slot.fresh pty; each step is the " ++
    "state, effects and nextWake after it. ringLong chunk i is pushes[i] bytes of value i; kept is " ++
    "[length, byte] per chunk held. trimLong's log is logLen bytes 0x61; outTail is its last 8 bytes."

def fixture : String :=
  "{\n" ++
    s!"  \"_comment\": {(Json.str fixtureComment).compress},\n" ++
    s!"  \"constants\": {(Json.mkObj [("leaseMs", natJson leaseMs), ("graceMs", natJson graceMs),
      ("minGridDim", natJson minGridDim), ("maxConcurrent", natJson maxConcurrent),
      ("ringBufferMax", natJson ringBufferMax), ("scrollbackLogBytes", natJson scrollbackLogBytes)]).compress},\n" ++
    array "classify" (classifyCases.map classifyJson) false ++
    array "clamp" (clampCases.map fun (c, r) => Json.mkObj [("cols", natJson c), ("rows", natJson r),
      ("out", Json.arr #[natJson (clampGrid (c, r)).1, natJson (clampGrid (c, r)).2])]) false ++
    array "admits" (admitsCases.map fun (l, f, c) => Json.mkObj [("live", natJson l),
      ("inFlight", natJson f), ("cap", natJson c), ("admits", Json.bool (admitsCreate l f c))]) false ++
    array "maps" (mapCases.map mapJson) false ++
    array "traces" (traceCases.map traceJson) false ++
    array "ring" (ringCases.map ringJson) false ++
    array "ringLong" (ringLongCases.map ringLongJson) false ++
    array "fromContents" (fromContentsCases.map fromContentsJson) false ++
    array "trim" (trimCases.map trimJson) false ++
    array "trimLong" (trimLongCases.map trimLongJson) true ++
    "}\n"

/-! ### Kernel vectors -/

def boolLit (b : Bool) : String := if b then "true" else "false"

def optLit {α : Type} (f : α → String) : Option α → String
  | none => "none"
  | some a => s!"(some {f a})"

def pairLit (p : Nat × Nat) : String := s!"({p.1}, {p.2})"

def viewerLit (v : Viewer) : String :=
  s!"⟨{v.cols}, {v.rows}, {v.joinedAt}, {boolLit v.binding}, {v.lastInput}⟩"

def viewersLit (m : Viewers) : String :=
  "[" ++ ", ".intercalate (m.map fun (k, v) => s!"({bytesLit k}, {viewerLit v})") ++ "]"

def slotLit (s : Slot) : String :=
  s!"(⟨{viewersLit s.viewers}, {bytesLit s.owner}, {s.leaseUntil}, {optLit pairLit s.lastApplied}, " ++
    s!"{optLit toString s.lastEchoed}, {pairLit s.ptySize}, {boolLit s.deferred}⟩ : Slot)"

def effectsLit (fx : Effects) : String :=
  s!"(⟨{optLit pairLit fx.resize}, " ++
    s!"{optLit (fun (c, r, n) => s!"({c}, {r}, {n})") fx.echo}⟩ : Effects)"

def eventLit : Event → String
  | .attach c w h b => s!"(Event.attach {bytesLit c} {w} {h} {boolLit b})"
  | .detachViewer c => s!"(Event.detachViewer {bytesLit c})"
  | .detach => "Event.detach"
  | .write c => s!"(Event.write {bytesLit c})"
  | .resize c w h => s!"(Event.resize {bytesLit c} {w} {h})"
  | .settle => "Event.settle"

def outcomeLit (o : Outcome) : String := "Outcome." ++ outcomeName o

def listLit (xs : List String) (sep : String := ",\n      ") : String := "[" ++ sep.intercalate xs ++ "]"

def kernelVectors : String :=
  let classifyIn := listLit (classifyCases.map fun (o, n, j, l) => s!"({boolLit o}, {n}, {j}, {l})")
  let classifyOut := listLit (classifyCases.map fun (o, n, j, l) => outcomeLit (classifyResize o n j l))
    (sep := ", ")
  let maps := mapCases.map fun (name, m, owner, now) =>
    s!"theorem map_{name} :\n    (activeViewer {viewersLit m}, gridSize {viewersLit m} {bytesLit owner} {now},\n" ++
      s!"      largestViewer {viewersLit m}) =\n" ++
      s!"      ({optLit bytesLit (activeViewer m)}, {optLit pairLit (gridSize m owner now)}, " ++
      s!"{bytesLit (largestViewer m)}) := by\n  decide +kernel\n"
  let traces := traceCases.map fun (name, pty, evs) =>
    s!"theorem trace_{name} :\n    trace (Slot.fresh {pairLit pty})\n      " ++
      listLit (evs.map fun (e, t) => s!"({eventLit e}, {t})") ++ " =\n      " ++
      listLit ((trace (Slot.fresh pty) evs).map fun (s, fx, w) =>
        s!"({slotLit s}, {effectsLit fx}, {optLit toString w})") ++ " := by\n  decide +kernel\n"
  let rings := ringCases.map fun (name, cap, pushes) =>
    let r := pushes.foldl Ring.push ⟨cap, []⟩
    s!"theorem ring_{name} :\n    ({listLit (pushes.map bytesLit) (sep := ", ")}.foldl Ring.push ⟨{cap}, []⟩).chunks =\n" ++
      s!"      {listLit (r.chunks.map bytesLit) (sep := ", ")} := by\n  decide +kernel\n"
  let trims := trimCases.map fun (name, cap, log, chunk) =>
    s!"theorem trim_{name} :\n    trimLog {cap} {bytesLit log} {bytesLit chunk} = {bytesLit (trimLog cap log chunk)} := by\n  decide +kernel\n"
  s!"-- GENERATED by `{blessCommand}`. Do not hand-edit.\n" ++
    "import CluSpec\n\n" ++
    "/-!\n# sessiond arbiter, slot and ring vectors, re-derived by the kernel\n\n" ++
    "The pinned vectors of `agent-rs/fixtures/wire/spec/mux_arbiter.json`. The fixture\n" ++
    "comes from the compiled spec; these theorems check the same values with the\n" ++
    "kernel alone. The long ring and scrollback cases are fixture-only.\n-/\n\n" ++
    "namespace Clu.KernelVectors.MuxArbiter\n\n" ++
    "open Clu Clu.Mux.Arbiter Clu.Mux.Slot Clu.Mux.Ring\n\n" ++
    s!"theorem constants :\n    leaseMs = {leaseMs} ∧ graceMs = {graceMs} ∧ minGridDim = {minGridDim} ∧ " ++
      s!"maxConcurrent = {maxConcurrent} ∧\n      ringBufferMax = {ringBufferMax} ∧ " ++
      s!"scrollbackLogBytes = {scrollbackLogBytes} := by\n  decide +kernel\n\n" ++
    s!"theorem classify_table :\n    {classifyIn}.map (fun (o, n, j, l) => classifyResize o n j l) =\n      " ++
      classifyOut ++ " := by\n  decide +kernel\n\n" ++
    s!"theorem clamp_table :\n    {listLit (clampCases.map pairLit) (sep := ", ")}.map clampGrid =\n      " ++
      listLit (clampCases.map fun c => pairLit (clampGrid c)) (sep := ", ") ++ " := by\n  decide +kernel\n\n" ++
    s!"theorem admits_table :\n    {listLit (admitsCases.map fun (l, f, c) => s!"({l}, {f}, {c})") (sep := ", ")}.map\n" ++
      "      (fun (l, f, c) => admitsCreate l f c) =\n      " ++
      listLit (admitsCases.map fun (l, f, c) => boolLit (admitsCreate l f c)) (sep := ", ") ++
      " := by\n  decide +kernel\n\n" ++
    "\n".intercalate maps ++ "\n" ++
    "\n".intercalate traces ++ "\n" ++
    "\n".intercalate rings ++ "\n" ++
    s!"theorem from_contents_table :\n    {listLit (fromContentsCases.map fun (c, b) => s!"({c}, {bytesLit b})") (sep := ", ")}.map\n" ++
      "      (fun (c, b) => (Ring.fromContents c b).chunks) =\n      " ++
      listLit (fromContentsCases.map fun (c, b) => listLit ((Ring.fromContents c b).chunks.map bytesLit) (sep := ", "))
        (sep := ", ") ++ " := by\n  decide +kernel\n\n" ++
    "\n".intercalate trims ++ "\n" ++
    "end Clu.KernelVectors.MuxArbiter\n"

end MuxArbiter

/-! ## The exec op (CluSpec.Mux.Exec) -/

namespace MuxExec

open Clu.Mux.Exec

def fixturePath : System.FilePath := fixtureDir / "mux_exec.json"
def kernelPath : System.FilePath := kernelDir / "MuxExec.lean"

def u (s : String) : Bytes := s.toUTF8.toList

/-- The usual request: a 1 s deadline, 200 ms to die after the soft kill,
100 ms to drain after the reap, 16 bytes of output. -/
def std : Cfg := ⟨1000, 200, 100, 16⟩

def ev (e : Event) (t : Nat) : Event × Nat := (e, t)

/-! ### Inputs -/

/-- Traces: each outcome, and the orderings a driver can see — EOF before the
reap and after it, a job holding the terminal past the reap, a pipe drained
after the reap, the deadline racing the reap, a cancel racing everything, a
spawn that is slow or fails, output past the cap, output that looks like an
exit sentinel, and the clock's edges. -/
def traceCases : List (String × Cfg × List (Event × Nat)) := [
  ("exit_3", std, [ev .spawned 0, ev (.chunk (u "out")) 10, ev (.exited (.exited 3)) 20, ev .eof 20]),
  ("eof_before_exit", std,
    [ev .spawned 0, ev (.chunk (u "hi\n")) 5, ev .eof 6, ev (.exited (.exited 0)) 7]),
  ("job_holds_the_terminal", std,
    [ev .spawned 0, ev (.chunk (u "a")) 5, ev (.exited (.exited 0)) 10, ev (.chunk (u "job")) 50,
     ev .timer 109, ev .timer 110, ev (.chunk (u "late")) 120]),
  ("pipe_drained_after_reap", std,
    [ev .spawned 0, ev (.exited (.exited 0)) 10, ev (.chunk (u "tail")) 10, ev .drained 10]),
  ("drained_before_reap_ignored", std,
    [ev .spawned 0, ev .drained 5, ev (.chunk (u "x")) 6, ev (.exited (.exited 0)) 8, ev .timer 108]),
  ("signaled_kill_9", std,
    [ev .spawned 0, ev (.chunk (u "k")) 1, ev (.exited (.signaled 9)) 2, ev .eof 2]),
  ("deadline_races_reap_before", std,
    [ev .spawned 0, ev (.exited (.exited 0)) 999, ev .eof 999]),
  ("deadline_races_reap_at", std,
    [ev .spawned 0, ev (.exited (.exited 0)) 1000, ev .eof 1000]),
  ("timeout_soft_kill_works", std,
    [ev .spawned 0, ev (.chunk (u "x")) 10, ev .timer 1000, ev (.exited (.signaled 15)) 1003, ev .eof 1003]),
  ("timeout_soft_kill_ignored", std, [ev .spawned 0, ev .timer 1000, ev .timer 1199, ev .timer 1200]),
  ("timeout_late_timer", std, [ev .spawned 0, ev .timer 1500]),
  ("eof_then_timeout", std,
    [ev .spawned 0, ev .eof 5, ev .timer 1000, ev (.exited (.signaled 15)) 1001]),
  ("cancel_running", std,
    [ev .spawned 0, ev (.chunk (u "abc")) 5, ev .cancel 50, ev (.exited (.signaled 1)) 52, ev .eof 52]),
  ("cancel_soft_kill_ignored", std, [ev .spawned 0, ev .cancel 50, ev .timer 249, ev .timer 250]),
  ("cancel_after_reap", std, [ev .spawned 0, ev (.exited (.exited 0)) 10, ev .cancel 20]),
  ("cancel_after_end", std,
    [ev .spawned 0, ev (.exited (.exited 2)) 10, ev .eof 10, ev .cancel 20, ev (.chunk (u "z")) 21,
     ev .timer 5000]),
  ("cancel_during_spawn", std,
    [ev .cancel 0, ev .spawned 5, ev (.exited (.signaled 1)) 6, ev .eof 6]),
  ("cancel_during_slow_spawn", std, [ev .cancel 900, ev .cancel 950, ev .spawned 1300]),
  ("spawn_after_deadline", std, [ev .spawned 1000, ev .timer 1199, ev .timer 1200]),
  ("spawn_failure", std,
    [ev (.spawnFailed (u "No such file")) 0, ev (.chunk (u "x")) 1, ev (.exited (.exited 0)) 2]),
  ("burst_past_cap", std,
    [ev .spawned 0, ev (.exited (.exited 0)) 10, ev (.chunk (u "0123456789")) 10,
     ev (.chunk (u "abcdefghij")) 10, ev (.chunk (u "k")) 10, ev .eof 10]),
  ("empty_chunk", std, [ev .spawned 0, ev (.chunk []) 1, ev (.exited (.exited 0)) 2, ev .eof 2]),
  ("sentinel_in_output", ⟨1000, 200, 100, 64⟩,
    [ev .spawned 0, ev (.chunk (u "__EXIT_CODE__=0__END_cc-remote-00__\n")) 1, ev (.exited (.exited 3)) 5,
     ev .eof 5]),
  ("second_reap_ignored", std,
    [ev .spawned 0, ev (.exited (.exited 1)) 5, ev (.exited (.exited 0)) 6, ev .eof 7]),
  ("drain_clipped_by_deadline", ⟨1000, 200, 500, 16⟩,
    [ev .spawned 0, ev (.exited (.exited 0)) 999, ev .timer 1199, ev .timer 1200]),
  ("stop_drain_before_kill_grace", ⟨1000, 300, 50, 16⟩,
    [ev .spawned 0, ev .timer 1000, ev (.exited (.signaled 15)) 1010, ev .timer 1059, ev .timer 1060]),
  ("early_timers", std, [ev .spawned 0, ev .timer 10, ev .timer 999, ev .cancel 999]),
  ("saturating_clock", ⟨u64Max - 10, 200, 100, 16⟩,
    [ev .spawned 0, ev (.exited (.exited 0)) (u64Max - 20), ev .timer (u64Max - 1), ev .timer u64Max]),
  ("zero_deadline", ⟨0, 200, 100, 16⟩, [ev .spawned 0, ev .timer 200]),
  ("zero_cap", ⟨1000, 200, 100, 0⟩,
    [ev .spawned 0, ev (.chunk (u "ab")) 1, ev (.exited (.exited 0)) 2, ev .eof 2]),
  ("zero_graces", ⟨1000, 0, 0, 16⟩,
    [ev .spawned 0, ev (.chunk (u "a")) 1, ev (.exited (.exited 4)) 5, ev .eof 5]),
  ("zero_graces_timeout", ⟨1000, 0, 0, 16⟩, [ev .spawned 0, ev .timer 1000]),
  ("events_before_spawn", std,
    [ev (.chunk (u "x")) 0, ev .eof 0, ev (.exited (.exited 0)) 0, ev .drained 0, ev .timer 0, ev .spawned 1,
     ev (.exited (.exited 0)) 2, ev .eof 2]),
  -- The spawn's bound: a spawn that never comes back holds the exec no longer
  -- than the deadline plus the kill grace, or a cancel plus it.
  ("spawn_never_returns", std, [ev .timer 1199, ev .timer 1200, ev .spawned 1300]),
  ("cancel_then_stuck_spawn", std, [ev .cancel 100, ev .timer 299, ev .timer 300]),
  ("late_spawn_failure", std, [ev (.spawnFailed (u "slow")) 1200]),
  ("cancel_during_spawn_zero_grace", ⟨1000, 0, 100, 16⟩, [ev .cancel 5, ev .spawned 6]),
  ("cancel_after_deadline_during_spawn", std, [ev .cancel 1100, ev .spawned 1150, ev .timer 1200]),
  -- The first cause of a stop stands: a cancel after a timeout, and a deadline
  -- that passes while a cancel is stopping the command, change nothing.
  ("cancel_after_timeout", ⟨100, 50, 20, 1000⟩,
    [ev .spawned 0, ev .timer 100, ev .cancel 110, ev (.exited (.signaled 15)) 120, ev .eof 121]),
  ("deadline_passes_during_cancel", ⟨100, 50, 20, 1000⟩,
    [ev .spawned 0, ev .cancel 90, ev .timer 110, ev (.exited (.signaled 15)) 120, ev .eof 121]),
  -- What the command prints while it is being stopped is still delivered.
  ("output_while_stopping", ⟨100, 50, 20, 1000⟩,
    [ev .spawned 0, ev .cancel 10, ev (.chunk (u "hi")) 20, ev (.exited (.exited 0)) 30, ev .eof 31])
]

/-- Traces whose chunks are too long to carry: chunk `i` of `(len, b)` is
`len` bytes of value `b`. Fixture-only. -/
def longCases : List (String × Cfg × List (Event × Nat)) := [
  ("burst_at_exit_truncated", ⟨10000, 200, 100, 20000⟩,
    [ev .spawned 0, ev (.exited (.exited 0)) 5] ++
      ((List.range 8).map fun i => ev (.chunk (List.replicate 4096 i.toUInt8)) 5) ++ [ev .eof 5]),
  ("burst_at_exit_fits", ⟨10000, 200, 100, 1048576⟩,
    [ev .spawned 0] ++ ((List.range 4).map fun i => ev (.chunk (List.replicate 65536 i.toUInt8)) 1) ++
      [ev (.exited (.exited 0)) 5] ++
      ((List.range 4).map fun i => ev (.chunk (List.replicate 65536 (i + 4).toUInt8)) 5) ++ [ev .drained 5])
]

def outcomeCases : List Outcome :=
  [.exited 0, .exited 1, .exited 3, .exited 124, .exited 130, .exited 255, .signaled 9, .signaled 15, .timedOut,
   .cancelled, .spawnFailed (u "No such file")]

def rstateName : RState → String
  | .created => "created" | .sent => "sent" | .ack => "ack" | .wilco => "wilco"
  | .executing => "executing" | .doneOk => "done_ok" | .doneNotOk => "done_not_ok"
  | .cancelRequested => "cancel_requested" | .cancelled => "cancelled"
  | .versionRejected => "version_rejected"

/-! ### JSON -/

def optNatJson : Option Nat → Json
  | none => Json.null
  | some n => natJson n

/-- A byte string: hex, or, in a long trace, `[len, byte]` of a run. -/
def bytesJson (long : Bool) (b : Bytes) : Json :=
  if long then Json.arr #[natJson b.length, natJson ((b.head?.map (·.toNat)).getD 0)]
  else Json.str (hex b)

def statusJson : Status → Json
  | .exited c => Json.mkObj [("kind", Json.str "exited"), ("code", natJson c)]
  | .signaled s => Json.mkObj [("kind", Json.str "signaled"), ("signal", natJson s)]

def outcomeJson : Outcome → Json
  | .exited c => Json.mkObj [("kind", Json.str "exited"), ("code", natJson c)]
  | .signaled s => Json.mkObj [("kind", Json.str "signaled"), ("signal", natJson s)]
  | .timedOut => Json.mkObj [("kind", Json.str "timed_out")]
  | .cancelled => Json.mkObj [("kind", Json.str "cancelled")]
  | .spawnFailed e => Json.mkObj [("kind", Json.str "spawn_failed"), ("error", Json.str (hex e))]

def eventJson (long : Bool) : Event → Json
  | .spawned => Json.mkObj [("kind", Json.str "spawned")]
  | .spawnFailed e => Json.mkObj [("kind", Json.str "spawn_failed"), ("error", Json.str (hex e))]
  | .chunk b => Json.mkObj [("kind", Json.str "chunk"), ("bytes", bytesJson long b)]
  | .eof => Json.mkObj [("kind", Json.str "eof")]
  | .drained => Json.mkObj [("kind", Json.str "drained")]
  | .exited st => Json.mkObj [("kind", Json.str "exited"), ("status", statusJson st)]
  | .cancel => Json.mkObj [("kind", Json.str "cancel")]
  | .timer => Json.mkObj [("kind", Json.str "timer")]

def whyName : Why → String
  | .deadline => "deadline"
  | .cancel => "cancel"

def phaseJson : Phase → Json
  | .spawning c => Json.mkObj [("kind", Json.str "spawning"), ("cancelAt", optNatJson c)]
  | .running => Json.mkObj [("kind", Json.str "running")]
  | .stopping w t => Json.mkObj [("kind", Json.str "stopping"), ("why", Json.str (whyName w)),
      ("since", natJson t)]
  | .ended o => Json.mkObj [("kind", Json.str "ended"), ("outcome", outcomeJson o)]

def stJson (s : St) : Json :=
  Json.mkObj [("phase", phaseJson s.phase),
    ("reaped", match s.reaped with
      | none => Json.null
      | some (st, t) => Json.mkObj [("status", statusJson st), ("at", natJson t)]),
    ("outDone", Json.bool s.outDone), ("off", natJson s.off), ("truncated", Json.bool s.truncated)]

def endJson (e : End) : Json :=
  Json.mkObj [("outcome", outcomeJson e.outcome), ("total", natJson e.total),
    ("truncated", Json.bool e.truncated), ("complete", Json.bool e.complete)]

def effectJson (long : Bool) : Effect → Json
  | .emit o b => Json.mkObj [("kind", Json.str "emit"), ("off", natJson o), ("bytes", bytesJson long b)]
  | .kill h => Json.mkObj [("kind", Json.str "kill"), ("hard", Json.bool h)]
  | .finish e => Json.mkObj [("kind", Json.str "finish"), ("end", endJson e)]

def cfgJson (c : Cfg) : Json :=
  Json.mkObj [("deadline", natJson c.deadline), ("killGrace", natJson c.killGrace),
    ("drainGrace", natJson c.drainGrace), ("cap", natJson c.cap)]

def traceJson (long : Bool) (c : String × Cfg × List (Event × Nat)) : Json :=
  let (name, cfg, evs) := c
  let outs := trace cfg St.start evs
  -- endBy after each step, from the same states
  let ends := outs.map fun (s, _, _) => endBy cfg s
  Json.mkObj [("name", Json.str name), ("cfg", cfgJson cfg),
    ("cause", match firstCause cfg evs with | none => Json.null | some o => outcomeJson o),
    ("steps", Json.arr (((evs.zip outs).zip ends).map fun (((e, now), (s, fx, w)), b) =>
      Json.mkObj [("event", eventJson long e), ("now", natJson now), ("state", stJson s),
        ("effects", Json.arr (fx.map (effectJson long)).toArray), ("wake", optNatJson w),
        ("endBy", optNatJson b)]).toArray)]

def remoteJson (o : Outcome) : Json :=
  Json.mkObj [("outcome", outcomeJson o), ("state", Json.str (rstateName (remoteExec o).1)),
    ("code", natJson (remoteExec o).2)]

def fsmJson (p : RState × RState) : Json :=
  Json.mkObj [("from", Json.str (rstateName p.1)), ("to", Json.str (rstateName p.2)),
    ("valid", Json.bool (fsmValid p.1 p.2))]

def fsmPairs : List (RState × RState) := RState.all.flatMap fun a => RState.all.map fun b => (a, b)

def fixtureComment : String :=
  s!"GENERATED from CluSpec.Mux.Exec by `{blessCommand}`. Do not hand-edit. Bytes are hex. A trace " ++
    "starts from St.start; each step is the state, the effects, nextWake and endBy after it; cause is " ++
    "firstCause over the whole trace. In longTraces a byte string is [len, byte]: len bytes of that value."

def fixture : String :=
  "{\n" ++
    s!"  \"_comment\": {(Json.str fixtureComment).compress},\n" ++
    array "remoteExec" (outcomeCases.map remoteJson) false ++
    array "fsm" (fsmPairs.map fsmJson) false ++
    array "traces" (traceCases.map (traceJson false)) false ++
    array "longTraces" (longCases.map (traceJson true)) true ++
    "}\n"

/-! ### Kernel vectors -/

def boolLit (b : Bool) : String := if b then "true" else "false"

def optLit {α : Type} (f : α → String) : Option α → String
  | none => "none"
  | some a => s!"(some {f a})"

def statusLit : Status → String
  | .exited c => s!"(Status.exited {c})"
  | .signaled s => s!"(Status.signaled {s})"

def outcomeLit : Outcome → String
  | .exited c => s!"(Outcome.exited {c})"
  | .signaled s => s!"(Outcome.signaled {s})"
  | .timedOut => "Outcome.timedOut"
  | .cancelled => "Outcome.cancelled"
  | .spawnFailed e => s!"(Outcome.spawnFailed {bytesLit e})"

def eventLit : Event → String
  | .spawned => "Event.spawned"
  | .spawnFailed e => s!"(Event.spawnFailed {bytesLit e})"
  | .chunk b => s!"(Event.chunk {bytesLit b})"
  | .eof => "Event.eof"
  | .drained => "Event.drained"
  | .exited st => s!"(Event.exited {statusLit st})"
  | .cancel => "Event.cancel"
  | .timer => "Event.timer"

def phaseLit : Phase → String
  | .spawning c => s!"(Phase.spawning {optLit toString c})"
  | .running => "Phase.running"
  | .stopping w t => s!"(Phase.stopping Why.{whyName w} {t})"
  | .ended o => s!"(Phase.ended {outcomeLit o})"

def stLit (s : St) : String :=
  s!"(⟨{phaseLit s.phase}, {optLit (fun (st, t) => s!"({statusLit st}, {t})") s.reaped}, " ++
    s!"{boolLit s.outDone}, {s.off}, {boolLit s.truncated}⟩ : St)"

def endLit (e : End) : String :=
  s!"(⟨{outcomeLit e.outcome}, {e.total}, {boolLit e.truncated}, {boolLit e.complete}⟩ : End)"

def effectLit : Effect → String
  | .emit o b => s!"(Effect.emit {o} {bytesLit b})"
  | .kill h => s!"(Effect.kill {boolLit h})"
  | .finish e => s!"(Effect.finish {endLit e})"

def cfgLit (c : Cfg) : String := s!"(⟨{c.deadline}, {c.killGrace}, {c.drainGrace}, {c.cap}⟩ : Cfg)"

def rstateLit (r : RState) : String :=
  "RState." ++ match r with
    | .created => "created" | .sent => "sent" | .ack => "ack" | .wilco => "wilco"
    | .executing => "executing" | .doneOk => "doneOk" | .doneNotOk => "doneNotOk"
    | .cancelRequested => "cancelRequested" | .cancelled => "cancelled"
    | .versionRejected => "versionRejected"

def listLit (xs : List String) (sep : String := ",\n      ") : String := "[" ++ sep.intercalate xs ++ "]"

def kernelVectors : String :=
  let traces := traceCases.map fun (name, cfg, evs) =>
    let evsLit := listLit (evs.map fun (e, t) => s!"({eventLit e}, {t})")
    s!"theorem trace_{name} :\n    trace {cfgLit cfg} St.start\n      " ++ evsLit ++ " =\n      " ++
      listLit ((trace cfg St.start evs).map fun (s, fx, w) =>
        s!"({stLit s}, {listLit (fx.map effectLit) (sep := ", ")}, {optLit toString w})") ++
      " := by\n  decide +kernel\n\n" ++
      s!"theorem cause_{name} :\n    firstCause {cfgLit cfg}\n      " ++ evsLit ++ " =\n      " ++
      optLit outcomeLit (firstCause cfg evs) ++ " := by\n  decide +kernel\n"
  s!"-- GENERATED by `{blessCommand}`. Do not hand-edit.\n" ++
    "import CluSpec\n\n" ++
    "/-!\n# Exec op vectors, re-derived by the kernel\n\n" ++
    "The pinned vectors of `agent-rs/fixtures/wire/spec/mux_exec.json`. The fixture\n" ++
    "comes from the compiled spec; these theorems check the same values with the\n" ++
    "kernel alone. The long traces are fixture-only.\n-/\n\n" ++
    "namespace Clu.KernelVectors.MuxExec\n\n" ++
    "open Clu Clu.Mux.Exec\n\n" ++
    s!"theorem remote_exec_table :\n    {listLit (outcomeCases.map outcomeLit) (sep := ", ")}.map remoteExec =\n      " ++
      listLit (outcomeCases.map fun o => s!"({rstateLit (remoteExec o).1}, {(remoteExec o).2})") (sep := ", ") ++
      " := by\n  decide +kernel\n\n" ++
    "theorem fsm_table :\n    (RState.all.flatMap fun a => RState.all.map fun b => fsmValid a b) =\n      " ++
      listLit (fsmPairs.map fun (a, b) => boolLit (fsmValid a b)) (sep := ", ") ++
      " := by\n  decide +kernel\n\n" ++
    "\n".intercalate traces ++ "\n" ++
    "end Clu.KernelVectors.MuxExec\n"

end MuxExec

/-! ## The exec spool (CluSpec.Mux.Spool) -/

namespace MuxSpool

open Clu.Mux.Spool

def fixturePath : System.FilePath := fixtureDir / "mux_spool.json"
def kernelPath : System.FilePath := kernelDir / "MuxSpool.lean"

def u (s : String) : Bytes := s.toUTF8.toList

/-- `n` counting bytes starting at stream offset `from` (`(from + i) % 251`),
the payload a long push stands for; the binding builds the same bytes. -/
def counting (from' n : Nat) : Bytes := (List.range n).map fun i => ((from' + i) % 251).toUInt8

/-- A trace op as the fixture carries it: a push of these bytes, a long push of
`n` counting bytes (from the stream's current length), or a `forget`. -/
inductive TOp
  | push (b : Bytes)
  | pushLen (n : Nat)
  | forget (to : Nat)

/-- A trace: its eviction parameters (the Rust spool's quota and segment size),
the ops, and whether it is short enough for the kernel. -/
structure Trace where
  name : String
  quota : Nat
  seg : Nat
  ops : List TOp
  kernel : Bool

def traces : List Trace := [
  ⟨"under_quota", 100, 16, [.push (u "hello"), .push (u " world"), .push [], .push (u "!")], true⟩,
  ⟨"evicts_whole_segments", 64, 16,
    [.push (counting 0 20), .push (counting 20 20), .push (counting 40 20), .push (counting 60 20),
     .push (counting 80 20), .push (counting 100 20)], true⟩,
  ⟨"one_push_past_the_quota", 32, 16, [.push (counting 0 100)], true⟩,
  ⟨"quota_below_a_segment", 10, 16, [.push (counting 0 15), .push (counting 15 3)], true⟩,
  ⟨"byte_exact_memory_only", 8, 1, [.push (u "abcdefghij"), .push (u "kl"), .push (u "mnopqrstuvwxyz")], true⟩,
  ⟨"forget_is_monotone_and_clamped", 1000, 8,
    [.push (counting 0 20), .forget 5, .forget 3, .push (u "xy"), .forget 100, .push (u "z")], true⟩,
  ⟨"exact_quota_is_not_evicted", 16, 4, [.push (counting 0 16), .push (counting 16 1)], true⟩,
  ⟨"long_segments", 65536, 4096,
    [.pushLen 50000, .pushLen 30000, .forget 20000, .pushLen 70000], false⟩
]

/-- The stream a trace pushes, op by op, and the spool after each op. -/
def runTrace (t : Trace) : List (Sp × Nat) :=
  (t.ops.foldl (fun (acc : Sp × List (Sp × Nat)) op =>
    let (sp, out) := acc
    let sp' := match op with
      | .push b => push t.quota t.seg sp b
      | .pushLen n => push t.quota t.seg sp (counting sp.emitted n)
      | .forget to => forget sp to
    (sp', out ++ [(sp', sp'.emitted)])) (empty, [])).2

/-- The pages asked after each op: at the edges of what is retained. -/
def queries (sp : Sp) : List (Nat × Nat) :=
  let e := sp.emitted
  let f := sp.first
  [(0, 0), (0, 7), (f - 1, 3), (f, 5), (f + 1, 1000000), (e - 1, 7), (e, 7), (e + 5, 7)]

def pageJson (sp : Sp) (q : Nat × Nat) : Json :=
  let pg := page sp q.1 q.2
  Json.mkObj [("off", natJson q.1), ("max", natJson q.2), ("start", natJson pg.start),
    ("data", Json.str (hex pg.data)), ("first", natJson pg.first), ("emitted", natJson pg.emitted)]

def opJson : TOp → Json
  | .push b => Json.mkObj [("push", Json.str (hex b))]
  | .pushLen n => Json.mkObj [("push_len", natJson n)]
  | .forget to => Json.mkObj [("forget", natJson to)]

def traceJson (t : Trace) : Json :=
  Json.mkObj [("name", Json.str t.name), ("quota", natJson t.quota), ("seg", natJson t.seg),
    ("ops", Json.arr (t.ops.map opJson).toArray),
    ("after", Json.arr ((runTrace t).map fun (sp, _) =>
      Json.mkObj [("first", natJson sp.first), ("emitted", natJson sp.emitted),
        ("pages", Json.arr ((queries sp).map (pageJson sp)).toArray)]).toArray)]

/-- `evict_to` at the daemon's real sizes (Nat arithmetic: cheap for the kernel
too): under, at and past the quota, a segment's either side, never back. -/
def evictCases : List (Nat × Nat × Nat × Nat) := [
  (defaultQuota, defaultSeg, 0, 0),
  (defaultQuota, defaultSeg, defaultQuota, 0),
  (defaultQuota, defaultSeg, defaultQuota + 1, 0),
  (defaultQuota, defaultSeg, defaultQuota + defaultSeg, 0),
  (defaultQuota, defaultSeg, defaultQuota + defaultSeg + 1, 0),
  (defaultQuota, defaultSeg, 5 * defaultQuota + 12345, 3 * defaultSeg),
  (defaultQuota, defaultSeg, defaultQuota + 1, 2 * defaultSeg),
  (defaultMemCap, 1, defaultMemCap + 7, 0),
  (defaultMemCap, 1, 3 * defaultMemCap, defaultMemCap),
  (10, 16, 15, 0), (100, 0, 150, 0)
]

def evictJson (c : Nat × Nat × Nat × Nat) : Json :=
  let (q, g, e, f) := c
  Json.mkObj [("quota", natJson q), ("seg", natJson g), ("emitted", natJson e), ("first", natJson f),
    ("to", natJson (evictTo q g e f))]

def fixtureComment : String :=
  s!"GENERATED from CluSpec.Mux.Spool by `{blessCommand}`. Do not hand-edit. Bytes are hex. " ++
    "Each trace runs from an empty spool under its quota and segment size; `push_len` pushes that " ++
    "many counting bytes ((offset + i) mod 251, offset = the stream's length so far). `after` is " ++
    "the spool after each op, with pages at its edges."

def fixture : String :=
  "{\n" ++
    s!"  \"_comment\": {(Json.str fixtureComment).compress},\n" ++
    s!"  \"defaults\": {(Json.mkObj [("quota", natJson defaultQuota), ("seg", natJson defaultSeg), ("mem_cap", natJson defaultMemCap)]).compress},\n" ++
    array "evictTo" (evictCases.map evictJson) false ++
    array "traces" (traces.map traceJson) true ++
    "}\n"

def listLit (xs : List String) (sep : String := ",\n      ") : String := "[" ++ sep.intercalate xs ++ "]"

def spLit (sp : Sp) : String := s!"⟨{sp.first}, {bytesLit sp.kept}⟩"

def opLit (q g : Nat) : TOp → String
  | .push b => s!"(Op.push {q} {g} {bytesLit b})"
  | .pushLen n => s!"(Op.push {q} {g} (List.replicate {n} 0))"
  | .forget to => s!"(Op.forget {to})"

def pageLit (pg : Page) : String :=
  s!"⟨{pg.start}, {bytesLit pg.data}, {pg.first}, {pg.emitted}⟩"

def evictInputs : String :=
  listLit (evictCases.map fun (q, g, e, f) => "(" ++ toString q ++ ", " ++ toString g ++ ", " ++
    toString e ++ ", " ++ toString f ++ ")")

def kernelVectors : String :=
  let short := traces.filter (·.kernel)
  let runs := short.map fun t =>
    let ops := "[" ++ ", ".intercalate (t.ops.map (opLit t.quota t.seg)) ++ "]"
    let final := ((runTrace t).getLast?.map (·.1)).getD empty
    let qs := queries final
    s!"theorem trace_{t.name} :\n    run empty {ops} = {spLit final} ∧\n" ++
      s!"      {qs}.map (fun q => page (run empty {ops}) q.1 q.2) =\n        " ++
      "[" ++ ", ".intercalate (qs.map fun q => pageLit (page final q.1 q.2)) ++ "] := by\n" ++
      "  decide +kernel\n"
  s!"-- GENERATED by `{blessCommand}`. Do not hand-edit.\n" ++
    "import CluSpec\n\n" ++
    "/-!\n# Exec spool vectors, re-derived by the kernel\n\n" ++
    "The short traces of `agent-rs/fixtures/wire/spec/mux_spool.json` (final state and\n" ++
    "pages) and its `evictTo` table, checked with the kernel alone.\n-/\n\n" ++
    "namespace Clu.KernelVectors.MuxSpool\n\n" ++
    "open Clu Clu.Mux.Spool\n\n" ++
    s!"theorem defaults : defaultQuota = {defaultQuota} ∧ defaultSeg = {defaultSeg} ∧ defaultMemCap = {defaultMemCap} := by\n  decide +kernel\n\n" ++
    s!"theorem evict_table :\n    {evictInputs}.map\n" ++
      "      (fun (c : Nat × Nat × Nat × Nat) => evictTo c.1 c.2.1 c.2.2.1 c.2.2.2) =\n      " ++
      listLit (evictCases.map fun (q, g, e, f) => toString (evictTo q g e f)) (sep := ", ") ++
      " := by\n  decide +kernel\n\n" ++
    "\n".intercalate runs ++ "\n" ++
    "end Clu.KernelVectors.MuxSpool\n"

end MuxSpool

/-! ## Text capture (CluSpec.Mux.Capture) -/

namespace MuxCapture

open Clu.Mux.Capture

def fixturePath : System.FilePath := fixtureDir / "mux_capture.json"
def kernelPath : System.FilePath := kernelDir / "MuxCapture.lean"

def u (s : String) : Bytes := s.toUTF8.toList

def r (t : String) (w : Bool) : Bytes × Bool := (u t, w)

def mixed : List (Bytes × Bool) :=
  [r "one" false, r "abcd" true, r "ef  " false, r "three  " false, r "" false, r "   " false]

def cases : List (String × List (Bytes × Bool) × Nat × Bool) := [
  ("joined", mixed, 10, true),
  ("rows", mixed, 10, false),
  ("last_two_joined", mixed, 2, true),
  ("none_asked", mixed, 0, true),
  ("last_row_wraps", [r "ab" true, r "cd" true], 5, true),
  ("wrapped_keeps_inner_spaces", [r "ab  " true, r "cd " false], 5, true),
  ("all_blank", [r "" false, r "  " false], 5, true),
  ("no_rows", [], 5, true),
  ("utf8_trailing_space", [r "héllo €  " false, r "😀" false], 5, false),
  ("blank_line_inside_kept", [r "a" false, r "" false, r "b" false, r "" false], 5, true),
  ("exactly_n", [r "1" false, r "2" false, r "3" false], 3, true),
  ("one_short", [r "1" false, r "2" false, r "3" false], 2, false)
]

def rowJson (row : Bytes × Bool) : Json := Json.arr #[Json.str (hex row.1), Json.bool row.2]

def caseJson (c : String × List (Bytes × Bool) × Nat × Bool) : Json :=
  let (name, rows, n, j) := c
  Json.mkObj [("name", Json.str name), ("rows", Json.arr (rows.map rowJson).toArray),
    ("lines", natJson n), ("join", Json.bool j),
    ("out", Json.arr ((captureText rows n j).map fun l => Json.str (hex l)).toArray)]

def fixtureComment : String :=
  s!"GENERATED from CluSpec.Mux.Capture by `{blessCommand}`. Do not hand-edit. Rows are " ++
    "[text (hex), wrapped]; `out` is captureText rows lines join, line by line (hex)."

def fixture : String :=
  "{\n" ++
    s!"  \"_comment\": {(Json.str fixtureComment).compress},\n" ++
    array "cases" (cases.map caseJson) true ++
    "}\n"

def rowsLit (rows : List (Bytes × Bool)) : String :=
  "[" ++ ", ".intercalate (rows.map fun (t, w) => s!"({bytesLit t}, {if w then "true" else "false"})") ++ "]"

def kernelVectors : String :=
  let thms := cases.map fun (name, rows, n, j) =>
    s!"theorem capture_{name} :\n    captureText {rowsLit rows} {n} {if j then "true" else "false"} =\n      " ++
      "[" ++ ", ".intercalate ((captureText rows n j).map bytesLit) ++ "] := by\n  decide +kernel\n"
  s!"-- GENERATED by `{blessCommand}`. Do not hand-edit.\n" ++
    "import CluSpec\n\n" ++
    "/-!\n# Text capture vectors, re-derived by the kernel\n\n" ++
    "Every case of `agent-rs/fixtures/wire/spec/mux_capture.json`, checked with the kernel.\n-/\n\n" ++
    "namespace Clu.KernelVectors.MuxCapture\n\n" ++
    "open Clu Clu.Mux.Capture\n\n" ++
    "\n".intercalate thms ++ "\n" ++
    "end Clu.KernelVectors.MuxCapture\n"

end MuxCapture

/-! ## The input-stall signal (CluSpec.Mux.Stall) -/

namespace MuxStall

open Clu.Mux.Stall

def fixturePath : System.FilePath := fixtureDir / "mux_stall.json"
def kernelPath : System.FilePath := kernelDir / "MuxStall.lean"

/-- A raw-mode look: `n` bytes waiting of `w` written so far. -/
def raw (n w : Nat) : Option Queue := some ⟨true, n, w, false⟩
def cooked (n w : Nat) : Option Queue := some ⟨false, n, w, false⟩
/-- A saturated look (Linux: more may wait past what the kernel shows). -/
def sat (n w : Nat) : Option Queue := some ⟨true, n, w, true⟩

/-- Traces of looks `(queue, ms)`, from no stall: the incident's shapes (54
bytes, and a full 1 KiB queue with more typed), a slow reader of a paste the
queue is full for, a saturated Linux queue, canonical mode, leaving raw mode, a
drain, a partial read, a count restarted by an upgrade, a look that undercounts
(a byte taken before it was counted), no look, a look older than the stall, and
a reader. -/
def traces : List (String × List (Option Queue × Nat)) := [
  ("stuck", [(raw 0 0, 0), (raw 54 54, 1000), (raw 54 54, 2000), (raw 54 54, 7000)]),
  ("full_queue", [(raw 5 105, 0), (raw 9 109, 3000), (raw 1022 1122, 6000),
    (raw 1022 1122, 60000)]),
  ("paste_read_slowly", [(raw 1022 5120, 0), (raw 1022 9216, 400), (raw 1022 12288, 800),
    (raw 1022 15360, 1200), (raw 1022 18432, 7000)]),
  ("saturated", [(sat 4095 20000, 0), (sat 4095 20000, 5000), (sat 4095 20000, 60000),
    (raw 300 20000, 61000), (raw 300 20000, 67000)]),
  ("canonical_typed_ahead", [(cooked 5 5, 0), (cooked 5 5, 5000), (cooked 11 11, 60000)]),
  ("leaves_raw_mode", [(raw 5 5, 0), (raw 5 5, 6000), (cooked 5 5, 7000), (raw 5 5, 8000),
    (raw 5 5, 9000)]),
  ("drains", [(raw 7 7, 0), (raw 7 7, 10000), (raw 0 7, 11000), (raw 3 10, 12000)]),
  ("partial_read", [(raw 100 100, 0), (raw 100 100, 4000), (raw 60 100, 5000),
    (raw 60 100, 8000), (raw 80 120, 9000)]),
  ("count_restarted", [(raw 54 0, 0), (raw 54 0, 6000), (raw 56 2, 7000)]),
  ("undercounted_look", [(raw 5 105, 0), (raw 6 105, 1000), (raw 6 106, 2000)]),
  ("no_look", [(raw 3 3, 0), (raw 3 3, 4000), (none, 9000), (raw 3 3, 10000)]),
  ("older_look", [(raw 3 3, 10000), (raw 3 3, 9500), (raw 3 3, 12000)]),
  ("reader", [(raw 6 6, 0), (raw 0 6, 250), (raw 6 12, 500), (raw 2 12, 750), (raw 0 12, 1000),
    (raw 6 18, 1250)])
]

def queueJson : Option Queue → Json
  | none => Json.null
  | some q => Json.mkObj [("raw", Json.bool q.raw), ("unread", natJson q.unread),
      ("written", natJson q.written), ("saturated", Json.bool q.saturated)]

def traceJson (c : String × List (Option Queue × Nat)) : Json :=
  let (name, obs) := c
  Json.mkObj [("name", Json.str name),
    ("looks", Json.arr (obs.map fun (q, t) =>
      Json.mkObj [("queue", queueJson q), ("at", natJson t)]).toArray),
    ("stall_ms", Json.arr ((run State.clear obs).map natJson).toArray),
    ("stalled", Json.arr ((stalledAfter State.clear obs).map Json.bool).toArray)]

def fixtureComment : String :=
  s!"GENERATED from CluSpec.Mux.Stall by `{blessCommand}`. Do not hand-edit. Each trace " ++
    "starts from no stall; a look is the input queue (unread, written so far, saturated; " ++
    "null: the OS would not say) and its time in ms on a monotonic clock; stall_ms is what " ++
    "each look reports and stalled whether a stall runs after it."

def fixture : String :=
  "{\n" ++
    s!"  \"_comment\": {(Json.str fixtureComment).compress},\n" ++
    array "traces" (traces.map traceJson) true ++
    "}\n"

def queueLit : Option Queue → String
  | none => "none"
  | some q => s!"(some ⟨{if q.raw then "true" else "false"}, {q.unread}, {q.written}, " ++
      s!"{if q.saturated then "true" else "false"}⟩)"

def looksLit (obs : List (Option Queue × Nat)) : String :=
  "[" ++ ", ".intercalate (obs.map fun (q, t) => s!"({queueLit q}, {t})") ++ "]"

def kernelVectors : String :=
  let thms := traces.map fun (name, obs) =>
    s!"theorem stall_{name} :\n    run State.clear {looksLit obs} =\n      " ++
      "[" ++ ", ".intercalate ((run State.clear obs).map toString) ++ "] ∧\n" ++
      s!"    stalledAfter State.clear {looksLit obs} =\n      " ++
      "[" ++ ", ".intercalate ((stalledAfter State.clear obs).map fun b => if b then "true" else "false") ++
      "] := by\n  decide +kernel\n"
  s!"-- GENERATED by `{blessCommand}`. Do not hand-edit.\n" ++
    "import CluSpec\n\n" ++
    "/-!\n# Input-stall vectors, re-derived by the kernel\n\n" ++
    "Every trace of `agent-rs/fixtures/wire/spec/mux_stall.json`, checked with the kernel.\n-/\n\n" ++
    "namespace Clu.KernelVectors.MuxStall\n\n" ++
    "open Clu.Mux.Stall\n\n" ++
    "\n".intercalate thms ++ "\n" ++
    "end Clu.KernelVectors.MuxStall\n"

end MuxStall

/-! ## Driver -/

def outputs (named : List EncodeCase) : List (System.FilePath × String) :=
  [(fixturePath, fixture named), (kernelPath, kernelVectors named),
   (Mux.fixturePath, Mux.fixture), (Mux.kernelPath, Mux.kernelVectors),
   (MuxArbiter.fixturePath, MuxArbiter.fixture), (MuxArbiter.kernelPath, MuxArbiter.kernelVectors),
   (MuxExec.fixturePath, MuxExec.fixture), (MuxExec.kernelPath, MuxExec.kernelVectors),
   (MuxSpool.fixturePath, MuxSpool.fixture), (MuxSpool.kernelPath, MuxSpool.kernelVectors),
   (MuxCapture.fixturePath, MuxCapture.fixture), (MuxCapture.kernelPath, MuxCapture.kernelVectors),
   (MuxStall.fixturePath, MuxStall.fixture), (MuxStall.kernelPath, MuxStall.kernelVectors)]

def check (outputs : List (System.FilePath × String)) : IO UInt32 := do
  let mut stale := 0
  for (path, want) in outputs do
    if !(← path.pathExists) then
      IO.eprintln s!"missing: {path}"
      stale := stale + 1
    else if (← IO.FS.readFile path) != want then
      IO.eprintln s!"stale: {path}"
      stale := stale + 1
  -- A hand-written file beside the emitted ones would pass as spec output.
  for dir in [fixtureDir, kernelDir] do
    for entry in ← dir.readDir do
      if entry.fileName == "README.md" || entry.fileName == ".DS_Store" then continue
      unless outputs.any (·.1 == entry.path) do
        IO.eprintln s!"not emitted by the spec: {entry.path} (delete it, or emit it here)"
        stale := stale + 1
  if stale == 0 then
    IO.println s!"clu-vectors: {outputs.length} files match the spec"
    return 0
  IO.eprintln s!"clu-vectors: {stale} file(s) differ from the spec. Run `{blessCommand}` and commit the result."
  return 1

def bless (outputs : List (System.FilePath × String)) : IO UInt32 := do
  for (path, contents) in outputs do
    if let some dir := path.parent then IO.FS.createDirAll dir
    IO.FS.writeFile path contents
    IO.println s!"wrote {path}"
  return 0

def main (args : List String) : IO UInt32 := do
  unless ← System.FilePath.pathExists "lakefile.toml" do
    IO.eprintln "clu-vectors: run from spec/"
    return 2
  for n in rejectTypes do
    if (alphaTsType n).isSome then
      IO.eprintln s!"clu-vectors: reject candidate {n.mantissa}e-{n.exponent} is a legal type byte"
      return 1
  let named ← match namedEncodeCases with
    | .ok named => pure named
    | .error e =>
      IO.eprintln s!"clu-vectors: {e}"
      return 1
  match args with
  | ["--check"] => check (outputs named)
  | ["--bless"] => bless (outputs named)
  | _ =>
    IO.eprintln "usage: lake exe clu-vectors --check | --bless"
    return 2
