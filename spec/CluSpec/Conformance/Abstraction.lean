import CluSpec.Wire.Frame
import CluSpec.Mux.Proto
import CluSpec.Mux.ProtoProofs
import CluSpec.Mux.SlotProofs
import CluSpec.Mux.ExecProofs

/-!
# Abstraction maps

A binding test reads a fixture, runs the real implementation, and compares the
result with the spec through one of these maps. Each map states what it loses.
-/

namespace Clu.Conformance.Frame

open Clu.Wire.Frame

/-! ## Fixture rendering -/

/-- A parse verdict as `frame.json` renders it: a tag plus the fields that tag
carries. Absent fields are omitted from the JSON object. -/
structure Verdict where
  tag : String
  type : Option Nat := none
  payload : Option Bytes := none
  consumed : Option Nat := none
  len : Option Nat := none
  deriving DecidableEq, Repr

def Verdict.ofParse : Parse → Verdict
  | .incomplete => { tag := "incomplete" }
  | .error (.oversized l) => { tag := "oversized", len := some l }
  | .error .emptyFrame => { tag := "empty" }
  | .frame t p c => { tag := "frame", type := some t.toNat, payload := some p, consumed := some c }

/-- The rendering loses nothing. -/
theorem Verdict.ofParse_injective (a b : Parse) (h : Verdict.ofParse a = Verdict.ofParse b) :
    a = b := by
  cases a with
  | incomplete => cases b with
    | incomplete => rfl
    | error e => cases e <;> simp [Verdict.ofParse] at h
    | frame => simp [Verdict.ofParse] at h
  | error e => cases e with
    | oversized l => cases b with
      | incomplete => simp [Verdict.ofParse] at h
      | error e' => cases e' <;> simp_all [Verdict.ofParse]
      | frame => simp [Verdict.ofParse] at h
    | emptyFrame => cases b with
      | incomplete => simp [Verdict.ofParse] at h
      | error e' => cases e' <;> simp_all [Verdict.ofParse]
      | frame => simp [Verdict.ofParse] at h
  | frame t p c => cases b with
    | incomplete => simp [Verdict.ofParse] at h
    | error e => cases e <;> simp [Verdict.ofParse] at h
    | frame t' p' c' =>
      simp only [Verdict.ofParse, Verdict.mk.injEq, Option.some.injEq, true_and] at h
      obtain ⟨ht, hp, hc, -⟩ := h
      rw [UInt8.toNat_inj.mp ht, hp, hc]

/-! ## agent-rs -/

/-- `Result<ParseResult<'_>, ProtocolError>` from `clud_protocol::parse_frame`.
`consumed` is at most `max + 4` (`consumed_bounds`) and the oversized length at
most `2^32 - 1` (`be32_lt`); both fit a `usize`. `encode_frame` needs no map:
`u8` is `UInt8`, `&[u8]` and `Vec<u8>` are `Bytes`. -/
inductive RsParse
  | okIncomplete
  | okFrame (msgType : UInt8) (payload : Bytes) (consumed : Nat)
  | errOversized (len : Nat)
  | errEmptyFrame

def alphaRs : RsParse → Parse
  | .okIncomplete => .incomplete
  | .okFrame t p c => .frame t p c
  | .errOversized l => .error (.oversized l)
  | .errEmptyFrame => .error .emptyFrame

/-- `alphaRs` loses nothing: distinct Rust results are distinct verdicts. -/
theorem alphaRs_injective (a b : RsParse) (h : alphaRs a = alphaRs b) : a = b := by
  cases a <;> cases b <;> simp_all [alphaRs]

/-- `alphaRs` misses nothing: every spec verdict is some Rust result. -/
theorem alphaRs_surjective (p : Parse) : ∃ r, alphaRs r = p := by
  cases p with
  | incomplete => exact ⟨.okIncomplete, rfl⟩
  | error e => cases e with
    | oversized l => exact ⟨.errOversized l, rfl⟩
    | emptyFrame => exact ⟨.errEmptyFrame, rfl⟩
  | frame t p c => exact ⟨.okFrame t p c, rfl⟩

/-! ## clu-client -/

/-- A JS `number` as the fixture carries it: the finite value
`mantissa · 10^-exponent`. JSON cannot carry NaN, ±Infinity or -0, so the TS
binding checks NaN and ±Infinity itself; -0 is admitted as 0, as
`Number.isInteger(-0)` is true. -/
structure JsNumber where
  mantissa : Int
  exponent : Nat
  deriving DecidableEq, Repr

/-- `encodeFrame`'s type domain: an integer in 0..255 is that byte; any other
number throws `RangeError`. -/
def alphaTsType (n : JsNumber) : Option UInt8 :=
  if n.mantissa % 10 ^ n.exponent = 0 ∧ 0 ≤ n.mantissa / 10 ^ n.exponent ∧
      n.mantissa / 10 ^ n.exponent < 256 then
    some (n.mantissa / 10 ^ n.exponent).toNat.toUInt8
  else none

/-- Every byte is admitted, as itself. -/
theorem alphaTsType_byte (t : UInt8) : alphaTsType ⟨t.toNat, 0⟩ = some t := by
  have := t.toNat_lt
  simp [alphaTsType]
  omega

/-- An admitted number denotes exactly its byte: nothing wraps modulo 256. -/
theorem alphaTsType_exact (n : JsNumber) (t : UInt8) (h : alphaTsType n = some t) :
    n.mantissa = t.toNat * 10 ^ n.exponent := by
  simp only [alphaTsType] at h
  split at h
  · rename_i hc
    obtain ⟨hm, h0, h256⟩ := hc
    cases h
    have hd := Int.mul_ediv_cancel' (Int.dvd_of_emod_eq_zero hm)
    have ht : ((n.mantissa / 10 ^ n.exponent).toNat.toUInt8.toNat : Int) =
        n.mantissa / 10 ^ n.exponent := by
      simp only [Nat.toUInt8, UInt8.toNat_ofNat']
      omega
    rw [ht, Int.mul_comm]
    exact hd.symm
  · cases h

end Clu.Conformance.Frame

namespace Clu.Conformance.Mux

open Clu.Mux.Proto

/-! ## sessiond: fixture rendering -/

/-- A frame's variant: the `MuxFrame` variant, `snake_case` in the fixture. -/
inductive Kind
  | hello | create | attach | write | resize | setColors | listPids | detach | detachViewer
  | kill | list | capture
  | has | isAttached | drainRing | shutdown | helloOk | createEnv | upgrade | upgradeResult
  | bool | bytes | entries | ok | data | exit | size
  | execStart | execPage | execWatch | execUnwatch | execCancel | execList | execText
  | execStarted | execPageData | execWatching | execEntries | pidEntries | execChunk | execEnd
  deriving DecidableEq, Repr

def Kind.name : Kind → String
  | .hello => "hello" | .create => "create" | .attach => "attach" | .write => "write"
  | .resize => "resize" | .setColors => "set_colors" | .listPids => "list_pids"
  | .detach => "detach"
  | .detachViewer => "detach_viewer"
  | .kill => "kill" | .list => "list" | .capture => "capture" | .has => "has"
  | .isAttached => "is_attached" | .drainRing => "drain_ring" | .shutdown => "shutdown"
  | .helloOk => "hello_ok" | .createEnv => "create_env" | .upgrade => "upgrade"
  | .upgradeResult => "upgrade_result" | .bool => "bool" | .bytes => "bytes"
  | .entries => "entries" | .ok => "ok" | .data => "data" | .exit => "exit" | .size => "size"
  | .execStart => "exec_start" | .execPage => "exec_page" | .execWatch => "exec_watch"
  | .execUnwatch => "exec_unwatch" | .execCancel => "exec_cancel" | .execList => "exec_list"
  | .execText => "exec_text" | .execStarted => "exec_started" | .execPageData => "exec_page_data"
  | .execWatching => "exec_watching" | .execEntries => "exec_entries"
  | .pidEntries => "pid_entries" | .execChunk => "exec_chunk"
  | .execEnd => "exec_end"

/-- The fixture's keys for each variant: the Rust field names, in declaration
order. -/
def Kind.keys : Kind → List String
  | .hello => ["req", "version"]
  | .create => ["req", "name", "cwd", "cols", "rows"]
  | .attach => ["req", "name", "index", "cols", "rows", "conn_id", "binding"]
  | .write => ["name", "data", "conn_id"]
  | .resize => ["name", "cols", "rows", "conn_id"]
  | .setColors => ["name", "fg_r", "fg_g", "fg_b", "bg_r", "bg_g", "bg_b"]
  | .listPids => ["req"]
  | .detach => ["name"]
  | .detachViewer => ["name", "conn_id"]
  | .kill | .capture | .has | .isAttached | .drainRing => ["req", "name"]
  | .list | .shutdown | .upgrade | .ok => ["req"]
  | .helloOk => ["req", "version", "pid", "sessions", "build_version"]
  | .createEnv => ["req", "name", "cwd", "cols", "rows", "env"]
  | .upgradeResult => ["req", "ok", "error"]
  | .bool => ["req", "ok"]
  | .bytes => ["req", "ok", "data"]
  | .entries => ["req", "entries", "ext", "stall"]
  | .data => ["index", "data"]
  | .exit => ["name", "index", "code"]
  | .size => ["index", "name", "cols", "rows", "viewers"]
  | .execStart => ["req", "id", "mode", "flags", "cols", "rows", "timeout_ms", "kill_grace_ms",
      "drain_grace_ms", "program", "args", "cwd", "env"]
  | .execPage => ["req", "id", "off", "max"]
  | .execWatch | .execCancel => ["req", "id"]
  | .execUnwatch => ["id"]
  | .execList => ["req"]
  | .execText => ["req", "id", "lines", "join"]
  | .execStarted => ["req", "ok", "error"]
  | .execPageData => ["req", "found", "first", "emitted", "ended", "start", "data"]
  | .execWatching => ["req", "ok", "from", "redraw"]
  | .execEntries => ["req", "execs"]
  | .pidEntries => ["req", "session_pids", "exec_pids"]
  | .execChunk => ["id", "off", "data"]
  | .execEnd => ["id", "outcome", "code", "total", "complete", "error"]

def Kind.all : List Kind :=
  [.hello, .create, .attach, .write, .resize, .setColors, .listPids, .detach, .detachViewer,
   .kill, .list, .capture,
   .has, .isAttached, .drainRing, .shutdown, .helloOk, .createEnv, .upgrade, .upgradeResult,
   .bool, .bytes, .entries, .ok, .data, .exit, .size, .execStart, .execPage, .execWatch,
   .execUnwatch, .execCancel, .execList, .execText, .execStarted, .execPageData, .execWatching,
   .execEntries, .pidEntries, .execChunk, .execEnd]

def Kind.ofName? (s : String) : Option Kind := Kind.all.find? (·.name == s)

theorem Kind.ofName_name (k : Kind) : Kind.ofName? k.name = some k := by
  cases k <;> decide +kernel

/-- Distinct variants have distinct names. -/
theorem Kind.name_injective (a b : Kind) (h : a.name = b.name) : a = b := by
  have ha := Kind.ofName_name a
  rw [h, Kind.ofName_name b] at ha
  exact (Option.some.inj ha).symm

/-- EXIT's code as Rust's `i32`. -/
def toSigned (x : UInt32) : Int := if x.toNat < 2147483648 then x.toNat else x.toNat - 4294967296

def ofSigned (i : Int) : UInt32 := (i % 4294967296).toNat.toUInt32

theorem ofSigned_toSigned (x : UInt32) : ofSigned (toSigned x) = x := by
  have hx := x.toNat_lt
  have h : (toSigned x % 4294967296).toNat = x.toNat := by
    unfold toSigned; split <;> omega
  simp only [ofSigned, h]
  simp

/-- A field value as the fixture writes it: a number, bytes in hex (strings
too, so an invalid one can be written), a bool, a nullable number, bytes or
signed number, CREATE_ENV's pairs, LIST's rows, LIST's nullable v7 block and
its nullable v9 stall block. -/
inductive RVal
  | num (n : Nat)
  | hex (b : Bytes)
  | bool (b : Bool)
  | optHex (b : Option Bytes)
  | optInt (i : Option Int)
  | pairs (ps : List (Bytes × Bytes))
  | rows (es : List Entry)
  | exts (x : Option (List Ext))
  /-- v9: LIST's stall block. -/
  | stalls (s : Option (List UInt64))
  /-- v8: EXEC_START's arguments. -/
  | strs (ss : List Bytes)
  /-- v8: EXEC_LIST's rows. -/
  | execs (xs : List ExecRow)
  /-- v11: LIST_PIDS/PID_ENTRIES' rows. -/
  | pidPairs (ps : List (Bytes × UInt32))

def kindOf : Frame → Kind
  | .hello .. => .hello | .create .. => .create | .attach .. => .attach | .write .. => .write
  | .resize .. => .resize | .setColors .. => .setColors | .listPids .. => .listPids
  | .detach .. => .detach | .detachViewer .. => .detachViewer
  | .kill .. => .kill | .list .. => .list | .capture .. => .capture | .has .. => .has
  | .isAttached .. => .isAttached | .drainRing .. => .drainRing | .shutdown .. => .shutdown
  | .helloOk .. => .helloOk | .createEnv .. => .createEnv | .upgrade .. => .upgrade
  | .upgradeResult .. => .upgradeResult | .bool .. => .bool | .bytes .. => .bytes
  | .entries .. => .entries | .ok _ => .ok | .data .. => .data | .exit .. => .exit
  | .size .. => .size
  | .execStart .. => .execStart | .execPage .. => .execPage | .execWatch .. => .execWatch
  | .execUnwatch .. => .execUnwatch | .execCancel .. => .execCancel | .execList .. => .execList
  | .execText .. => .execText | .execStarted .. => .execStarted
  | .execPageData .. => .execPageData | .execWatching .. => .execWatching
  | .execEntries .. => .execEntries | .pidEntries .. => .pidEntries
  | .execChunk .. => .execChunk | .execEnd .. => .execEnd

/-- The field values, in `Kind.keys` order. -/
def fieldsOf : Frame → List RVal
  | .hello q v => [.num q.toNat, .num v.toNat]
  | .create q n c co ro => [.num q.toNat, .hex n, .hex c, .num co.toNat, .num ro.toNat]
  | .attach q n i co ro cid b =>
    [.num q.toNat, .hex n, .num i.toNat, .num co.toNat, .num ro.toNat, .hex cid, .bool b]
  | .write n d c => [.hex n, .hex d, .hex c]
  | .resize n co ro c => [.hex n, .num co.toNat, .num ro.toNat, .hex c]
  | .setColors n fgR fgG fgB bgR bgG bgB =>
    [.hex n, .num fgR.toNat, .num fgG.toNat, .num fgB.toNat, .num bgR.toNat, .num bgG.toNat,
      .num bgB.toNat]
  | .listPids q => [.num q.toNat]
  | .detach n => [.hex n]
  | .detachViewer n c => [.hex n, .hex c]
  | .kill q n | .capture q n | .has q n | .isAttached q n | .drainRing q n => [.num q.toNat, .hex n]
  | .list q | .shutdown q | .upgrade q | .ok q => [.num q.toNat]
  | .helloOk q v p s bv => [.num q.toNat, .num v.toNat, .num p.toNat, .num s.toNat, .optHex bv]
  | .createEnv q n c co ro e =>
    [.num q.toNat, .hex n, .hex c, .num co.toNat, .num ro.toNat, .pairs e]
  | .upgradeResult q b e => [.num q.toNat, .bool b, .hex e]
  | .bool q b => [.num q.toNat, .bool b]
  | .bytes q b d => [.num q.toNat, .bool b, .hex d]
  | .entries q es x st => [.num q.toNat, .rows es, .exts x, .stalls st]
  | .data i d => [.num i.toNat, .hex d]
  | .exit n i c => [.hex n, .num i.toNat, .optInt (c.map toSigned)]
  | .size i n co ro v => [.num i.toNat, .hex n, .num co.toNat, .num ro.toNat, .num v.toNat]
  | .execStart q i m fl co ro t k d p a c e =>
    [.num q.toNat, .hex i, .num m.toNat, .num fl.toNat, .num co.toNat, .num ro.toNat, .num t.toNat,
      .num k.toNat, .num d.toNat, .hex p, .strs a, .hex c, .pairs e]
  | .execPage q i o mx => [.num q.toNat, .hex i, .num o.toNat, .num mx.toNat]
  | .execWatch q i | .execCancel q i => [.num q.toNat, .hex i]
  | .execUnwatch i => [.hex i]
  | .execList q => [.num q.toNat]
  | .execText q i l j => [.num q.toNat, .hex i, .num l.toNat, .bool j]
  | .execStarted q b e => [.num q.toNat, .bool b, .hex e]
  | .execPageData q b f em en st d =>
    [.num q.toNat, .bool b, .num f.toNat, .num em.toNat, .bool en, .num st.toNat, .hex d]
  | .execWatching q b f r => [.num q.toNat, .bool b, .num f.toNat, .hex r]
  | .execEntries q xs => [.num q.toNat, .execs xs]
  | .pidEntries q ss es => [.num q.toNat, .pidPairs ss, .pidPairs es]
  | .execChunk i o d => [.hex i, .num o.toNat, .hex d]
  | .execEnd i k c t b e => [.hex i, .num k.toNat, .num c.toNat, .num t.toNat, .bool b, .hex e]

/-- The fixture's object for a frame: its variant's name, and its keys paired
with its values. -/
def render (f : Frame) : String × List (String × RVal) :=
  ((kindOf f).name, (kindOf f).keys.zip (fieldsOf f))

def RVal.asNat : RVal → Nat | .num n => n | _ => 0
def RVal.asHex : RVal → Bytes | .hex b => b | _ => []
def RVal.asBool : RVal → Bool | .bool b => b | _ => false
def RVal.asOptHex : RVal → Option Bytes | .optHex b => b | _ => none
def RVal.asOptInt : RVal → Option Int | .optInt i => i | _ => none
def RVal.asPairs : RVal → List (Bytes × Bytes) | .pairs ps => ps | _ => []
def RVal.asRows : RVal → List Entry | .rows es => es | _ => []
def RVal.asExts : RVal → Option (List Ext) | .exts x => x | _ => none
def RVal.asStalls : RVal → Option (List UInt64) | .stalls s => s | _ => none
def RVal.asStrs : RVal → List Bytes | .strs ss => ss | _ => []
def RVal.asExecs : RVal → List ExecRow | .execs xs => xs | _ => []
def RVal.asPidPairs : RVal → List (Bytes × UInt32) | .pidPairs ps => ps | _ => []

/-- Reads a rendered frame back: the left inverse that makes the rendering
lossless. -/
def unrender (k : Kind) (vs : List RVal) : Frame :=
  let v (i : Nat) : RVal := vs.getD i (.num 0)
  let n (i : Nat) := (v i).asNat
  let h (i : Nat) := (v i).asHex
  match k with
  | .hello => .hello (n 0).toUInt32 (n 1).toUInt32
  | .create => .create (n 0).toUInt32 (h 1) (h 2) (n 3).toUInt16 (n 4).toUInt16
  | .attach => .attach (n 0).toUInt32 (h 1) (n 2).toUInt8 (n 3).toUInt16 (n 4).toUInt16 (h 5)
      (v 6).asBool
  | .write => .write (h 0) (h 1) (h 2)
  | .resize => .resize (h 0) (n 1).toUInt16 (n 2).toUInt16 (h 3)
  | .setColors => .setColors (h 0) (n 1).toUInt8 (n 2).toUInt8 (n 3).toUInt8 (n 4).toUInt8
      (n 5).toUInt8 (n 6).toUInt8
  | .listPids => .listPids (n 0).toUInt32
  | .detach => .detach (h 0)
  | .detachViewer => .detachViewer (h 0) (h 1)
  | .kill => .kill (n 0).toUInt32 (h 1)
  | .list => .list (n 0).toUInt32
  | .capture => .capture (n 0).toUInt32 (h 1)
  | .has => .has (n 0).toUInt32 (h 1)
  | .isAttached => .isAttached (n 0).toUInt32 (h 1)
  | .drainRing => .drainRing (n 0).toUInt32 (h 1)
  | .shutdown => .shutdown (n 0).toUInt32
  | .helloOk => .helloOk (n 0).toUInt32 (n 1).toUInt32 (n 2).toUInt32 (n 3).toUInt32
      (v 4).asOptHex
  | .createEnv => .createEnv (n 0).toUInt32 (h 1) (h 2) (n 3).toUInt16 (n 4).toUInt16
      (v 5).asPairs
  | .upgrade => .upgrade (n 0).toUInt32
  | .upgradeResult => .upgradeResult (n 0).toUInt32 (v 1).asBool (h 2)
  | .bool => .bool (n 0).toUInt32 (v 1).asBool
  | .bytes => .bytes (n 0).toUInt32 (v 1).asBool (h 2)
  | .entries => .entries (n 0).toUInt32 (v 1).asRows (v 2).asExts (v 3).asStalls
  | .ok => .ok (n 0).toUInt32
  | .data => .data (n 0).toUInt8 (h 1)
  | .exit => .exit (h 0) (n 1).toUInt8 ((v 2).asOptInt.map ofSigned)
  | .size => .size (n 0).toUInt8 (h 1) (n 2).toUInt16 (n 3).toUInt16 (n 4).toUInt32
  | .execStart => .execStart (n 0).toUInt32 (h 1) (n 2).toUInt8 (n 3).toUInt8 (n 4).toUInt16
      (n 5).toUInt16 (n 6).toUInt64 (n 7).toUInt64 (n 8).toUInt64 (h 9) (v 10).asStrs (h 11)
      (v 12).asPairs
  | .execPage => .execPage (n 0).toUInt32 (h 1) (n 2).toUInt64 (n 3).toUInt32
  | .execWatch => .execWatch (n 0).toUInt32 (h 1)
  | .execUnwatch => .execUnwatch (h 0)
  | .execCancel => .execCancel (n 0).toUInt32 (h 1)
  | .execList => .execList (n 0).toUInt32
  | .execText => .execText (n 0).toUInt32 (h 1) (n 2).toUInt32 (v 3).asBool
  | .execStarted => .execStarted (n 0).toUInt32 (v 1).asBool (h 2)
  | .execPageData => .execPageData (n 0).toUInt32 (v 1).asBool (n 2).toUInt64 (n 3).toUInt64
      (v 4).asBool (n 5).toUInt64 (h 6)
  | .execWatching => .execWatching (n 0).toUInt32 (v 1).asBool (n 2).toUInt64 (h 3)
  | .execEntries => .execEntries (n 0).toUInt32 (v 1).asExecs
  | .pidEntries => .pidEntries (n 0).toUInt32 (v 1).asPidPairs (v 2).asPidPairs
  | .execChunk => .execChunk (h 0) (n 1).toUInt64 (h 2)
  | .execEnd => .execEnd (h 0) (n 1).toUInt8 (n 2).toUInt32 (n 3).toUInt64 (v 4).asBool (h 5)

theorem unrender_fields (f : Frame) : unrender (kindOf f) (fieldsOf f) = f := by
  cases f with
  | exit n i c =>
    cases c <;> simp [unrender, kindOf, fieldsOf, RVal.asHex, RVal.asNat,
      RVal.asOptInt, ofSigned_toSigned]
  | _ => simp [unrender, kindOf, fieldsOf, RVal.asHex, RVal.asNat, RVal.asBool,
      RVal.asOptHex, RVal.asPairs, RVal.asRows, RVal.asExts, RVal.asStalls, RVal.asStrs,
      RVal.asExecs, RVal.asPidPairs]

theorem fieldsOf_length (f : Frame) : (fieldsOf f).length = (kindOf f).keys.length := by
  cases f <;> rfl

/-- The frame rendering loses nothing. -/
theorem render_injective (a b : Frame) (h : render a = render b) : a = b := by
  simp only [render, Prod.mk.injEq] at h
  obtain ⟨hk, hz⟩ := h
  have hk' := Kind.name_injective _ _ hk
  have hf : fieldsOf a = fieldsOf b := by
    have ha := List.map_snd_zip (l₁ := (kindOf a).keys) (l₂ := fieldsOf a)
      (Nat.le_of_eq (fieldsOf_length _))
    have hb := List.map_snd_zip (l₁ := (kindOf b).keys) (l₂ := fieldsOf b)
      (Nat.le_of_eq (fieldsOf_length _))
    rw [← ha, ← hb, hz]
  rw [← unrender_fields a, ← unrender_fields b, hk', hf]

/-- A decode result as `mux_proto.json` renders it: a tag plus the fields that
tag carries. -/
structure Verdict where
  tag : String
  frame : Option (String × List (String × RVal)) := none
  consumed : Option Nat := none
  len : Option Nat := none
  op : Option Nat := none

def Verdict.ofDecode : Decode → Verdict
  | .incomplete => { tag := "incomplete" }
  | .frame f c => { tag := "frame", frame := some (render f), consumed := some c }
  | .error (.oversized n) => { tag := "oversized", len := some n }
  | .error (.unknownOp op) => { tag := "unknown_op", op := some op.toNat }
  | .error (.truncated op) => { tag := "truncated", op := some op.toNat }
  | .error (.badString op) => { tag := "bad_string", op := some op.toNat }

/-- The decode rendering loses nothing. -/
theorem Verdict.ofDecode_injective (a b : Decode) (h : Verdict.ofDecode a = Verdict.ofDecode b) :
    a = b := by
  cases a with
  | incomplete => cases b with
    | incomplete => rfl
    | frame => simp [Verdict.ofDecode] at h
    | error e => cases e <;> simp [Verdict.ofDecode] at h
  | frame f c => cases b with
    | incomplete => simp [Verdict.ofDecode] at h
    | frame g d =>
      simp only [Verdict.ofDecode, Verdict.mk.injEq, Option.some.injEq, true_and] at h
      rw [render_injective f g h.1, h.2.1]
    | error e => cases e <;> simp [Verdict.ofDecode] at h
  | error e => cases b with
    | incomplete => cases e <;> simp [Verdict.ofDecode] at h
    | frame => cases e <;> simp [Verdict.ofDecode] at h
    | error e' =>
      cases e <;> cases e' <;> simp [Verdict.ofDecode] at h <;>
        first | rw [h] | rw [UInt8.toNat_inj.mp h]

/-! ## sessiond: agent-rs -/

/-- A Rust `MuxFrame`: a spec frame whose strings are UTF-8, as a Rust
`String` always is. EXIT's `i32` code is carried as its bits. -/
abbrev RsFrame := { f : Frame // f.utf8Ok = true }

/-- `Result<Option<(MuxFrame, usize)>, MuxProtoError>` from
`clud_mux::proto::decode`. -/
inductive RsMuxDecode
  | okNone
  | okSome (f : RsFrame) (consumed : Nat)
  | errOversized (len : Nat)
  | errUnknownOp (op : UInt8)
  | errTruncated (op : UInt8)
  | errBadString (op : UInt8)

def alphaRs : RsMuxDecode → Decode
  | .okNone => .incomplete
  | .okSome f c => .frame f.val c
  | .errOversized n => .error (.oversized n)
  | .errUnknownOp op => .error (.unknownOp op)
  | .errTruncated op => .error (.truncated op)
  | .errBadString op => .error (.badString op)

/-- `alphaRs` loses nothing: distinct Rust results are distinct decodes. -/
theorem alphaRs_injective (a b : RsMuxDecode) (h : alphaRs a = alphaRs b) : a = b := by
  cases a <;> cases b <;> simp_all [alphaRs]
  exact Subtype.ext h.1

/-- `alphaRs` misses nothing: every decode outcome is some Rust result. A frame
is one because every string `decode` returns is UTF-8 (`decode_utf8Ok`). -/
theorem alphaRs_surjective (b : Bytes) : ∃ r, alphaRs r = decode b := by
  cases h : decode b with
  | incomplete => exact ⟨.okNone, rfl⟩
  | frame f c => exact ⟨.okSome ⟨f, decode_utf8Ok b f c h⟩ c, rfl⟩
  | error e => cases e with
    | oversized n => exact ⟨.errOversized n, rfl⟩
    | unknownOp op => exact ⟨.errUnknownOp op, rfl⟩
    | truncated op => exact ⟨.errTruncated op, rfl⟩
    | badString op => exact ⟨.errBadString op, rfl⟩

/-- `EncodeError` from `MuxFrame::encode`. -/
inductive RsEncodeError
  | stringTooLong (len : Nat)
  | tooManyItems (count : Nat)
  | oversized (len : Nat)
  | stallWithoutExt

def alphaRsEnc : Except RsEncodeError Bytes → Except EncErr Bytes
  | .ok b => .ok b
  | .error (.stringTooLong n) => .error (.strTooLong n)
  | .error (.tooManyItems n) => .error (.tooMany n)
  | .error (.oversized n) => .error (.oversized n)
  | .error .stallWithoutExt => .error .stallWithoutExt

theorem alphaRsEnc_injective (a b : Except RsEncodeError Bytes) (h : alphaRsEnc a = alphaRsEnc b) :
    a = b := by
  rcases a with (e | x) <;> rcases b with (e' | y) <;>
    (try cases e) <;> (try cases e') <;> simp_all [alphaRsEnc]

theorem alphaRsEnc_surjective (x : Except EncErr Bytes) : ∃ r, alphaRsEnc r = x := by
  rcases x with (e | b)
  · cases e with
    | strTooLong n => exact ⟨.error (.stringTooLong n), rfl⟩
    | tooMany n => exact ⟨.error (.tooManyItems n), rfl⟩
    | oversized n => exact ⟨.error (.oversized n), rfl⟩
    | stallWithoutExt => exact ⟨.error .stallWithoutExt, rfl⟩
  · exact ⟨.ok b, rfl⟩

end Clu.Conformance.Mux

namespace Clu.Conformance.MuxArbiter

open Clu Clu.Mux.Arbiter Clu.Mux.Slot

/-! ## sessiond arbiter and viewer slot: the viewer map

A Rust `HashMap<String, ViewerSize>` is unordered; the spec's viewer map is a
list with no repeated id. The binding compares the two as maps: it builds a
`HashMap` from the fixture's list and checks equality. That comparison loses
the list's order and nothing else (`lookup_ext_perm`), and nothing the spec
answers depends on the order: the arbiter functions (`gridSize_perm`,
`activeViewer_perm`, `largestViewer_perm`) and the whole slot machine
(`step_perm`, `nextWake_perm`). Ids are the UTF-8 bytes of the Rust `String`,
compared bytewise as Rust compares `str` (`bytesLt`); the vectors carry ties
between non-ASCII ids and between an id and its prefix. -/

theorem nodup_of_keys {m : Viewers} (h : (keys m).Nodup) : m.Nodup := by
  induction m with
  | nil => exact List.nodup_nil
  | cons e m ih =>
    rw [keys_cons, List.nodup_cons] at h
    rw [List.nodup_cons]
    exact ⟨fun he => h.1 (mem_keys_of_mem he), ih h.2⟩

/-- Two maps with the same entries under every id are the same map, up to
order: comparing as maps loses only the order. -/
theorem lookup_ext_perm {m₁ m₂ : Viewers} (h₁ : (keys m₁).Nodup) (h₂ : (keys m₂).Nodup)
    (h : ∀ k, lookup k m₁ = lookup k m₂) : m₁.Perm m₂ := by
  have hn₁ : m₁.Nodup := nodup_of_keys h₁
  have hn₂ : m₂.Nodup := nodup_of_keys h₂
  rw [List.perm_ext_iff_of_nodup hn₁ hn₂]
  intro e
  obtain ⟨k, v⟩ := e
  constructor
  · intro he
    have := mem_lookup h₁ he
    rw [h k] at this
    exact lookup_some_mem this
  · intro he
    have := mem_lookup h₂ he
    rw [← h k] at this
    exact lookup_some_mem this

/-- Two slots that differ at most in the order of their viewer lists. -/
structure Equiv (s₁ s₂ : Slot) : Prop where
  viewers : s₁.viewers.Perm s₂.viewers
  owner : s₁.owner = s₂.owner
  lease : s₁.leaseUntil = s₂.leaseUntil
  applied : s₁.lastApplied = s₂.lastApplied
  echoed : s₁.lastEchoed = s₂.lastEchoed
  pty : s₁.ptySize = s₂.ptySize
  deferred : s₁.deferred = s₂.deferred

theorem erase_perm {m₁ m₂ : Viewers} (hp : m₁.Perm m₂) (k : Bytes) :
    (erase k m₁).Perm (erase k m₂) :=
  hp.filter _

theorem upsert_perm {m₁ m₂ : Viewers} (hp : m₁.Perm m₂) (k : Bytes) (v : Viewer) :
    (upsert k v m₁).Perm (upsert k v m₂) :=
  (erase_perm hp k).cons _

theorem nil_iff_of_perm {m₁ m₂ : Viewers} (hp : m₁.Perm m₂) : m₁ = [] ↔ m₂ = [] :=
  ⟨fun h => by rw [h] at hp; exact List.nil_perm.mp hp,
   fun h => by rw [h] at hp; exact List.perm_nil.mp hp⟩

theorem recompute_equiv {s₁ s₂ : Slot} (hn : (keys s₁.viewers).Nodup) (h : Equiv s₁ s₂) (now : Nat) :
    Equiv (recompute s₁ now).1 (recompute s₂ now).1 ∧ (recompute s₁ now).2 = (recompute s₂ now).2 := by
  have hnil := nil_iff_of_perm h.viewers
  have hlen := h.viewers.length_eq
  have hg : gridSize s₁.viewers s₁.owner now = gridSize s₂.viewers s₂.owner now := by
    rw [h.owner]; exact gridSize_perm hn h.viewers s₂.owner now
  by_cases hv : s₁.viewers = []
  · rw [recompute_empty hv, recompute_empty (hnil.mp hv)]
    exact ⟨h, rfl⟩
  · have hv₂ : s₂.viewers ≠ [] := fun e => hv (hnil.mpr e)
    cases hg₁ : gridSize s₁.viewers s₁.owner now with
    | none =>
      have hg₂ : gridSize s₂.viewers s₂.owner now = none := by rw [← hg, hg₁]
      rw [recompute_of_none hv hg₁, recompute_of_none hv₂ hg₂]
      refine ⟨⟨h.viewers, h.owner, h.lease, h.applied, by simp [hlen], h.pty, rfl⟩, ?_⟩
      simp only [h.echoed, hlen, h.pty]
    | some g =>
      have hg₂ : gridSize s₂.viewers s₂.owner now = some g := by rw [← hg, hg₁]
      rw [recompute_of_some hv hg₁, recompute_of_some hv₂ hg₂]
      refine ⟨⟨h.viewers, h.owner, h.lease, rfl, by simp [hlen], ?_, rfl⟩, ?_⟩
      · simp only [h.applied, h.pty]
      · simp only [h.applied, h.echoed, hlen]

theorem any_perm {m₁ m₂ : Viewers} (hp : m₁.Perm m₂) (f : Entry → Bool) : m₁.any f = m₂.any f := by
  cases h₁ : m₁.any f with
  | true =>
    obtain ⟨e, he, hf⟩ := List.any_eq_true.mp h₁
    exact (List.any_eq_true.mpr ⟨e, hp.mem_iff.mp he, hf⟩).symm
  | false =>
    cases h₂ : m₂.any f with
    | false => rfl
    | true =>
      obtain ⟨e, he, hf⟩ := List.any_eq_true.mp h₂
      have := List.any_eq_true.mpr ⟨e, hp.mem_iff.mpr he, hf⟩
      rw [h₁] at this; exact absurd this (by decide)

theorem normalize_equiv {s₁ s₂ : Slot} (hn : (keys s₁.viewers).Nodup) (h : Equiv s₁ s₂) :
    Equiv (normalize s₁) (normalize s₂) := by
  have hob : ownerBinds s₁ = ownerBinds s₂ := by
    unfold ownerBinds; rw [h.owner, lookup_perm hn h.viewers]
  unfold normalize
  rw [hob, any_perm h.viewers]
  split
  · exact ⟨h.viewers, largestViewer_perm hn h.viewers, rfl, h.applied, h.echoed, h.pty, h.deferred⟩
  · exact h

theorem apply_equiv {s₁ s₂ : Slot} (hn : (keys s₁.viewers).Nodup) (h : Equiv s₁ s₂) (now : Nat) :
    Equiv (apply s₁ now).1 (apply s₂ now).1 ∧ (apply s₁ now).2 = (apply s₂ now).2 := by
  rw [apply_eq, apply_eq]
  exact recompute_equiv (by rw [normalize_viewers]; exact hn) (normalize_equiv hn h) now

theorem reset_equiv {s₁ s₂ : Slot} (h : Equiv s₁ s₂) : Equiv (reset s₁) (reset s₂) :=
  ⟨List.Perm.refl _, rfl, rfl, rfl, rfl, h.pty, rfl⟩

/-- The slot machine does not depend on the order of the viewer list: slots
that differ only in it step to slots that differ only in it, with the same
effects. So a Rust `HashMap`, whatever its iteration order, is bound by
comparing it with the spec's list as a map. -/
theorem step_perm {s₁ s₂ : Slot} (hs : Inv s₁) (h : Equiv s₁ s₂) (e : Event) (now : Nat) :
    Equiv (step s₁ e now).1 (step s₂ e now).1 ∧ (step s₁ e now).2 = (step s₂ e now).2 := by
  have hn := hs.nodup
  have hl : ∀ k, lookup k s₁.viewers = lookup k s₂.viewers := lookup_perm hn h.viewers
  have hnil := nil_iff_of_perm h.viewers
  cases e with
  | attach conn cols rows binding =>
    by_cases hc : conn = []
    · simp only [step, ite_eq_left hc]; exact ⟨h, by trivial⟩
    simp only [step, ite_eq_right hc, attach]
    have hj : joiner s₁ conn cols rows (binding && hasSize cols rows) now =
        joiner s₂ conn cols rows (binding && hasSize cols rows) now := by
      simp [joiner, hl conn]
    rw [hj]
    generalize joiner s₂ conn cols rows (binding && hasSize cols rows) now = v
    have hvp := upsert_perm h.viewers conn v
    have hvn : (keys (upsert conn v s₁.viewers)).Nodup := nodup_upsert hn conn v
    have hr : renewsLease s₁ conn cols rows = renewsLease s₂ conn cols rows := by
      simp only [renewsLease, h.owner, hl conn]
    rw [hr]
    by_cases e₁ : s₁.viewers = []
    · have e₂ : s₂.viewers = [] := hnil.mp e₁
      simp only [e₁, e₂, ↓reduceIte]
      refine apply_equiv (by simp [keys, upsert, erase]) ?_ now
      exact ⟨List.Perm.refl _, rfl, rfl, h.applied, h.echoed, h.pty, h.deferred⟩
    · have e₂ : ¬ s₂.viewers = [] := fun e => e₁ (hnil.mpr e)
      simp only [e₁, e₂, ↓reduceIte]
      split
      · refine apply_equiv hvn ?_ now
        exact ⟨hvp, h.owner, rfl, h.applied, h.echoed, h.pty, h.deferred⟩
      · refine apply_equiv hvn ?_ now
        exact ⟨hvp, h.owner, h.lease, h.applied, h.echoed, h.pty, h.deferred⟩
  | detachViewer conn =>
    simp only [step, detachViewer]
    have hep := erase_perm h.viewers conn
    have hen := nodup_erase hn conn
    by_cases he : erase conn s₁.viewers = []
    · have he₂ : erase conn s₂.viewers = [] := (nil_iff_of_perm hep).mp he
      simp only [he, he₂, ↓reduceIte]
      exact ⟨reset_equiv h, by trivial⟩
    · have he₂ : erase conn s₂.viewers ≠ [] := fun e => he ((nil_iff_of_perm hep).mpr e)
      simp only [he, he₂, ↓reduceIte, h.owner]
      split
      · rw [largestViewer_perm hen hep]
        refine apply_equiv hen ?_ now
        exact ⟨hep, rfl, rfl, h.applied, h.echoed, h.pty, h.deferred⟩
      · refine apply_equiv hen ?_ now
        exact ⟨hep, (by first | rfl | exact h.owner), (by first | rfl | exact h.lease), h.applied,
          h.echoed, h.pty, h.deferred⟩
  | detach => exact ⟨reset_equiv h, rfl⟩
  | write conn =>
    simp only [step, write, hl conn]
    split
    · exact ⟨h, rfl⟩
    · rename_i v _
      have hvp := upsert_perm h.viewers conn { v with lastInput := max now 1 }
      have hvn := nodup_upsert hn conn { v with lastInput := max now 1 }
      rw [activeViewer_perm hn h.viewers, activeViewer_perm hvn hvp]
      have hq : Equiv { s₁ with viewers := upsert conn { v with lastInput := max now 1 } s₁.viewers }
          { s₂ with viewers := upsert conn { v with lastInput := max now 1 } s₂.viewers } :=
        ⟨hvp, h.owner, h.lease, h.applied, h.echoed, h.pty, h.deferred⟩
      split
      · exact ⟨hq, rfl⟩
      · refine apply_equiv hvn ?_ now
        exact hq
  | resize conn cols rows =>
    simp only [step, resize, hl conn]
    split
    · exact ⟨h, rfl⟩
    · rename_i p _
      split
      · exact ⟨h, rfl⟩
      · have hvp := upsert_perm h.viewers conn { p with cols := cols, rows := rows, binding := true }
        have hvn := nodup_upsert hn conn { p with cols := cols, rows := rows, binding := true }
        have hq : Equiv (resized s₁ conn p cols rows) (resized s₂ conn p cols rows) := by
          unfold resized
          exact normalize_equiv hvn ⟨hvp, h.owner, h.lease, h.applied, h.echoed, h.pty, h.deferred⟩
        have hqn : (keys (resized s₁ conn p cols rows).viewers).Nodup := by
          rw [resized_viewers]; exact hvn
        rw [hq.owner, hq.lease]
        split
        · exact apply_equiv hqn hq now
        · refine apply_equiv ?_ ?_ now
          · exact hqn
          · exact ⟨hq.viewers, rfl, rfl, hq.applied, hq.echoed, hq.pty, hq.deferred⟩
        · refine ⟨?_, rfl⟩
          exact ⟨hq.viewers, (by first | rfl | exact hq.owner), (by first | rfl | exact hq.lease),
            hq.applied, hq.echoed, hq.pty, rfl⟩
  | settle => exact apply_equiv hn h now

theorem minOf_perm {l₁ l₂ : List Nat} (hp : l₁.Perm l₂) : minOf l₁ = minOf l₂ := by
  cases h₁ : minOf l₁ with
  | none =>
    cases l₁ with
    | nil => rw [List.nil_perm.mp hp]; rfl
    | cons x xs => simp [minOf] at h₁
  | some w₁ =>
    cases h₂ : minOf l₂ with
    | none =>
      cases l₂ with
      | nil => rw [List.perm_nil.mp hp] at h₁; simp [minOf] at h₁
      | cons x xs => simp [minOf] at h₂
    | some w₂ =>
      have m₁ := hp.mem_iff.mp (minOf_mem h₁)
      have m₂ := hp.mem_iff.mpr (minOf_mem h₂)
      obtain ⟨a, ha, hle₁⟩ := minOf_le m₂
      obtain ⟨b, hb, hle₂⟩ := minOf_le m₁
      rw [h₁] at ha; rw [h₂] at hb
      simp only [Option.some.injEq] at ha hb
      subst ha; subst hb
      congr 1; omega

/-- Nor does the settle timer's wake. -/
theorem nextWake_perm {s₁ s₂ : Slot} (h : Equiv s₁ s₂) (now : Nat) :
    nextWake s₁ now = nextWake s₂ now := by
  unfold nextWake
  apply minOf_perm
  rw [h.deferred, h.lease]
  apply List.Perm.append_right
  unfold graceDeadlines
  rw [h.owner]
  exact ((h.viewers.filter _).map _).filter _

end Clu.Conformance.MuxArbiter

namespace Clu.Conformance.MuxExec

open Clu Clu.Mux.Exec

/-! ## The exec machine: `u64` numbers

agent-rs keeps the machine's times, offsets and cap as `u64` and its exit
codes and signals as `u32`; the spec's are `Nat`. The map from Rust is the
inclusion, injective, so a binding comparing the two compares everything. What
it could lose is a number past `u64::MAX`, which Rust cannot hold: every time
the machine arms or promises is at most `u64::MAX` when the deadline is, every
offset is at most the cap, and the saturating sums are Rust's own
(`satAdd`). -/

theorem satAdd_le (a b : Nat) : satAdd a b ≤ u64Max := Nat.min_le_right _ _

/-- Every wake the driver arms fits a `u64`. -/
theorem nextWake_fits {cfg : Cfg} {s : St} (hd : cfg.deadline ≤ u64Max) {w : Nat}
    (h : nextWake cfg s = some w) : w ≤ u64Max := by
  unfold nextWake at h
  split at h
  · split at h
    · simp only [Option.some.injEq] at h; subst h
      exact Nat.le_trans (Nat.min_le_left _ _) (satAdd_le _ _)
    · simp only [Option.some.injEq] at h; subst h; exact hd
  · simp only [Option.some.injEq] at h; subst h
    unfold stopEnd; split
    · exact Nat.le_trans (Nat.min_le_left _ _) (satAdd_le _ _)
    · exact satAdd_le _ _
  · simp only [Option.some.injEq] at h; subst h; exact satAdd_le _ _
  · cases h

/-- Every end the machine promises fits a `u64`. -/
theorem endBy_fits {cfg : Cfg} {s : St} {b : Nat} (h : endBy cfg s = some b) : b ≤ u64Max := by
  unfold endBy at h
  split at h
  · split at h
    · simp only [Option.some.injEq] at h; subst h
      exact Nat.le_trans (Nat.min_le_left _ _) (satAdd_le _ _)
    · simp only [Option.some.injEq] at h; subst h; exact satAdd_le _ _
  · simp only [Option.some.injEq] at h; subst h
    unfold stopEnd; split
    · exact Nat.le_trans (Nat.min_le_left _ _) (satAdd_le _ _)
    · exact satAdd_le _ _
  · simp only [Option.some.injEq] at h; subst h; exact satAdd_le _ _
  · cases h

/-- `u32::MAX`: an exit code or a signal number in Rust. -/
def u32Max : Nat := 4294967295

/-- The REMOTE_EXEC exit code fits a `u32` on the reachable domain — exit
codes are `u32`s, and a signal is at most 64 (Linux's `SIGRTMAX`; macOS
stops at 31) — so Rust's `128u32.saturating_add(s)` never saturates there and
agrees with the spec's `128 + s`. -/
theorem remoteExec_code_fits (o : Outcome) (hc : ∀ c, o = .exited c → c ≤ u32Max)
    (hs : ∀ s, o = .signaled s → s ≤ 64) : (remoteExec o).2 ≤ u32Max := by
  cases o with
  | exited c => cases c with
    | zero => simp [remoteExec, u32Max]
    | succ n => simpa [remoteExec] using hc _ rfl
  | signaled s => have := hs s rfl; simp only [remoteExec, u32Max]; omega
  | timedOut => simp [remoteExec, u32Max]
  | cancelled => simp [remoteExec, u32Max]
  | spawnFailed e => simp [remoteExec, u32Max]

/-- Every offset, and so every chunk's end, is at most the cap. -/
theorem off_fits (cfg : Cfg) (es : List (Event × Nat)) : (run cfg St.start es).1.off ≤ cfg.cap :=
  (inv_run (start_inv cfg) es).off_le

end Clu.Conformance.MuxExec
