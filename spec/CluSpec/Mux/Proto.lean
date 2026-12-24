import CluSpec.Prelude.Bytes
import CluSpec.Prelude.Utf8
import CluSpec.Wire.Frame

/-!
# sessiond loopback protocol

Executable spec of the agent ↔ sessiond protocol in `clud_mux`
(agent-rs/crates/clud-mux/src): the frame codec (`proto.rs` `encode` /
`decode`), the version window and per-frame gates (`is_compatible`,
`supports_*`), the client's emission gate (`client.rs` `frame_for`), its reply
routing (`req_of`), and which reply the daemon sends for each request
(`daemon.rs` `dispatch`).

**Envelope.** Every frame is `Clu.Wire.Frame`'s envelope `[len:4 BE][op:1][fields]`,
where `len` counts the op byte and the fields, capped at `MAX_FRAME` = 8 MiB.
`decode` is `Clu.Wire.Frame.parse maxFrame` followed by the per-op field
grammar, so it inherits that envelope's checks and their order.

**Field grammar.** Each op has a `Layout`: closed fields, whose extent their
own bytes fix (`u8`, `u16`, `u32`, `u64`, a `u16`-prefixed UTF-8 string, a
counted list of strings, EXIT's flagged exit code, CREATE_ENV's pairs, LIST's
entries, EXEC_LIST's rows), then at most one open field that runs to the end
of the body: a raw tail (WRITE, BYTES, DATA, EXEC_PAGE_DATA, EXEC_WATCHING,
EXEC_CHUNK),
HELLO_OK's optional `build_version` (v5), or ENTRIES' optional v7 extension
block and the optional v9 stall block after it. Every layout starts with the
`u32` correlation id `req`. Bytes after the last field of a layout without an
open field are ignored, and so are bytes after a whole optional block: that is
how a v4 reader skips v5's `build_version`, a v6 reader v7's extension block,
and a v7 or v8 reader v9's stall block.

**Strings** are `Bytes` that must be well-formed UTF-8 (`validUtf8`, Rust's
`String::from_utf8`). A frame over `Bytes` can hold an invalid string; a Rust
`MuxFrame` cannot, and `Clu.Conformance.Mux` carries that as a subtype.

**Numbers** use the fixed-width types of the Rust fields. EXIT's `i32` code is
carried as its two's-complement bits (`UInt32`; Rust `as u32` / `as i32`).
-/

namespace Clu.Mux.Proto

open Clu

/-! ## Constants -/

/-- `MAX_FRAME`: the largest body (`op` onward) either side accepts. -/
def maxFrame : Nat := 8 * 1024 * 1024

/-- `PROTO_VERSION`: the protocol this build speaks. v8 adds the exec op, v9
LIST's stall block, v10 SET_COLORS (a one-way request: a viewer's current
terminal foreground/background, for the session's grid to answer a program's
OSC 10/11 colour queries — see `agent-rs/crates/clud-mux/src/query.rs`), v11
LIST_PIDS/PID_ENTRIES (a request/reply pair: every live session's and exec's
pid, by name/id, for the agent's task roster — a brand-new op rather than a
new block on LIST/EXEC_LIST, so the heavily-proven ENTRIES/EXEC_ENTRIES
layouts are untouched; see `agent-rs/crates/clud-bin/src/tasks_roster/`). -/
def protoVersion : Nat := 11

/-- `MIN_COMPAT_VERSION`: the oldest daemon protocol this build adopts. -/
def minCompat : Nat := 3

/-- `STALL_UNKNOWN`: the v9 stall a daemon sends for a row it could not
measure on this LIST (its stall probe batch overran its budget). Unknown, not
0; the codec carries it like any other `u64`, and the reader keeps what it
last knew. -/
def stallUnknown : UInt64 := 18446744073709551615

/-! ## Frames -/

/-- One LIST row: `(name, attached, created_ms, cwd)`. -/
structure Entry where
  name : Bytes
  attached : Bool
  createdMs : UInt64
  cwd : Bytes
  deriving DecidableEq, Repr

/-- v7: what a LIST row adds (`EntryExt`), carried in a block after the rows
so that a v6 reader, which stops after them, still reads the reply. `fg` is the
name of the terminal's foreground process-group leader, `activityAt` the
wall-clock millisecond of the session's last output byte, `fgCwd` the leader's
working directory; empty or 0 when the daemon could not tell. -/
structure Ext where
  fg : Bytes
  activityAt : UInt64
  fgCwd : Bytes
  deriving DecidableEq, Repr

/-- v8: one EXEC_LIST row (`ExecRow`): a running or recently ended exec. Execs
are listed here and never in the session LIST. `mode` 0 pipe / 1 terminal;
`state` 0 running / 1 ended; `outcome` and `code` say how an ended one ended. -/
structure ExecRow where
  id : Bytes
  program : Bytes
  mode : UInt8
  state : UInt8
  startedMs : UInt64
  emitted : UInt64
  first : UInt64
  watchers : UInt32
  outcome : UInt8
  code : UInt32
  deriving DecidableEq, Repr

/-- `MuxFrame`, constructor for variant and field for field, in the Rust
declaration order. `req` is the correlation id; the one-way requests and the
events have none (they are written with `req = 0`). -/
inductive Frame
  | hello (req version : UInt32)
  | create (req : UInt32) (name cwd : Bytes) (cols rows : UInt16)
  | attach (req : UInt32) (name : Bytes) (index : UInt8) (cols rows : UInt16) (connId : Bytes)
      (binding : Bool)
  | write (name data connId : Bytes)
  | resize (name : Bytes) (cols rows : UInt16) (connId : Bytes)
  /- v10: a viewer's current terminal palette, one-way. The most recent
  report for a name replaces whatever the session had. -/
  | setColors (name : Bytes) (fgR fgG fgB bgR bgG bgB : UInt8)
  /- v11: every live session's and exec's pid, by name/id — the agent's
  task-roster read. A brand-new request/reply pair, never a block on
  LIST/EXEC_LIST. -/
  | listPids (req : UInt32)
  | detach (name : Bytes)
  | detachViewer (name connId : Bytes)
  | kill (req : UInt32) (name : Bytes)
  | list (req : UInt32)
  | capture (req : UInt32) (name : Bytes)
  | has (req : UInt32) (name : Bytes)
  | isAttached (req : UInt32) (name : Bytes)
  | drainRing (req : UInt32) (name : Bytes)
  | shutdown (req : UInt32)
  | helloOk (req version pid sessions : UInt32) (buildVersion : Option Bytes)
  | createEnv (req : UInt32) (name cwd : Bytes) (cols rows : UInt16) (env : List (Bytes × Bytes))
  | upgrade (req : UInt32)
  | upgradeResult (req : UInt32) (ok : Bool) (error : Bytes)
  | bool (req : UInt32) (ok : Bool)
  | bytes (req : UInt32) (ok : Bool) (data : Bytes)
  /- v9: `stall`, one `u64` per row after the v7 block: how long, in ms, typed input
  has sat unread in that terminal in raw mode (0 when it has not). -/
  | entries (req : UInt32) (entries : List Entry) (ext : Option (List Ext))
      (stall : Option (List UInt64))
  | ok (req : UInt32)
  | data (index : UInt8) (data : Bytes)
  | exit (name : Bytes) (index : UInt8) (code : Option UInt32)
  | size (index : UInt8) (name : Bytes) (cols rows : UInt16) (viewers : UInt32)
  /- v8: the exec op. -/
  | execStart (req : UInt32) (id : Bytes) (mode flags : UInt8) (cols rows : UInt16)
      (timeout killGrace drainGrace : UInt64) (program : Bytes) (args : List Bytes) (cwd : Bytes)
      (env : List (Bytes × Bytes))
  | execPage (req : UInt32) (id : Bytes) (off : UInt64) (maxLen : UInt32)
  | execWatch (req : UInt32) (id : Bytes)
  | execUnwatch (id : Bytes)
  | execCancel (req : UInt32) (id : Bytes)
  | execList (req : UInt32)
  | execText (req : UInt32) (id : Bytes) (lines : UInt32) (join : Bool)
  | execStarted (req : UInt32) (ok : Bool) (error : Bytes)
  | execPageData (req : UInt32) (found : Bool) (first emitted : UInt64) (ended : Bool)
      (start : UInt64) (data : Bytes)
  | execWatching (req : UInt32) (ok : Bool) (fromOff : UInt64) (redraw : Bytes)
  | execEntries (req : UInt32) (execs : List ExecRow)
  /- v11: LIST_PIDS' reply — every live session's pid by name, then every
  live exec's pid by id. `0` ⇒ no live pid (reaped, or never known). -/
  | pidEntries (req : UInt32) (sessionPids : List (Bytes × UInt32))
      (execPids : List (Bytes × UInt32))
  | execChunk (id : Bytes) (off : UInt64) (data : Bytes)
  | execEnd (id : Bytes) (outcome : UInt8) (code : UInt32) (total : UInt64) (complete : Bool)
      (error : Bytes)
  deriving DecidableEq, Repr

/-! ## Field grammar -/

/-- A closed field: its own bytes fix where it ends. -/
inductive Field
  | u8 | u16 | u32 | u64
  /-- `u16` length, then that many bytes of UTF-8. -/
  | str
  /-- EXEC_START's arguments: a `u16` count, then that many `str`. -/
  | strs
  /-- EXIT's code: a `u8` flag, then a `u32` when the flag is nonzero. -/
  | code
  /-- CREATE_ENV's env: a `u16` count, then that many `(str, str)`. -/
  | pairs
  /-- LIST's rows: a `u16` count, then that many `(str, u8, u64, str)`. -/
  | entries
  /-- EXEC_LIST's rows: a `u16` count, then that many
  `(str, str, u8, u8, u64, u64, u64, u32, u8, u32)`. -/
  | execs
  /-- PID_ENTRIES' rows: a `u16` count, then that many `(str, u32)`. -/
  | pidPairs
  deriving DecidableEq, Repr

/-- An open field: it runs to the end of the body. -/
inductive Last
  /-- Raw bytes, verbatim. -/
  | tail
  /-- HELLO_OK's `build_version`: absent when the body ends, a string otherwise. -/
  | optStr
  /-- ENTRIES' v7 block: absent when the body ends, otherwise a `u16` count
  then that many `(str, u64, str)`. What a v7 or v8 peer reads. -/
  | optExts
  /-- ENTRIES' v7 block, then its v9 stall block: absent when the body ends,
  otherwise the v7 block, then — absent when the body ends there — a `u16`
  count and that many `u64`. -/
  | optExtsStall
  deriving DecidableEq, Repr

structure Layout where
  fields : List Field
  last : Option Last
  deriving DecidableEq, Repr

inductive Val
  | u8 (x : UInt8)
  | u16 (x : UInt16)
  | u32 (x : UInt32)
  | u64 (x : UInt64)
  | str (s : Bytes)
  | strs (ss : List Bytes)
  | code (c : Option UInt32)
  | pairs (ps : List (Bytes × Bytes))
  | entries (es : List Entry)
  | execs (xs : List ExecRow)
  | pidPairs (ps : List (Bytes × UInt32))
  deriving DecidableEq, Repr

inductive LastVal
  | tail (b : Bytes)
  | optStr (s : Option Bytes)
  | optExts (x : Option (List Ext))
  | optExtsStall (x : Option (List Ext)) (s : Option (List UInt64))
  deriving DecidableEq, Repr

def Val.kind : Val → Field
  | .u8 _ => .u8 | .u16 _ => .u16 | .u32 _ => .u32 | .u64 _ => .u64 | .str _ => .str
  | .strs _ => .strs | .code _ => .code | .pairs _ => .pairs | .entries _ => .entries
  | .execs _ => .execs | .pidPairs _ => .pidPairs

def LastVal.kind : LastVal → Last
  | .tail _ => .tail | .optStr _ => .optStr | .optExts _ => .optExts
  | .optExtsStall _ _ => .optExtsStall

/-! ## The op table -/

/-- Who sends an op, and whether it is answered. -/
inductive Class
  /-- client → daemon, answered by exactly one reply carrying its `req`. -/
  | request
  /-- client → daemon, never answered; `req` is written 0 and not read. -/
  | oneWay
  /-- daemon → client, carrying the `req` of the request it answers. -/
  | reply
  /-- daemon → every client, unsolicited; `req` is written 0 and not read. -/
  | event
  deriving DecidableEq, Repr

structure OpInfo where
  cls : Class
  /-- The protocol version that introduced this op's current layout. Below
  `minCompat` a layout may differ (ATTACH gained `binding` in v3, a LIST row
  `cwd` in v2). The only decoding claims there are for HELLO_OK from v1
  (`helloOk_read_before_v5`) and ENTRIES from v2 (`entries_read_before_v7`). -/
  since : Nat
  layout : Layout
  /-- For a request: the op of the reply the daemon sends. -/
  reply : Option UInt8
  deriving DecidableEq, Repr

/-- The op table, field order as on the wire. -/
def opInfo : UInt8 → Option OpInfo
  | 0x01 => some ⟨.request, 1, ⟨[.u32, .u32], none⟩, some 0x81⟩
  | 0x02 => some ⟨.request, 1, ⟨[.u32, .u16, .u16, .str, .str], none⟩, some 0x82⟩
  | 0x03 => some ⟨.request, 3, ⟨[.u32, .u8, .u16, .u16, .u8, .str, .str], none⟩, some 0x82⟩
  | 0x04 => some ⟨.oneWay, 1, ⟨[.u32, .str], some .tail⟩, none⟩
  | 0x05 => some ⟨.oneWay, 1, ⟨[.u32, .u16, .u16, .str, .str], none⟩, none⟩
  | 0x06 => some ⟨.oneWay, 1, ⟨[.u32, .str], none⟩, none⟩
  | 0x07 => some ⟨.oneWay, 1, ⟨[.u32, .str, .str], none⟩, none⟩
  | 0x08 => some ⟨.request, 1, ⟨[.u32, .str], none⟩, some 0x85⟩
  | 0x09 => some ⟨.request, 1, ⟨[.u32], none⟩, some 0x84⟩
  | 0x0a => some ⟨.request, 1, ⟨[.u32, .str], none⟩, some 0x83⟩
  | 0x0b => some ⟨.request, 1, ⟨[.u32, .str], none⟩, some 0x82⟩
  | 0x0c => some ⟨.request, 1, ⟨[.u32, .str], none⟩, some 0x82⟩
  | 0x0d => some ⟨.request, 1, ⟨[.u32, .str], none⟩, some 0x83⟩
  | 0x0e => some ⟨.request, 1, ⟨[.u32], none⟩, some 0x85⟩
  | 0x0f => some ⟨.oneWay, 4, ⟨[.u32, .str, .str], some .tail⟩, none⟩
  | 0x10 => some ⟨.request, 5, ⟨[.u32], none⟩, some 0x86⟩
  | 0x11 => some ⟨.request, 6, ⟨[.u32, .u16, .u16, .str, .str, .pairs], none⟩, some 0x82⟩
  | 0x12 => some ⟨.request, 8, ⟨[.u32, .str, .u8, .u8, .u16, .u16, .u64, .u64, .u64, .str, .strs,
      .str, .pairs], none⟩, some 0x87⟩
  | 0x13 => some ⟨.request, 8, ⟨[.u32, .str, .u64, .u32], none⟩, some 0x88⟩
  | 0x14 => some ⟨.request, 8, ⟨[.u32, .str], none⟩, some 0x89⟩
  | 0x15 => some ⟨.oneWay, 8, ⟨[.u32, .str], none⟩, none⟩
  | 0x16 => some ⟨.request, 8, ⟨[.u32, .str], none⟩, some 0x82⟩
  | 0x17 => some ⟨.request, 8, ⟨[.u32], none⟩, some 0x8a⟩
  | 0x18 => some ⟨.request, 8, ⟨[.u32, .str, .u32, .u8], none⟩, some 0x83⟩
  | 0x19 => some ⟨.oneWay, 10,
      ⟨[.u32, .u8, .u8, .u8, .u8, .u8, .u8, .str], none⟩, none⟩
  | 0x1a => some ⟨.request, 11, ⟨[.u32], none⟩, some 0x8c⟩
  | 0x81 => some ⟨.reply, 1, ⟨[.u32, .u32, .u32, .u32], some .optStr⟩, none⟩
  | 0x82 => some ⟨.reply, 1, ⟨[.u32, .u8], none⟩, none⟩
  | 0x83 => some ⟨.reply, 1, ⟨[.u32, .u8], some .tail⟩, none⟩
  | 0x84 => some ⟨.reply, 2, ⟨[.u32, .entries], some .optExtsStall⟩, none⟩
  | 0x85 => some ⟨.reply, 1, ⟨[.u32], none⟩, none⟩
  | 0x86 => some ⟨.reply, 5, ⟨[.u32, .u8, .str], none⟩, none⟩
  | 0x87 => some ⟨.reply, 8, ⟨[.u32, .u8, .str], none⟩, none⟩
  | 0x88 => some ⟨.reply, 8, ⟨[.u32, .u8, .u64, .u64, .u8, .u64], some .tail⟩, none⟩
  | 0x89 => some ⟨.reply, 8, ⟨[.u32, .u8, .u64], some .tail⟩, none⟩
  | 0x8a => some ⟨.reply, 8, ⟨[.u32, .execs], none⟩, none⟩
  | 0x8c => some ⟨.reply, 11, ⟨[.u32, .pidPairs, .pidPairs], none⟩, none⟩
  | 0xe0 => some ⟨.event, 1, ⟨[.u32, .u8], some .tail⟩, none⟩
  | 0xe1 => some ⟨.event, 1, ⟨[.u32, .u8, .code, .str], none⟩, none⟩
  | 0xe2 => some ⟨.event, 1, ⟨[.u32, .u8, .u16, .u16, .u32, .str], none⟩, none⟩
  | 0xe3 => some ⟨.event, 8, ⟨[.u32, .str, .u64], some .tail⟩, none⟩
  | 0xe4 => some ⟨.event, 8, ⟨[.u32, .str, .u8, .u32, .u64, .u8, .str], none⟩, none⟩
  | _ => none

/-- Every op byte the table allocates. -/
def allOps : List UInt8 :=
  [0x01, 0x02, 0x03, 0x04, 0x05, 0x06, 0x07, 0x08, 0x09, 0x0a, 0x0b, 0x0c, 0x0d, 0x0e, 0x0f,
   0x10, 0x11, 0x12, 0x13, 0x14, 0x15, 0x16, 0x17, 0x18, 0x19, 0x1a, 0x81, 0x82, 0x83, 0x84, 0x85,
   0x86, 0x87, 0x88, 0x89, 0x8a, 0x8c, 0xe0, 0xe1, 0xe2, 0xe3, 0xe4]

/-- The v8 exec requests: the ops a client sends only once HELLO says v8. -/
def execOps : List UInt8 := [0x12, 0x13, 0x14, 0x15, 0x16, 0x17, 0x18]

/-- The current decoder's layouts. -/
def layout (op : UInt8) : Option Layout := (opInfo op).map (·.layout)

/-- The version that appended an open field to a layout older than it:
HELLO_OK's `build_version` (v5) and ENTRIES' extension block (v7). A peer below
it reads the layout without that field. 0 for every other op. -/
def openSince : UInt8 → Nat
  | 0x81 => 5
  | 0x84 => 7
  | _ => 0

/-- The version that gave an open field its current form after an older one:
ENTRIES' stall block (v9), after its v7 block. From `openSince` up to it, a peer
reads the v7 block alone (`Last.optExts`). 0 for every other op. -/
def stallSince : UInt8 → Nat
  | 0x84 => 9
  | _ => 0

/-- The layouts a peer speaking protocol `v` (3 ≤ v ≤ 11) decodes with: an op
newer than `v` is unknown to it (so a v7 peer rejects every exec frame), before
`openSince op` a layout ends before its open field (HELLO_OK at `sessions`
before v5, ENTRIES after its rows before v7), and before `stallSince op` ENTRIES
ends after its v7 block. -/
def layoutAt (v : Nat) (op : UInt8) : Option Layout :=
  match opInfo op with
  | none => none
  | some i =>
    if i.since ≤ v then
      if v < openSince op then some ⟨i.layout.fields, none⟩
      else if v < stallSince op then some ⟨i.layout.fields, some .optExts⟩
      else some i.layout
    else none

/-! ## Encoding -/

def bool8 (b : Bool) : UInt8 := if b then 1 else 0

/-- The op byte `encode` writes. WRITE is two ops: an empty `conn_id` keeps the
v3 opcode `0x04`, a non-empty one is `0x0f`. -/
def Frame.op : Frame → UInt8
  | .hello .. => 0x01 | .create .. => 0x02 | .attach .. => 0x03
  | .write _ _ c => if c.isEmpty then 0x04 else 0x0f
  | .resize .. => 0x05 | .setColors .. => 0x19 | .listPids .. => 0x1a
  | .detach .. => 0x06 | .detachViewer .. => 0x07 | .kill .. => 0x08
  | .list .. => 0x09 | .capture .. => 0x0a | .has .. => 0x0b | .isAttached .. => 0x0c
  | .drainRing .. => 0x0d | .shutdown .. => 0x0e | .upgrade .. => 0x10 | .createEnv .. => 0x11
  | .helloOk .. => 0x81 | .bool .. => 0x82 | .bytes .. => 0x83 | .entries .. => 0x84
  | .ok _ => 0x85 | .upgradeResult .. => 0x86
  | .data .. => 0xe0 | .exit .. => 0xe1 | .size .. => 0xe2
  | .execStart .. => 0x12 | .execPage .. => 0x13 | .execWatch .. => 0x14
  | .execUnwatch .. => 0x15 | .execCancel .. => 0x16 | .execList .. => 0x17
  | .execText .. => 0x18 | .execStarted .. => 0x87 | .execPageData .. => 0x88
  | .execWatching .. => 0x89 | .execEntries .. => 0x8a | .pidEntries .. => 0x8c
  | .execChunk .. => 0xe3
  | .execEnd .. => 0xe4

/-- The field values `encode` writes, in wire order: the closed fields, then
the open one. One-way requests and events write `req = 0`. -/
def Frame.vals : Frame → List Val × Option LastVal
  | .hello q v => ([.u32 q, .u32 v], none)
  | .create q n c co ro => ([.u32 q, .u16 co, .u16 ro, .str n, .str c], none)
  | .attach q n i co ro cid b =>
    ([.u32 q, .u8 i, .u16 co, .u16 ro, .u8 (bool8 b), .str n, .str cid], none)
  | .write n d c =>
    if c.isEmpty then ([.u32 0, .str n], some (.tail d))
    else ([.u32 0, .str c, .str n], some (.tail d))
  | .resize n co ro c => ([.u32 0, .u16 co, .u16 ro, .str n, .str c], none)
  | .setColors n fgR fgG fgB bgR bgG bgB =>
    ([.u32 0, .u8 fgR, .u8 fgG, .u8 fgB, .u8 bgR, .u8 bgG, .u8 bgB, .str n], none)
  | .listPids q => ([.u32 q], none)
  | .detach n => ([.u32 0, .str n], none)
  | .detachViewer n c => ([.u32 0, .str n, .str c], none)
  | .kill q n => ([.u32 q, .str n], none)
  | .list q => ([.u32 q], none)
  | .capture q n => ([.u32 q, .str n], none)
  | .has q n => ([.u32 q, .str n], none)
  | .isAttached q n => ([.u32 q, .str n], none)
  | .drainRing q n => ([.u32 q, .str n], none)
  | .shutdown q => ([.u32 q], none)
  | .helloOk q v p s bv => ([.u32 q, .u32 v, .u32 p, .u32 s], some (.optStr bv))
  | .createEnv q n c co ro env => ([.u32 q, .u16 co, .u16 ro, .str n, .str c, .pairs env], none)
  | .upgrade q => ([.u32 q], none)
  | .upgradeResult q b e => ([.u32 q, .u8 (bool8 b), .str e], none)
  | .bool q b => ([.u32 q, .u8 (bool8 b)], none)
  | .bytes q b d => ([.u32 q, .u8 (bool8 b)], some (.tail d))
  | .entries q es x s => ([.u32 q, .entries es], some (.optExtsStall x s))
  | .ok q => ([.u32 q], none)
  | .data i d => ([.u32 0, .u8 i], some (.tail d))
  | .exit n i c => ([.u32 0, .u8 i, .code c, .str n], none)
  | .size i n co ro v => ([.u32 0, .u8 i, .u16 co, .u16 ro, .u32 v, .str n], none)
  | .execStart q i m fl co ro t k d p a c e =>
    ([.u32 q, .str i, .u8 m, .u8 fl, .u16 co, .u16 ro, .u64 t, .u64 k, .u64 d, .str p, .strs a,
      .str c, .pairs e], none)
  | .execPage q i o mx => ([.u32 q, .str i, .u64 o, .u32 mx], none)
  | .execWatch q i => ([.u32 q, .str i], none)
  | .execUnwatch i => ([.u32 0, .str i], none)
  | .execCancel q i => ([.u32 q, .str i], none)
  | .execList q => ([.u32 q], none)
  | .execText q i l j => ([.u32 q, .str i, .u32 l, .u8 (bool8 j)], none)
  | .execStarted q b e => ([.u32 q, .u8 (bool8 b), .str e], none)
  | .execPageData q b f em en st d =>
    ([.u32 q, .u8 (bool8 b), .u64 f, .u64 em, .u8 (bool8 en), .u64 st], some (.tail d))
  | .execWatching q b f r => ([.u32 q, .u8 (bool8 b), .u64 f], some (.tail r))
  | .execEntries q xs => ([.u32 q, .execs xs], none)
  | .pidEntries q ss es => ([.u32 q, .pidPairs ss, .pidPairs es], none)
  | .execChunk i o d => ([.u32 0, .str i, .u64 o], some (.tail d))
  | .execEnd i k c t b e => ([.u32 0, .str i, .u8 k, .u32 c, .u64 t, .u8 (bool8 b), .str e], none)

def wrStr (s : Bytes) : Bytes := u16be s.length ++ s

def wrPairs : List (Bytes × Bytes) → Bytes
  | [] => []
  | (k, v) :: ps => wrStr k ++ (wrStr v ++ wrPairs ps)

def wrEntry (e : Entry) : Bytes :=
  wrStr e.name ++ (bool8 e.attached :: (u64be e.createdMs.toNat ++ wrStr e.cwd))

def wrEntries : List Entry → Bytes
  | [] => []
  | e :: es => wrEntry e ++ wrEntries es

def wrStrs : List Bytes → Bytes
  | [] => []
  | s :: ss => wrStr s ++ wrStrs ss

/-- An EXEC_LIST row's fixed-width part, after its two strings: 35 bytes. -/
def wrExecFixed (x : ExecRow) : Bytes :=
  x.mode :: (x.state :: (u64be x.startedMs.toNat ++ (u64be x.emitted.toNat ++
    (u64be x.first.toNat ++ (u32be x.watchers.toNat ++ (x.outcome :: u32be x.code.toNat))))))

def wrExecRow (x : ExecRow) : Bytes := wrStr x.id ++ (wrStr x.program ++ wrExecFixed x)

def wrExecRows : List ExecRow → Bytes
  | [] => []
  | x :: xs => wrExecRow x ++ wrExecRows xs

/-- One PID_ENTRIES row: a name/id string, then its pid as a plain `u32`. -/
def wrPidPair (p : Bytes × UInt32) : Bytes := wrStr p.1 ++ u32be p.2.toNat

def wrPidPairs : List (Bytes × UInt32) → Bytes
  | [] => []
  | p :: ps => wrPidPair p ++ wrPidPairs ps

def wrExt (x : Ext) : Bytes := wrStr x.fg ++ (u64be x.activityAt.toNat ++ wrStr x.fgCwd)

def wrExts : List Ext → Bytes
  | [] => []
  | x :: xs => wrExt x ++ wrExts xs

def wrStalls : List UInt64 → Bytes
  | [] => []
  | x :: xs => u64be x.toNat ++ wrStalls xs

def Val.wr : Val → Bytes
  | .u8 x => [x]
  | .u16 x => u16be x.toNat
  | .u32 x => u32be x.toNat
  | .u64 x => u64be x.toNat
  | .str s => wrStr s
  | .strs ss => u16be ss.length ++ wrStrs ss
  | .code none => [0]
  | .code (some c) => 1 :: u32be c.toNat
  | .pairs ps => u16be ps.length ++ wrPairs ps
  | .entries es => u16be es.length ++ wrEntries es
  | .execs xs => u16be xs.length ++ wrExecRows xs
  | .pidPairs ps => u16be ps.length ++ wrPidPairs ps

def wrVals : List Val → Bytes
  | [] => []
  | v :: vs => v.wr ++ wrVals vs

def LastVal.wr : LastVal → Bytes
  | .tail b => b
  | .optStr none => []
  | .optStr (some s) => wrStr s
  | .optExts none => []
  | .optExts (some xs) => u16be xs.length ++ wrExts xs
  /- A stall block without the v7 block is never written: `lenErr` refuses it. -/
  | .optExtsStall none _ => []
  | .optExtsStall (some xs) none => u16be xs.length ++ wrExts xs
  | .optExtsStall (some xs) (some ss) =>
    u16be xs.length ++ (wrExts xs ++ (u16be ss.length ++ wrStalls ss))

def wrLast : Option LastVal → Bytes
  | none => []
  | some l => l.wr

/-- Everything after the op byte. -/
def Frame.fieldBytes (f : Frame) : Bytes := wrVals f.vals.1 ++ wrLast f.vals.2

/-- The body: the op byte, then the fields. -/
def Frame.body (f : Frame) : Bytes := f.op :: f.fieldBytes

/-- The body length the header carries: the op byte and the fields. -/
def Frame.bodyLen (f : Frame) : Nat := f.fieldBytes.length + 1

/-- The frame on the wire, lengths taken as they are. `encodeChecked` is the
encoder a sender runs; this is its output when it accepts. -/
def encode (f : Frame) : Bytes := Clu.Wire.Frame.encode f.op f.fieldBytes

/-- WRITE as protocol v3 lays it out, `[len][0x04][req = 0][u16 |name|][name][data]`
with `len = 7 + |name| + |data|`: the frame a v3 daemon reads. -/
def v3Write (name data : Bytes) : Bytes :=
  u32be (7 + name.length + data.length) ++ [0x04, 0, 0, 0, 0] ++ u16be name.length ++ name ++ data

/-- What a frame decodes to when `junk` follows its fields inside the body: a
raw tail takes it as data; after any other layout it is ignored (after an
absent optional field it is read as that field instead: see `decode_trailing`). -/
def Frame.absorb (f : Frame) (junk : Bytes) : Frame :=
  match f with
  | .write n d c => .write n (d ++ junk) c
  | .bytes q b d => .bytes q b (d ++ junk)
  | .data i d => .data i (d ++ junk)
  | .execPageData q b fi em en st d => .execPageData q b fi em en st (d ++ junk)
  | .execWatching q b fr r => .execWatching q b fr (r ++ junk)
  | .execChunk i o d => .execChunk i o (d ++ junk)
  | _ => f

def absorbLast : Option LastVal → Bytes → Option LastVal
  | some (.tail d), j => some (.tail (d ++ j))
  | lv, _ => lv

/-! ## Well-formedness and the checked encoder -/

/-- Why `encodeChecked` refuses a frame. -/
inductive EncErr
  /-- A string longer than its `u16` length prefix can say. -/
  | strTooLong (len : Nat)
  /-- More CREATE_ENV pairs or LIST rows than a `u16` count can say. -/
  | tooMany (count : Nat)
  /-- A body past `maxFrame`, which the receiver rejects as oversized. -/
  | oversized (len : Nat)
  /-- An ENTRIES with the v9 stall block but no v7 block: the receiver would
  read the stall block as the v7 block. -/
  | stallWithoutExt
  deriving DecidableEq, Repr

def strErr (s : Bytes) : Option EncErr :=
  if s.length < 65536 then none else some (.strTooLong s.length)

def countErr (n : Nat) : Option EncErr :=
  if n < 65536 then none else some (.tooMany n)

def pairsErr : List (Bytes × Bytes) → Option EncErr
  | [] => none
  | (k, v) :: ps => (strErr k).or ((strErr v).or (pairsErr ps))

def entriesErr : List Entry → Option EncErr
  | [] => none
  | e :: es => (strErr e.name).or ((strErr e.cwd).or (entriesErr es))

def extsErr : List Ext → Option EncErr
  | [] => none
  | x :: xs => (strErr x.fg).or ((strErr x.fgCwd).or (extsErr xs))

def strsErr : List Bytes → Option EncErr
  | [] => none
  | s :: ss => (strErr s).or (strsErr ss)

def execRowsErr : List ExecRow → Option EncErr
  | [] => none
  | x :: xs => (strErr x.id).or ((strErr x.program).or (execRowsErr xs))

def pidPairsErr : List (Bytes × UInt32) → Option EncErr
  | [] => none
  | p :: ps => (strErr p.1).or (pidPairsErr ps)

/-- The first length a `u16` prefix cannot carry, in wire order: a count is
checked before the items it counts. -/
def Val.lenErr : Val → Option EncErr
  | .str s => strErr s
  | .strs ss => (countErr ss.length).or (strsErr ss)
  | .execs xs => (countErr xs.length).or (execRowsErr xs)
  | .pairs ps => (countErr ps.length).or (pairsErr ps)
  | .entries es => (countErr es.length).or (entriesErr es)
  | .pidPairs ps => (countErr ps.length).or (pidPairsErr ps)
  | _ => none

def valsErr : List Val → Option EncErr
  | [] => none
  | v :: vs => v.lenErr.or (valsErr vs)

/-- The stall block's count, if there is one. -/
def stallErr : Option (List UInt64) → Option EncErr
  | none => none
  | some ss => countErr ss.length

def LastVal.lenErr : LastVal → Option EncErr
  | .optStr (some s) => strErr s
  | .optExts (some xs) => (countErr xs.length).or (extsErr xs)
  | .optExtsStall none (some _) => some .stallWithoutExt
  | .optExtsStall (some xs) s => (countErr xs.length).or ((extsErr xs).or (stallErr s))
  | _ => none

def lastErr : Option LastVal → Option EncErr
  | none => none
  | some l => l.lenErr

def Frame.lenErr (f : Frame) : Option EncErr := (valsErr f.vals.1).or (lastErr f.vals.2)

def pairsUtf8 : List (Bytes × Bytes) → Bool
  | [] => true
  | (k, v) :: ps => validUtf8 k && (validUtf8 v && pairsUtf8 ps)

def entriesUtf8 : List Entry → Bool
  | [] => true
  | e :: es => validUtf8 e.name && (validUtf8 e.cwd && entriesUtf8 es)

def extsUtf8 : List Ext → Bool
  | [] => true
  | x :: xs => validUtf8 x.fg && (validUtf8 x.fgCwd && extsUtf8 xs)

def strsUtf8 : List Bytes → Bool
  | [] => true
  | s :: ss => validUtf8 s && strsUtf8 ss

def execRowsUtf8 : List ExecRow → Bool
  | [] => true
  | x :: xs => validUtf8 x.id && (validUtf8 x.program && execRowsUtf8 xs)

def pidPairsUtf8 : List (Bytes × UInt32) → Bool
  | [] => true
  | p :: ps => validUtf8 p.1 && pidPairsUtf8 ps

def Val.utf8Ok : Val → Bool
  | .str s => validUtf8 s
  | .strs ss => strsUtf8 ss
  | .execs xs => execRowsUtf8 xs
  | .pairs ps => pairsUtf8 ps
  | .entries es => entriesUtf8 es
  | .pidPairs ps => pidPairsUtf8 ps
  | _ => true

def valsUtf8 : List Val → Bool
  | [] => true
  | v :: vs => v.utf8Ok && valsUtf8 vs

def LastVal.utf8Ok : LastVal → Bool
  | .optStr (some s) => validUtf8 s
  | .optExts (some xs) => extsUtf8 xs
  | .optExtsStall (some xs) _ => extsUtf8 xs
  | _ => true

def lastUtf8 : Option LastVal → Bool
  | none => true
  | some l => l.utf8Ok

/-- Every string field is well-formed UTF-8. A Rust `MuxFrame` always is: its
strings are `String`s. -/
def Frame.utf8Ok (f : Frame) : Bool := valsUtf8 f.vals.1 && lastUtf8 f.vals.2

/-- A frame the receiver decodes back to itself: every length fits its prefix,
every string is UTF-8, and the body is within `maxFrame`. -/
def Frame.WF (f : Frame) : Prop := f.lenErr = none ∧ f.utf8Ok = true ∧ f.bodyLen ≤ maxFrame

/-- Equality of encoder results is decidable, so a vector can pin one. -/
instance instDecidableEqExcept {ε α : Type} [DecidableEq ε] [DecidableEq α] :
    DecidableEq (Except ε α) := fun a b =>
  match a, b with
  | .ok x, .ok y =>
    if h : x = y then isTrue (h ▸ rfl) else isFalse (fun e => h (Except.ok.inj e))
  | .error x, .error y =>
    if h : x = y then isTrue (h ▸ rfl) else isFalse (fun e => h (Except.error.inj e))
  | .ok _, .error _ => isFalse (fun e => by cases e)
  | .error _, .ok _ => isFalse (fun e => by cases e)

/-- The sender's encoder (Rust `MuxFrame::encode`): refuses what the receiver
would reject or misread, and never truncates. Strings, counts and the stall
block's place are checked in wire order, then the body size. -/
def encodeChecked (f : Frame) : Except EncErr Bytes :=
  match f.lenErr with
  | some e => .error e
  | none => if maxFrame < f.bodyLen then .error (.oversized f.bodyLen) else .ok (encode f)

/-! ## Decoding -/

/-- A field reader's outcome: the value and the rest, too few bytes, or a
string that is not UTF-8. -/
inductive Res (α : Type) where
  | ok (a : α) (rest : Bytes)
  | trunc
  | bad
  deriving DecidableEq, Repr

def Res.bind {α β : Type} (x : Res α) (f : α → Bytes → Res β) : Res β :=
  match x with
  | .ok a r => f a r
  | .trunc => .trunc
  | .bad => .bad

def rdU8 : Bytes → Res UInt8
  | a :: r => .ok a r
  | [] => .trunc

def rdU16 : Bytes → Res UInt16
  | a :: b :: r => .ok (be16 a b).toUInt16 r
  | _ => .trunc

def rdU32 : Bytes → Res UInt32
  | a :: b :: c :: d :: r => .ok (be32 a b c d).toUInt32 r
  | _ => .trunc

def rdU64 : Bytes → Res UInt64
  | a :: b :: c :: d :: e :: f :: g :: h :: r => .ok (be64 a b c d e f g h).toUInt64 r
  | _ => .trunc

/-- The length is checked before the contents: a short string is truncated,
never bad. -/
def rdStr : Bytes → Res Bytes
  | a :: b :: r =>
    if r.length < be16 a b then .trunc
    else if validUtf8 (r.take (be16 a b)) then .ok (r.take (be16 a b)) (r.drop (be16 a b))
    else .bad
  | _ => .trunc

/-- Any nonzero flag means a code follows. -/
def rdCode : Bytes → Res (Option UInt32)
  | [] => .trunc
  | f :: r => if f = 0 then .ok none r else (rdU32 r).bind fun c r' => .ok (some c) r'

def rdPairs : Nat → Bytes → Res (List (Bytes × Bytes))
  | 0, b => .ok [] b
  | n + 1, b =>
    (rdStr b).bind fun k r =>
    (rdStr r).bind fun v r' =>
    (rdPairs n r').bind fun ps r'' => .ok ((k, v) :: ps) r''

/-- Any nonzero `attached` byte is true. -/
def rdEntries : Nat → Bytes → Res (List Entry)
  | 0, b => .ok [] b
  | n + 1, b =>
    (rdStr b).bind fun name r1 =>
    (rdU8 r1).bind fun att r2 =>
    (rdU64 r2).bind fun ms r3 =>
    (rdStr r3).bind fun cwd r4 =>
    (rdEntries n r4).bind fun es r5 => .ok (⟨name, att != 0, ms, cwd⟩ :: es) r5

def rdStrs : Nat → Bytes → Res (List Bytes)
  | 0, b => .ok [] b
  | n + 1, b =>
    (rdStr b).bind fun s r =>
    (rdStrs n r).bind fun ss r' => .ok (s :: ss) r'

/-- An EXEC_LIST row's fixed-width part: `mode state startedMs emitted first
watchers outcome code`. -/
def rdExecFixed (b : Bytes) :
    Res (UInt8 × UInt8 × UInt64 × UInt64 × UInt64 × UInt32 × UInt8 × UInt32) :=
  (rdU8 b).bind fun m r1 =>
  (rdU8 r1).bind fun st r2 =>
  (rdU64 r2).bind fun sm r3 =>
  (rdU64 r3).bind fun em r4 =>
  (rdU64 r4).bind fun fi r5 =>
  (rdU32 r5).bind fun w r6 =>
  (rdU8 r6).bind fun k r7 =>
  (rdU32 r7).bind fun c r8 => .ok (m, st, sm, em, fi, w, k, c) r8

/-- EXEC_LIST's rows: two strings, then the fixed part, per row. -/
def rdExecRows : Nat → Bytes → Res (List ExecRow)
  | 0, b => .ok [] b
  | n + 1, b =>
    (rdStr b).bind fun i r1 =>
    (rdStr r1).bind fun p r2 =>
    (rdExecFixed r2).bind fun t r3 =>
    (rdExecRows n r3).bind fun xs r4 =>
      .ok (⟨i, p, t.1, t.2.1, t.2.2.1, t.2.2.2.1, t.2.2.2.2.1, t.2.2.2.2.2.1, t.2.2.2.2.2.2.1,
        t.2.2.2.2.2.2.2⟩ :: xs) r4

/-- A PID_ENTRIES row: a string, then its pid as a plain `u32`. -/
def rdPidPairs : Nat → Bytes → Res (List (Bytes × UInt32))
  | 0, b => .ok [] b
  | n + 1, b =>
    (rdStr b).bind fun name r1 =>
    (rdU32 r1).bind fun pid r2 =>
    (rdPidPairs n r2).bind fun ps r3 => .ok ((name, pid) :: ps) r3

/-- An extension record's `fg` and `fgCwd` are strings like any other. -/
def rdExts : Nat → Bytes → Res (List Ext)
  | 0, b => .ok [] b
  | n + 1, b =>
    (rdStr b).bind fun fg r1 =>
    (rdU64 r1).bind fun act r2 =>
    (rdStr r2).bind fun cwd r3 =>
    (rdExts n r3).bind fun xs r4 => .ok (⟨fg, act, cwd⟩ :: xs) r4

def rdStalls : Nat → Bytes → Res (List UInt64)
  | 0, b => .ok [] b
  | n + 1, b =>
    (rdU64 b).bind fun x r =>
    (rdStalls n r).bind fun xs r' => .ok (x :: xs) r'

/-- The v9 stall block after a whole v7 block: absent only when no byte is
left, a `u16` count and that many `u64` otherwise. -/
def rdStallBlock : Bytes → Res (Option (List UInt64))
  | [] => .ok none []
  | a :: r =>
    (rdU16 (a :: r)).bind fun n r' =>
    (rdStalls n.toNat r').bind fun ss r'' => .ok (some ss) r''

def rdField : Field → Bytes → Res Val
  | .u8, b => (rdU8 b).bind fun x r => .ok (.u8 x) r
  | .u16, b => (rdU16 b).bind fun x r => .ok (.u16 x) r
  | .u32, b => (rdU32 b).bind fun x r => .ok (.u32 x) r
  | .u64, b => (rdU64 b).bind fun x r => .ok (.u64 x) r
  | .str, b => (rdStr b).bind fun s r => .ok (.str s) r
  | .strs, b => (rdU16 b).bind fun n r => (rdStrs n.toNat r).bind fun ss r' => .ok (.strs ss) r'
  | .code, b => (rdCode b).bind fun c r => .ok (.code c) r
  | .pairs, b => (rdU16 b).bind fun n r => (rdPairs n.toNat r).bind fun ps r' => .ok (.pairs ps) r'
  | .entries, b =>
    (rdU16 b).bind fun n r => (rdEntries n.toNat r).bind fun es r' => .ok (.entries es) r'
  | .execs, b =>
    (rdU16 b).bind fun n r => (rdExecRows n.toNat r).bind fun xs r' => .ok (.execs xs) r'
  | .pidPairs, b =>
    (rdU16 b).bind fun n r => (rdPidPairs n.toNat r).bind fun ps r' => .ok (.pidPairs ps) r'

def rdFields : List Field → Bytes → Res (List Val)
  | [], b => .ok [] b
  | f :: fs, b => (rdField f b).bind fun v r => (rdFields fs r).bind fun vs r' => .ok (v :: vs) r'

/-- The open field, if any, reads to the end of the body. Without one, the
bytes left over are ignored. An optional field (HELLO_OK's `build_version`,
ENTRIES' extension block, and its stall block after a whole extension block)
is absent only when no byte is left: a stray byte or a short field is a
truncated frame. Bytes after a present one are ignored, like bytes after a
closed layout. -/
def rdLast : Option Last → Bytes → Res (Option LastVal)
  | none, b => .ok none b
  | some .tail, b => .ok (some (.tail b)) []
  | some .optStr, [] => .ok (some (.optStr none)) []
  | some .optStr, a :: r => (rdStr (a :: r)).bind fun s r' => .ok (some (.optStr (some s))) r'
  | some .optExts, [] => .ok (some (.optExts none)) []
  | some .optExts, a :: r =>
    (rdU16 (a :: r)).bind fun n r' =>
    (rdExts n.toNat r').bind fun xs r'' => .ok (some (.optExts (some xs))) r''
  | some .optExtsStall, [] => .ok (some (.optExtsStall none none)) []
  | some .optExtsStall, a :: r =>
    (rdU16 (a :: r)).bind fun n r' =>
    (rdExts n.toNat r').bind fun xs r'' =>
    (rdStallBlock r'').bind fun s r3 => .ok (some (.optExtsStall (some xs) s)) r3

def Val.asU8 : Val → UInt8 | .u8 x => x | _ => 0
def Val.asU16 : Val → UInt16 | .u16 x => x | _ => 0
def Val.asU32 : Val → UInt32 | .u32 x => x | _ => 0
def Val.asU64 : Val → UInt64 | .u64 x => x | _ => 0
def Val.asStrs : Val → List Bytes | .strs ss => ss | _ => []
def Val.asExecs : Val → List ExecRow | .execs xs => xs | _ => []
def Val.asPidPairs : Val → List (Bytes × UInt32) | .pidPairs ps => ps | _ => []
def Val.asStr : Val → Bytes | .str s => s | _ => []
def Val.asCode : Val → Option UInt32 | .code c => c | _ => none
def Val.asPairs : Val → List (Bytes × Bytes) | .pairs ps => ps | _ => []
def Val.asEntries : Val → List Entry | .entries es => es | _ => []
def asTail : Option LastVal → Bytes | some (.tail b) => b | _ => []
def asOptStr : Option LastVal → Option Bytes | some (.optStr s) => s | _ => none
def asOptExts : Option LastVal → Option (List Ext)
  | some (.optExts x) => x | some (.optExtsStall x _) => x | _ => none
def asOptStall : Option LastVal → Option (List UInt64) | some (.optExtsStall _ s) => s | _ => none

/-- The frame an op's field values denote. A one-way request or an event
ignores the `req` it was sent with; a bool is any nonzero byte; WRITE_ATTR
(`0x0f`) is a WRITE whatever its `conn_id`. Only reached with values its op's
layout read. -/
def Frame.ofVals (op : UInt8) (vs : List Val) (lv : Option LastVal) : Frame :=
  let v (i : Nat) : Val := vs.getD i (.u8 0)
  match op with
  | 0x01 => .hello (v 0).asU32 (v 1).asU32
  | 0x02 => .create (v 0).asU32 (v 3).asStr (v 4).asStr (v 1).asU16 (v 2).asU16
  | 0x03 => .attach (v 0).asU32 (v 5).asStr (v 1).asU8 (v 2).asU16 (v 3).asU16 (v 6).asStr
      ((v 4).asU8 != 0)
  | 0x04 => .write (v 1).asStr (asTail lv) []
  | 0x05 => .resize (v 3).asStr (v 1).asU16 (v 2).asU16 (v 4).asStr
  | 0x19 => .setColors (v 7).asStr (v 1).asU8 (v 2).asU8 (v 3).asU8 (v 4).asU8 (v 5).asU8
      (v 6).asU8
  | 0x1a => .listPids (v 0).asU32
  | 0x06 => .detach (v 1).asStr
  | 0x07 => .detachViewer (v 1).asStr (v 2).asStr
  | 0x08 => .kill (v 0).asU32 (v 1).asStr
  | 0x09 => .list (v 0).asU32
  | 0x0a => .capture (v 0).asU32 (v 1).asStr
  | 0x0b => .has (v 0).asU32 (v 1).asStr
  | 0x0c => .isAttached (v 0).asU32 (v 1).asStr
  | 0x0d => .drainRing (v 0).asU32 (v 1).asStr
  | 0x0e => .shutdown (v 0).asU32
  | 0x0f => .write (v 2).asStr (asTail lv) (v 1).asStr
  | 0x10 => .upgrade (v 0).asU32
  | 0x11 => .createEnv (v 0).asU32 (v 3).asStr (v 4).asStr (v 1).asU16 (v 2).asU16 (v 5).asPairs
  | 0x81 => .helloOk (v 0).asU32 (v 1).asU32 (v 2).asU32 (v 3).asU32 (asOptStr lv)
  | 0x82 => .bool (v 0).asU32 ((v 1).asU8 != 0)
  | 0x83 => .bytes (v 0).asU32 ((v 1).asU8 != 0) (asTail lv)
  | 0x84 => .entries (v 0).asU32 (v 1).asEntries (asOptExts lv) (asOptStall lv)
  | 0x85 => .ok (v 0).asU32
  | 0x86 => .upgradeResult (v 0).asU32 ((v 1).asU8 != 0) (v 2).asStr
  | 0xe0 => .data (v 1).asU8 (asTail lv)
  | 0xe1 => .exit (v 3).asStr (v 1).asU8 (v 2).asCode
  | 0xe2 => .size (v 1).asU8 (v 5).asStr (v 2).asU16 (v 3).asU16 (v 4).asU32
  | 0x12 => .execStart (v 0).asU32 (v 1).asStr (v 2).asU8 (v 3).asU8 (v 4).asU16 (v 5).asU16
      (v 6).asU64 (v 7).asU64 (v 8).asU64 (v 9).asStr (v 10).asStrs (v 11).asStr (v 12).asPairs
  | 0x13 => .execPage (v 0).asU32 (v 1).asStr (v 2).asU64 (v 3).asU32
  | 0x14 => .execWatch (v 0).asU32 (v 1).asStr
  | 0x15 => .execUnwatch (v 1).asStr
  | 0x16 => .execCancel (v 0).asU32 (v 1).asStr
  | 0x17 => .execList (v 0).asU32
  | 0x18 => .execText (v 0).asU32 (v 1).asStr (v 2).asU32 ((v 3).asU8 != 0)
  | 0x87 => .execStarted (v 0).asU32 ((v 1).asU8 != 0) (v 2).asStr
  | 0x88 => .execPageData (v 0).asU32 ((v 1).asU8 != 0) (v 2).asU64 (v 3).asU64
      ((v 4).asU8 != 0) (v 5).asU64 (asTail lv)
  | 0x89 => .execWatching (v 0).asU32 ((v 1).asU8 != 0) (v 2).asU64 (asTail lv)
  | 0x8a => .execEntries (v 0).asU32 (v 1).asExecs
  | 0x8c => .pidEntries (v 0).asU32 (v 1).asPidPairs (v 2).asPidPairs
  | 0xe3 => .execChunk (v 1).asStr (v 2).asU64 (asTail lv)
  | 0xe4 => .execEnd (v 1).asStr (v 2).asU8 (v 3).asU32 (v 4).asU64 ((v 5).asU8 != 0) (v 6).asStr
  | _ => .list 0

/-- `MuxProtoError`. -/
inductive Err
  /-- The header's length is past `maxFrame`: decided from the header alone. -/
  | oversized (len : Nat)
  | unknownOp (op : UInt8)
  /-- A field ran past the body. Op 0 is a body too short for op and `req`. -/
  | truncated (op : UInt8)
  | badString (op : UInt8)
  deriving DecidableEq, Repr

/-- `decode`'s result: `Ok(None)`, `Err(e)`, or `Ok(Some((frame, consumed)))`. -/
inductive Decode
  | incomplete
  | error (e : Err)
  | frame (f : Frame) (consumed : Nat)
  deriving DecidableEq, Repr

/-- The fields after the op byte, under the layouts `lay`: `req` first (a body
shorter than op and `req` is `truncated 0` whatever the op), then the op's
layout; an op without one is unknown. -/
def decodeFieldsWith (lay : UInt8 → Option Layout) (op : UInt8) (fields : Bytes) :
    Except Err Frame :=
  if fields.length < 4 then .error (.truncated 0)
  else
    match lay op with
    | none => .error (.unknownOp op)
    | some L =>
      match rdFields L.fields fields with
      | .trunc => .error (.truncated op)
      | .bad => .error (.badString op)
      | .ok vs r =>
        match rdLast L.last r with
        | .trunc => .error (.truncated op)
        | .bad => .error (.badString op)
        | .ok lv _ => .ok (Frame.ofVals op vs lv)

def decodeWith (lay : UInt8 → Option Layout) (b : Bytes) : Decode :=
  match Clu.Wire.Frame.parse maxFrame b with
  | .incomplete => .incomplete
  | .error (.oversized n) => .error (.oversized n)
  | .error .emptyFrame => .error (.truncated 0)
  | .frame op fields c =>
    match decodeFieldsWith lay op fields with
    | .ok f => .frame f c
    | .error e => .error e

/-- `clud_mux::proto::decode`. -/
def decode (b : Bytes) : Decode := decodeWith layout b

/-- The decoder of a peer speaking protocol `v`, for `3 ≤ v ≤ 11`. -/
def decodeAt (v : Nat) (b : Bytes) : Decode := decodeWith (layoutAt v) b

/-! ## Versions -/

/-- `is_compatible`: the window of daemon protocols this build adopts. -/
def isCompatible (v : Nat) : Bool := minCompat ≤ v && v ≤ protoVersion

/-- `supports_attributed_write`. -/
def supportsAttributedWrite (v : Nat) : Bool := 4 ≤ v

/-- `supports_upgrade`. -/
def supportsUpgrade (v : Nat) : Bool := 5 ≤ v

/-- `supports_create_env`. -/
def supportsCreateEnv (v : Nat) : Bool := 6 ≤ v

/-- `supports_list_ext`: a daemon at `v` appends the v7 extension block to its
LIST reply. A reply-side gate: nothing a client sends depends on it (LIST is
the same request at every version), and `decode` reads whatever block is there;
it names the version from which the block is present. -/
def supportsListExt (v : Nat) : Bool := 7 ≤ v

/-- `supports_exec`: a daemon at `v` runs execs (the v8 EXEC_* ops). Below it
none is sent — there is no degraded form — and the agent runs the command in
process instead. -/
def supportsExec (v : Nat) : Bool := 8 ≤ v

/-- `supports_list_stall`: a daemon at `v` appends the v9 stall block to its
LIST reply, after the v7 block. A reply-side gate like `supportsListExt`. -/
def supportsListStall (v : Nat) : Bool := 9 ≤ v

/-- `supports_viewer_colors`: a daemon at `v` understands SET_COLORS. Below
it the client simply never reports a viewer's colours — the session's grid
then answers nothing to OSC 10/11, exactly the behaviour before v10. -/
def supportsViewerColors (v : Nat) : Bool := 10 ≤ v

/-- `supports_task_pids`: a daemon at `v` answers LIST_PIDS. Below it the
agent simply reports no pid for a session or an exec row, as it did before
v11. -/
def supportsTaskPids (v : Nat) : Bool := 11 ≤ v

/-- The version a client drives a daemon at: the daemon's own, clamped to this
build's. `hello` adopts only a daemon inside the window, where this is the
daemon's version; an adopter that keeps a newer daemon (`hello_accepting_newer`)
stores this clamp, since this build sends no frame it does not define. Every
per-frame gate reads the negotiated version. -/
def negotiated (daemonV : Nat) : Nat := min daemonV protoVersion

def Class.fromClient : Class → Bool
  | .request | .oneWay => true
  | _ => false

/-- The ops a daemon speaking protocol `v` accepts from a client: v3 knows
`01..0e`, v4 adds `0f`, v5 `10`, v6 `11`; v7 adds none (it extends a reply);
v8 adds the exec requests `12..18`; v9 adds none (it extends a reply again);
v10 adds `19` (SET_COLORS); v11 adds `1a` (LIST_PIDS). Any other op makes it
drop the connection (`UnknownOp`). A daemon newer than this build is modelled with this
build's table: a version bump only adds ops and never changes a layout
(proto.rs, the module doc), so a newer daemon reads every frame this build
defines, and nothing is claimed about ops this build does not know. -/
def knownOps (v : Nat) : List UInt8 :=
  allOps.filter fun op =>
    match opInfo op with
    | some i => i.cls.fromClient && decide (i.since ≤ v)
    | none => false

/-- The class of the op a frame is written with. -/
def Frame.cls (f : Frame) : Option Class := (opInfo f.op).map (·.cls)

/-- A frame a client sends: a request or a one-way request. -/
def Frame.fromClient (f : Frame) : Bool := (f.cls.map Class.fromClient).getD false

/-- `client.rs` `frame_for`: the frame to put on the wire for `f` when the
daemon speaks `v`, or `none` when there is none. Attribution is dropped below
v4 and the env below v6, since the bytes and the shell still land. UPGRADE has
no downgrade and is refused below v5, the exec requests below v8, SET_COLORS
below v10 and LIST_PIDS below v11. A client never sends a reply or an event. -/
def frameFor (f : Frame) (v : Nat) : Option Frame :=
  match f with
  | .write n d c => some (if supportsAttributedWrite v then .write n d c else .write n d [])
  | .createEnv q n c co ro env =>
    some (if supportsCreateEnv v then .createEnv q n c co ro env else .create q n c co ro)
  | .upgrade q => if supportsUpgrade v then some (.upgrade q) else none
  | .execStart .. | .execPage .. | .execWatch .. | .execUnwatch .. | .execCancel ..
  | .execList .. | .execText .. => if supportsExec v then some f else none
  /- v10: no degraded form — below v10 the grid simply never learns this
  viewer's colours, which is the pre-v10 (unanswered) behaviour. -/
  | .setColors .. => if supportsViewerColors v then some f else none
  /- v11: no degraded form — below v11 the agent simply reports no pid. -/
  | .listPids .. => if supportsTaskPids v then some f else none
  | .hello .. | .create .. | .attach .. | .resize .. | .detach .. | .detachViewer ..
  | .kill .. | .list .. | .capture .. | .has .. | .isAttached .. | .drainRing ..
  | .shutdown .. => some f
  | _ => none

/-- An earlier `frame_for`, kept as a regression guard: UPGRADE went out to any
daemon (`version_safe_send_breaks`). -/
def frameForLegacy (f : Frame) (v : Nat) : Option Frame :=
  match f with
  | .upgrade q => some (.upgrade q)
  | _ => frameFor f v

/-! ## Reply routing -/

/-- The `req` field of a frame that has one. -/
def Frame.req? : Frame → Option UInt32
  | .hello q _ | .create q .. | .attach q .. | .kill q _ | .list q | .capture q _ | .has q _
  | .isAttached q _ | .drainRing q _ | .shutdown q | .createEnv q .. | .upgrade q
  | .helloOk q .. | .upgradeResult q .. | .bool q _ | .bytes q .. | .entries q .. | .ok q
  | .execStart q .. | .execPage q .. | .execWatch q _ | .execCancel q _ | .execList q
  | .execText q .. | .execStarted q .. | .execPageData q .. | .execWatching q ..
  | .execEntries q _ | .listPids q | .pidEntries q .. => some q
  | .write .. | .resize .. | .setColors .. | .detach .. | .detachViewer .. | .data .. | .exit ..
  | .size .. | .execUnwatch _ | .execChunk .. | .execEnd .. => none

/-- `client.rs` `req_of`: the waiter a frame from the daemon is routed to.
Events are dispatched to callbacks instead, and a request never reaches a
client. -/
def reqOf : Frame → Option UInt32
  | .helloOk q .. | .bool q _ | .bytes q .. | .entries q .. | .ok q | .upgradeResult q ..
  | .execStarted q .. | .execPageData q .. | .execWatching q .. | .execEntries q _
  | .pidEntries q .. => some q
  | _ => none

/-- An earlier `req_of`, kept as a regression guard: UPGRADE_RESULT fell through
to `req = 0`, which no waiter holds (`routing_breaks_legacy`). -/
def reqOfLegacy : Frame → UInt32
  | .helloOk q .. | .bool q _ | .bytes q .. | .entries q .. | .ok q => q
  | _ => 0

/-- The reply op the contract promises for a request op. -/
def expectedReply (op : UInt8) : Option UInt8 := (opInfo op).bind (·.reply)

/-- What the daemon's registry answers, abstracted: `dispatch` is a function of
the request and these. -/
structure Oracle where
  pid : UInt32
  sessions : UInt32
  build : Bytes
  created : Bool
  attached : Bool
  /-- One row per session: the v6 row, its v7 extension and its v9 stall, read
  together. -/
  rows : List (Entry × Ext × UInt64)
  capture : Option Bytes
  has : Bool
  isAttached : Bool
  ring : Option Bytes
  /-- The upgrade pre-flight: `none` passes, `some reason` refuses. -/
  upgradeRefusal : Option Bytes
  /-- v8, the exec registry — a registry of its own, apart from the sessions
  above. EXEC_START: `none` starts it, `some reason` refuses. -/
  execRefusal : Option Bytes
  /-- EXEC_PAGE: `(first, emitted, ended, start, data)`, or `none` for no such
  exec. -/
  execPage : Option (UInt64 × UInt64 × Bool × UInt64 × Bytes)
  /-- EXEC_WATCH: `(from, redraw)`, or `none` for no such exec. -/
  execWatch : Option (UInt64 × Bytes)
  /-- EXEC_CANCEL: a running exec was told to stop. -/
  execCancelled : Bool
  /-- EXEC_LIST's rows: the execs, running and retained. -/
  execs : List ExecRow
  /-- EXEC_TEXT: the rendered lines, or `none` for no such exec. -/
  execText : Option Bytes
  /-- v11, LIST_PIDS: every live session's pid, by name. -/
  sessionPids : List (Bytes × UInt32)
  /-- v11, LIST_PIDS: every live exec's pid, by id. -/
  execPids : List (Bytes × UInt32)

/-- `daemon.rs` `dispatch`: the reply to one frame, if any. HELLO_OK always
reports this build's protocol; one-way requests get no reply; a reply or event
sent to the daemon is logged and ignored. -/
def dispatch (o : Oracle) : Frame → Option Frame
  | .hello q _ => some (.helloOk q protoVersion.toUInt32 o.pid o.sessions (some o.build))
  | .create q .. => some (.bool q o.created)
  | .createEnv q .. => some (.bool q o.created)
  | .attach q .. => some (.bool q o.attached)
  | .kill q _ => some (.ok q)
  | .list q => some (.entries q (o.rows.map Prod.fst) (some (o.rows.map (·.2.1)))
      (some (o.rows.map (·.2.2))))
  | .capture q _ =>
    some (match o.capture with | some b => .bytes q true b | none => .bytes q false [])
  | .has q _ => some (.bool q o.has)
  | .isAttached q _ => some (.bool q o.isAttached)
  | .drainRing q _ =>
    some (match o.ring with | some b => .bytes q true b | none => .bytes q false [])
  | .upgrade q =>
    some (match o.upgradeRefusal with
      | none => .upgradeResult q true []
      | some e => .upgradeResult q false e)
  | .shutdown q => some (.ok q)
  | .execStart q .. =>
    some (match o.execRefusal with
      | none => .execStarted q true []
      | some e => .execStarted q false e)
  | .execPage q .. =>
    some (match o.execPage with
      | some (f, em, en, st, d) => .execPageData q true f em en st d
      | none => .execPageData q false 0 0 false 0 [])
  | .execWatch q _ =>
    some (match o.execWatch with
      | some (f, r) => .execWatching q true f r
      | none => .execWatching q false 0 [])
  | .execCancel q _ => some (.bool q o.execCancelled)
  | .execList q => some (.execEntries q o.execs)
  | .listPids q => some (.pidEntries q o.sessionPids o.execPids)
  | .execText q .. =>
    some (match o.execText with | some t => .bytes q true t | none => .bytes q false [])
  | _ => none

/-! ## LIST rows -/

/-- `proto.rs` `pair_ext`: each LIST row with its v7 extension, by position; or
with none, when the reply has no extension block (a daemon before v7) or one
whose length is not the rows' (which the daemon never sends:
`dispatch_list_rows`). The codec does not pair: a block of any length decodes. -/
def pairExt (es : List Entry) : Option (List Ext) → List (Entry × Option Ext)
  | some xs => if xs.length = es.length then es.zip (xs.map some) else es.map (·, none)
  | none => es.map (·, none)

/-- `proto.rs` `pair_stall`: each LIST row's v9 stall, by position; `none` for
every row when the reply has no stall block (a daemon before v9) or one whose
length is not the rows' (which the daemon never sends). -/
def pairStall (es : List Entry) : Option (List UInt64) → List (Option UInt64)
  | some ss => if ss.length = es.length then ss.map some else es.map fun _ => none
  | none => es.map fun _ => none

/-- What a LIST reply lists: its rows, each paired with its extension. -/
def Frame.listing : Frame → List (Entry × Option Ext)
  | .entries _ es x _ => pairExt es x
  | _ => []

/-- Each row's stall in a LIST reply. -/
def Frame.stalls : Frame → List (Option UInt64)
  | .entries _ es _ s => pairStall es s
  | _ => []

/-- The LIST reply a daemon speaking `v` sends for `rows`: the v7 block from
v7 on and the stall block from v9 on, none before (such a daemon predates
them). `dispatch` is this at `protoVersion` (`dispatch_list_rows`). -/
def listReplyAt (v : Nat) (q : UInt32) (rows : List (Entry × Ext × UInt64)) : Frame :=
  .entries q (rows.map Prod.fst) (if supportsListExt v then some (rows.map (·.2.1)) else none)
    (if supportsListStall v then some (rows.map (·.2.2)) else none)

/-- ENTRIES as protocol v6 lays it out, `[len][0x84][req][u16 count][rows]`:
the reply a daemon before v7 sends. -/
def v6Entries (q : UInt32) (es : List Entry) : Bytes :=
  Clu.Wire.Frame.encode 0x84 (u32be q.toNat ++ (u16be es.length ++ wrEntries es))

/-- ENTRIES as protocol v7 and v8 lay it out, `[len][0x84][req][u16 count][rows]
[u16 count][records]`: the reply a daemon before v9 sends. -/
def v8Entries (q : UInt32) (es : List Entry) (xs : List Ext) : Bytes :=
  Clu.Wire.Frame.encode 0x84
    (u32be q.toNat ++ (u16be es.length ++ wrEntries es) ++ (u16be xs.length ++ wrExts xs))

end Clu.Mux.Proto
