import CluSpec.Prelude.Bytes

/-!
# sessiond byte rings: the replay ring and the scrollback log

Executable spec of two bounded byte buffers in `clud_mux`:

* `RingBuffer` (`mux.rs`), the reconnect-replay ring: whole output chunks,
  oldest evicted first while over the cap, but never the last one. So the
  bound is *cap or singleton*: the bytes held are within the cap, or the ring
  holds one chunk (which alone may exceed it).
* `trim_log` (`mux.rs`), the scrollback log each session keeps for the
  reattach redraw: append, keep the newest `cap` bytes, and when bytes were
  dropped, drop through the next newline too, so a redraw never starts
  mid-line.

The caps are parameters: `RING_BUFFER_MAX` (64 KiB) and
`SCROLLBACK_LOG_BYTES` (256 KiB) in production, smaller in the vectors.
-/

namespace Clu.Mux.Ring

open Clu

/-- `RING_BUFFER_MAX`. -/
def ringBufferMax : Nat := 64 * 1024

/-- `SCROLLBACK_LOG_BYTES`. -/
def scrollbackLogBytes : Nat := 256 * 1024

/-- `RingBuffer`: its cap and its chunks, oldest first. Rust also keeps the
total, which is `total` here. -/
structure Ring where
  cap : Nat
  chunks : List Bytes
  deriving DecidableEq, Repr

def total (cs : List Bytes) : Nat := (cs.map List.length).sum

/-- Drop the oldest chunk while over the cap and more than one is held. -/
def evict (cap : Nat) : List Bytes → List Bytes
  | [] => []
  | [c] => [c]
  | c :: d :: cs => if cap < total (c :: d :: cs) then evict cap (d :: cs) else c :: d :: cs

/-- `RingBuffer::push`. -/
def Ring.push (r : Ring) (d : Bytes) : Ring := { r with chunks := evict r.cap (r.chunks ++ [d]) }

/-- `RingBuffer::contents`: the chunks, concatenated. -/
def Ring.contents (r : Ring) : Bytes := r.chunks.flatten

/-- `RingBuffer::drain`: the contents, and an empty ring; `none` when empty. -/
def Ring.drain (r : Ring) : Ring × Option Bytes :=
  if r.chunks = [] then (r, none) else ({ r with chunks := [] }, some r.contents)

/-- `RingBuffer::from_contents_with_cap`: the upgrade's rebuild, one chunk
through `push`. Nothing is cut: see `fromContents_contents`. -/
def Ring.fromContents (cap : Nat) (b : Bytes) : Ring :=
  if b = [] then ⟨cap, []⟩ else (Ring.mk cap []).push b

/-- The bytes after the first newline, if there is one. -/
def afterNewline : Bytes → Option Bytes
  | [] => none
  | b :: bs => if b = 10 then some bs else afterNewline bs

/-- The newest `cap` bytes of `l`. -/
def newest (cap : Nat) (l : Bytes) : Bytes := l.drop (l.length - cap)

/-- `trim_log`: `log ++ chunk`, cut to its newest `cap` bytes, and when that
cut anything, cut through the next newline as well. -/
def trimLog (cap : Nat) (log chunk : Bytes) : Bytes :=
  if cap < (log ++ chunk).length then
    (afterNewline (newest cap (log ++ chunk))).getD (newest cap (log ++ chunk))
  else log ++ chunk

end Clu.Mux.Ring
