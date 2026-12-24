import CluSpec.Prelude.Bytes

/-!
# The exec spool: offset-addressed retention and paging

Executable spec of `clud_mux::spool::Spool`, which keeps an exec's output for
EXEC_PAGE. There is no hard output cap and no in-band `[truncated]` marker:
output is offset-addressed and paged.

An exec's output is one byte stream `S`, addressed by offset from 0: the
offsets its live EXEC_CHUNK events carry, which are contiguous
(invariant I2 of `CluSpec.Mux.Exec`). The spool retains a suffix of it, `S[first, |S|)`,
and answers a page `(off, max)` at any later time.

**The contract** (`SpoolProofs`):

* a page is an exact slice of the emitted stream: its bytes are
  `S[start, start + |data|)` (`page_exact`), so no byte is invented,
  duplicated or reordered, and two consecutive pages concatenate to one slice
  when nothing between them was evicted (`pages_concat`);
* a page never spans a gap: it starts at `max off first` (`page_start`), so a
  consumer asking at or above `first` gets exactly its offset
  (`page_no_skip`), and one asking below it gets `start = first` and the typed
  `first` back (`page_gap_typed`), never a text marker;
* inside the retained range a page is never short (`page_full`);
* `first` never decreases (`first_mono_push`, `first_mono_forget`,
  `first_mono_run`), and eviction happens only once the retained bytes pass
  the quota (`push_keeps_under_quota`), then to the next segment boundary and
  no further (`push_first_aligned`, `push_evict_minimal`), leaving at most the
  quota retained (`push_retained_le`);
* a live chunk and a page of it agree (`chunk_page`).

**Storage** (memory tail, spill segment files) is below this abstraction: the
Rust spool keeps `[first, |S|)` across memory and 0600 segment files, and the
binding checks its pages against this spec with the stream spilled and not.
A spill failure is modelled as what it is reported as: `forget`, an eviction
up to what memory still holds; so is switching to the memory-only parameters,
which are just the parameters of the later `push`es. `Spool::skip_to` is not
modelled: the daemon calls it only when output reached the spool with a hole in
its offsets, which `CluSpec.Mux.Exec`'s contiguous chunks rule out. It then
logs an error, evicts everything kept, and goes on from after the hole, so
`emitted` counts the hole's bytes as well.

**Numbers** are `Nat` (Rust `u64`; offsets never approach `2^64`).
-/

namespace Clu.Mux.Spool

open Clu

/-- The daemon's defaults (`spool.rs`): quota 1 GiB, 16 MiB segments, a 1 MiB
memory tail. -/
def defaultQuota : Nat := 1073741824
def defaultSeg : Nat := 16777216
def defaultMemCap : Nat := 1048576

/-- `n` rounded up to a multiple of `s` (for `s ≥ 1`). -/
def ceilTo (n s : Nat) : Nat := (n + s - 1) / s * s

/-- `evict_to`: where eviction moves `first` after a push. Nowhere while the
retained bytes fit the quota; otherwise to the smallest multiple of the segment
size at or above `emitted - quota`, never backwards, never past `emitted`. A
segment size of 0 is taken as 1. -/
def evictTo (quota seg emitted first : Nat) : Nat :=
  if emitted - first ≤ quota then first
  else min emitted (max first (ceilTo (emitted - quota) (max seg 1)))

/-- The spool: the first retained offset and the bytes kept from it. -/
structure Sp where
  first : Nat
  kept : Bytes
  deriving DecidableEq, Repr

/-- The stream's length: every byte ever pushed. -/
def Sp.emitted (s : Sp) : Nat := s.first + s.kept.length

/-- A new spool. -/
def empty : Sp := ⟨0, []⟩

/-- Move `first` up to `to`, never down and never past `emitted`, dropping
what lies below it. -/
def forget (s : Sp) (to : Nat) : Sp :=
  ⟨min s.emitted (max s.first to), s.kept.drop (min s.emitted (max s.first to) - s.first)⟩

/-- `Spool::push`: append, then evict under `(quota, seg)`. -/
def push (quota seg : Nat) (s : Sp) (b : Bytes) : Sp :=
  forget ⟨s.first, s.kept ++ b⟩ (evictTo quota seg (s.first + (s.kept ++ b).length) s.first)

/-- One page of the stream. -/
structure Page where
  start : Nat
  data : Bytes
  first : Nat
  emitted : Nat
  deriving DecidableEq, Repr

/-- `Spool::page`: at most `m` bytes from `max off first`. -/
def page (s : Sp) (off m : Nat) : Page :=
  ⟨max off s.first, (s.kept.drop (max off s.first - s.first)).take m, s.first, s.emitted⟩

/-- What happens to a spool: a push under some parameters, or an eviction (a
spill failure). -/
inductive Op where
  | push (quota seg : Nat) (b : Bytes)
  | forget (to : Nat)
  deriving DecidableEq, Repr

def Op.apply (s : Sp) : Op → Sp
  | .push q g b => Spool.push q g s b
  | .forget t => Spool.forget s t

/-- The spool after a run of ops from `s`. -/
def run (s : Sp) (ops : List Op) : Sp := ops.foldl Op.apply s

/-- The bytes a run of ops emits: its pushes, in order. -/
def stream : List Op → Bytes
  | [] => []
  | .push _ _ b :: ops => b ++ stream ops
  | .forget _ :: ops => stream ops

/-- `s` retains the stream `S` from `first`: the invariant. -/
def Holds (S : Bytes) (s : Sp) : Prop := s.first ≤ S.length ∧ s.kept = S.drop s.first

end Clu.Mux.Spool
