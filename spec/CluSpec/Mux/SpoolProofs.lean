import CluSpec.Mux.Spool

/-!
# The exec spool: properties

Stated from the contract (the spool's module docs): pages are exact slices of the emitted stream, never span a gap and
report a typed first retained offset; that offset never decreases; eviction
waits for the quota and stops at the next segment boundary.
-/

namespace Clu.Mux.Spool

open Clu

/-! ## The invariant -/

theorem holds_empty : Holds [] empty := ⟨Nat.le_refl 0, rfl⟩

theorem emitted_eq (S : Bytes) (s : Sp) (h : Holds S s) : s.emitted = S.length := by
  obtain ⟨hf, hk⟩ := h
  simp only [Sp.emitted, hk, List.length_drop]
  omega

theorem forget_first (s : Sp) (to : Nat) :
    (forget s to).first = min s.emitted (max s.first to) := rfl

theorem holds_forget (S : Bytes) (s : Sp) (to : Nat) (h : Holds S s) : Holds S (forget s to) := by
  have he := emitted_eq S s h
  obtain ⟨hf, hk⟩ := h
  refine ⟨?_, ?_⟩
  · simp only [forget]; rw [he]; omega
  · simp only [forget, hk, List.drop_drop]
    congr 1
    rw [he]
    omega

theorem holds_push (S b : Bytes) (s : Sp) (q g : Nat) (h : Holds S s) :
    Holds (S ++ b) (push q g s b) := by
  obtain ⟨hf, hk⟩ := h
  have h' : Holds (S ++ b) ⟨s.first, s.kept ++ b⟩ := by
    refine ⟨by simp; omega, ?_⟩
    simp only [hk, List.drop_append_of_le_length hf]
  exact holds_forget _ _ _ h'

theorem holds_apply (S : Bytes) (s : Sp) (o : Op) (h : Holds S s) :
    Holds (S ++ stream [o]) (o.apply s) := by
  cases o with
  | push q g b => simpa [stream, Op.apply] using holds_push S b s q g h
  | forget t => simpa [stream, Op.apply] using holds_forget S s t h

/-- Every run from any spool that holds `S` holds `S` followed by what the run
pushed. -/
theorem holds_run (S : Bytes) (s : Sp) (ops : List Op) (h : Holds S s) :
    Holds (S ++ stream ops) (run s ops) := by
  induction ops generalizing S s with
  | nil => simpa [run, stream] using h
  | cons o ops ih =>
    have h1 := holds_apply S s o h
    have h2 := ih (S ++ stream [o]) (o.apply s) h1
    cases o <;> simpa [run, stream, List.foldl, List.append_assoc] using h2

/-- From a new spool, a run retains a suffix of exactly the bytes it pushed. -/
theorem holds_run_empty (ops : List Op) : Holds (stream ops) (run empty ops) := by
  simpa using holds_run [] empty ops holds_empty

/-! ## Pages -/

theorem page_start (s : Sp) (off m : Nat) : (page s off m).start = max off s.first := rfl

theorem page_first (s : Sp) (off m : Nat) : (page s off m).first = s.first := rfl

theorem page_emitted (s : Sp) (off m : Nat) : (page s off m).emitted = s.emitted := rfl

/-- A page is an exact slice of the emitted stream: the bytes at its start, at
most `m` of them. Nothing invented, duplicated or reordered. -/
theorem page_exact (S : Bytes) (s : Sp) (off m : Nat) (h : Holds S s) :
    (page s off m).data = (S.drop (page s off m).start).take m := by
  obtain ⟨hf, hk⟩ := h
  simp only [page, hk, List.drop_drop]
  congr 2
  omega

theorem page_length_le (s : Sp) (off m : Nat) : (page s off m).data.length ≤ m := by
  simp only [page, List.length_take]; omega

/-- A page never reaches past what was emitted, nor starts below what is
retained: it lies inside `[first, emitted)` whenever it holds a byte. -/
theorem page_within (S : Bytes) (s : Sp) (off m : Nat) (h : Holds S s) :
    s.first ≤ (page s off m).start ∧
      ((page s off m).data ≠ [] → (page s off m).start + (page s off m).data.length ≤ s.emitted) := by
  refine ⟨by simp only [page_start]; omega, fun hne => ?_⟩
  have hl : (page s off m).data.length = min m (S.length - (page s off m).start) := by
    rw [page_exact S s off m h, List.length_take, List.length_drop]
  have h0 : (page s off m).data.length ≠ 0 := fun h0 => hne (List.eq_nil_of_length_eq_zero h0)
  rw [emitted_eq S s h]
  omega

/-- At or above `first`, a page starts exactly where it was asked to: no byte
is skipped silently. -/
theorem page_no_skip (s : Sp) (off m : Nat) (h : s.first ≤ off) : (page s off m).start = off := by
  simp only [page_start]; omega

/-- Below `first`, the page starts at `first` and says so: the gap
`[off, first)` is explicit and typed, never a marker in the data. -/
theorem page_gap_typed (s : Sp) (off m : Nat) (h : off < s.first) :
    (page s off m).start = s.first ∧ (page s off m).first = s.first ∧ off < (page s off m).first :=
  ⟨by simp only [page_start]; omega, rfl, h⟩

/-- Inside the retained range a page is never short. -/
theorem page_full (S : Bytes) (s : Sp) (off m : Nat) (h : Holds S s) (hf : s.first ≤ off)
    (hm : off + m ≤ S.length) : (page s off m).data.length = m := by
  rw [page_exact S s off m h, page_no_skip s off m hf]
  simp only [List.length_take, List.length_drop]
  omega

theorem take_len_take (l : Bytes) (n : Nat) : l.take (l.take n).length = l.take n := by
  rw [List.length_take]
  by_cases h : n ≤ l.length
  · rw [Nat.min_eq_left h]
  · rw [Nat.min_eq_right (by omega), List.take_length, List.take_of_length_le (by omega)]

/-- Two consecutive pages, the second read at the first's end and not earlier
than the first (the stream only grows), and with nothing evicted past that
point in between (`hnext`), concatenate to one slice of the stream: no byte is
duplicated or reordered across pages. -/
theorem pages_concat (S T : Bytes) (s1 s2 : Sp) (off m1 m2 : Nat) (h1 : Holds S s1)
    (h2 : Holds (S ++ T) s2)
    (hnext : (page s2 ((page s1 off m1).start + (page s1 off m1).data.length) m2).start =
      (page s1 off m1).start + (page s1 off m1).data.length) :
    (page s1 off m1).data ++
        (page s2 ((page s1 off m1).start + (page s1 off m1).data.length) m2).data =
      ((S ++ T).drop (page s1 off m1).start).take
        ((page s1 off m1).data.length +
          (page s2 ((page s1 off m1).start + (page s1 off m1).data.length) m2).data.length) := by
  generalize hp1 : page s1 off m1 = p1 at *
  generalize hp2 : page s2 (p1.start + p1.data.length) m2 = p2 at *
  have e1 : p1.data = (S.drop p1.start).take m1 := by rw [← hp1]; exact page_exact S s1 off m1 h1
  have e2 : p2.data = ((S ++ T).drop (p1.start + p1.data.length)).take m2 := by
    rw [← hnext, ← hp2]; exact page_exact (S ++ T) s2 _ m2 h2
  have e1' : p1.data = ((S ++ T).drop p1.start).take p1.data.length := by
    by_cases hs : p1.start ≤ S.length
    · rw [List.drop_append_of_le_length hs, List.take_append_of_le_length]
      · rw [e1, take_len_take]
      · rw [e1, List.length_take, List.length_drop]; omega
    · have hnil : p1.data = [] := by
        rw [e1, List.drop_eq_nil_of_le (by omega : S.length ≤ p1.start), List.take_nil]
      rw [hnil]; rfl
  have e2' : p2.data = ((S ++ T).drop (p1.start + p1.data.length)).take p2.data.length := by
    rw [e2, take_len_take]
  rw [List.take_add, List.drop_drop, ← e1', ← e2']

/-- A chunk of the stream and the page of the same length at its offset agree,
as long as the chunk is still retained: what a live EXEC_CHUNK delivered and
what EXEC_PAGE returns later are the same bytes. -/
theorem chunk_page (A c B : Bytes) (s : Sp) (h : Holds (A ++ c ++ B) s) (hr : s.first ≤ A.length) :
    (page s A.length c.length).data = c := by
  rw [page_exact _ s _ _ h, page_no_skip s _ _ hr]
  simp [List.append_assoc]

/-! ## `first` and eviction -/

theorem ceilTo_ge (n s : Nat) (hs : 1 ≤ s) : n ≤ ceilTo n s := by
  unfold ceilTo
  have := Nat.lt_div_mul_add (a := n + s - 1) (b := s) (by omega)
  omega

theorem ceilTo_lt (n s : Nat) (hs : 1 ≤ s) : ceilTo n s < n + s := by
  unfold ceilTo
  have := Nat.div_mul_le_self (n + s - 1) s
  omega

theorem ceilTo_mod (n s : Nat) : ceilTo n s % s = 0 := by
  unfold ceilTo; exact Nat.mul_mod_left _ _

theorem evictTo_ge (q g e f : Nat) (hf : f ≤ e) : f ≤ evictTo q g e f := by
  unfold evictTo; split <;> omega

theorem evictTo_le (q g e f : Nat) (hf : f ≤ e) : evictTo q g e f ≤ e := by
  unfold evictTo; split <;> omega

theorem evictTo_under (q g e f : Nat) (h : e - f ≤ q) : evictTo q g e f = f := by
  unfold evictTo; split <;> omega

theorem evictTo_retained (q g e f : Nat) : e - evictTo q g e f ≤ q := by
  unfold evictTo
  split
  · omega
  · have := ceilTo_ge (e - q) (max g 1) (Nat.le_max_right _ _)
    omega

theorem evictTo_aligned (q g e f : Nat) :
    evictTo q g e f = f ∨ evictTo q g e f = e ∨ evictTo q g e f % max g 1 = 0 := by
  unfold evictTo
  split
  · left; rfl
  · have hm := ceilTo_mod (e - q) (max g 1)
    by_cases h1 : e ≤ max f (ceilTo (e - q) (max g 1))
    · right; left; omega
    · by_cases h2 : f ≤ ceilTo (e - q) (max g 1)
      · right; right
        rw [Nat.min_eq_right (by omega), Nat.max_eq_right h2]
        exact hm
      · left; omega

theorem evictTo_minimal (q g e f : Nat) (hm : f < evictTo q g e f) :
    evictTo q g e f < e - q + max g 1 := by
  have hc := ceilTo_lt (e - q) (max g 1) (Nat.le_max_right _ _)
  unfold evictTo at *
  split <;> split at hm <;> omega

theorem forget_emitted (s : Sp) (to : Nat) : (forget s to).emitted = s.emitted := by
  simp only [forget, Sp.emitted, List.length_drop]
  omega

theorem push_emitted (q g : Nat) (s : Sp) (b : Bytes) :
    (push q g s b).emitted = s.emitted + b.length := by
  unfold push
  rw [forget_emitted]
  simp only [Sp.emitted, List.length_append]
  omega

theorem push_first (q g : Nat) (s : Sp) (b : Bytes) :
    (push q g s b).first = evictTo q g (s.emitted + b.length) s.first := by
  have hf : s.first ≤ s.emitted + b.length := by simp only [Sp.emitted]; omega
  have h1 := evictTo_ge q g (s.emitted + b.length) s.first hf
  have h2 := evictTo_le q g (s.emitted + b.length) s.first hf
  have he : s.first + (s.kept ++ b).length = s.emitted + b.length := by
    simp only [Sp.emitted, List.length_append]; omega
  show min (s.first + (s.kept ++ b).length)
      (max s.first (evictTo q g (s.first + (s.kept ++ b).length) s.first)) = _
  rw [he]
  omega

theorem push_kept_length (q g : Nat) (s : Sp) (b : Bytes) :
    (push q g s b).kept.length = (push q g s b).emitted - (push q g s b).first := by
  simp only [Sp.emitted]; omega

theorem first_mono_forget (s : Sp) (to : Nat) : s.first ≤ (forget s to).first := by
  simp only [forget, Sp.emitted]; omega

theorem first_mono_push (q g : Nat) (s : Sp) (b : Bytes) : s.first ≤ (push q g s b).first := by
  rw [push_first]; exact evictTo_ge _ _ _ _ (by simp only [Sp.emitted]; omega)

theorem first_mono_apply (s : Sp) (o : Op) : s.first ≤ (o.apply s).first := by
  cases o with
  | push q g b => exact first_mono_push q g s b
  | forget t => exact first_mono_forget s t

/-- `first` never decreases along a run. -/
theorem first_mono_run (s : Sp) (ops : List Op) : s.first ≤ (run s ops).first := by
  induction ops generalizing s with
  | nil => exact Nat.le_refl _
  | cons o ops ih =>
    exact Nat.le_trans (first_mono_apply s o) (by simpa [run, List.foldl] using ih (o.apply s))

/-- Nothing is evicted while the retained bytes, with the new ones, fit the
quota. -/
theorem push_keeps_under_quota (q g : Nat) (s : Sp) (b : Bytes) (h : s.kept.length + b.length ≤ q) :
    (push q g s b).first = s.first := by
  rw [push_first, evictTo_under]; simp only [Sp.emitted]; omega

/-- After a push the retained bytes fit the quota. -/
theorem push_retained_le (q g : Nat) (s : Sp) (b : Bytes) : (push q g s b).kept.length ≤ q := by
  rw [push_kept_length, push_emitted, push_first]
  exact evictTo_retained _ _ _ _

/-- Eviction lands on a segment boundary — or keeps `first`, or reaches
`emitted` when a single push outgrows the quota past its last boundary. -/
theorem push_first_aligned (q g : Nat) (s : Sp) (b : Bytes) :
    (push q g s b).first = s.first ∨ (push q g s b).first = (push q g s b).emitted ∨
      (push q g s b).first % max g 1 = 0 := by
  rw [push_emitted, push_first]
  exact evictTo_aligned _ _ _ _

/-- Eviction stops at the first boundary that brings the retained bytes within
the quota: whatever it evicted, it evicted less than one segment beyond what
the quota required. -/
theorem push_evict_minimal (q g : Nat) (s : Sp) (b : Bytes)
    (hmoved : s.first < (push q g s b).first) :
    (push q g s b).first < (push q g s b).emitted - q + max g 1 := by
  rw [push_emitted]
  rw [push_first] at *
  exact evictTo_minimal _ _ _ _ hmoved

/-! ## The contract, end to end -/

/-- From a new spool, after any run: every page is an exact slice of what the
run pushed, starts at `max off first`, and `first` has only moved up. -/
theorem run_pages (ops : List Op) (off m : Nat) :
    (page (run empty ops) off m).data =
        ((stream ops).drop (page (run empty ops) off m).start).take m ∧
      (page (run empty ops) off m).start = Nat.max off (run empty ops).first ∧
      (run empty ops).emitted = (stream ops).length :=
  ⟨page_exact _ _ off m (holds_run_empty ops), rfl, emitted_eq _ _ (holds_run_empty ops)⟩

end Clu.Mux.Spool
