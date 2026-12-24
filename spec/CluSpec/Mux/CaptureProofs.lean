import CluSpec.Mux.Capture

/-!
# Text capture: properties

Stated from the contract: a capture is the tail of the logical lines, loses no
byte to joining and only trailing spaces to trimming, and never ends on a blank
line. Unlike tmux's `capture-pane -p -J`, it does not keep trailing spaces.
-/

namespace Clu.Mux.Capture

open Clu

/-! ## Joining -/

theorem joinGo_flatten (cur : Bytes) (o : Bool) (rows : List (Bytes × Bool))
    (h : o = false → cur = []) :
    (joinGo cur o rows).flatten = cur ++ (rows.map Prod.fst).flatten := by
  induction rows generalizing cur o with
  | nil =>
    cases o
    · simp [joinGo, h rfl]
    · simp [joinGo]
  | cons r rs ih =>
    obtain ⟨t, w⟩ := r
    cases w
    · simp only [joinGo, Bool.false_eq_true, ite_false, List.flatten_cons, List.map_cons]
      rw [ih [] false (fun _ => rfl)]
      simp [List.append_assoc]
    · simp only [joinGo, ite_true, List.map_cons, List.flatten_cons]
      rw [ih (cur ++ t) true (fun h => by cases h)]
      simp [List.append_assoc]

/-- Joining keeps every byte of every row, in order. -/
theorem joinRows_flatten (rows : List (Bytes × Bool)) :
    (joinRows rows).flatten = (rows.map Prod.fst).flatten := by
  unfold joinRows
  simpa using joinGo_flatten [] false rows (fun _ => rfl)

/-- Without soft wraps, every row is a line. -/
theorem joinRows_nowrap (rows : List (Bytes × Bool)) (h : ∀ r ∈ rows, r.2 = false) :
    joinRows rows = rows.map Prod.fst := by
  unfold joinRows
  induction rows with
  | nil => rfl
  | cons r rs ih =>
    obtain ⟨t, w⟩ := r
    have hw : w = false := h (t, w) (List.mem_cons_self ..)
    subst hw
    simp only [joinGo, Bool.false_eq_true, ite_false, List.nil_append, List.map_cons]
    rw [ih (fun r hr => h r (List.mem_cons_of_mem _ hr))]

/-- A row that is not soft-wrapped ends its line. -/
theorem joinRows_hard (t : Bytes) (rs : List (Bytes × Bool)) :
    joinRows ((t, false) :: rs) = t :: joinRows rs := by simp [joinRows, joinGo]

/-- A soft-wrapped row runs on into the next row, and into no other. -/
theorem joinRows_soft (t u : Bytes) (w : Bool) (rs : List (Bytes × Bool)) :
    joinRows ((t, true) :: (u, w) :: rs) = joinRows ((t ++ u, w) :: rs) := by
  simp [joinRows, joinGo]

/-- A soft-wrapped last row has nothing to run on into: it is a line. With
`joinRows_hard`, `joinRows_soft` and `joinRows_nowrap` on the empty list, this
determines `joinRows`. -/
theorem joinRows_last (t : Bytes) : joinRows [(t, true)] = [t] := by simp [joinRows, joinGo]

/-! ## Trimming -/

/-- A line loses only trailing spaces. -/
theorem trimEnd_spaces (b : Bytes) :
    ∃ k, b = trimEnd b ++ List.replicate k 0x20 := by
  unfold trimEnd
  refine ⟨(b.reverse.takeWhile (· == 0x20)).length, ?_⟩
  have hsplit := List.takeWhile_append_dropWhile (p := (· == (0x20 : UInt8))) (l := b.reverse)
  have hrep : b.reverse.takeWhile (· == (0x20 : UInt8)) =
      List.replicate (b.reverse.takeWhile (· == 0x20)).length 0x20 := by
    apply List.eq_replicate_iff.mpr
    refine ⟨rfl, fun x hx => ?_⟩
    have hall := List.all_takeWhile (p := (· == (0x20 : UInt8))) (l := b.reverse)
    rw [List.all_eq_true] at hall
    simpa using hall x hx
  conv => lhs; rw [← List.reverse_reverse b, ← hsplit]
  rw [List.reverse_append]
  conv => lhs; rhs; rw [hrep]
  rw [List.reverse_replicate]

/-- A trimmed line never ends in a space. -/
theorem trimEnd_last (b : Bytes) : (trimEnd b).getLast? ≠ some 0x20 := by
  unfold trimEnd
  rw [List.getLast?_reverse]
  intro h
  have := List.head?_dropWhile_not (p := (· == (0x20 : UInt8))) (l := b.reverse)
  rw [h] at this
  simp at this

/-! ## The capture -/

theorem dropTrailingBlank_blanks (ls : List Bytes) :
    ∃ k, ls = dropTrailingBlank ls ++ List.replicate k [] := by
  unfold dropTrailingBlank
  refine ⟨(ls.reverse.takeWhile (· == [])).length, ?_⟩
  have hsplit := List.takeWhile_append_dropWhile (p := (· == ([] : Bytes))) (l := ls.reverse)
  have hrep : ls.reverse.takeWhile (· == ([] : Bytes)) =
      List.replicate (ls.reverse.takeWhile (· == [])).length [] := by
    apply List.eq_replicate_iff.mpr
    refine ⟨rfl, fun x hx => ?_⟩
    have hall := List.all_takeWhile (p := (· == ([] : Bytes))) (l := ls.reverse)
    rw [List.all_eq_true] at hall
    simpa using hall x hx
  conv => lhs; rw [← List.reverse_reverse ls, ← hsplit]
  rw [List.reverse_append]
  conv => lhs; rhs; rw [hrep]
  rw [List.reverse_replicate]

/-- The lines a capture chooses from are the trimmed rows (joined or not) with
nothing missing but blank lines at the end. -/
theorem lines_only_blanks_dropped (rows : List (Bytes × Bool)) (j : Bool) :
    ∃ k, (if j then joinRows rows else rows.map Prod.fst).map trimEnd =
      lines rows j ++ List.replicate k [] := dropTrailingBlank_blanks _

theorem dropTrailingBlank_last (ls : List Bytes) : (dropTrailingBlank ls).getLast? ≠ some [] := by
  unfold dropTrailingBlank
  rw [List.getLast?_reverse]
  intro h
  have := List.head?_dropWhile_not (p := (· == ([] : Bytes))) (l := ls.reverse)
  rw [h] at this
  simp at this

/-- At most `n` lines. -/
theorem captureText_length_le (rows : List (Bytes × Bool)) (n : Nat) (j : Bool) :
    (captureText rows n j).length ≤ n := by
  simp only [captureText, List.length_drop]; omega

/-- The capture is the tail of the logical lines: nothing reordered, nothing
from the middle dropped. -/
theorem captureText_suffix (rows : List (Bytes × Bool)) (n : Nat) (j : Bool) :
    ∃ pre, pre ++ captureText rows n j = lines rows j :=
  ⟨(lines rows j).take ((lines rows j).length - n), List.take_append_drop _ _⟩

/-- When the lines fit, all of them. -/
theorem captureText_all (rows : List (Bytes × Bool)) (n : Nat) (j : Bool)
    (h : (lines rows j).length ≤ n) : captureText rows n j = lines rows j := by
  simp only [captureText, Nat.sub_eq_zero_of_le h, List.drop_zero]

/-- A capture never ends on a blank line. -/
theorem captureText_last_nonblank (rows : List (Bytes × Bool)) (n : Nat) (j : Bool) :
    (captureText rows n j).getLast? ≠ some [] := by
  intro h
  apply dropTrailingBlank_last ((if j then joinRows rows else rows.map Prod.fst).map trimEnd)
  have hs := captureText_suffix rows n j
  obtain ⟨pre, hpre⟩ := hs
  have hne : captureText rows n j ≠ [] := by
    intro he; rw [he] at h; simp at h
  unfold lines at hpre
  rw [← hpre, List.getLast?_append, h]
  rfl

end Clu.Mux.Capture
