import CluSpec.Mux.Ring

/-!
# sessiond byte rings: properties

Stated from the contract (the `mux.rs` and `lib.rs` docs), not read off the
implementation.
-/

namespace Clu.Mux.Ring

open Clu

/-! ## Eviction -/

theorem total_cons (c : Bytes) (cs : List Bytes) : total (c :: cs) = c.length + total cs := by
  simp [total]

theorem total_append (xs ys : List Bytes) : total (xs ++ ys) = total xs + total ys := by
  simp [total, List.sum_append]

/-- The replay ring's bound, *cap or singleton*: within the cap, or one chunk
(the newest, which alone may exceed it). -/
theorem evict_bounded (cap : Nat) (cs : List Bytes) :
    total (evict cap cs) ≤ cap ∨ (evict cap cs).length ≤ 1 := by
  induction cs with
  | nil => simp [evict, total]
  | cons c cs ih =>
    cases cs with
    | nil => simp [evict]
    | cons d ds =>
      simp only [evict]
      split
      · exact ih
      · rename_i h; exact Or.inl (by omega)

/-- Only the oldest chunks are dropped: what is kept is a suffix. -/
theorem evict_suffix (cap : Nat) (cs : List Bytes) : ∃ p, cs = p ++ evict cap cs := by
  induction cs with
  | nil => exact ⟨[], rfl⟩
  | cons c cs ih =>
    cases cs with
    | nil => exact ⟨[], rfl⟩
    | cons d ds =>
      simp only [evict]
      split
      · obtain ⟨p, hp⟩ := ih
        exact ⟨c :: p, by rw [List.cons_append, ← hp]⟩
      · exact ⟨[], rfl⟩

/-- Nothing is dropped while the whole fits. -/
theorem evict_fits {cap : Nat} {cs : List Bytes} (h : total cs ≤ cap) : evict cap cs = cs := by
  cases cs with
  | nil => rfl
  | cons c cs =>
    cases cs with
    | nil => rfl
    | cons d ds =>
      simp only [evict]
      split
      · omega
      · rfl

/-- A chunk is dropped only while the chunks after it would still not fit it:
the last chunk dropped would have taken the kept ones over the cap. -/
theorem evict_minimal (cap : Nat) (cs : List Bytes) :
    ∀ p c, cs = p ++ c :: evict cap cs → cap < total (c :: evict cap cs) := by
  induction cs with
  | nil => intro p c h; simp at h
  | cons x xs ih =>
    intro p c h
    cases xs with
    | nil =>
      simp only [evict] at h
      have := congrArg List.length h
      simp at this
    | cons y ys =>
      simp only [evict] at h ⊢
      split at h
      · rename_i hover
        simp only [hover, ↓reduceIte]
        cases p with
        | nil =>
          simp only [List.nil_append, List.cons.injEq] at h
          obtain ⟨hx, hy⟩ := h
          rw [← hx, ← hy]; exact hover
        | cons q qs =>
          simp only [List.cons_append, List.cons.injEq] at h
          exact ih qs c h.2
      · have := congrArg List.length h
        simp at this
        omega

/-- The newest chunk is always kept, as the last. -/
theorem evict_last (cap : Nat) (cs : List Bytes) (d : Bytes) :
    (evict cap (cs ++ [d])).getLast? = some d := by
  induction cs with
  | nil => simp [evict]
  | cons c cs ih =>
    cases cs with
    | nil =>
      simp only [List.cons_append, List.nil_append, evict]
      split
      · simp [evict]
      · simp
    | cons e es =>
      simp only [List.cons_append] at ih ⊢
      simp only [evict]
      split
      · exact ih
      · simp [List.getLast?_cons]

/-! ## The replay ring (`RingBuffer`) -/

/-- The ring's bound, for `push`: cap or singleton. -/
theorem push_bounded (r : Ring) (d : Bytes) :
    total (r.push d).chunks ≤ r.cap ∨ (r.push d).chunks.length ≤ 1 :=
  evict_bounded r.cap (r.chunks ++ [d])

/-- FIFO: a push drops only the oldest chunks, and keeps the one pushed as the
newest. -/
theorem push_fifo (r : Ring) (d : Bytes) :
    (∃ p, r.chunks ++ [d] = p ++ (r.push d).chunks) ∧ (r.push d).chunks.getLast? = some d :=
  ⟨evict_suffix r.cap (r.chunks ++ [d]), evict_last r.cap r.chunks d⟩

/-- A push that fits drops nothing. -/
theorem push_fits {r : Ring} {d : Bytes} (h : total r.chunks + d.length ≤ r.cap) :
    (r.push d).chunks = r.chunks ++ [d] := by
  apply evict_fits
  have hd : total [d] = d.length := by simp [total]
  rw [total_append, hd]; exact h

/-- The bytes held after a push are a suffix of the bytes before it followed by
the chunk, and end with the chunk. -/
theorem push_contents (r : Ring) (d : Bytes) :
    (∃ p, r.contents ++ d = p ++ (r.push d).contents) ∧ ∃ q, (r.push d).contents = q ++ d := by
  obtain ⟨p, hp⟩ := evict_suffix r.cap (r.chunks ++ [d])
  refine ⟨⟨p.flatten, ?_⟩, ?_⟩
  · simp only [Ring.contents, Ring.push]
    rw [← List.flatten_append, ← hp]
    simp
  · have hl := evict_last r.cap r.chunks d
    simp only [Ring.contents, Ring.push]
    generalize evict r.cap (r.chunks ++ [d]) = ks at hl
    obtain ⟨ks', hks⟩ : ∃ ks', ks = ks' ++ [d] := by
      rw [List.getLast?_eq_some_iff] at hl
      exact hl
    exact ⟨ks'.flatten, by rw [hks]; simp⟩

/-- `drain` hands back everything held, oldest first, and empties the ring;
`none` exactly when it held nothing. -/
theorem drain_spec (r : Ring) :
    (r.drain).1.chunks = [] ∧ (r.drain).1.cap = r.cap ∧
      (r.drain).2 = if r.chunks = [] then none else some r.contents := by
  unfold Ring.drain
  split <;> simp_all

/-- Rebuilding a ring from its bytes loses none of them (the
upgrade must not drop a pending replay), and the rule is still cap or
singleton: all of it is one chunk. -/
theorem fromContents_contents (cap : Nat) (b : Bytes) : (Ring.fromContents cap b).contents = b := by
  unfold Ring.fromContents
  split
  · rename_i h; simp [Ring.contents, h]
  · simp [Ring.push, Ring.contents, evict]

theorem fromContents_bounded (cap : Nat) (b : Bytes) :
    total (Ring.fromContents cap b).chunks ≤ cap ∨ (Ring.fromContents cap b).chunks.length ≤ 1 := by
  unfold Ring.fromContents
  split
  · simp [total]
  · exact push_bounded _ b

/-! ## The scrollback log (`trim_log`) -/

theorem afterNewline_some {r t : Bytes} (h : afterNewline r = some t) :
    ∃ p, r = p ++ 10 :: t ∧ (10 : UInt8) ∉ p := by
  induction r with
  | nil => simp [afterNewline] at h
  | cons b bs ih =>
    simp only [afterNewline] at h
    split at h
    · rename_i hb
      simp only [Option.some.injEq] at h
      exact ⟨[], by rw [hb, h]; rfl, by simp⟩
    · rename_i hb
      obtain ⟨p, hp, hn⟩ := ih h
      refine ⟨b :: p, by rw [hp]; rfl, ?_⟩
      simp only [List.mem_cons, not_or]
      exact ⟨fun e => hb e.symm, hn⟩

theorem afterNewline_none {r : Bytes} (h : afterNewline r = none) : (10 : UInt8) ∉ r := by
  induction r with
  | nil => simp
  | cons b bs ih =>
    simp only [afterNewline] at h
    split at h
    · simp at h
    · rename_i hb
      simp only [List.mem_cons, not_or]
      exact ⟨fun e => hb e.symm, ih h⟩

/-- The log never holds more than its cap. -/
theorem trimLog_bounded (cap : Nat) (log chunk : Bytes) : (trimLog cap log chunk).length ≤ cap := by
  unfold trimLog
  split
  · rename_i hover
    have hn : (newest cap (log ++ chunk)).length = cap := by
      simp only [newest, List.length_drop]; omega
    cases h : afterNewline (newest cap (log ++ chunk)) with
    | none => simp only [Option.getD_none]; omega
    | some t =>
      obtain ⟨p, hp, _⟩ := afterNewline_some h
      simp only [Option.getD_some]
      have := congrArg List.length hp
      simp only [List.length_append, List.length_cons] at this
      omega
  · omega

theorem take_newest (cap : Nat) (l : Bytes) : l = l.take (l.length - cap) ++ newest cap l :=
  (List.take_append_drop _ _).symm

/-- The log keeps only the newest bytes: it is a suffix of the old log
followed by the chunk. -/
theorem trimLog_suffix (cap : Nat) (log chunk : Bytes) :
    ∃ p, log ++ chunk = p ++ trimLog cap log chunk := by
  unfold trimLog
  split
  · cases h : afterNewline (newest cap (log ++ chunk)) with
    | none =>
      exact ⟨(log ++ chunk).take ((log ++ chunk).length - cap), take_newest cap _⟩
    | some t =>
      obtain ⟨p, hp, _⟩ := afterNewline_some h
      refine ⟨(log ++ chunk).take ((log ++ chunk).length - cap) ++ p ++ [10], ?_⟩
      simp only [Option.getD_some, List.append_assoc, List.cons_append, List.nil_append]
      rw [← hp]; exact take_newest cap _
  · exact ⟨[], rfl⟩

/-- A chunk that keeps the log within its cap is appended whole. -/
theorem trimLog_fits {cap : Nat} {log chunk : Bytes} (h : (log ++ chunk).length ≤ cap) :
    trimLog cap log chunk = log ++ chunk := by
  unfold trimLog
  have : ¬ cap < (log ++ chunk).length := by omega
  simp only [this, ↓reduceIte]

/-- When the cap cut bytes and a newline is left after the cut, the log starts
right after a newline of the stream: a redraw never starts mid-line. Which
newline is `trimLog_first_newline`. -/
theorem trimLog_line_aligned {cap : Nat} {log chunk : Bytes} (hover : cap < (log ++ chunk).length)
    (hnl : (10 : UInt8) ∈ newest cap (log ++ chunk)) :
    ∃ p, log ++ chunk = p ++ 10 :: trimLog cap log chunk := by
  unfold trimLog
  simp only [hover, ↓reduceIte]
  cases h : afterNewline (newest cap (log ++ chunk)) with
  | none => exact absurd hnl (afterNewline_none h)
  | some t =>
    obtain ⟨p, hp, _⟩ := afterNewline_some h
    refine ⟨(log ++ chunk).take ((log ++ chunk).length - cap) ++ p, ?_⟩
    simp only [Option.getD_some, List.append_assoc]
    rw [← hp]
    exact take_newest cap _

/-- That newline is the first one after the cut, so no more is dropped than the
broken line at the start: `p`, the part of the kept window that goes, holds no
newline of its own. -/
theorem trimLog_first_newline {cap : Nat} {log chunk : Bytes} (hover : cap < (log ++ chunk).length)
    (hnl : (10 : UInt8) ∈ newest cap (log ++ chunk)) :
    ∃ p, (10 : UInt8) ∉ p ∧ newest cap (log ++ chunk) = p ++ 10 :: trimLog cap log chunk := by
  unfold trimLog
  simp only [hover, ↓reduceIte]
  cases h : afterNewline (newest cap (log ++ chunk)) with
  | none => exact absurd hnl (afterNewline_none h)
  | some t =>
    obtain ⟨p, hp, hq⟩ := afterNewline_some h
    exact ⟨p, hq, by simpa using hp⟩

end Clu.Mux.Ring
