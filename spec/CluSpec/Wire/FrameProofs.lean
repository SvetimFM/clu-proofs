import CluSpec.Wire.Frame

/-!
# Frame envelope: properties

Stated from the contract in the protocol docs, over an arbitrary cap `max`.
-/

namespace Clu.Wire.Frame

/-- Totality and classification, in the buffer-index view the contract uses:
`len = be32 b[0..4]`, `type = b[4]`, `payload = b[5..4+len]`. Exactly one
outcome, chosen by `|b| < 4`, `len > max`, `|b| < 4 + len`, `len = 0`; every
index read is in bounds. -/
theorem parse_classification (max : Nat) (b : Bytes) :
    parse max b =
      if h4 : b.length < 4 then .incomplete
      else
        let len := be32 b[0] b[1] b[2] b[3]
        if len > max then .error (.oversized len)
        else if hs : b.length < 4 + len then .incomplete
        else if hz : len = 0 then .error .emptyFrame
        else .frame b[4] ((b.drop 5).take (len - 1)) (4 + len) := by
  match b with
  | [] | [_] | [_, _] | [_, _, _] => simp [parse]
  | b0 :: b1 :: b2 :: b3 :: rest =>
    simp only [parse, List.length_cons, List.getElem_cons_zero, List.getElem_cons_succ]
    have h4 : ¬ rest.length + 1 + 1 + 1 + 1 < 4 := by omega
    by_cases h1 : be32 b0 b1 b2 b3 > max
    · simp [h1]
    · by_cases h2 : rest.length < be32 b0 b1 b2 b3
      · have : rest.length + 1 + 1 + 1 + 1 < 4 + be32 b0 b1 b2 b3 := by omega
        simp [h1, h2, this]
      · have : ¬ rest.length + 1 + 1 + 1 + 1 < 4 + be32 b0 b1 b2 b3 := by omega
        by_cases h3 : be32 b0 b1 b2 b3 = 0
        · simp [h1, h2, h3, h4]
        · simp [h1, h2, h3, h4, this, List.drop_take]

/-- Round trip with prefix stability: whatever follows a frame is ignored.
Neither `encode_frame` nor `encodeFrame` enforces `hmax`; past the cap the round
trip fails (`encode_breaks_roundtrip`). -/
theorem parse_encode (max : Nat) (t : UInt8) (p r : Bytes)
    (hmax : p.length + 1 ≤ max) (hw : p.length + 1 < 2 ^ 32) :
    parse max (encode t p ++ r) = .frame t p (p.length + 5) := by
  simp only [encode, u32be, List.cons_append, List.nil_append, parse, be32_digits,
    Nat.mod_eq_of_lt hw]
  have h1 : ¬ p.length + 1 > max := by omega
  have h2 : ¬ p.length + r.length < p.length := by omega
  simp [h1, h2]
  omega

private theorem take_four_cons (n : Nat) (a b c d : UInt8) (l : Bytes) :
    List.take (n + 4) (a :: b :: c :: d :: l) = [a, b, c, d] ++ List.take n l := by
  simp [List.take_succ_cons]

/-- Canonicity: the consumed prefix of a parsed frame is exactly the encoding of
what was parsed. So `encode` is injective, and no frame has two encodings. -/
theorem parse_frame_canonical (max : Nat) (b : Bytes) (t : UInt8) (q : Bytes) (c : Nat)
    (h : parse max b = .frame t q c) : b.take c = encode t q := by
  match b, h with
  | b0 :: b1 :: b2 :: b3 :: rest, h =>
    simp only [parse] at h
    split at h
    · cases h
    · split at h
      · cases h
      · split at h
        · cases h
        · rename_i hs hz
          cases h
          have hq : ((rest.take (be32 b0 b1 b2 b3)).drop 1).length + 1 = be32 b0 b1 b2 b3 := by
            simp only [List.length_drop, List.length_take]; omega
          have h0 : 0 < (rest.take (be32 b0 b1 b2 b3)).length := by simp; omega
          simp only [encode, hq, u32be_be32]
          rw [List.getElem_cons_drop (i := 0) h0, List.drop_zero, Nat.add_comm, take_four_cons]

/-- Bounds on `consumed`: at least a header and a type byte, never past the
buffer, never past the cap. -/
theorem consumed_bounds (max : Nat) (b : Bytes) (t : UInt8) (q : Bytes) (c : Nat)
    (h : parse max b = .frame t q c) : 5 ≤ c ∧ c ≤ b.length ∧ c ≤ max + 4 := by
  match b, h with
  | b0 :: b1 :: b2 :: b3 :: rest, h =>
    simp only [parse] at h
    split at h
    · cases h
    · rename_i hm
      split at h
      · cases h
      · split at h
        · cases h
        · rename_i hs hz
          cases h
          simp only [List.length_cons]
          omega

/-- A verdict other than `incomplete` never changes when bytes are appended. -/
theorem extension_stability (max : Nat) (b r : Bytes) (h : parse max b ≠ .incomplete) :
    parse max (b ++ r) = parse max b := by
  match b, h with
  | [], h | [_], h | [_, _], h | [_, _, _], h => simp [parse] at h
  | b0 :: b1 :: b2 :: b3 :: rest, h =>
    simp only [List.cons_append]
    simp only [parse] at h ⊢
    by_cases h1 : be32 b0 b1 b2 b3 > max
    · simp [h1]
    · by_cases h2 : rest.length < be32 b0 b1 b2 b3
      · simp [h1, h2] at h
      · have h2' : ¬ (rest ++ r).length < be32 b0 b1 b2 b3 := by simp; omega
        by_cases h3 : be32 b0 b1 b2 b3 = 0
        · simp [h1, h2, h2', h3]
        · have ht : (rest ++ r).take (be32 b0 b1 b2 b3) = rest.take (be32 b0 b1 b2 b3) :=
            List.take_append_of_le_length (by omega)
          have h2'' : ¬ rest.length + r.length < be32 b0 b1 b2 b3 := by omega
          simp [h1, h2, h2', h2'', h3, ht]

/-- Once the header is in, `incomplete` is live: some completion is a frame. -/
theorem incomplete_live_after_header (max : Nat) (b : Bytes)
    (h4 : 4 ≤ b.length) (h : parse max b = .incomplete) :
    ∃ r t q c, parse max (b ++ r) = .frame t q c := by
  match b, h4, h with
  | b0 :: b1 :: b2 :: b3 :: rest, _, h =>
    simp only [parse] at h
    by_cases h1 : be32 b0 b1 b2 b3 > max
    · simp [h1] at h
    · by_cases h2 : rest.length < be32 b0 b1 b2 b3
      · refine ⟨List.replicate (be32 b0 b1 b2 b3 - rest.length) 0, ?_⟩
        have h2' : ¬ (rest ++ List.replicate (be32 b0 b1 b2 b3 - rest.length) 0).length
            < be32 b0 b1 b2 b3 := by simp; omega
        have h3 : ¬ be32 b0 b1 b2 b3 = 0 := by omega
        simp only [List.cons_append, parse, h1, h2', h3]
        exact ⟨_, _, _, rfl⟩
      · by_cases h3 : be32 b0 b1 b2 b3 = 0 <;> simp [h1, h2, h3] at h

/-- `[0x07]` is incomplete, yet every completion of three or more bytes carries a
length of at least `0x07000000`, so under any cap below that (agent-rs:
100 MiB) it is oversized. Shorter completions are still incomplete. -/
theorem doomed_prefix (max : Nat) (hmax : max < 0x07000000) :
    parse max [0x07] = .incomplete ∧
      ∀ r : Bytes, 3 ≤ r.length →
        ∃ len, max < len ∧ parse max (0x07 :: r) = .error (.oversized len) := by
  refine ⟨rfl, ?_⟩
  intro r hr
  match r, hr with
  | a :: b :: c :: rest, _ =>
    have hl : be32 0x07 a b c > max := by simp [be32]; omega
    exact ⟨be32 0x07 a b c, hl, by simp [parse, hl]⟩

/-- `incomplete` is not live before the header is in: under a cap below
`0x07000000`, no completion of `[0x07]` is a frame. This refutes the unrestricted
`incomplete_is_live`; `incomplete_live_after_header` is the true restriction. -/
theorem incomplete_not_live (max : Nat) (hmax : max < 0x07000000) :
    ¬ ∀ b : Bytes, parse max b = .incomplete → ∃ r t q c, parse max (b ++ r) = .frame t q c := by
  intro h
  obtain ⟨r, t, q, c, hr⟩ := h [0x07] (doomed_prefix max hmax).1
  match r, hr with
  | [], hr | [_], hr | [_, _], hr => simp [parse] at hr
  | a :: b :: d :: rest, hr =>
    obtain ⟨len, -, hl⟩ := (doomed_prefix max hmax).2 (a :: b :: d :: rest) (by simp)
    simp only [List.cons_append, List.nil_append] at hr
    rw [hl] at hr
    cases hr

/-- The length field is `(1 + |p|) mod 2^32`: the `as u32` truncation, stated. -/
theorem encode_header_mod (t : UInt8) (p : Bytes) :
    header? (encode t p) = some ((p.length + 1) % 2 ^ 32) := by
  simp only [encode, u32be, List.cons_append, header?]
  rw [be32_digits]

/-- Below `2^32` the header is exact: `|encode t p| = 5 + |p|` and the length
field is `1 + |p|`. This is the precondition of `encode_frame`'s `as u32`. -/
theorem encode_length (t : UInt8) (p : Bytes) (hw : p.length + 1 < 2 ^ 32) :
    (encode t p).length = 5 + p.length ∧ header? (encode t p) = some (1 + p.length) := by
  refine ⟨?_, ?_⟩
  · simp [encode, u32be]; omega
  · rw [encode_header_mod, Nat.mod_eq_of_lt hw, Nat.add_comm]

/-- A frame opens with its length field and its type byte. -/
theorem encode_head (t : UInt8) (p : Bytes) :
    (encode t p).take 5 = u32be (p.length + 1) ++ [t] := by
  simp [encode, u32be]

/-- Past the cap the round trip fails: an over-cap payload encodes to a frame
that parses as `oversized`. `encode_frame` and `encodeFrame` both emit such
frames, since neither checks the cap. -/
theorem encode_breaks_roundtrip (max : Nat) (t : UInt8) (p : Bytes)
    (hmax : max < p.length + 1) (hw : p.length + 1 < 2 ^ 32) :
    parse max (encode t p) = .error (.oversized (p.length + 1)) := by
  simp only [encode, u32be, List.cons_append, List.nil_append, parse, be32_digits,
    Nat.mod_eq_of_lt hw]
  simp [hmax]

end Clu.Wire.Frame
