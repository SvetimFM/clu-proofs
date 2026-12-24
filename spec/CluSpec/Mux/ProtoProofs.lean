import CluSpec.Mux.Proto
import CluSpec.Wire.FrameProofs

/-!
# sessiond loopback protocol: properties

Stated from the contract (the proto.rs module and constant docs), not read off
the implementation.
-/

namespace Clu.Mux.Proto

open Clu

/-! ## Field readers against field writers -/

@[simp] theorem Res.ok_bind {α β : Type} (a : α) (r : Bytes) (f : α → Bytes → Res β) :
    (Res.ok a r).bind f = f a r := rfl

@[simp] theorem Res.trunc_bind {α β : Type} (f : α → Bytes → Res β) :
    (Res.trunc : Res α).bind f = .trunc := rfl

@[simp] theorem Res.bad_bind {α β : Type} (f : α → Bytes → Res β) :
    (Res.bad : Res α).bind f = .bad := rfl

theorem Res.ite_bind {α β : Type} (c : Bool) (a : α) (r : Bytes) (f : α → Bytes → Res β) :
    (if c = true then Res.ok a r else Res.bad).bind f = if c = true then f a r else .bad := by
  cases c <;> rfl

theorem or_eq_none {α : Type} (a b : Option α) : a.or b = none ↔ a = none ∧ b = none := by
  cases a <;> simp [Option.or]

theorem strErr_eq_none (s : Bytes) : strErr s = none ↔ s.length < 65536 := by
  unfold strErr; split <;> simp_all

theorem countErr_eq_none (n : Nat) : countErr n = none ↔ n < 65536 := by
  unfold countErr; split <;> simp_all

theorem bool8_ne_zero (b : Bool) : (bool8 b != 0) = b := by
  cases b <;> rfl

theorem rdU16_u16be (n : Nat) (r : Bytes) (hn : n < 65536) :
    rdU16 (u16be n ++ r) = .ok n.toUInt16 r := by
  simp only [u16be, List.cons_append, List.nil_append, rdU16, be16_digits]
  rw [Nat.mod_eq_of_lt (by omega)]

theorem rdU32_u32be (x : UInt32) (r : Bytes) : rdU32 (u32be x.toNat ++ r) = .ok x r := by
  have hx := x.toNat_lt
  simp only [u32be, List.cons_append, List.nil_append, rdU32, be32_digits]
  congr 1
  rw [Nat.mod_eq_of_lt hx]
  simp

theorem rdU64_u64be (x : UInt64) (r : Bytes) : rdU64 (u64be x.toNat ++ r) = .ok x r := by
  have hx := x.toNat_lt
  simp only [u64be, u32be, List.cons_append, List.nil_append, rdU64, be64_digits]
  congr 1
  rw [Nat.mod_eq_of_lt hx]
  simp

/-- A string within its length prefix reads back, or is `bad` when it is not
UTF-8; never `trunc`. -/
theorem rdStr_wrStr (s r : Bytes) (h : s.length < 65536) :
    rdStr (wrStr s ++ r) = if validUtf8 s then .ok s r else .bad := by
  simp only [wrStr, u16be, List.cons_append, List.nil_append, List.append_assoc, rdStr, be16_digits]
  rw [Nat.mod_eq_of_lt (by omega)]
  have h1 : ¬ s.length + r.length < s.length := by omega
  simp [h1]

theorem rdPairs_wrPairs (ps : List (Bytes × Bytes)) (r : Bytes) (h : pairsErr ps = none) :
    rdPairs ps.length (wrPairs ps ++ r) = if pairsUtf8 ps then .ok ps r else .bad := by
  induction ps with
  | nil => rfl
  | cons p ps ih =>
    obtain ⟨k, v⟩ := p
    simp only [pairsErr, or_eq_none, strErr_eq_none] at h
    obtain ⟨hk, hv, hps⟩ := h
    simp only [wrPairs, List.length_cons, rdPairs, List.append_assoc]
    rw [rdStr_wrStr _ _ hk]
    by_cases hkv : validUtf8 k
    · simp only [hkv, ite_true, Res.ok_bind]
      rw [rdStr_wrStr _ _ hv]
      by_cases hvv : validUtf8 v
      · simp only [hvv, ite_true, Res.ok_bind]
        rw [ih hps]
        by_cases hp : pairsUtf8 ps <;> simp [hp, pairsUtf8, hkv, hvv]
      · simp [hvv, pairsUtf8]
    · simp [hkv, pairsUtf8]

theorem rdEntries_wrEntries (es : List Entry) (r : Bytes) (h : entriesErr es = none) :
    rdEntries es.length (wrEntries es ++ r) = if entriesUtf8 es then .ok es r else .bad := by
  induction es with
  | nil => rfl
  | cons e es ih =>
    obtain ⟨name, att, ms, cwd⟩ := e
    simp only [entriesErr, or_eq_none, strErr_eq_none] at h
    obtain ⟨hn, hc, hes⟩ := h
    simp only [wrEntries, wrEntry, List.length_cons, rdEntries, List.append_assoc,
      List.cons_append]
    rw [rdStr_wrStr _ _ hn]
    by_cases hnv : validUtf8 name
    · simp only [hnv, ite_true, Res.ok_bind, rdU8]
      rw [rdU64_u64be, Res.ok_bind, rdStr_wrStr _ _ hc]
      by_cases hcv : validUtf8 cwd
      · simp only [hcv, ite_true, Res.ok_bind]
        rw [ih hes]
        by_cases hp : entriesUtf8 es <;> simp [hp, entriesUtf8, hnv, hcv, bool8_ne_zero]
      · simp [hcv, entriesUtf8]
    · simp [hnv, entriesUtf8]

theorem rdExts_wrExts (xs : List Ext) (r : Bytes) (h : extsErr xs = none) :
    rdExts xs.length (wrExts xs ++ r) = if extsUtf8 xs then .ok xs r else .bad := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    obtain ⟨fg, act, cwd⟩ := x
    simp only [extsErr, or_eq_none, strErr_eq_none] at h
    obtain ⟨hf, hc, hxs⟩ := h
    simp only [wrExts, wrExt, List.length_cons, rdExts, List.append_assoc]
    rw [rdStr_wrStr _ _ hf]
    by_cases hfv : validUtf8 fg
    · simp only [hfv, ite_true, Res.ok_bind]
      rw [rdU64_u64be, Res.ok_bind, rdStr_wrStr _ _ hc]
      by_cases hcv : validUtf8 cwd
      · simp only [hcv, ite_true, Res.ok_bind]
        rw [ih hxs]
        by_cases hp : extsUtf8 xs <;> simp [hp, extsUtf8, hfv, hcv]
      · simp [hcv, extsUtf8]
    · simp [hfv, extsUtf8]

theorem rdStalls_wrStalls (ss : List UInt64) (r : Bytes) :
    rdStalls ss.length (wrStalls ss ++ r) = .ok ss r := by
  induction ss with
  | nil => rfl
  | cons x xs ih =>
    simp only [wrStalls, List.length_cons, rdStalls, List.append_assoc, rdU64_u64be, Res.ok_bind,
      ih]

/-- The v9 stall block reads back, whatever follows it. -/
theorem rdStallBlock_wr (ss : List UInt64) (r : Bytes) (hc : ss.length < 65536) :
    rdStallBlock (u16be ss.length ++ (wrStalls ss ++ r)) = .ok (some ss) r := by
  obtain ⟨a, b, hab⟩ : ∃ a b, u16be ss.length ++ (wrStalls ss ++ r) =
      a :: b :: (wrStalls ss ++ r) := ⟨_, _, rfl⟩
  rw [hab, rdStallBlock, ← hab, rdU16_u16be _ _ hc, Res.ok_bind, Nat.toUInt16,
    UInt16.toNat_ofNat', Nat.mod_eq_of_lt (by omega), rdStalls_wrStalls]
  rfl

theorem rdStrs_wrStrs (ss : List Bytes) (r : Bytes) (h : strsErr ss = none) :
    rdStrs ss.length (wrStrs ss ++ r) = if strsUtf8 ss then .ok ss r else .bad := by
  induction ss with
  | nil => rfl
  | cons s ss ih =>
    simp only [strsErr, or_eq_none, strErr_eq_none] at h
    obtain ⟨hs, hss⟩ := h
    simp only [wrStrs, List.length_cons, rdStrs, List.append_assoc]
    rw [rdStr_wrStr _ _ hs]
    by_cases hv : validUtf8 s
    · simp only [hv, ite_true, Res.ok_bind]
      rw [ih hss]
      by_cases hq : strsUtf8 ss <;> simp [hq, strsUtf8, hv]
    · simp [hv, strsUtf8]

theorem rdExecFixed_wr (x : ExecRow) (r : Bytes) :
    rdExecFixed (wrExecFixed x ++ r) =
      .ok (x.mode, x.state, x.startedMs, x.emitted, x.first, x.watchers, x.outcome, x.code) r := by
  simp only [wrExecFixed, rdExecFixed, List.cons_append, List.append_assoc, rdU8, Res.ok_bind]
  rw [rdU64_u64be, Res.ok_bind, rdU64_u64be, Res.ok_bind, rdU64_u64be, Res.ok_bind, rdU32_u32be,
    Res.ok_bind]
  simp only [rdU8, Res.ok_bind]
  rw [rdU32_u32be, Res.ok_bind]

theorem rdExecRows_wrExecRows (xs : List ExecRow) (r : Bytes) (h : execRowsErr xs = none) :
    rdExecRows xs.length (wrExecRows xs ++ r) = if execRowsUtf8 xs then .ok xs r else .bad := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    simp only [execRowsErr, or_eq_none, strErr_eq_none] at h
    obtain ⟨hi, hp, hxs⟩ := h
    simp only [wrExecRows, wrExecRow, List.length_cons, rdExecRows, List.append_assoc]
    rw [rdStr_wrStr _ _ hi]
    by_cases hiv : validUtf8 x.id
    · simp only [hiv, ite_true, Res.ok_bind]
      rw [rdStr_wrStr _ _ hp]
      by_cases hpv : validUtf8 x.program
      · simp only [hpv, ite_true, Res.ok_bind]
        rw [rdExecFixed_wr, Res.ok_bind, ih hxs]
        by_cases hq : execRowsUtf8 xs <;> simp [hq, execRowsUtf8, hiv, hpv]
      · simp [hpv, execRowsUtf8]
    · simp [hiv, execRowsUtf8]

theorem rdPidPairs_wrPidPairs (ps : List (Bytes × UInt32)) (r : Bytes) (h : pidPairsErr ps = none) :
    rdPidPairs ps.length (wrPidPairs ps ++ r) = if pidPairsUtf8 ps then .ok ps r else .bad := by
  induction ps with
  | nil => rfl
  | cons p ps ih =>
    obtain ⟨name, pid⟩ := p
    simp only [pidPairsErr, or_eq_none, strErr_eq_none] at h
    obtain ⟨hn, hps⟩ := h
    simp only [wrPidPairs, wrPidPair, List.length_cons, rdPidPairs, List.append_assoc]
    rw [rdStr_wrStr _ _ hn]
    by_cases hnv : validUtf8 name
    · simp only [hnv, ite_true, Res.ok_bind]
      rw [rdU32_u32be, Res.ok_bind, ih hps]
      by_cases hp : pidPairsUtf8 ps <;> simp [hp, pidPairsUtf8, hnv]
    · simp [hnv, pidPairsUtf8]

theorem rdField_wr (v : Val) (r : Bytes) (h : v.lenErr = none) :
    rdField v.kind (v.wr ++ r) = if v.utf8Ok then .ok v r else .bad := by
  cases v with
  | u8 x => rfl
  | u16 x =>
    simp only [Val.kind, Val.wr, rdField, rdU16_u16be _ _ x.toNat_lt, Val.utf8Ok]
    simp
  | u32 x => simp only [Val.kind, Val.wr, rdField, rdU32_u32be, Val.utf8Ok]; rfl
  | u64 x => simp only [Val.kind, Val.wr, rdField, rdU64_u64be, Val.utf8Ok]; rfl
  | str s =>
    simp only [Val.lenErr, strErr_eq_none] at h
    simp only [Val.kind, Val.wr, rdField, rdStr_wrStr _ _ h, Val.utf8Ok]
    by_cases hv : validUtf8 s <;> simp [hv]
  | strs ss =>
    simp only [Val.lenErr, or_eq_none, countErr_eq_none] at h
    simp only [Val.kind, Val.wr, rdField, List.append_assoc, rdU16_u16be _ _ h.1, Res.ok_bind]
    rw [Nat.toUInt16, UInt16.toNat_ofNat', Nat.mod_eq_of_lt (by omega), rdStrs_wrStrs _ _ h.2]
    simp only [Val.utf8Ok]
    by_cases hv : strsUtf8 ss <;> simp [hv]
  | execs xs =>
    simp only [Val.lenErr, or_eq_none, countErr_eq_none] at h
    simp only [Val.kind, Val.wr, rdField, List.append_assoc, rdU16_u16be _ _ h.1, Res.ok_bind]
    rw [Nat.toUInt16, UInt16.toNat_ofNat', Nat.mod_eq_of_lt (by omega), rdExecRows_wrExecRows _ _ h.2]
    simp only [Val.utf8Ok]
    by_cases hv : execRowsUtf8 xs <;> simp [hv]
  | code c =>
    cases c with
    | none => rfl
    | some c => simp only [Val.kind, Val.wr, rdField, List.cons_append, rdCode, rdU32_u32be]; rfl
  | pairs ps =>
    simp only [Val.lenErr, or_eq_none, countErr_eq_none] at h
    simp only [Val.kind, Val.wr, rdField, List.append_assoc, rdU16_u16be _ _ h.1, Res.ok_bind]
    rw [Nat.toUInt16, UInt16.toNat_ofNat', Nat.mod_eq_of_lt (by omega), rdPairs_wrPairs _ _ h.2]
    simp only [Val.utf8Ok]
    by_cases hv : pairsUtf8 ps <;> simp [hv]
  | entries es =>
    simp only [Val.lenErr, or_eq_none, countErr_eq_none] at h
    simp only [Val.kind, Val.wr, rdField, List.append_assoc, rdU16_u16be _ _ h.1, Res.ok_bind]
    rw [Nat.toUInt16, UInt16.toNat_ofNat', Nat.mod_eq_of_lt (by omega), rdEntries_wrEntries _ _ h.2]
    simp only [Val.utf8Ok]
    by_cases hv : entriesUtf8 es <;> simp [hv]
  | pidPairs ps =>
    simp only [Val.lenErr, or_eq_none, countErr_eq_none] at h
    simp only [Val.kind, Val.wr, rdField, List.append_assoc, rdU16_u16be _ _ h.1, Res.ok_bind]
    rw [Nat.toUInt16, UInt16.toNat_ofNat', Nat.mod_eq_of_lt (by omega), rdPidPairs_wrPidPairs _ _ h.2]
    simp only [Val.utf8Ok]
    by_cases hv : pidPairsUtf8 ps <;> simp [hv]

theorem rdFields_wrVals (vs : List Val) (r : Bytes) (h : valsErr vs = none) :
    rdFields (vs.map Val.kind) (wrVals vs ++ r) = if valsUtf8 vs then .ok vs r else .bad := by
  induction vs with
  | nil => rfl
  | cons v vs ih =>
    simp only [valsErr, or_eq_none] at h
    simp only [List.map_cons, rdFields, wrVals, List.append_assoc]
    rw [rdField_wr v _ h.1]
    by_cases hv : v.utf8Ok
    · simp only [hv, ite_true, Res.ok_bind]
      rw [ih h.2]
      by_cases hvs : valsUtf8 vs <;> simp [hvs, valsUtf8, hv]
    · simp [hv, valsUtf8]

theorem rdLast_wrLast (lv : Option LastVal) (h : lastErr lv = none) :
    rdLast (lv.map LastVal.kind) (wrLast lv) = if lastUtf8 lv then .ok lv [] else .bad := by
  match lv with
  | none => rfl
  | some (.tail b) => rfl
  | some (.optStr none) => rfl
  | some (.optStr (some s)) =>
    simp only [lastErr, LastVal.lenErr, strErr_eq_none] at h
    have hw : wrStr s = wrStr s ++ [] := (List.append_nil _).symm
    simp only [Option.map, LastVal.kind, wrLast, LastVal.wr, lastUtf8, LastVal.utf8Ok]
    obtain ⟨a, b, hab⟩ : ∃ a b, wrStr s = a :: b :: s := ⟨_, _, rfl⟩
    rw [hab, rdLast, ← hab, hw, rdStr_wrStr _ _ h]
    by_cases hv : validUtf8 s <;> simp [hv]
  | some (.optExts none) => rfl
  | some (.optExts (some xs)) =>
    simp only [lastErr, LastVal.lenErr, or_eq_none, countErr_eq_none] at h
    simp only [Option.map, LastVal.kind, wrLast, LastVal.wr, lastUtf8, LastVal.utf8Ok]
    obtain ⟨a, b, hab⟩ : ∃ a b, u16be xs.length ++ wrExts xs = a :: b :: wrExts xs :=
      ⟨_, _, rfl⟩
    have hw : u16be xs.length ++ wrExts xs = u16be xs.length ++ (wrExts xs ++ []) := by simp
    rw [hab, rdLast, ← hab, hw, rdU16_u16be _ _ h.1, Res.ok_bind, Nat.toUInt16,
      UInt16.toNat_ofNat', Nat.mod_eq_of_lt (by omega), rdExts_wrExts _ _ h.2]
    by_cases hv : extsUtf8 xs <;> simp [hv]
  | some (.optExtsStall none none) => rfl
  | some (.optExtsStall none (some _)) => simp [lastErr, LastVal.lenErr] at h
  | some (.optExtsStall (some xs) none) =>
    simp only [lastErr, LastVal.lenErr, or_eq_none, countErr_eq_none, stallErr] at h
    simp only [Option.map, LastVal.kind, wrLast, LastVal.wr, lastUtf8, LastVal.utf8Ok]
    obtain ⟨a, b, hab⟩ : ∃ a b, u16be xs.length ++ wrExts xs = a :: b :: wrExts xs :=
      ⟨_, _, rfl⟩
    have hw : u16be xs.length ++ wrExts xs = u16be xs.length ++ (wrExts xs ++ []) := by simp
    rw [hab, rdLast, ← hab, hw, rdU16_u16be _ _ h.1, Res.ok_bind, Nat.toUInt16,
      UInt16.toNat_ofNat', Nat.mod_eq_of_lt (by omega), rdExts_wrExts _ _ h.2.1]
    by_cases hv : extsUtf8 xs <;> simp [hv, rdStallBlock]
  | some (.optExtsStall (some xs) (some ss)) =>
    simp only [lastErr, LastVal.lenErr, or_eq_none, countErr_eq_none, stallErr] at h
    simp only [Option.map, LastVal.kind, wrLast, LastVal.wr, lastUtf8, LastVal.utf8Ok]
    obtain ⟨a, b, hab⟩ : ∃ a b, u16be xs.length ++ (wrExts xs ++ (u16be ss.length ++ wrStalls ss)) =
        a :: b :: (wrExts xs ++ (u16be ss.length ++ wrStalls ss)) := ⟨_, _, rfl⟩
    rw [hab, rdLast, ← hab, rdU16_u16be _ _ h.1, Res.ok_bind, Nat.toUInt16,
      UInt16.toNat_ofNat', Nat.mod_eq_of_lt (by omega), rdExts_wrExts _ _ h.2.1]
    by_cases hv : extsUtf8 xs
    · have hb := rdStallBlock_wr ss [] h.2.2
      rw [List.append_nil] at hb
      simp [hv, hb]
    · simp [hv]

/-! ## Frames against the op table -/

/-- Every frame is written with its op's layout. -/
theorem layout_op (f : Frame) :
    layout f.op = some ⟨f.vals.1.map Val.kind, f.vals.2.map LastVal.kind⟩ := by
  cases f with
  | write n d c =>
    simp only [Frame.op, Frame.vals]
    split <;> rfl
  | _ => rfl

/-- Decoding what a frame writes gives the frame back. -/
theorem ofVals_vals (f : Frame) : Frame.ofVals f.op f.vals.1 f.vals.2 = f := by
  cases f with
  | write n d c =>
    simp only [Frame.op, Frame.vals]
    split
    · rename_i hc
      rw [List.isEmpty_iff] at hc
      subst hc
      rfl
    · rfl
  | attach q n i co ro cid b => cases b <;> rfl
  | upgradeResult q b e => cases b <;> rfl
  | bool q b => cases b <;> rfl
  | bytes q b d => cases b <;> rfl
  | execText q i l j => cases j <;> rfl
  | execStarted q b e => cases b <;> rfl
  | execPageData q b f em en st d => cases b <;> cases en <;> rfl
  | execWatching q b f r => cases b <;> rfl
  | execEnd i k c t b e => cases b <;> rfl
  | _ => rfl

/-- Every frame carries at least the `u32` after its op. -/
theorem fieldBytes_length (f : Frame) : 4 ≤ f.fieldBytes.length := by
  cases f with
  | write n d c =>
    simp only [Frame.fieldBytes, Frame.vals]
    split <;> simp [wrVals, Val.wr, u32be]
  | _ => simp [Frame.fieldBytes, Frame.vals, wrVals, Val.wr, u32be]

theorem encode_length (f : Frame) : (encode f).length = f.bodyLen + 4 := by
  simp only [encode, Clu.Wire.Frame.encode, List.length_append, u32be_length, List.length_cons,
    Frame.bodyLen]
  omega

theorem decodeFields_fieldBytes (lay : UInt8 → Option Layout) (f : Frame)
    (hlay : lay f.op = layout f.op) (hl : f.lenErr = none) :
    decodeFieldsWith lay f.op f.fieldBytes =
      if f.utf8Ok then .ok f else .error (.badString f.op) := by
  have h4 := fieldBytes_length f
  simp only [Frame.lenErr, or_eq_none] at hl
  unfold decodeFieldsWith
  rw [ite_eq_right (by omega), hlay, layout_op]
  simp only [Frame.fieldBytes]
  rw [rdFields_wrVals _ _ hl.1]
  by_cases hv : valsUtf8 f.vals.1
  · simp only [hv, ite_true]
    rw [rdLast_wrLast _ hl.2]
    by_cases hlv : lastUtf8 f.vals.2
    · simp [hlv, ofVals_vals, Frame.utf8Ok, hv]
    · simp [hlv, Frame.utf8Ok, hv]
  · simp [hv, Frame.utf8Ok]

/-- `decodeWith` once the envelope has parsed. -/
theorem decodeWith_of_parse (lay : UInt8 → Option Layout) (b : Bytes) (op : UInt8)
    (fields : Bytes) (c : Nat) (h : Clu.Wire.Frame.parse maxFrame b = .frame op fields c) :
    decodeWith lay b =
      match decodeFieldsWith lay op fields with
      | .ok f => .frame f c
      | .error e => .error e := by
  simp only [decodeWith, h]
  rfl

theorem decodeWith_encode (lay : UInt8 → Option Layout) (f : Frame) (r : Bytes)
    (hlay : lay f.op = layout f.op) (hl : f.lenErr = none) (hmax : f.bodyLen ≤ maxFrame) :
    decodeWith lay (encode f ++ r) =
      if f.utf8Ok then .frame f (encode f).length else .error (.badString f.op) := by
  have hw : f.fieldBytes.length + 1 < 2 ^ 32 := by
    simp only [Frame.bodyLen, maxFrame] at hmax; omega
  have hp : Clu.Wire.Frame.parse maxFrame (encode f ++ r) =
      .frame f.op f.fieldBytes (f.fieldBytes.length + 5) :=
    Clu.Wire.Frame.parse_encode maxFrame f.op f.fieldBytes r hmax hw
  rw [decodeWith_of_parse lay _ _ _ _ hp, decodeFields_fieldBytes lay f hlay hl, encode_length]
  have h5 : f.fieldBytes.length + 5 = f.bodyLen + 4 := by simp only [Frame.bodyLen]
  rw [h5]
  by_cases hu : f.utf8Ok <;> simp [hu]

/-! ## Round trip -/

/-- Round trip, with prefix stability, and the `BadString` classification: a
frame whose lengths fit their prefixes and whose body is within the cap decodes
to itself, whatever follows it, when its strings are UTF-8, and to
`badString` of its own op when one is not. Never `truncated`, never another
frame. -/
theorem decode_encode (f : Frame) (r : Bytes) (hl : f.lenErr = none)
    (hmax : f.bodyLen ≤ maxFrame) :
    decode (encode f ++ r) =
      if f.utf8Ok then .frame f (encode f).length else .error (.badString f.op) :=
  decodeWith_encode layout f r rfl hl hmax

/-- Round trip on well-formed frames. -/
theorem decode_encode_wf (f : Frame) (r : Bytes) (hf : f.WF) :
    decode (encode f ++ r) = .frame f (encode f).length := by
  rw [decode_encode f r hf.1 hf.2.2, ite_eq_left hf.2.1]

/-- The encoder is injective on well-formed frames. -/
theorem encode_injective (f g : Frame) (hf : f.WF) (hg : g.WF) (h : encode f = encode g) :
    f = g := by
  have h1 := decode_encode_wf f [] hf
  rw [h, decode_encode_wf g [] hg] at h1
  exact (Decode.frame.inj h1).1.symm

/-- The checked encoder accepts exactly the frames whose lengths fit their
prefixes and whose body is within the cap, and then emits `encode`. -/
theorem encodeChecked_ok_iff (f : Frame) (b : Bytes) :
    encodeChecked f = .ok b ↔ f.lenErr = none ∧ f.bodyLen ≤ maxFrame ∧ b = encode f := by
  unfold encodeChecked
  cases hl : f.lenErr with
  | some e => simp
  | none =>
    by_cases hm : maxFrame < f.bodyLen
    · simp only [hm, ite_true, reduceCtorEq, false_iff, not_and]
      intro h; omega
    · simp only [hm, ite_false, Except.ok.injEq, true_and]
      constructor
      · intro h; exact ⟨by omega, h.symm⟩
      · intro h; exact h.2.symm

/-- The sender's guarantee: whatever the checked encoder emits, the receiver
decodes back to the same frame, whatever follows it on the stream. `utf8Ok`
is Rust's `String` invariant, not a check. -/
theorem encodeChecked_roundtrip (f : Frame) (b r : Bytes) (hu : f.utf8Ok = true)
    (h : encodeChecked f = .ok b) : decode (b ++ r) = .frame f b.length := by
  obtain ⟨hl, hm, rfl⟩ := (encodeChecked_ok_iff f b).1 h
  exact decode_encode_wf f r ⟨hl, hu, hm⟩

/-- A frame with a length its prefix cannot carry is refused, with the first
such length in wire order. -/
theorem encodeChecked_refuses_lenErr (f : Frame) (e : EncErr) (h : f.lenErr = some e) :
    encodeChecked f = .error e := by
  simp [encodeChecked, h]

/-- The strings a closed field carries. -/
def Val.strings : Val → List Bytes
  | .str s => [s]
  | .strs ss => ss
  | .pairs ps => ps.flatMap fun p => [p.1, p.2]
  | .entries es => es.flatMap fun e => [e.name, e.cwd]
  | .execs xs => xs.flatMap fun x => [x.id, x.program]
  | .pidPairs ps => ps.map Prod.fst
  | _ => []

/-- The strings an open field carries. -/
def LastVal.strings : LastVal → List Bytes
  | .optStr (some s) => [s]
  | .optExts (some xs) => xs.flatMap fun x => [x.fg, x.fgCwd]
  | .optExtsStall (some xs) _ => xs.flatMap fun x => [x.fg, x.fgCwd]
  | _ => []

/-- Every length-prefixed string a frame carries, wherever it sits. WRITE's and
DATA's bytes are not strings: they run to the end of the frame. -/
def Frame.strings (f : Frame) : List Bytes :=
  f.vals.1.flatMap Val.strings ++ (f.vals.2.map LastVal.strings).getD []

theorem Val.strings_fit (v : Val) (h : v.lenErr = none) : ∀ s ∈ v.strings, s.length < 65536 := by
  cases v with
  | str s => simpa [Val.strings, Val.lenErr, strErr_eq_none] using h
  | strs ss =>
    simp only [Val.lenErr, or_eq_none] at h
    obtain ⟨-, h⟩ := h
    simp only [Val.strings]
    induction ss with
    | nil => simp
    | cons s ss ih =>
      simp only [strsErr, or_eq_none, strErr_eq_none] at h
      simpa [h.1] using ih h.2
  | pairs ps =>
    simp only [Val.lenErr, or_eq_none] at h
    obtain ⟨-, h⟩ := h
    simp only [Val.strings]
    induction ps with
    | nil => simp
    | cons p ps ih =>
      simp only [pairsErr, or_eq_none, strErr_eq_none] at h
      simpa [h.1, h.2.1] using ih h.2.2
  | entries es =>
    simp only [Val.lenErr, or_eq_none] at h
    obtain ⟨-, h⟩ := h
    simp only [Val.strings]
    induction es with
    | nil => simp
    | cons e es ih =>
      simp only [entriesErr, or_eq_none, strErr_eq_none] at h
      simpa [h.1, h.2.1] using ih h.2.2
  | execs xs =>
    simp only [Val.lenErr, or_eq_none] at h
    obtain ⟨-, h⟩ := h
    simp only [Val.strings]
    induction xs with
    | nil => simp
    | cons x xs ih =>
      simp only [execRowsErr, or_eq_none, strErr_eq_none] at h
      simpa [h.1, h.2.1] using ih h.2.2
  | pidPairs ps =>
    simp only [Val.lenErr, or_eq_none] at h
    obtain ⟨-, h⟩ := h
    simp only [Val.strings]
    induction ps with
    | nil => simp
    | cons p ps ih =>
      simp only [pidPairsErr, or_eq_none, strErr_eq_none] at h
      simpa [h.1] using ih h.2
  | _ => simp [Val.strings]

theorem exts_strings_fit (xs : List Ext) (h : extsErr xs = none) :
    ∀ s ∈ xs.flatMap (fun x => [x.fg, x.fgCwd]), s.length < 65536 := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    simp only [extsErr, or_eq_none, strErr_eq_none] at h
    simpa [h.1, h.2.1] using ih h.2.2

theorem LastVal.strings_fit (l : LastVal) (h : l.lenErr = none) :
    ∀ s ∈ l.strings, s.length < 65536 := by
  match l, h with
  | .tail _, _ | .optStr none, _ | .optExts none, _ | .optExtsStall none _, _ =>
    simp [LastVal.strings]
  | .optStr (some s), h => simpa [LastVal.strings, LastVal.lenErr, strErr_eq_none] using h
  | .optExts (some xs), h =>
    simp only [LastVal.lenErr, or_eq_none] at h
    exact exts_strings_fit xs h.2
  | .optExtsStall (some xs) _, h =>
    simp only [LastVal.lenErr, or_eq_none] at h
    exact exts_strings_fit xs h.2.1

/-- A string past 65535 bytes, the most its `u16` prefix can say, is refused
wherever in the frame it sits. It is never cut: a cut can fall inside a code
point, and the peer would then refuse the frame as `BadString`. -/
theorem encodeChecked_refuses_long_string (f : Frame) (s : Bytes) (hs : s ∈ f.strings)
    (hl : 65535 < s.length) : ∃ e, encodeChecked f = .error e := by
  cases h : f.lenErr with
  | some e => exact ⟨e, encodeChecked_refuses_lenErr f e h⟩
  | none =>
    simp only [Frame.lenErr, or_eq_none] at h
    simp only [Frame.strings, List.mem_append, List.mem_flatMap] at hs
    have hv : ∀ vs : List Val, valsErr vs = none → ∀ v ∈ vs, v.lenErr = none := by
      intro vs
      induction vs with
      | nil => simp
      | cons v vs ih =>
        intro h
        simp only [valsErr, or_eq_none] at h
        simpa [h.1] using ih h.2
    rcases hs with ⟨v, hv', hs⟩ | hs
    · have := v.strings_fit (hv _ h.1 v hv') s hs
      omega
    · cases ho : f.vals.2 with
      | none => simp [ho] at hs
      | some l =>
        have := l.strings_fit (by simpa [ho, lastErr] using h.2) s (by simpa [ho] using hs)
        omega

/-- A body past the cap is refused before it is sent: the receiver would drop
the connection as `Oversized`. -/
theorem encodeChecked_refuses_oversized (f : Frame) (hl : f.lenErr = none)
    (hm : maxFrame < f.bodyLen) : encodeChecked f = .error (.oversized f.bodyLen) := by
  simp [encodeChecked, hl, hm]

/-! ## The envelope under `decode` -/

theorem decodeWith_of_parse_incomplete (lay : UInt8 → Option Layout) (b : Bytes)
    (h : Clu.Wire.Frame.parse maxFrame b = .incomplete) : decodeWith lay b = .incomplete := by
  simp only [decodeWith, h]

theorem decodeWith_of_parse_oversized (lay : UInt8 → Option Layout) (b : Bytes) (n : Nat)
    (h : Clu.Wire.Frame.parse maxFrame b = .error (.oversized n)) :
    decodeWith lay b = .error (.oversized n) := by
  simp only [decodeWith, h]

theorem decodeWith_of_parse_empty (lay : UInt8 → Option Layout) (b : Bytes)
    (h : Clu.Wire.Frame.parse maxFrame b = .error .emptyFrame) :
    decodeWith lay b = .error (.truncated 0) := by
  simp only [decodeWith, h]

/-- `decode` reads the stream through the envelope alone: equal envelope
verdicts give equal decodes. -/
theorem decodeWith_congr (lay : UInt8 → Option Layout) (b b' : Bytes)
    (h : Clu.Wire.Frame.parse maxFrame b = Clu.Wire.Frame.parse maxFrame b') :
    decodeWith lay b = decodeWith lay b' := by
  simp only [decodeWith, h]

theorem decodeWith_frame (lay : UInt8 → Option Layout) (b : Bytes) (f : Frame) (c : Nat)
    (h : decodeWith lay b = .frame f c) :
    ∃ op fields, Clu.Wire.Frame.parse maxFrame b = .frame op fields c ∧
      decodeFieldsWith lay op fields = .ok f := by
  cases hp : Clu.Wire.Frame.parse maxFrame b with
  | incomplete => rw [decodeWith_of_parse_incomplete lay b hp] at h; cases h
  | error e =>
    cases e with
    | oversized n => rw [decodeWith_of_parse_oversized lay b n hp] at h; cases h
    | emptyFrame => rw [decodeWith_of_parse_empty lay b hp] at h; cases h
  | frame op fields c' =>
    rw [decodeWith_of_parse lay b op fields c' hp] at h
    split at h
    · rename_i f' hf
      cases h
      exact ⟨op, fields, rfl, hf⟩
    · cases h

/-- A frame's strict prefixes are incomplete: the envelope never parses before
its last byte. -/
theorem parse_take_incomplete (max : Nat) (b : Bytes) (t : UInt8) (q : Bytes) (c : Nat)
    (h : Clu.Wire.Frame.parse max b = .frame t q c) (k : Nat) (hk : k < c) :
    Clu.Wire.Frame.parse max (b.take k) = .incomplete := by
  match b, h with
  | b0 :: b1 :: b2 :: b3 :: rest, h =>
    simp only [Clu.Wire.Frame.parse] at h
    split at h
    · cases h
    · rename_i hm
      split at h
      · cases h
      · split at h
        · cases h
        · cases h
          match k, hk with
          | 0, _ | 1, _ | 2, _ | 3, _ => rfl
          | k + 4, hk =>
            have ht : (b0 :: b1 :: b2 :: b3 :: rest).take (k + 4) =
                b0 :: b1 :: b2 :: b3 :: rest.take k := by simp [List.take_succ_cons]
            have hl : (rest.take k).length < be32 b0 b1 b2 b3 := by
              simp only [List.length_take]; omega
            rw [ht]
            simp only [Clu.Wire.Frame.parse, hm, hl, dite_true, ite_false]

/-- Every strict prefix of a decoded frame is `incomplete`: the decoder waits
for the whole frame and never reports on part of one. -/
theorem decode_prefix_incomplete (b : Bytes) (f : Frame) (c : Nat) (h : decode b = .frame f c)
    (k : Nat) (hk : k < c) : decode (b.take k) = .incomplete := by
  obtain ⟨op, fields, hp, -⟩ := decodeWith_frame layout b f c h
  exact decodeWith_of_parse_incomplete layout _ (parse_take_incomplete maxFrame b op fields c hp k hk)

/-- In particular every strict prefix of a well-formed frame's encoding. -/
theorem encode_prefix_incomplete (f : Frame) (hf : f.WF) (k : Nat) (hk : k < (encode f).length) :
    decode ((encode f).take k) = .incomplete := by
  have h := decode_encode_wf f [] hf
  rw [List.append_nil] at h
  exact decode_prefix_incomplete _ f _ h k hk

/-- A verdict other than `incomplete` never changes when more bytes arrive. -/
theorem decode_extension (b r : Bytes) (h : decode b ≠ .incomplete) :
    decode (b ++ r) = decode b := by
  apply decodeWith_congr
  apply Clu.Wire.Frame.extension_stability
  intro hp
  exact h (decodeWith_of_parse_incomplete layout b hp)

/-- `consumed = 4 + len`: framing comes from the length prefix alone. A frame
consumes its header and its whole body, at least `op` and `req`, never more
than the buffer or the cap allows. -/
theorem decode_consumed (b : Bytes) (f : Frame) (c : Nat) (h : decode b = .frame f c) :
    ∃ len, Clu.Wire.Frame.header? b = some len ∧ c = 4 + len ∧ 5 ≤ len ∧ len ≤ maxFrame ∧
      c ≤ b.length := by
  obtain ⟨op, fields, hp, hd⟩ := decodeWith_frame layout b f c h
  have h4 : 4 ≤ fields.length := by
    unfold decodeFieldsWith at hd
    split at hd
    · cases hd
    · omega
  match b, hp with
  | b0 :: b1 :: b2 :: b3 :: rest, hp =>
    simp only [Clu.Wire.Frame.parse] at hp
    split at hp
    · cases hp
    · rename_i hm
      split at hp
      · cases hp
      · split at hp
        · cases hp
        · rename_i hs hz
          cases hp
          simp only [List.length_drop, List.length_take] at h4
          refine ⟨be32 b0 b1 b2 b3, rfl, rfl, by omega, by omega, ?_⟩
          simp only [List.length_cons]; omega

/-! ## Error classification -/

/-- `Oversized` is decided from the header alone: once four bytes say the body
is past the cap, nothing after them matters, and nothing more is read. -/
theorem decode_oversized_of_header (b : Bytes) (n : Nat)
    (h : Clu.Wire.Frame.header? b = some n) (hn : maxFrame < n) :
    decode b = .error (.oversized n) := by
  match b, h with
  | b0 :: b1 :: b2 :: b3 :: rest, h =>
    simp only [Clu.Wire.Frame.header?, Option.some.injEq] at h
    subst h
    apply decodeWith_of_parse_oversized
    simp [Clu.Wire.Frame.parse, hn]

/-- And it is the only way to get `Oversized`. -/
theorem decode_oversized_iff (b : Bytes) (n : Nat) :
    decode b = .error (.oversized n) ↔ Clu.Wire.Frame.header? b = some n ∧ maxFrame < n := by
  constructor
  · intro h
    cases hp : Clu.Wire.Frame.parse maxFrame b with
    | incomplete => rw [decode, decodeWith_of_parse_incomplete layout b hp] at h; cases h
    | error e =>
      cases e with
      | oversized m =>
        rw [decode, decodeWith_of_parse_oversized layout b m hp] at h
        cases h
        match b, hp with
        | b0 :: b1 :: b2 :: b3 :: rest, hp =>
          simp only [Clu.Wire.Frame.parse] at hp
          split at hp
          · rename_i hm
            cases hp
            exact ⟨rfl, hm⟩
          · split at hp
            · cases hp
            · split at hp <;> cases hp
      | emptyFrame => rw [decode, decodeWith_of_parse_empty layout b hp] at h; cases h
    | frame op fields c =>
      rw [decode, decodeWith_of_parse layout b op fields c hp] at h
      split at h <;> rename_i hd
      · cases h
      · cases h
        unfold decodeFieldsWith at hd
        split at hd
        · cases hd
        · split at hd
          · cases hd
          · split at hd
            · cases hd
            · cases hd
            · split at hd <;> cases hd
  · intro ⟨hh, hn⟩
    exact decode_oversized_of_header b n hh hn

/-- A field that reads no string never fails as `bad`. -/
def Field.isStr : Field → Bool
  | .str | .strs | .pairs | .entries | .execs | .pidPairs => true
  | _ => false

/-- A layout with a string somewhere in it. -/
def Layout.hasStr (L : Layout) : Bool :=
  L.fields.any Field.isStr || L.last == some .optStr || L.last == some .optExts ||
    L.last == some .optExtsStall

theorem rdU32_ne_bad (b : Bytes) : rdU32 b ≠ .bad := by
  unfold rdU32; split <;> simp

theorem rdU64_ne_bad (b : Bytes) : rdU64 b ≠ .bad := by
  unfold rdU64; split <;> simp

theorem rdField_bad (f : Field) (b : Bytes) (h : rdField f b = .bad) : f.isStr = true := by
  cases f with
  | str | strs | pairs | entries | execs | pidPairs => rfl
  | u8 => cases b <;> simp [rdField, rdU8] at h
  | u64 =>
    simp only [rdField] at h
    cases hr : rdU64 b with
    | ok a r => rw [hr] at h; simp at h
    | trunc => rw [hr] at h; simp at h
    | bad => exact absurd hr (rdU64_ne_bad b)
  | u16 =>
    simp only [rdField, rdU16] at h
    split at h <;> simp at h
  | u32 =>
    simp only [rdField] at h
    cases hr : rdU32 b with
    | ok a r => rw [hr] at h; simp at h
    | trunc => rw [hr] at h; simp at h
    | bad => exact absurd hr (rdU32_ne_bad b)
  | code =>
    simp only [rdField] at h
    cases b with
    | nil => simp [rdCode] at h
    | cons a r =>
      simp only [rdCode] at h
      split at h
      · simp at h
      · cases hr : rdU32 r with
        | ok a r => rw [hr] at h; simp at h
        | trunc => rw [hr] at h; simp at h
        | bad => exact absurd hr (rdU32_ne_bad r)

theorem rdFields_bad (fs : List Field) (b : Bytes) (h : rdFields fs b = .bad) :
    fs.any Field.isStr = true := by
  induction fs generalizing b with
  | nil => simp [rdFields] at h
  | cons f fs ih =>
    simp only [rdFields] at h
    cases hf : rdField f b with
    | ok v r =>
      rw [hf] at h
      simp only [Res.ok_bind] at h
      cases hr : rdFields fs r with
      | ok vs r' => rw [hr] at h; simp at h
      | trunc => rw [hr] at h; simp at h
      | bad => simp [ih r hr]
    | trunc => rw [hf] at h; simp at h
    | bad => simp [rdField_bad f b hf]

theorem rdLast_bad (l : Option Last) (b : Bytes) (h : rdLast l b = .bad) :
    l = some .optStr ∨ l = some .optExts ∨ l = some .optExtsStall := by
  match l, b with
  | none, _ => simp [rdLast] at h
  | some .tail, _ => simp [rdLast] at h
  | some .optStr, _ => exact Or.inl rfl
  | some .optExts, _ => exact Or.inr (Or.inl rfl)
  | some .optExtsStall, _ => exact Or.inr (Or.inr rfl)

/-- Where a decode error comes from, once the envelope has parsed: a body too
short for `req` is `truncated 0`; an op without a layout is `unknownOp op`; a
field past the body is `truncated op`; a string that is not UTF-8 is
`badString op`, and only an op whose layout reads a string reports it. -/
theorem decodeFields_error (op : UInt8) (fields : Bytes) (e : Err)
    (h : decodeFieldsWith layout op fields = .error e) :
    (fields.length < 4 ∧ e = .truncated 0) ∨
      (4 ≤ fields.length ∧ layout op = none ∧ e = .unknownOp op) ∨
      (4 ≤ fields.length ∧ ∃ L, layout op = some L ∧
        (e = .truncated op ∨ (e = .badString op ∧ L.hasStr = true))) := by
  unfold decodeFieldsWith at h
  split at h
  · cases h; exact Or.inl ⟨by omega, rfl⟩
  · rename_i h4
    split at h
    · rename_i hl
      cases h; exact Or.inr (Or.inl ⟨by omega, hl, rfl⟩)
    · rename_i L hl
      refine Or.inr (Or.inr ⟨by omega, L, hl, ?_⟩)
      split at h
      · cases h; exact Or.inl rfl
      · rename_i hb
        cases h
        exact Or.inr ⟨rfl, by simp [Layout.hasStr, rdFields_bad _ _ hb]⟩
      · split at h
        · cases h; exact Or.inl rfl
        · rename_i hb
          cases h
          refine Or.inr ⟨rfl, ?_⟩
          rcases rdLast_bad _ _ hb with hl | hl | hl <;> simp [Layout.hasStr, hl]
        · cases h

theorem parse_frame_op (max : Nat) (b : Bytes) (t : UInt8) (q : Bytes) (c : Nat)
    (h : Clu.Wire.Frame.parse max b = .frame t q c) : b[4]? = some t := by
  have hc := Clu.Wire.Frame.parse_frame_canonical max b t q c h
  have hb := Clu.Wire.Frame.consumed_bounds max b t q c h
  have h4 : (b.take c)[4]? = b[4]? := by
    rw [List.getElem?_take]; simp; omega
  rw [← h4, hc]
  simp [Clu.Wire.Frame.encode, u32be]

/-- Every decode error but `oversized` comes from a parsed envelope, or is the
empty body. -/
theorem decode_error_cases (b : Bytes) (e : Err) (h : decode b = .error e) :
    (∃ n, e = .oversized n) ∨
      (Clu.Wire.Frame.parse maxFrame b = .error .emptyFrame ∧ e = .truncated 0) ∨
      (∃ op fields c, Clu.Wire.Frame.parse maxFrame b = .frame op fields c ∧
        decodeFieldsWith layout op fields = .error e) := by
  cases hp : Clu.Wire.Frame.parse maxFrame b with
  | incomplete => rw [decode, decodeWith_of_parse_incomplete layout b hp] at h; cases h
  | error e' =>
    cases e' with
    | oversized m =>
      rw [decode, decodeWith_of_parse_oversized layout b m hp] at h
      cases h; exact Or.inl ⟨m, rfl⟩
    | emptyFrame =>
      rw [decode, decodeWith_of_parse_empty layout b hp] at h
      cases h; exact Or.inr (Or.inl ⟨rfl, rfl⟩)
  | frame op fields c =>
    rw [decode, decodeWith_of_parse layout b op fields c hp] at h
    split at h <;> rename_i hd
    · cases h
    · cases h; exact Or.inr (Or.inr ⟨op, fields, c, rfl, hd⟩)

/-- `truncated 0` is a complete body too short to hold its op and `req`, and
nothing else: no layout is allocated to op 0. -/
theorem decode_truncated_zero_iff (b : Bytes) :
    decode b = .error (.truncated 0) ↔
      ∃ len, Clu.Wire.Frame.header? b = some len ∧ len < 5 ∧ 4 + len ≤ b.length := by
  constructor
  · intro h
    rcases decode_error_cases b _ h with ⟨n, hn⟩ | ⟨hp, -⟩ | ⟨op, fields, c, hp, hd⟩
    · cases hn
    · match b, hp with
      | b0 :: b1 :: b2 :: b3 :: rest, hp =>
        simp only [Clu.Wire.Frame.parse] at hp
        split at hp
        · cases hp
        · split at hp
          · cases hp
          · rename_i hs
            split at hp
            · rename_i hz
              refine ⟨be32 b0 b1 b2 b3, rfl, by omega, ?_⟩
              simp only [List.length_cons]; omega
            · cases hp
    · rcases decodeFields_error op fields _ hd with ⟨h4, -⟩ | ⟨-, -, he⟩ | ⟨-, L, hl, he | ⟨he, -⟩⟩
      · match b, hp with
        | b0 :: b1 :: b2 :: b3 :: rest, hp =>
          simp only [Clu.Wire.Frame.parse] at hp
          split at hp
          · cases hp
          · split at hp
            · cases hp
            · rename_i hs
              split at hp
              · cases hp
              · cases hp
                simp only [List.length_drop, List.length_take] at h4
                refine ⟨be32 b0 b1 b2 b3, rfl, by omega, ?_⟩
                simp only [List.length_cons]; omega
      · cases he
      · cases he
        rw [show layout 0 = none from rfl] at hl
        cases hl
      · cases he
  · intro ⟨len, hh, h5, hb⟩
    match b, hh with
    | b0 :: b1 :: b2 :: b3 :: rest, hh =>
      simp only [Clu.Wire.Frame.header?, Option.some.injEq] at hh
      subst hh
      simp only [List.length_cons] at hb
      cases hp : Clu.Wire.Frame.parse maxFrame (b0 :: b1 :: b2 :: b3 :: rest) with
      | incomplete =>
        exfalso
        simp only [Clu.Wire.Frame.parse] at hp
        split at hp
        · cases hp
        · split at hp
          · omega
          · split at hp <;> cases hp
      | error e =>
        cases e with
        | oversized n =>
          exfalso
          simp only [Clu.Wire.Frame.parse] at hp
          split at hp
          · simp only [maxFrame] at *; omega
          · split at hp
            · cases hp
            · split at hp <;> cases hp
        | emptyFrame => exact decodeWith_of_parse_empty layout _ hp
      | frame op fields c =>
        have hl : fields.length < 4 := by
          simp only [Clu.Wire.Frame.parse] at hp
          split at hp
          · cases hp
          · split at hp
            · cases hp
            · split at hp
              · cases hp
              · cases hp
                simp only [List.length_drop, List.length_take]
                omega
        rw [decode, decodeWith_of_parse layout _ _ _ _ hp]
        have hd : decodeFieldsWith layout op fields = .error (.truncated 0) := by
          unfold decodeFieldsWith
          exact ite_eq_left hl
        rw [hd]

/-- A complete body within the cap parses as a frame whose fields are the body
after the op byte. -/
theorem parse_frame_of_header (b : Bytes) (len : Nat) (hh : Clu.Wire.Frame.header? b = some len)
    (h1 : 1 ≤ len) (hm : len ≤ maxFrame) (hb : 4 + len ≤ b.length) :
    ∃ op fields, Clu.Wire.Frame.parse maxFrame b = .frame op fields (4 + len) ∧
      fields.length = len - 1 ∧ b[4]? = some op := by
  match b, hh with
  | b0 :: b1 :: b2 :: b3 :: rest, hh =>
    simp only [Clu.Wire.Frame.header?, Option.some.injEq] at hh
    subst hh
    simp only [List.length_cons] at hb
    cases hp : Clu.Wire.Frame.parse maxFrame (b0 :: b1 :: b2 :: b3 :: rest) with
    | incomplete =>
      exfalso
      simp only [Clu.Wire.Frame.parse] at hp
      split at hp
      · cases hp
      · split at hp
        · omega
        · split at hp <;> cases hp
    | error e =>
      exfalso
      simp only [Clu.Wire.Frame.parse] at hp
      split at hp
      · omega
      · split at hp
        · cases hp
        · split at hp
          · omega
          · cases hp
    | frame op fields c =>
      refine ⟨op, fields, ?_, ?_, parse_frame_op maxFrame _ op fields c hp⟩
      · simp only [Clu.Wire.Frame.parse] at hp
        split at hp
        · cases hp
        · split at hp
          · cases hp
          · split at hp
            · cases hp
            · cases hp; rfl
      · simp only [Clu.Wire.Frame.parse] at hp
        split at hp
        · cases hp
        · split at hp
          · cases hp
          · split at hp
            · cases hp
            · cases hp
              simp only [List.length_drop, List.length_take]
              omega

/-- `unknownOp` names the frame's own op byte, and is reported exactly when
that byte has no layout, once a whole body of at least `op` and `req` is in. -/
theorem decode_unknownOp_iff (b : Bytes) (op : UInt8) :
    decode b = .error (.unknownOp op) ↔
      ∃ len, Clu.Wire.Frame.header? b = some len ∧ 5 ≤ len ∧ len ≤ maxFrame ∧
        4 + len ≤ b.length ∧ b[4]? = some op ∧ layout op = none := by
  constructor
  · intro h
    rcases decode_error_cases b _ h with ⟨n, hn⟩ | ⟨-, hn⟩ | ⟨op', fields, c, hp, hd⟩
    · cases hn
    · cases hn
    · rcases decodeFields_error op' fields _ hd with ⟨-, he⟩ | ⟨h4, hl, he⟩ | ⟨-, L, -, he | ⟨he, -⟩⟩
      · cases he
      · cases he
        have hb := Clu.Wire.Frame.consumed_bounds maxFrame b op fields c hp
        have hop := parse_frame_op maxFrame b op fields c hp
        match b, hp with
        | b0 :: b1 :: b2 :: b3 :: rest, hp =>
          simp only [Clu.Wire.Frame.parse] at hp
          split at hp
          · cases hp
          · split at hp
            · cases hp
            · split at hp
              · cases hp
              · rename_i hm hs hz
                cases hp
                simp only [List.length_drop, List.length_take] at h4
                refine ⟨be32 b0 b1 b2 b3, rfl, by omega, by omega, ?_, hop, hl⟩
                simp only [List.length_cons]; omega
      · cases he
      · cases he
  · intro ⟨len, hh, h5, hm, hb, hop, hl⟩
    obtain ⟨op', fields, hp, hf, hop'⟩ := parse_frame_of_header b len hh (by omega) hm hb
    rw [hop] at hop'
    cases hop'
    rw [decode, decodeWith_of_parse layout _ _ _ _ hp]
    have hd : decodeFieldsWith layout op fields = .error (.unknownOp op) := by
      unfold decodeFieldsWith
      rw [ite_eq_right (by omega), hl]
    rw [hd]

/-- The error classification. Apart from `oversized` (decided by the header)
and `truncated 0` (a body too short for op and `req`), every error names the
op byte the frame carries: `unknownOp` when the table has no layout for it,
`truncated` or `badString` when it has one, and `badString` only for a layout
that reads a string. -/
theorem decode_error_classification (b : Bytes) (e : Err) (h : decode b = .error e) :
    (∃ n, e = .oversized n ∧ ∃ len, Clu.Wire.Frame.header? b = some len ∧ maxFrame < len) ∨
      e = .truncated 0 ∨
      ∃ op, b[4]? = some op ∧
        ((e = .unknownOp op ∧ layout op = none) ∨
          ∃ L, layout op = some L ∧ (e = .truncated op ∨ (e = .badString op ∧ L.hasStr = true))) := by
  rcases decode_error_cases b e h with ⟨n, hn⟩ | ⟨-, hn⟩ | ⟨op, fields, c, hp, hd⟩
  · subst hn
    exact Or.inl ⟨n, rfl, n, ((decode_oversized_iff b n).1 h)⟩
  · exact Or.inr (Or.inl hn)
  · have hop := parse_frame_op maxFrame b op fields c hp
    rcases decodeFields_error op fields e hd with ⟨-, he⟩ | ⟨-, hl, he⟩ | ⟨-, L, hl, hr⟩
    · exact Or.inr (Or.inl he)
    · exact Or.inr (Or.inr ⟨op, hop, Or.inl ⟨he, hl⟩⟩)
    · exact Or.inr (Or.inr ⟨op, hop, Or.inr ⟨L, hl, hr⟩⟩)

/-! ## Decoded strings are UTF-8 -/

theorem rdStr_ok_valid (b s r : Bytes) (h : rdStr b = .ok s r) : validUtf8 s = true := by
  unfold rdStr at h
  split at h
  · split at h
    · cases h
    · split at h
      · rename_i hv; cases h; exact hv
      · cases h
  · cases h

theorem rdPairs_ok_valid (n : Nat) (b : Bytes) (ps : List (Bytes × Bytes)) (r : Bytes)
    (h : rdPairs n b = .ok ps r) : pairsUtf8 ps = true := by
  induction n generalizing b ps r with
  | zero => simp only [rdPairs, Res.ok.injEq] at h; rw [← h.1]; rfl
  | succ n ih =>
    simp only [rdPairs] at h
    cases hk : rdStr b with
    | trunc => rw [hk] at h; cases h
    | bad => rw [hk] at h; cases h
    | ok k r1 =>
      rw [hk, Res.ok_bind] at h
      cases hv : rdStr r1 with
      | trunc => rw [hv] at h; cases h
      | bad => rw [hv] at h; cases h
      | ok v r2 =>
        rw [hv, Res.ok_bind] at h
        cases hp : rdPairs n r2 with
        | trunc => rw [hp] at h; cases h
        | bad => rw [hp] at h; cases h
        | ok ps' r3 =>
          rw [hp, Res.ok_bind, Res.ok.injEq] at h
          rw [← h.1]
          simp [pairsUtf8, rdStr_ok_valid _ _ _ hk, rdStr_ok_valid _ _ _ hv, ih _ _ _ hp]

theorem rdEntries_ok_valid (n : Nat) (b : Bytes) (es : List Entry) (r : Bytes)
    (h : rdEntries n b = .ok es r) : entriesUtf8 es = true := by
  induction n generalizing b es r with
  | zero => simp only [rdEntries, Res.ok.injEq] at h; rw [← h.1]; rfl
  | succ n ih =>
    simp only [rdEntries] at h
    cases hk : rdStr b with
    | trunc => rw [hk] at h; cases h
    | bad => rw [hk] at h; cases h
    | ok name r1 =>
      rw [hk, Res.ok_bind] at h
      cases ha : rdU8 r1 with
      | trunc => rw [ha] at h; cases h
      | bad => rw [ha] at h; cases h
      | ok att r2 =>
        rw [ha, Res.ok_bind] at h
        cases hm : rdU64 r2 with
        | trunc => rw [hm] at h; cases h
        | bad => rw [hm] at h; cases h
        | ok ms r3 =>
          rw [hm, Res.ok_bind] at h
          cases hc : rdStr r3 with
          | trunc => rw [hc] at h; cases h
          | bad => rw [hc] at h; cases h
          | ok cwd r4 =>
            rw [hc, Res.ok_bind] at h
            cases he : rdEntries n r4 with
            | trunc => rw [he] at h; cases h
            | bad => rw [he] at h; cases h
            | ok es' r5 =>
              rw [he, Res.ok_bind, Res.ok.injEq] at h
              rw [← h.1]
              simp [entriesUtf8, rdStr_ok_valid _ _ _ hk, rdStr_ok_valid _ _ _ hc, ih _ _ _ he]

theorem Res.bind_ok_inv {α β : Type} (x : Res α) (f : α → Bytes → Res β) (b : β) (r : Bytes)
    (h : x.bind f = .ok b r) : ∃ a r', x = .ok a r' ∧ f a r' = .ok b r := by
  cases x with
  | ok a r' => exact ⟨a, r', rfl, h⟩
  | trunc => cases h
  | bad => cases h

theorem rdExts_ok_valid (n : Nat) (b : Bytes) (xs : List Ext) (r : Bytes)
    (h : rdExts n b = .ok xs r) : extsUtf8 xs = true := by
  induction n generalizing b xs r with
  | zero => simp only [rdExts, Res.ok.injEq] at h; rw [← h.1]; rfl
  | succ n ih =>
    simp only [rdExts] at h
    obtain ⟨fg, r1, hf, h⟩ := Res.bind_ok_inv _ _ _ _ h
    obtain ⟨act, r2, -, h⟩ := Res.bind_ok_inv _ _ _ _ h
    obtain ⟨cwd, r3, hc, h⟩ := Res.bind_ok_inv _ _ _ _ h
    obtain ⟨xs', r4, hxs, h⟩ := Res.bind_ok_inv _ _ _ _ h
    simp only [Res.ok.injEq] at h
    rw [← h.1]
    simp [extsUtf8, rdStr_ok_valid _ _ _ hf, rdStr_ok_valid _ _ _ hc, ih _ _ _ hxs]

theorem rdStrs_ok_valid (n : Nat) (b : Bytes) (ss : List Bytes) (r : Bytes)
    (h : rdStrs n b = .ok ss r) : strsUtf8 ss = true := by
  induction n generalizing b ss r with
  | zero => simp only [rdStrs, Res.ok.injEq] at h; rw [← h.1]; rfl
  | succ n ih =>
    simp only [rdStrs] at h
    obtain ⟨s, r1, hs, h⟩ := Res.bind_ok_inv _ _ _ _ h
    obtain ⟨ss', r2, hss, h⟩ := Res.bind_ok_inv _ _ _ _ h
    simp only [Res.ok.injEq] at h
    rw [← h.1]
    simp [strsUtf8, rdStr_ok_valid _ _ _ hs, ih _ _ _ hss]

theorem rdExecRows_ok_valid (n : Nat) (b : Bytes) (xs : List ExecRow) (r : Bytes)
    (h : rdExecRows n b = .ok xs r) : execRowsUtf8 xs = true := by
  induction n generalizing b xs r with
  | zero => simp only [rdExecRows, Res.ok.injEq] at h; rw [← h.1]; rfl
  | succ n ih =>
    simp only [rdExecRows] at h
    obtain ⟨i, r1, hi, h⟩ := Res.bind_ok_inv _ _ _ _ h
    obtain ⟨p, r2, hp, h⟩ := Res.bind_ok_inv _ _ _ _ h
    obtain ⟨_, _, -, h⟩ := Res.bind_ok_inv _ _ _ _ h
    obtain ⟨xs', r4, hxs, h⟩ := Res.bind_ok_inv _ _ _ _ h
    simp only [Res.ok.injEq] at h
    rw [← h.1]
    simp [execRowsUtf8, rdStr_ok_valid _ _ _ hi, rdStr_ok_valid _ _ _ hp, ih _ _ _ hxs]

theorem rdPidPairs_ok_valid (n : Nat) (b : Bytes) (ps : List (Bytes × UInt32)) (r : Bytes)
    (h : rdPidPairs n b = .ok ps r) : pidPairsUtf8 ps = true := by
  induction n generalizing b ps r with
  | zero => simp only [rdPidPairs, Res.ok.injEq] at h; rw [← h.1]; rfl
  | succ n ih =>
    simp only [rdPidPairs] at h
    obtain ⟨name, r1, hn, h⟩ := Res.bind_ok_inv _ _ _ _ h
    obtain ⟨_, r2, -, h⟩ := Res.bind_ok_inv _ _ _ _ h
    obtain ⟨ps', r3, hps, h⟩ := Res.bind_ok_inv _ _ _ _ h
    simp only [Res.ok.injEq] at h
    rw [← h.1]
    simp [pidPairsUtf8, rdStr_ok_valid _ _ _ hn, ih _ _ _ hps]

theorem rdField_ok_valid (f : Field) (b : Bytes) (v : Val) (r : Bytes)
    (h : rdField f b = .ok v r) : v.utf8Ok = true := by
  cases f with
  | u8 => obtain ⟨_, _, _, h⟩ := Res.bind_ok_inv _ _ _ _ h; cases h; rfl
  | u16 => obtain ⟨_, _, _, h⟩ := Res.bind_ok_inv _ _ _ _ h; cases h; rfl
  | u32 => obtain ⟨_, _, _, h⟩ := Res.bind_ok_inv _ _ _ _ h; cases h; rfl
  | u64 => obtain ⟨_, _, _, h⟩ := Res.bind_ok_inv _ _ _ _ h; cases h; rfl
  | strs =>
    obtain ⟨_, _, _, h⟩ := Res.bind_ok_inv _ _ _ _ h
    obtain ⟨ss, _, hss, h⟩ := Res.bind_ok_inv _ _ _ _ h
    cases h; exact rdStrs_ok_valid _ _ _ _ hss
  | execs =>
    obtain ⟨_, _, _, h⟩ := Res.bind_ok_inv _ _ _ _ h
    obtain ⟨xs, _, hxs, h⟩ := Res.bind_ok_inv _ _ _ _ h
    cases h; exact rdExecRows_ok_valid _ _ _ _ hxs
  | code => obtain ⟨_, _, _, h⟩ := Res.bind_ok_inv _ _ _ _ h; cases h; rfl
  | str =>
    obtain ⟨s, _, hs, h⟩ := Res.bind_ok_inv _ _ _ _ h
    cases h; exact rdStr_ok_valid _ _ _ hs
  | pairs =>
    obtain ⟨_, _, _, h⟩ := Res.bind_ok_inv _ _ _ _ h
    obtain ⟨ps, _, hps, h⟩ := Res.bind_ok_inv _ _ _ _ h
    cases h; exact rdPairs_ok_valid _ _ _ _ hps
  | entries =>
    obtain ⟨_, _, _, h⟩ := Res.bind_ok_inv _ _ _ _ h
    obtain ⟨es, _, hes, h⟩ := Res.bind_ok_inv _ _ _ _ h
    cases h; exact rdEntries_ok_valid _ _ _ _ hes
  | pidPairs =>
    obtain ⟨_, _, _, h⟩ := Res.bind_ok_inv _ _ _ _ h
    obtain ⟨ps, _, hps, h⟩ := Res.bind_ok_inv _ _ _ _ h
    cases h; exact rdPidPairs_ok_valid _ _ _ _ hps

theorem rdFields_ok_valid (fs : List Field) (b : Bytes) (vs : List Val) (r : Bytes)
    (h : rdFields fs b = .ok vs r) : valsUtf8 vs = true := by
  induction fs generalizing b vs r with
  | nil => simp only [rdFields, Res.ok.injEq] at h; rw [← h.1]; rfl
  | cons f fs ih =>
    simp only [rdFields] at h
    obtain ⟨v, r1, hv, h⟩ := Res.bind_ok_inv _ _ _ _ h
    obtain ⟨vs', r2, hvs, h⟩ := Res.bind_ok_inv _ _ _ _ h
    simp only [Res.ok.injEq] at h
    rw [← h.1]
    simp [valsUtf8, rdField_ok_valid _ _ _ _ hv, ih _ _ _ hvs]

theorem rdLast_ok_valid (l : Option Last) (b : Bytes) (lv : Option LastVal) (r : Bytes)
    (h : rdLast l b = .ok lv r) : lastUtf8 lv = true := by
  match l, b with
  | none, _ => simp only [rdLast, Res.ok.injEq] at h; rw [← h.1]; rfl
  | some .tail, _ => simp only [rdLast, Res.ok.injEq] at h; rw [← h.1]; rfl
  | some .optStr, [] => simp only [rdLast, Res.ok.injEq] at h; rw [← h.1]; rfl
  | some .optStr, a :: b' =>
    simp only [rdLast] at h
    obtain ⟨s, _, hs, h⟩ := Res.bind_ok_inv _ _ _ _ h
    simp only [Res.ok.injEq] at h
    rw [← h.1]
    exact rdStr_ok_valid _ _ _ hs
  | some .optExts, [] => simp only [rdLast, Res.ok.injEq] at h; rw [← h.1]; rfl
  | some .optExts, a :: b' =>
    simp only [rdLast] at h
    obtain ⟨n, _, -, h⟩ := Res.bind_ok_inv _ _ _ _ h
    obtain ⟨xs, _, hxs, h⟩ := Res.bind_ok_inv _ _ _ _ h
    simp only [Res.ok.injEq] at h
    rw [← h.1]
    exact rdExts_ok_valid _ _ _ _ hxs
  | some .optExtsStall, [] => simp only [rdLast, Res.ok.injEq] at h; rw [← h.1]; rfl
  | some .optExtsStall, a :: b' =>
    simp only [rdLast] at h
    obtain ⟨n, _, -, h⟩ := Res.bind_ok_inv _ _ _ _ h
    obtain ⟨xs, _, hxs, h⟩ := Res.bind_ok_inv _ _ _ _ h
    obtain ⟨_, _, -, h⟩ := Res.bind_ok_inv _ _ _ _ h
    simp only [Res.ok.injEq] at h
    rw [← h.1]
    exact rdExts_ok_valid _ _ _ _ hxs

theorem getD_utf8 (vs : List Val) (i : Nat) (h : valsUtf8 vs = true) :
    (vs.getD i (.u8 0)).utf8Ok = true := by
  induction vs generalizing i with
  | nil => rfl
  | cons v vs ih =>
    simp only [valsUtf8, Bool.and_eq_true] at h
    cases i with
    | zero => exact h.1
    | succ i => exact ih i h.2

theorem Val.asStr_valid (v : Val) (h : v.utf8Ok = true) : validUtf8 v.asStr = true := by
  cases v <;> first | exact h | rfl

theorem Val.asPairs_valid (v : Val) (h : v.utf8Ok = true) : pairsUtf8 v.asPairs = true := by
  cases v <;> first | exact h | rfl

theorem Val.asEntries_valid (v : Val) (h : v.utf8Ok = true) :
    entriesUtf8 v.asEntries = true := by
  cases v <;> first | exact h | rfl

theorem Val.asStrs_valid (v : Val) (h : v.utf8Ok = true) : strsUtf8 v.asStrs = true := by
  cases v <;> first | exact h | rfl

theorem Val.asExecs_valid (v : Val) (h : v.utf8Ok = true) :
    execRowsUtf8 v.asExecs = true := by
  cases v <;> first | exact h | rfl

theorem Val.asPidPairs_valid (v : Val) (h : v.utf8Ok = true) :
    pidPairsUtf8 v.asPidPairs = true := by
  cases v <;> first | exact h | rfl

theorem asOptStr_valid (lv : Option LastVal) (h : lastUtf8 lv = true) :
    lastUtf8 (some (.optStr (asOptStr lv))) = true := by
  match lv with
  | none => rfl
  | some (.tail _) => rfl
  | some (.optStr none) => rfl
  | some (.optStr (some s)) => exact h
  | some (.optExts _) => rfl
  | some (.optExtsStall _ _) => rfl

theorem asOptExts_valid (lv : Option LastVal) (h : lastUtf8 lv = true) :
    lastUtf8 (some (.optExts (asOptExts lv))) = true := by
  match lv with
  | none => rfl
  | some (.tail _) => rfl
  | some (.optStr _) => rfl
  | some (.optExts none) => rfl
  | some (.optExts (some xs)) => exact h
  | some (.optExtsStall none _) => rfl
  | some (.optExtsStall (some xs) _) => exact h

/-- The v9 open field's strings are its v7 block's. -/
@[simp] theorem LastVal.utf8Ok_optExtsStall (x : Option (List Ext)) (s : Option (List UInt64)) :
    (LastVal.optExtsStall x s).utf8Ok = (LastVal.optExts x).utf8Ok := by
  cases x <;> rfl

theorem ofVals_utf8 (op : UInt8) (vs : List Val) (lv : Option LastVal)
    (hv : valsUtf8 vs = true) (hl : lastUtf8 lv = true) : (Frame.ofVals op vs lv).utf8Ok = true := by
  have s := fun i => Val.asStr_valid _ (getD_utf8 vs i hv)
  have p := fun i => Val.asPairs_valid _ (getD_utf8 vs i hv)
  have e := fun i => Val.asEntries_valid _ (getD_utf8 vs i hv)
  have ss := fun i => Val.asStrs_valid _ (getD_utf8 vs i hv)
  have xr := fun i => Val.asExecs_valid _ (getD_utf8 vs i hv)
  have pp := fun i => Val.asPidPairs_valid _ (getD_utf8 vs i hv)
  have o := asOptStr_valid lv hl
  have x := asOptExts_valid lv hl
  unfold Frame.ofVals
  split <;>
    simp only [Frame.utf8Ok, Frame.vals, valsUtf8, Val.utf8Ok, lastUtf8, LastVal.utf8Ok,
      Bool.and_true, Bool.true_and, Bool.and_eq_true] at * <;>
    (try split) <;>
    simp_all [valsUtf8, Val.utf8Ok]

/-- Every frame `decode` returns has UTF-8 strings: it is a Rust `MuxFrame`. -/
theorem decode_utf8Ok (b : Bytes) (f : Frame) (c : Nat) (h : decode b = .frame f c) :
    f.utf8Ok = true := by
  obtain ⟨op, fields, -, hd⟩ := decodeWith_frame layout b f c h
  unfold decodeFieldsWith at hd
  split at hd
  · cases hd
  · split at hd
    · cases hd
    · split at hd
      · cases hd
      · cases hd
      · rename_i vs r hvs
        split at hd
        · cases hd
        · cases hd
        · rename_i lv r' hlv
          cases hd
          exact ofVals_utf8 _ _ _ (rdFields_ok_valid _ _ _ _ hvs) (rdLast_ok_valid _ _ _ _ hlv)

/-! ## Trailing bytes -/

theorem decodeFields_ok (lay : UInt8 → Option Layout) (op : UInt8) (fields : Bytes) (L : Layout)
    (vs : List Val) (r : Bytes) (lv : Option LastVal) (r' : Bytes) (hlay : lay op = some L)
    (h4 : 4 ≤ fields.length) (hf : rdFields L.fields fields = .ok vs r)
    (hl : rdLast L.last r = .ok lv r') :
    decodeFieldsWith lay op fields = .ok (Frame.ofVals op vs lv) := by
  unfold decodeFieldsWith
  have h4' : ¬ fields.length < 4 := by omega
  rw [ite_eq_right h4', hlay]
  simp only [hf, hl]

theorem decodeFields_last_trunc (lay : UInt8 → Option Layout) (op : UInt8) (fields : Bytes)
    (L : Layout) (vs : List Val) (r : Bytes) (hlay : lay op = some L) (h4 : 4 ≤ fields.length)
    (hf : rdFields L.fields fields = .ok vs r) (hl : rdLast L.last r = .trunc) :
    decodeFieldsWith lay op fields = .error (.truncated op) := by
  unfold decodeFieldsWith
  have h4' : ¬ fields.length < 4 := by omega
  rw [ite_eq_right h4', hlay]
  simp only [hf, hl]

theorem rdLast_absorb (lv : Option LastVal) (j : Bytes) (hl : lastErr lv = none)
    (hu : lastUtf8 lv = true)
    (hj : lv = some (.optStr none) ∨ lv = some (.optExts none) ∨
      (∃ x, lv = some (.optExtsStall x none)) → j = []) :
    ∃ r, rdLast (lv.map LastVal.kind) (wrLast lv ++ j) = .ok (absorbLast lv j) r := by
  match lv with
  | none => exact ⟨j, rfl⟩
  | some (.tail d) => exact ⟨[], rfl⟩
  | some (.optStr none) => rw [hj (Or.inl rfl)]; exact ⟨[], rfl⟩
  | some (.optExts none) => rw [hj (Or.inr (Or.inl rfl))]; exact ⟨[], rfl⟩
  | some (.optExtsStall x none) =>
    rw [hj (Or.inr (Or.inr ⟨x, rfl⟩)), List.append_nil]
    exact ⟨[], by rw [rdLast_wrLast _ hl, ite_eq_left hu]; rfl⟩
  | some (.optExtsStall none (some _)) => simp [lastErr, LastVal.lenErr] at hl
  | some (.optExtsStall (some xs) (some ss)) =>
    simp only [lastErr, LastVal.lenErr, or_eq_none, countErr_eq_none, stallErr] at hl
    have hu' : extsUtf8 xs = true := hu
    refine ⟨j, ?_⟩
    simp only [Option.map, LastVal.kind, wrLast, LastVal.wr, List.append_assoc]
    obtain ⟨a, b, hab⟩ : ∃ a b, u16be xs.length ++ (wrExts xs ++ (u16be ss.length ++
        (wrStalls ss ++ j))) = a :: b :: (wrExts xs ++ (u16be ss.length ++ (wrStalls ss ++ j))) :=
      ⟨_, _, rfl⟩
    rw [hab, rdLast, ← hab, rdU16_u16be _ _ hl.1, Res.ok_bind, Nat.toUInt16,
      UInt16.toNat_ofNat', Nat.mod_eq_of_lt (by omega), rdExts_wrExts _ _ hl.2.1, ite_eq_left hu',
      Res.ok_bind, rdStallBlock_wr _ _ hl.2.2]
    rfl
  | some (.optExts (some xs)) =>
    simp only [lastErr, LastVal.lenErr, or_eq_none, countErr_eq_none] at hl
    have hu' : extsUtf8 xs = true := hu
    refine ⟨j, ?_⟩
    simp only [Option.map, LastVal.kind, wrLast, LastVal.wr]
    obtain ⟨a, b, hab⟩ : ∃ a b, u16be xs.length ++ wrExts xs ++ j = a :: b :: (wrExts xs ++ j) :=
      ⟨_, _, rfl⟩
    have hw : u16be xs.length ++ wrExts xs ++ j = u16be xs.length ++ (wrExts xs ++ j) := by simp
    rw [hab, rdLast, ← hab, hw, rdU16_u16be _ _ hl.1, Res.ok_bind, Nat.toUInt16,
      UInt16.toNat_ofNat', Nat.mod_eq_of_lt (by omega), rdExts_wrExts _ _ hl.2, ite_eq_left hu']
    rfl
  | some (.optStr (some s)) =>
    simp only [lastErr, LastVal.lenErr, strErr_eq_none] at hl
    have hu' : validUtf8 s = true := hu
    refine ⟨j, ?_⟩
    simp only [Option.map, LastVal.kind, wrLast, LastVal.wr]
    obtain ⟨a, b, hab⟩ : ∃ a b, wrStr s = a :: b :: s := ⟨_, _, rfl⟩
    have h1 : rdLast (some .optStr) (wrStr s ++ j) = (rdStr (wrStr s ++ j)).bind
        fun s r' => .ok (some (.optStr (some s))) r' := by
      rw [hab]; rfl
    rw [h1, rdStr_wrStr _ _ hl, ite_eq_left hu']
    rfl

theorem ofVals_absorb (f : Frame) (j : Bytes) :
    Frame.ofVals f.op f.vals.1 (absorbLast f.vals.2 j) = f.absorb j := by
  cases f with
  | write n d c =>
    simp only [Frame.op, Frame.vals]
    split
    · rename_i hc
      rw [List.isEmpty_iff] at hc
      subst hc
      rfl
    · rfl
  | attach q n i co ro cid b => cases b <;> rfl
  | upgradeResult q b e => cases b <;> rfl
  | bool q b => cases b <;> rfl
  | bytes q b d => cases b <;> rfl
  | execText q i l j => cases j <;> rfl
  | execStarted q b e => cases b <;> rfl
  | execPageData q b f em en st d => cases b <;> cases en <;> rfl
  | execWatching q b f r => cases b <;> rfl
  | execEnd i k c t b e => cases b <;> rfl
  | _ => rfl

/-- Trailing-byte tolerance, stated as the policy it is (decode is not
canonical): bytes after a frame's last field, inside its length, are data for a
layout that ends in a raw tail and are ignored after any other, once an
optional field is present (HELLO_OK's `build_version`, ENTRIES' v9 stall
block): after an absent one, they are that field — after an ENTRIES without its
stall block, the stall block (or, without its v7 block, the v7 block). This is
what keeps a trailing field additive: an older reader skips it and stays in
step (`helloOk_read_before_v5`, `entries_read_before_v7`,
`entries_read_before_v9`). -/
theorem decode_trailing (f : Frame) (j r : Bytes) (hf : f.WF)
    (hj : f.bodyLen + j.length ≤ maxFrame)
    (hho : (∃ q v p s, f = .helloOk q v p s none) → j = [])
    (hen : (∃ q es x, f = .entries q es x none) → j = []) :
    decode (Clu.Wire.Frame.encode f.op (f.fieldBytes ++ j) ++ r) =
      .frame (f.absorb j) (f.bodyLen + j.length + 4) := by
  obtain ⟨hl, hu, -⟩ := hf
  simp only [Frame.lenErr, or_eq_none] at hl
  simp only [Frame.utf8Ok, Bool.and_eq_true] at hu
  have hw : (f.fieldBytes ++ j).length + 1 ≤ maxFrame := by
    simp only [List.length_append]; simp only [Frame.bodyLen] at hj; omega
  have hw' : (f.fieldBytes ++ j).length + 1 < 2 ^ 32 := by simp only [maxFrame] at hw; omega
  have hp := Clu.Wire.Frame.parse_encode maxFrame f.op (f.fieldBytes ++ j) r hw hw'
  rw [decode, decodeWith_of_parse layout _ _ _ _ hp]
  have h4 := fieldBytes_length f
  have hj' : f.vals.2 = some (.optStr none) ∨ f.vals.2 = some (.optExts none) ∨
      (∃ x, f.vals.2 = some (.optExtsStall x none)) → j = [] := by
    rintro (hv | hv | ⟨x, hv⟩)
    · apply hho
      cases f <;> simp [Frame.vals] at hv
      · rename_i n d c; split at hv <;> cases hv
      · rename_i q v p s bv; subst hv; exact ⟨q, v, p, s, rfl⟩
    · exfalso
      cases f <;> simp [Frame.vals] at hv
      rename_i n d c; split at hv <;> cases hv
    · apply hen
      cases f <;> simp [Frame.vals] at hv
      · rename_i n d c; split at hv <;> cases hv
      · rename_i q es x' s; obtain ⟨-, rfl⟩ := hv; exact ⟨q, es, x', rfl⟩
  obtain ⟨r', hr'⟩ := rdLast_absorb f.vals.2 j hl.2 hu.2 hj'
  have hd : decodeFieldsWith layout f.op (f.fieldBytes ++ j) = .ok (f.absorb j) := by
    unfold decodeFieldsWith
    rw [ite_eq_right (by simp only [List.length_append]; omega), layout_op]
    simp only [Frame.fieldBytes, List.append_assoc]
    rw [rdFields_wrVals _ _ hl.1, ite_eq_left hu.1]
    simp only [hr', ofVals_absorb]
  rw [hd]
  simp only [List.length_append, Frame.bodyLen]
  congr 1
  omega

/-! ## Layouts across versions -/

/-- v3 WRITE layout equality: an unattributed WRITE is byte for byte the v3
frame, so an adopted v3 daemon still reads it. -/
theorem write_v3_layout (name data : Bytes) : encode (.write name data []) = v3Write name data := by
  simp only [encode, Clu.Wire.Frame.encode, Frame.op, Frame.fieldBytes, Frame.vals,
    List.isEmpty_nil, ite_true, wrVals, Val.wr, wrStr, wrLast, LastVal.wr, v3Write]
  have hl : (u32be (UInt32.toNat 0) ++ (u16be name.length ++ name ++ []) ++ data).length + 1 =
      7 + name.length + data.length := by
    simp [u32be, u16be]; omega
  rw [hl]
  simp [u32be]

/-- An attributed WRITE is a different op, which a v3 daemon rejects as
unknown instead of typing the `conn_id` into the shell. -/
theorem write_attr_op (name data connId : Bytes) (hc : connId ≠ []) :
    (encode (.write name data connId))[4]? = some 0x0f ∧ layoutAt 3 0x0f = none := by
  have hc' : connId.isEmpty = false := by cases connId <;> simp_all
  refine ⟨?_, rfl⟩
  simp [encode, Clu.Wire.Frame.encode, Frame.op, hc', u32be]

/-- The pre-v5 HELLO_OK body is a prefix of the v5 body: `build_version` is
appended, nothing before it moves. -/
theorem helloOk_v4_body_prefix (q v p s : UInt32) (bv : Bytes) :
    (Frame.helloOk q v p s none).body <+: (Frame.helloOk q v p s (some bv)).body :=
  ⟨wrStr bv, by simp [Frame.body, Frame.fieldBytes, Frame.vals, wrLast, LastVal.wr, Frame.op]⟩

/-- A reader from before v5 decodes a v5 HELLO_OK to the fields it knows,
consumes the whole frame, and so stays in step with the stream. -/
theorem helloOk_read_before_v5 (vv : Nat) (h1 : 1 ≤ vv) (h5 : vv < 5) (q v p s : UInt32)
    (bv r : Bytes) (hf : (Frame.helloOk q v p s (some bv)).WF) :
    decodeAt vv (encode (.helloOk q v p s (some bv)) ++ r) =
      .frame (.helloOk q v p s none) (encode (.helloOk q v p s (some bv))).length := by
  obtain ⟨-, -, hm⟩ := hf
  have hw : (Frame.helloOk q v p s (some bv)).fieldBytes.length + 1 < 2 ^ 32 := by
    simp only [Frame.bodyLen, maxFrame] at hm; omega
  have hp := Clu.Wire.Frame.parse_encode maxFrame 0x81 _ r hm hw
  rw [decodeAt, encode, show (Frame.helloOk q v p s (some bv)).op = 0x81 from rfl,
    decodeWith_of_parse _ _ _ _ _ hp]
  have hla : layoutAt vv 0x81 = some ⟨[.u32, .u32, .u32, .u32], none⟩ := by
    simp [layoutAt, opInfo, openSince, h1, h5]
  have hv : [Field.u32, .u32, .u32, .u32] = ([Val.u32 q, .u32 v, .u32 p, .u32 s]).map Val.kind :=
    rfl
  have hf : rdFields [.u32, .u32, .u32, .u32] (Frame.helloOk q v p s (some bv)).fieldBytes =
      .ok [.u32 q, .u32 v, .u32 p, .u32 s] (wrStr bv) := by
    rw [hv]
    exact rdFields_wrVals _ _ rfl
  rw [decodeFields_ok _ _ _ _ _ _ none (wrStr bv) hla (fieldBytes_length _) hf rfl]
  simp only [Frame.ofVals, List.getD, asOptStr]
  congr 1

/-- `build_version` is optional only as a whole. A HELLO_OK body
with bytes after `sessions` that do not make a whole string is truncated, not
a pre-v5 daemon. -/
theorem helloOk_partial_build_version (q v p s : UInt32) (junk r : Bytes) (hne : junk ≠ [])
    (ht : rdStr junk = .trunc) (hm : 17 + junk.length ≤ maxFrame) :
    decode (Clu.Wire.Frame.encode 0x81 (wrVals [.u32 q, .u32 v, .u32 p, .u32 s] ++ junk) ++ r) =
      .error (.truncated 0x81) := by
  have hl16 : (wrVals [.u32 q, .u32 v, .u32 p, .u32 s]).length = 16 := by
    simp [wrVals, Val.wr, u32be]
  have hw : (wrVals [.u32 q, .u32 v, .u32 p, .u32 s] ++ junk).length + 1 ≤ maxFrame := by
    simp only [List.length_append, hl16]; omega
  have hw' : (wrVals [.u32 q, .u32 v, .u32 p, .u32 s] ++ junk).length + 1 < 2 ^ 32 := by
    simp only [maxFrame] at hw; omega
  have hp := Clu.Wire.Frame.parse_encode maxFrame 0x81 _ r hw hw'
  rw [decode, decodeWith_of_parse layout _ _ _ _ hp]
  have hv : [Field.u32, .u32, .u32, .u32] = ([Val.u32 q, .u32 v, .u32 p, .u32 s]).map Val.kind :=
    rfl
  have hf : rdFields [.u32, .u32, .u32, .u32] (wrVals [.u32 q, .u32 v, .u32 p, .u32 s] ++ junk) =
      .ok [.u32 q, .u32 v, .u32 p, .u32 s] junk := by
    rw [hv]
    exact rdFields_wrVals _ _ rfl
  have hl : rdLast (some .optStr) junk = .trunc := by
    cases junk with
    | nil => exact absurd rfl hne
    | cons a rest =>
      show (rdStr (a :: rest)).bind _ = _
      rw [ht]
      rfl
  rw [decodeFields_last_trunc layout 0x81 _ ⟨[.u32, .u32, .u32, .u32], some .optStr⟩ _ _ rfl
    (by simp only [List.length_append, hl16]; omega) hf hl]

/-! ## What decoding forgets: decode is not canonical -/

/-- A bool is any nonzero byte, here for BOOL on the whole decode path; every
other bool field is `bool_fields_lenient`. -/
theorem decode_bool_lenient (q : UInt32) (x : UInt8) (r : Bytes) :
    decode (Clu.Wire.Frame.encode 0x82 (u32be q.toNat ++ [x]) ++ r) =
      .frame (.bool q (x != 0)) 10 := by
  have hp := Clu.Wire.Frame.parse_encode maxFrame 0x82 (u32be q.toNat ++ [x]) r
    (by simp [u32be, maxFrame]) (by simp [u32be])
  rw [decode, decodeWith_of_parse layout _ _ _ _ hp]
  have hf : rdFields [.u32, .u8] (u32be q.toNat ++ [x]) = .ok [.u32 q, .u8 x] [] := by
    simp only [rdFields, rdField, rdU32_u32be, Res.ok_bind, rdU8]
  rw [decodeFields_ok layout 0x82 _ ⟨[.u32, .u8], none⟩ _ _ none [] rfl (by simp [u32be]) hf rfl]
  simp [u32be, Frame.ofVals, List.getD, Val.asU32, Val.asU8]

/-- A one-way request is read whatever `req` it carries; `encode` writes 0. -/
theorem decode_detach_ignores_req (q : UInt32) (name r : Bytes) (hn : name.length < 65536)
    (hv : validUtf8 name = true) (hm : name.length + 7 ≤ maxFrame) :
    decode (Clu.Wire.Frame.encode 0x06 (u32be q.toNat ++ wrStr name) ++ r) =
      .frame (.detach name) (name.length + 11) := by
  have hl : (u32be q.toNat ++ wrStr name).length = name.length + 6 := by
    simp [u32be, wrStr, u16be]
  have hp := Clu.Wire.Frame.parse_encode maxFrame 0x06 (u32be q.toNat ++ wrStr name) r
    (by rw [hl]; omega) (by rw [hl]; simp only [maxFrame] at hm; omega)
  rw [decode, decodeWith_of_parse layout _ _ _ _ hp]
  have hf : rdFields [.u32, .str] (u32be q.toNat ++ wrStr name) = .ok [.u32 q, .str name] [] := by
    have h2 : wrStr name = wrStr name ++ [] := (List.append_nil _).symm
    rw [h2]
    simp only [rdFields, rdField, rdU32_u32be, Res.ok_bind, rdStr_wrStr _ _ hn, ite_eq_left hv]
  rw [decodeFields_ok layout 0x06 _ ⟨[.u32, .str], none⟩ _ _ none [] rfl (by omega) hf rfl, hl]
  rfl

/-- Decode is not canonical: it accepts bytes `encode` never writes. A bool
of 2, a one-way `req` other than 0, WRITE_ATTR with an empty `conn_id` (which
`encode` writes as op 0x04: the empty id means "unattributed"), and a trailing byte
each decode to a frame whose encoding differs from what was read. -/
theorem canonical_breaks :
    decode [0, 0, 0, 6, 0x82, 0, 0, 0, 1, 2] = .frame (.bool 1 true) 10 ∧
      encode (.bool 1 true) ≠ [0, 0, 0, 6, 0x82, 0, 0, 0, 1, 2] ∧
    decode [0, 0, 0, 8, 0x06, 0, 0, 0, 5, 0, 1, 0x61] = .frame (.detach [0x61]) 12 ∧
      encode (.detach [0x61]) ≠ [0, 0, 0, 8, 0x06, 0, 0, 0, 5, 0, 1, 0x61] ∧
    decode [0, 0, 0, 10, 0x0f, 0, 0, 0, 0, 0, 0, 0, 1, 0x61] = .frame (.write [0x61] [] []) 14 ∧
      encode (.write [0x61] [] []) ≠ [0, 0, 0, 10, 0x0f, 0, 0, 0, 0, 0, 0, 0, 1, 0x61] ∧
    decode [0, 0, 0, 6, 0x09, 0, 0, 0, 1, 0xff] = .frame (.list 1) 10 ∧
      encode (.list 1) ≠ [0, 0, 0, 6, 0x09, 0, 0, 0, 1, 0xff] := by
  decide +kernel

/-! ## Versions -/

theorem isCompatible_iff (v : Nat) :
    isCompatible v = true ↔ minCompat ≤ v ∧ v ≤ protoVersion := by
  simp [isCompatible]

/-- `is_compatible` is an interval: it rejects the future as well as the too
distant past, and admits everything between two admitted versions. -/
theorem isCompatible_interval (a b c : Nat) (ha : isCompatible a = true)
    (hc : isCompatible c = true) (hab : a ≤ b) (hbc : b ≤ c) : isCompatible b = true := by
  simp only [isCompatible_iff] at *
  omega

theorem isCompatible_window :
    isCompatible minCompat = true ∧ isCompatible protoVersion = true ∧
      isCompatible (minCompat - 1) = false ∧ isCompatible (protoVersion + 1) = false := by
  decide

/-- The per-frame gates up to v8 are upward-closed: such a feature, once a
daemon has it, every newer daemon has. The v10 and v11 gates are
`gates_v10_v11`. -/
theorem gates_upward_closed (v w : Nat) (h : v ≤ w) :
    (supportsAttributedWrite v = true → supportsAttributedWrite w = true) ∧
      (supportsUpgrade v = true → supportsUpgrade w = true) ∧
      (supportsCreateEnv v = true → supportsCreateEnv w = true) ∧
      (supportsExec v = true → supportsExec w = true) := by
  simp only [supportsAttributedWrite, supportsUpgrade, supportsCreateEnv, supportsExec,
    decide_eq_true_eq]
  omega

/-- The v10 and v11 gates are upward-closed too. -/
theorem gates_v10_v11 (v w : Nat) (h : v ≤ w) :
    (supportsViewerColors v = true → supportsViewerColors w = true) ∧
      (supportsTaskPids v = true → supportsTaskPids w = true) := by
  simp only [supportsViewerColors, supportsTaskPids, decide_eq_true_eq]
  omega

theorem mem_knownOps (v : Nat) (op : UInt8) :
    op ∈ knownOps v ↔
      op ∈ allOps ∧ ∃ i, opInfo op = some i ∧ i.cls.fromClient = true ∧ i.since ≤ v := by
  unfold knownOps
  rw [List.mem_filter]
  constructor
  · rintro ⟨hm, h⟩
    refine ⟨hm, ?_⟩
    split at h
    · rename_i i hi
      simp only [Bool.and_eq_true, decide_eq_true_eq] at h
      exact ⟨i, hi, h.1, h.2⟩
    · cases h
  · rintro ⟨hm, i, hi, hc, hs⟩
    refine ⟨hm, ?_⟩
    rw [hi]
    simp [hc, hs]

/-- A daemon knows every op an older one knows. -/
theorem knownOps_mono (v w : Nat) (op : UInt8) (h : v ≤ w) (hop : op ∈ knownOps v) :
    op ∈ knownOps w := by
  rw [mem_knownOps] at *
  obtain ⟨hm, i, hi, hc, hs⟩ := hop
  exact ⟨hm, i, hi, hc, by omega⟩

/-- The oldest adopted protocol knows exactly `01..0e`. -/
theorem knownOps_floor :
    knownOps minCompat =
      [0x01, 0x02, 0x03, 0x04, 0x05, 0x06, 0x07, 0x08, 0x09, 0x0a, 0x0b, 0x0c, 0x0d, 0x0e] := by
  decide

/-- The v4, v5 and v6 gates are their ops' entries in the table, so those gates
and the op table cannot drift apart. The exec gate is `execOps_gate`, the v10
and v11 gates `gates_match_table_v10_v11`. -/
theorem gates_match_table (v : Nat) :
    (supportsAttributedWrite v = true ↔ (0x0f : UInt8) ∈ knownOps v) ∧
      (supportsUpgrade v = true ↔ (0x10 : UInt8) ∈ knownOps v) ∧
      (supportsCreateEnv v = true ↔ (0x11 : UInt8) ∈ knownOps v) := by
  simp only [mem_knownOps, supportsAttributedWrite, supportsUpgrade, supportsCreateEnv,
    decide_eq_true_eq]
  refine ⟨⟨fun h => ⟨by decide, _, rfl, rfl, h⟩, fun ⟨_, i, hi, _, hs⟩ => ?_⟩,
    ⟨fun h => ⟨by decide, _, rfl, rfl, h⟩, fun ⟨_, i, hi, _, hs⟩ => ?_⟩,
    ⟨fun h => ⟨by decide, _, rfl, rfl, h⟩, fun ⟨_, i, hi, _, hs⟩ => ?_⟩⟩ <;>
  · simp only [opInfo, Option.some.injEq] at hi
    subst hi
    exact hs

/-- The v10 and v11 gates are their ops' entries in the table. -/
theorem gates_match_table_v10_v11 (v : Nat) :
    (supportsViewerColors v = true ↔ (0x19 : UInt8) ∈ knownOps v) ∧
      (supportsTaskPids v = true ↔ (0x1a : UInt8) ∈ knownOps v) := by
  simp only [mem_knownOps, supportsViewerColors, supportsTaskPids, decide_eq_true_eq]
  refine ⟨⟨fun h => ⟨by decide, _, rfl, rfl, h⟩, fun ⟨_, i, hi, _, hs⟩ => ?_⟩,
    ⟨fun h => ⟨by decide, _, rfl, rfl, h⟩, fun ⟨_, i, hi, _, hs⟩ => ?_⟩⟩ <;>
  · simp only [opInfo, Option.some.injEq] at hi
    subst hi
    exact hs

/-- The exec gate is the exec ops' entries in the table: a daemon knows each of
them exactly when it runs execs. -/
theorem execOps_gate (v : Nat) (op : UInt8) (hop : op ∈ execOps) :
    op ∈ knownOps v ↔ supportsExec v = true := by
  simp only [execOps, List.mem_cons, List.not_mem_nil, or_false] at hop
  simp only [mem_knownOps, supportsExec, decide_eq_true_eq]
  rcases hop with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
  · constructor
    · rintro ⟨-, i, hi, -, hs⟩
      simp only [opInfo, Option.some.injEq] at hi
      subst hi
      exact hs
    · intro h
      exact ⟨by decide, _, rfl, rfl, h⟩

/-- v8 adds exactly the exec requests to what a daemon accepts. -/
theorem knownOps_v8 : knownOps 8 = knownOps 7 ++ execOps := by
  decide

/-- v10 adds exactly SET_COLORS. -/
theorem knownOps_v10 : knownOps 10 = knownOps 9 ++ [0x19] := by
  decide

/-- v11 adds exactly LIST_PIDS. -/
theorem knownOps_v11 : knownOps 11 = knownOps 10 ++ [0x1a] := by
  decide

theorem floor_ops_known (w : Nat) (hw : minCompat ≤ w) (op : UInt8)
    (hop : op ∈ knownOps minCompat) : op ∈ knownOps w :=
  knownOps_mono minCompat w op hw hop

/-- The ops `frame_for` can emit at negotiated version `v`: the v3 set, or a
newer op only once `v` has it. -/
theorem frameFor_op (f g : Frame) (v : Nat) (h : frameFor f v = some g) :
    g.op ∈ knownOps minCompat ∨ (g.op = 0x0f ∧ 4 ≤ v) ∨ (g.op = 0x10 ∧ 5 ≤ v) ∨
      (g.op = 0x11 ∧ 6 ≤ v) ∨ (g.op ∈ execOps ∧ 8 ≤ v) ∨ (g.op = 0x19 ∧ 10 ≤ v) ∨
      (g.op = 0x1a ∧ 11 ≤ v) := by
  cases f with
  | write n d c =>
    simp only [frameFor, Option.some.injEq] at h
    subst h
    by_cases ha : supportsAttributedWrite v = true
    · rw [ite_eq_left ha]
      simp only [Frame.op]
      by_cases hc : c.isEmpty = true
      · rw [ite_eq_left hc]; left; rw [knownOps_floor]; simp
      · rw [ite_eq_right hc]
        simp only [supportsAttributedWrite, decide_eq_true_eq] at ha
        exact Or.inr (Or.inl ⟨rfl, ha⟩)
    · rw [ite_eq_right ha]; left; rw [knownOps_floor]; simp [Frame.op]
  | createEnv q n c co ro e =>
    simp only [frameFor, Option.some.injEq] at h
    subst h
    by_cases ha : supportsCreateEnv v = true
    · rw [ite_eq_left ha]
      simp only [supportsCreateEnv, decide_eq_true_eq] at ha
      exact Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, ha⟩)))
    · rw [ite_eq_right ha]; left; rw [knownOps_floor]; simp [Frame.op]
  | upgrade q =>
    simp only [frameFor] at h
    split at h
    · rename_i ha
      cases h
      simp only [supportsUpgrade, decide_eq_true_eq] at ha
      exact Or.inr (Or.inr (Or.inl ⟨rfl, ha⟩))
    · cases h
  | execStart | execPage | execWatch | execUnwatch | execCancel | execList | execText =>
    simp only [frameFor] at h
    split at h
    · rename_i ha
      cases h
      simp only [supportsExec, decide_eq_true_eq] at ha
      exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨by simp [Frame.op, execOps], ha⟩))))
    · cases h
  | setColors n fgR fgG fgB bgR bgG bgB =>
    simp only [frameFor] at h
    split at h
    · rename_i ha
      cases h
      simp only [supportsViewerColors, decide_eq_true_eq] at ha
      exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, ha⟩)))))
    · cases h
  | listPids q =>
    simp only [frameFor] at h
    split at h
    · rename_i ha
      cases h
      simp only [supportsTaskPids, decide_eq_true_eq] at ha
      exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨rfl, ha⟩)))))
    · cases h
  | hello | create | attach | resize | detach | detachViewer | kill | list | capture | has
  | isAttached | drainRing | shutdown =>
    simp only [frameFor, Option.some.injEq] at h
    subst h
    left
    rw [knownOps_floor]
    simp [Frame.op]
  | helloOk | upgradeResult | bool | bytes | entries | ok | data | exit | size | execStarted
  | execPageData | execWatching | execEntries | execChunk | execEnd | pidEntries =>
    simp [frameFor] at h

/-- **Version-safe send.** Whatever `frame_for` puts on the wire at the
negotiated version, the daemon knows its op, for every daemon this client
drives: one inside the window (where the negotiated version is its own), and a
newer one kept by `hello_accepting_newer` (clamped to this build). For a daemon
newer than this build, `knownOps` is this build's table: the statement then
rests on the protocol's additive-bump rule (a bump only adds ops, proto.rs
module doc), which it assumes and does not prove. -/
theorem version_safe_send (v : Nat) (hv : minCompat ≤ v) (f g : Frame)
    (h : frameFor f (negotiated v) = some g) : g.op ∈ knownOps v := by
  have hn : negotiated v ≤ v := Nat.min_le_left _ _
  rcases frameFor_op f g _ h with
    h3 | ⟨hop, h4⟩ | ⟨hop, h5⟩ | ⟨hop, h6⟩ | ⟨hop, h8⟩ | ⟨hop, h10⟩ | ⟨hop, h11⟩
  · exact floor_ops_known v hv _ h3
  · rw [hop, mem_knownOps]; exact ⟨by decide, _, rfl, rfl, by dsimp only; omega⟩
  · rw [hop, mem_knownOps]; exact ⟨by decide, _, rfl, rfl, by dsimp only; omega⟩
  · rw [hop, mem_knownOps]; exact ⟨by decide, _, rfl, rfl, by dsimp only; omega⟩
  · rw [execOps_gate v _ hop]
    simp only [supportsExec, decide_eq_true_eq]
    omega
  · rw [hop, mem_knownOps]; exact ⟨by decide, _, rfl, rfl, by dsimp only; omega⟩
  · rw [hop, mem_knownOps]; exact ⟨by decide, _, rfl, rfl, by dsimp only; omega⟩

/-- Inside the window the negotiated version is the daemon's own. -/
theorem negotiated_compatible (v : Nat) (hv : isCompatible v = true) : negotiated v = v := by
  simp only [isCompatible_iff] at hv
  simp only [negotiated]; omega

/-- Clamping changes no gate: every gate sits at or below this build's
version, so `frame_for` answers the same for a newer daemon's version and for
its clamp. -/
theorem frameFor_negotiated (f : Frame) (v : Nat) : frameFor f (negotiated v) = frameFor f v := by
  have ha : supportsAttributedWrite (negotiated v) = supportsAttributedWrite v := by
    unfold supportsAttributedWrite negotiated protoVersion; rw [decide_eq_decide]; omega
  have hu : supportsUpgrade (negotiated v) = supportsUpgrade v := by
    unfold supportsUpgrade negotiated protoVersion; rw [decide_eq_decide]; omega
  have hc : supportsCreateEnv (negotiated v) = supportsCreateEnv v := by
    unfold supportsCreateEnv negotiated protoVersion; rw [decide_eq_decide]; omega
  have he : supportsExec (negotiated v) = supportsExec v := by
    unfold supportsExec negotiated protoVersion; rw [decide_eq_decide]; omega
  have hv10 : supportsViewerColors (negotiated v) = supportsViewerColors v := by
    unfold supportsViewerColors negotiated protoVersion; rw [decide_eq_decide]; omega
  have hv11 : supportsTaskPids (negotiated v) = supportsTaskPids v := by
    unfold supportsTaskPids negotiated protoVersion; rw [decide_eq_decide]; omega
  cases f <;> simp only [frameFor, ha, hu, hc, he, hv10, hv11]

/-- With UPGRADE ungated (`frameForLegacy`), version-safe send is false: a v3
daemon, which drops the connection on op `0x10`, is the witness. -/
theorem version_safe_send_breaks :
    ¬ ∀ v f g, isCompatible v = true → frameForLegacy f v = some g → g.op ∈ knownOps v := by
  intro h
  have := h 3 (.upgrade 1) (.upgrade 1) rfl rfl
  revert this
  decide

theorem Frame.fromClient_write (n d c : Bytes) : (Frame.write n d c).fromClient = true := by
  simp only [Frame.fromClient, Frame.cls, Frame.op]
  split <;> rfl

/-- `frame_for` refuses only UPGRADE below v5, the exec requests below v8,
SET_COLORS below v10, LIST_PIDS below v11, and anything a client never sends. -/
theorem frameFor_none_iff (f : Frame) (v : Nat) :
    frameFor f v = none ↔ f.fromClient = false ∨ ((∃ q, f = .upgrade q) ∧ v < 5) ∨
      (f.op ∈ execOps ∧ v < 8) ∨ (f.op = 0x19 ∧ v < 10) ∨ (f.op = 0x1a ∧ v < 11) := by
  cases f with
  | write n d c =>
    simp only [frameFor, reduceCtorEq, false_iff]
    rintro (h | ⟨⟨q, hq⟩, -⟩ | ⟨hop, -⟩ | ⟨hop, -⟩ | ⟨hop, -⟩)
    · rw [Frame.fromClient_write] at h; cases h
    · cases hq
    · simp only [Frame.op, execOps] at hop
      split at hop <;> simp at hop
    · simp only [Frame.op] at hop
      split at hop <;> simp_all
    · simp only [Frame.op] at hop
      split at hop <;> simp_all
  | upgrade q =>
    simp only [frameFor, supportsUpgrade, decide_eq_true_eq]
    split <;> simp_all [Frame.fromClient, Frame.cls, Frame.op, opInfo, Class.fromClient, execOps]
  | execStart | execPage | execWatch | execUnwatch | execCancel | execList | execText =>
    simp only [frameFor, supportsExec, decide_eq_true_eq]
    split <;> simp_all [Frame.fromClient, Frame.cls, Frame.op, opInfo, Class.fromClient, execOps]
  | setColors n fgR fgG fgB bgR bgG bgB =>
    simp only [frameFor, supportsViewerColors, decide_eq_true_eq]
    split <;> simp_all [Frame.fromClient, Frame.cls, Frame.op, opInfo, Class.fromClient, execOps]
  | listPids q =>
    simp only [frameFor, supportsTaskPids, decide_eq_true_eq]
    split <;> simp_all [Frame.fromClient, Frame.cls, Frame.op, opInfo, Class.fromClient, execOps]
  | _ => simp [frameFor, Frame.fromClient, Frame.cls, Frame.op, opInfo, Class.fromClient, execOps]

/-- `frame_for` only degrades: it drops a WRITE's attribution below v4 and a
CREATE_ENV's env below v6; every other frame goes out as it is. -/
theorem frameFor_degrades_only (f g : Frame) (v : Nat) (h : frameFor f v = some g) :
    g = f ∨ (∃ n d c, f = .write n d c ∧ g = .write n d [] ∧ v < 4) ∨
      (∃ q n c co ro e, f = .createEnv q n c co ro e ∧ g = .create q n c co ro ∧ v < 6) := by
  cases f with
  | write n d c =>
    simp only [frameFor, Option.some.injEq] at h
    subst h
    by_cases ha : supportsAttributedWrite v = true
    · rw [ite_eq_left ha]; left; rfl
    · rw [ite_eq_right ha]
      simp only [supportsAttributedWrite, decide_eq_true_eq] at ha
      exact Or.inr (Or.inl ⟨n, d, c, rfl, rfl, by omega⟩)
  | createEnv q n c co ro e =>
    simp only [frameFor, Option.some.injEq] at h
    subst h
    by_cases ha : supportsCreateEnv v = true
    · rw [ite_eq_left ha]; left; rfl
    · rw [ite_eq_right ha]
      simp only [supportsCreateEnv, decide_eq_true_eq] at ha
      exact Or.inr (Or.inr ⟨q, n, c, co, ro, e, rfl, rfl, by omega⟩)
  | upgrade q =>
    simp only [frameFor] at h
    split at h
    · cases h; left; rfl
    · cases h
  | execStart | execPage | execWatch | execUnwatch | execCancel | execList | execText =>
    simp only [frameFor] at h
    split at h
    · cases h; left; rfl
    · cases h
  | setColors n fgR fgG fgB bgR bgG bgB =>
    simp only [frameFor] at h
    split at h
    · cases h; left; rfl
    · cases h
  | listPids q =>
    simp only [frameFor] at h
    split at h
    · cases h; left; rfl
    · cases h
  | _ => simp only [frameFor, Option.some.injEq, reduceCtorEq] at h <;> first | (subst h; left; rfl) | cases h

/-- At this build's own version nothing is degraded. -/
theorem frameFor_current (f : Frame) (h : f.fromClient = true) :
    frameFor f protoVersion = some f := by
  cases f with
  | write n d c => simp [frameFor, supportsAttributedWrite, protoVersion]
  | _ => simp_all [frameFor, Frame.fromClient, Frame.cls, Frame.op, opInfo, Class.fromClient,
      supportsUpgrade, supportsCreateEnv, supportsExec, supportsViewerColors, supportsTaskPids,
      protoVersion]

/-- A degraded frame keeps its correlation id, so its reply still routes. -/
theorem frameFor_req (f g : Frame) (v : Nat) (h : frameFor f v = some g) : g.req? = f.req? := by
  rcases frameFor_degrades_only f g v h with rfl | ⟨n, d, c, rfl, rfl, -⟩ |
    ⟨q, n, c, co, ro, e, rfl, rfl, -⟩ <;> rfl

/-- A client op has no open field added after its layout: `openSince` is 0 for
every op a client sends. -/
theorem openSince_fromClient (op : UInt8) (i : OpInfo) (hi : opInfo op = some i)
    (hc : i.cls.fromClient = true) : openSince op = 0 := by
  unfold opInfo at hi
  split at hi <;> simp only [Option.some.injEq, reduceCtorEq] at hi <;> subst hi <;>
    first | rfl | cases hc

/-- Nor had one its open field changed: `stallSince` is 0 for every op a
client sends. -/
theorem stallSince_fromClient (op : UInt8) (i : OpInfo) (hi : opInfo op = some i)
    (hc : i.cls.fromClient = true) : stallSince op = 0 := by
  unfold opInfo at hi
  split at hi <;> simp only [Option.some.injEq, reduceCtorEq] at hi <;> subst hi <;>
    first | rfl | cases hc

/-- A daemon decodes an op it knows with the current layout: no op a client
sends had its open field added or changed after its layout
(`openSince_fromClient`, `stallSince_fromClient`). -/
theorem layoutAt_known (v : Nat) (op : UInt8) (h : op ∈ knownOps v) :
    layoutAt v op = layout op := by
  rw [mem_knownOps] at h
  obtain ⟨-, i, hi, hc, hs⟩ := h
  simp only [layoutAt, layout, hi, Option.map_some, ite_eq_left hs]
  rw [openSince_fromClient op i hi hc, stallSince_fromClient op i hi hc]
  simp

/-- The daemon reads exactly what was sent: every well-formed frame `frame_for`
emits at the negotiated version decodes, under the daemon's own protocol's
layouts, to itself. The per-frame downgrade is lossless on the wire. -/
theorem daemon_reads_sent_frame (v : Nat) (hv : minCompat ≤ v) (f g : Frame) (r : Bytes)
    (h : frameFor f (negotiated v) = some g) (hg : g.WF) :
    decodeAt v (encode g ++ r) = .frame g (encode g).length := by
  have hk := version_safe_send v hv f g h
  rw [decodeAt, decodeWith_encode _ g r (layoutAt_known v g.op hk) hg.1 hg.2.2,
    ite_eq_left hg.2.1]

/-! ## Reply routing -/

theorem Frame.cls_write (n d c : Bytes) : (Frame.write n d c).cls = some .oneWay := by
  simp only [Frame.cls, Frame.op]
  split <;> rfl

/-- Every reply is routed to the waiter holding its `req`: `req_of r = r.req`
for every reply kind, UPGRADE_RESULT included. -/
theorem reqOf_reply (r : Frame) (h : r.cls = some .reply) : reqOf r = r.req? ∧ r.req? ≠ none := by
  cases r with
  | write n d c => rw [Frame.cls_write] at h; cases h
  | _ => simp_all [Frame.cls, Frame.op, opInfo, reqOf, Frame.req?]

/-- Nothing but a reply reaches a waiter: events go to their callbacks, and a
request is never answered to the client. -/
theorem reqOf_not_reply (r : Frame) (h : r.cls ≠ some .reply) : reqOf r = none := by
  cases r with
  | write n d c => rfl
  | _ => simp_all [Frame.cls, Frame.op, opInfo, reqOf]

/-- With the old routing some reply goes to a waiter that is not its own. The
witness is UPGRADE_RESULT, which fell through to `req = 0`, held by no waiter:
a refused upgrade timed out and was reported with a reason the daemon never
gave. -/
theorem reqOfLegacy_breaks : ∃ r : Frame, r.cls = some .reply ∧ r.req? ≠ some (reqOfLegacy r) :=
  ⟨.upgradeResult 7 false [], rfl, by decide⟩

/-- The op table is consistent: exactly the requests name a reply, and the
reply each names is a reply op. -/
theorem opInfo_replies :
    allOps.all (fun op => match opInfo op with
      | some i => (i.cls == .request) == i.reply.isSome &&
          (match i.reply with
            | some r => (opInfo r).map (·.cls) == some .reply
            | none => true)
      | none => false) = true := by
  decide

/-- The daemon answers every request with the reply kind the contract table
promises, and a one-way request with nothing (daemon.rs `dispatch`). -/
theorem dispatch_reply_op (o : Oracle) (f : Frame) (h : f.fromClient = true) :
    (dispatch o f).map Frame.op = expectedReply f.op := by
  cases f with
  | write n d c => simp only [dispatch, Option.map_none, Frame.op, expectedReply]; split <;> rfl
  | capture q n => simp only [dispatch]; split <;> rfl
  | drainRing q n => simp only [dispatch]; split <;> rfl
  | upgrade q => simp only [dispatch]; split <;> rfl
  | execStart => simp only [dispatch]; split <;> rfl
  | execPage => simp only [dispatch]; split <;> rfl
  | execWatch => simp only [dispatch]; split <;> rfl
  | execText => simp only [dispatch]; split <;> rfl
  | _ => simp_all [dispatch, Frame.fromClient, Frame.cls, Frame.op, opInfo, Class.fromClient,
      expectedReply]

/-- A reply or an event sent to the daemon is ignored. -/
theorem dispatch_non_client (o : Oracle) (f : Frame) (h : f.fromClient = false) :
    dispatch o f = none := by
  cases f with
  | write n d c => rw [Frame.fromClient_write] at h; cases h
  | _ => simp_all [dispatch, Frame.fromClient, Frame.cls, Frame.op, opInfo, Class.fromClient]

/-- The daemon's reply carries the request's `req` and is a reply op. -/
theorem dispatch_reply (o : Oracle) (f r : Frame) (h : dispatch o f = some r) :
    r.req? = f.req? ∧ r.cls = some .reply := by
  cases f <;> simp only [dispatch, reduceCtorEq, Option.some.injEq] at h <;> subst h <;>
    (try split) <;> exact ⟨rfl, rfl⟩

/-- End to end: the daemon's answer to a request reaches the waiter the client
registered for that request's `req`. -/
theorem routing_end_to_end (o : Oracle) (f r : Frame) (h : dispatch o f = some r) :
    reqOf r = f.req? := by
  obtain ⟨hq, hc⟩ := dispatch_reply o f r h
  rw [(reqOf_reply r hc).1, hq]

/-- With the old routing, end-to-end routing fails: some answer of the daemon
does not reach the waiter of its request. The witness is a refused UPGRADE. -/
theorem routing_breaks_legacy :
    ∃ o f r, dispatch o f = some r ∧ some (reqOfLegacy r) ≠ f.req? :=
  ⟨⟨0, 0, [], false, false, [], none, false, false, none, some [0x6e, 0x6f], none, none, none,
    false, [], none, [], []⟩, .upgrade 7,
    .upgradeResult 7 false [0x6e, 0x6f], rfl, by decide⟩

/-! ## Truncation -/

theorem take_append_ge (a b : Bytes) (k : Nat) (h : a.length ≤ k) :
    (a ++ b).take k = a ++ b.take (k - a.length) := by
  rw [List.take_append, List.take_of_length_le h]

theorem take_append_lt (a b : Bytes) (k : Nat) (h : k < a.length) :
    (a ++ b).take k = a.take k := List.take_append_of_le_length (by omega)

theorem rdU16_short (b : Bytes) (h : b.length < 2) : rdU16 b = .trunc := by
  match b, h with
  | [], _ | [_], _ => rfl

theorem rdU32_short (b : Bytes) (h : b.length < 4) : rdU32 b = .trunc := by
  match b, h with
  | [], _ | [_], _ | [_, _], _ | [_, _, _], _ => rfl

theorem rdU64_short (b : Bytes) (h : b.length < 8) : rdU64 b = .trunc := by
  match b, h with
  | [], _ | [_], _ | [_, _], _ | [_, _, _], _ | [_, _, _, _], _ | [_, _, _, _, _], _
  | [_, _, _, _, _, _], _ | [_, _, _, _, _, _, _], _ => rfl

theorem wrStr_length (s : Bytes) : (wrStr s).length = s.length + 2 := by
  simp [wrStr, u16be]

/-- The string rule every string field uses: a declared length past what
remains is truncated, whatever the bytes, before any UTF-8 check. -/
theorem rdStr_declared_past_remainder (a b : UInt8) (r : Bytes) (h : r.length < be16 a b) :
    rdStr (a :: b :: r) = .trunc := by
  simp [rdStr, h]

/-- A string cut short is truncated, never bad: the length is checked first. -/
theorem rdStr_take (s : Bytes) (k : Nat) (hs : s.length < 65536) (hk : k < (wrStr s).length) :
    rdStr ((wrStr s).take k) = .trunc := by
  rw [wrStr_length] at hk
  match k, hk with
  | 0, _ => rfl
  | 1, _ => rfl
  | k + 2, hk =>
    simp only [wrStr, u16be, List.cons_append, List.nil_append, List.take_succ_cons, rdStr,
      be16_digits]
    rw [Nat.mod_eq_of_lt (by omega)]
    have : (s.take k).length < s.length := by simp; omega
    exact ite_eq_left this

theorem rdPairs_take (ps : List (Bytes × Bytes)) (h : pairsErr ps = none)
    (hu : pairsUtf8 ps = true) (k : Nat) (hk : k < (wrPairs ps).length) :
    rdPairs ps.length ((wrPairs ps).take k) = .trunc := by
  induction ps generalizing k with
  | nil => simp [wrPairs] at hk
  | cons p ps ih =>
    obtain ⟨a, b⟩ := p
    simp only [pairsErr, or_eq_none, strErr_eq_none] at h
    simp only [pairsUtf8, Bool.and_eq_true] at hu
    simp only [wrPairs, List.length_append] at hk
    simp only [wrPairs, List.length_cons, rdPairs]
    by_cases h1 : k < (wrStr a).length
    · rw [take_append_lt _ _ _ h1, rdStr_take _ _ h.1 h1, Res.trunc_bind]
    · rw [take_append_ge _ _ _ (by omega), rdStr_wrStr _ _ h.1, ite_eq_left hu.1, Res.ok_bind]
      by_cases h2 : k - (wrStr a).length < (wrStr b).length
      · rw [take_append_lt _ _ _ h2, rdStr_take _ _ h.2.1 h2, Res.trunc_bind]
      · rw [take_append_ge _ _ _ (by omega), rdStr_wrStr _ _ h.2.1, ite_eq_left hu.2.1,
          Res.ok_bind, ih h.2.2 hu.2.2 _ (by omega), Res.trunc_bind]

theorem rdPidPairs_take (ps : List (Bytes × UInt32)) (h : pidPairsErr ps = none)
    (hu : pidPairsUtf8 ps = true) (k : Nat) (hk : k < (wrPidPairs ps).length) :
    rdPidPairs ps.length ((wrPidPairs ps).take k) = .trunc := by
  induction ps generalizing k with
  | nil => simp [wrPidPairs] at hk
  | cons p ps ih =>
    obtain ⟨name, pid⟩ := p
    simp only [pidPairsErr, or_eq_none, strErr_eq_none] at h
    simp only [pidPairsUtf8, Bool.and_eq_true] at hu
    simp only [wrPidPairs, wrPidPair, List.length_append, u32be_length] at hk
    simp only [wrPidPairs, wrPidPair, List.length_cons, rdPidPairs, List.append_assoc]
    by_cases h1 : k < (wrStr name).length
    · rw [take_append_lt _ _ _ h1, rdStr_take _ _ h.1 h1, Res.trunc_bind]
    · rw [take_append_ge _ _ _ (by omega), rdStr_wrStr _ _ h.1, ite_eq_left hu.1, Res.ok_bind]
      by_cases h2 : k - (wrStr name).length < 4
      · rw [take_append_lt _ _ _ (by rw [u32be_length]; omega), rdU32_short _ (by simp; omega),
          Res.trunc_bind]
      · rw [take_append_ge _ _ _ (by rw [u32be_length]; omega), rdU32_u32be, Res.ok_bind,
          u32be_length, ih h.2 hu.2 _ (by omega), Res.trunc_bind]

theorem rdStrs_take (ss : List Bytes) (h : strsErr ss = none)
    (hu : strsUtf8 ss = true) (k : Nat) (hk : k < (wrStrs ss).length) :
    rdStrs ss.length ((wrStrs ss).take k) = .trunc := by
  induction ss generalizing k with
  | nil => simp [wrStrs] at hk
  | cons a ss ih =>
    simp only [strsErr, or_eq_none, strErr_eq_none] at h
    simp only [strsUtf8, Bool.and_eq_true] at hu
    simp only [wrStrs, List.length_append] at hk
    simp only [wrStrs, List.length_cons, rdStrs]
    by_cases h1 : k < (wrStr a).length
    · rw [take_append_lt _ _ _ h1, rdStr_take _ _ h.1 h1, Res.trunc_bind]
    · rw [take_append_ge _ _ _ (by omega), rdStr_wrStr _ _ h.1, ite_eq_left hu.1, Res.ok_bind,
        ih h.2 hu.2 _ (by omega), Res.trunc_bind]

/-- A cut inside an EXEC_LIST row's fixed-width part is truncated. -/
theorem rdExecFixed_take (x : ExecRow) (rest : Bytes) (j : Nat) (hj : j < 35) :
    rdExecFixed ((wrExecFixed x ++ rest).take j) = .trunc := by
  simp only [wrExecFixed, List.cons_append, List.append_assoc]
  unfold rdExecFixed
  match j, hj with
  | 0, _ => rfl
  | 1, _ => rfl
  | j + 2, hj =>
    simp only [List.take_succ_cons, rdU8, Res.ok_bind]
    by_cases h3 : j < 8
    · rw [take_append_lt _ _ _ (by rw [u64be_length]; omega), rdU64_short _ (by simp; omega),
        Res.trunc_bind]
    rw [take_append_ge _ _ _ (by rw [u64be_length]; omega), rdU64_u64be, Res.ok_bind, u64be_length]
    by_cases h4 : j - 8 < 8
    · rw [take_append_lt _ _ _ (by rw [u64be_length]; omega), rdU64_short _ (by simp; omega),
        Res.trunc_bind]
    rw [take_append_ge _ _ _ (by rw [u64be_length]; omega), rdU64_u64be, Res.ok_bind, u64be_length]
    by_cases h5 : j - 8 - 8 < 8
    · rw [take_append_lt _ _ _ (by rw [u64be_length]; omega), rdU64_short _ (by simp; omega),
        Res.trunc_bind]
    rw [take_append_ge _ _ _ (by rw [u64be_length]; omega), rdU64_u64be, Res.ok_bind, u64be_length]
    by_cases h6 : j - 8 - 8 - 8 < 4
    · rw [take_append_lt _ _ _ (by rw [u32be_length]; omega), rdU32_short _ (by simp; omega),
        Res.trunc_bind]
    rw [take_append_ge _ _ _ (by rw [u32be_length]; omega), rdU32_u32be, Res.ok_bind, u32be_length]
    generalize hq : j - 8 - 8 - 8 - 4 = q
    match q, (by omega : q < 5) with
    | 0, _ => rfl
    | q + 1, hq' =>
      simp only [List.take_succ_cons, rdU8, Res.ok_bind]
      rw [take_append_lt _ _ _ (by rw [u32be_length]; omega), rdU32_short _ (by simp; omega),
        Res.trunc_bind]

theorem rdExecRows_take (xs : List ExecRow) (h : execRowsErr xs = none)
    (hu : execRowsUtf8 xs = true) (k : Nat) (hk : k < (wrExecRows xs).length) :
    rdExecRows xs.length ((wrExecRows xs).take k) = .trunc := by
  induction xs generalizing k with
  | nil => simp [wrExecRows] at hk
  | cons x xs ih =>
    simp only [execRowsErr, or_eq_none, strErr_eq_none] at h
    simp only [execRowsUtf8, Bool.and_eq_true] at hu
    have hfl : (wrExecFixed x).length = 35 := by simp [wrExecFixed, u64be_length, u32be_length]
    simp only [wrExecRows, wrExecRow, List.length_append] at hk
    simp only [wrExecRows, wrExecRow, List.length_cons, rdExecRows, List.append_assoc]
    by_cases h1 : k < (wrStr x.id).length
    · rw [take_append_lt _ _ _ h1, rdStr_take _ _ h.1 h1, Res.trunc_bind]
    · rw [take_append_ge _ _ _ (by omega), rdStr_wrStr _ _ h.1, ite_eq_left hu.1, Res.ok_bind]
      by_cases h2 : k - (wrStr x.id).length < (wrStr x.program).length
      · rw [take_append_lt _ _ _ h2, rdStr_take _ _ h.2.1 h2, Res.trunc_bind]
      · rw [take_append_ge _ _ _ (by omega), rdStr_wrStr _ _ h.2.1, ite_eq_left hu.2.1,
          Res.ok_bind]
        by_cases h3 : k - (wrStr x.id).length - (wrStr x.program).length < 35
        · rw [rdExecFixed_take _ _ _ h3, Res.trunc_bind]
        · rw [take_append_ge _ _ _ (by omega), rdExecFixed_wr, Res.ok_bind, hfl,
            ih h.2.2 hu.2.2 _ (by omega), Res.trunc_bind]

theorem rdEntries_take (es : List Entry) (h : entriesErr es = none)
    (hu : entriesUtf8 es = true) (k : Nat) (hk : k < (wrEntries es).length) :
    rdEntries es.length ((wrEntries es).take k) = .trunc := by
  induction es generalizing k with
  | nil => simp [wrEntries] at hk
  | cons e es ih =>
    obtain ⟨name, att, ms, cwd⟩ := e
    simp only [entriesErr, or_eq_none, strErr_eq_none] at h
    simp only [entriesUtf8, Bool.and_eq_true] at hu
    simp only [wrEntries, wrEntry, List.length_append, List.length_cons, u64be_length] at hk
    simp only [wrEntries, wrEntry, List.length_cons, rdEntries, List.append_assoc]
    by_cases h1 : k < (wrStr name).length
    · rw [take_append_lt _ _ _ h1, rdStr_take _ _ h.1 h1, Res.trunc_bind]
    · rw [take_append_ge _ _ _ (by omega), rdStr_wrStr _ _ h.1, ite_eq_left hu.1, Res.ok_bind]
      generalize hj : k - (wrStr name).length = j
      have hj' : j < 1 + 8 + (wrStr cwd).length + (wrEntries es).length := by omega
      match j, hj' with
      | 0, _ => rfl
      | j + 1, hj' =>
        simp only [List.cons_append, List.append_assoc, List.take_succ_cons, rdU8, Res.ok_bind]
        by_cases h2 : j < 8
        · rw [take_append_lt _ _ _ (by rw [u64be_length]; omega),
            rdU64_short _ (by simp; omega), Res.trunc_bind]
        · rw [take_append_ge _ _ _ (by rw [u64be_length]; omega), rdU64_u64be, Res.ok_bind]
          rw [u64be_length]
          by_cases h3 : j - 8 < (wrStr cwd).length
          · rw [take_append_lt _ _ _ h3, rdStr_take _ _ h.2.1 h3, Res.trunc_bind]
          · rw [take_append_ge _ _ _ (by omega), rdStr_wrStr _ _ h.2.1, ite_eq_left hu.2.1,
              Res.ok_bind, ih h.2.2 hu.2.2 _ (by omega), Res.trunc_bind]

theorem rdField_take (v : Val) (hl : v.lenErr = none) (hu : v.utf8Ok = true) (k : Nat)
    (hk : k < v.wr.length) : rdField v.kind (v.wr.take k) = .trunc := by
  cases v with
  | u8 x =>
    simp only [Val.wr, List.length_cons, List.length_nil] at hk
    match k, hk with
    | 0, _ => rfl
  | u16 x =>
    simp only [Val.wr, u16be_length] at hk
    have hs : (List.take k (Val.u16 x).wr).length < 2 := by simp [Val.wr, u16be_length]; omega
    simp only [Val.kind, rdField, rdU16_short _ hs, Res.trunc_bind]
  | u32 x =>
    simp only [Val.wr, u32be_length] at hk
    have hs : (List.take k (Val.u32 x).wr).length < 4 := by simp [Val.wr, u32be_length]; omega
    simp only [Val.kind, rdField, rdU32_short _ hs, Res.trunc_bind]
  | u64 x =>
    simp only [Val.wr, u64be_length] at hk
    have hs : (List.take k (Val.u64 x).wr).length < 8 := by simp [Val.wr, u64be_length]; omega
    simp only [Val.kind, rdField, rdU64_short _ hs, Res.trunc_bind]
  | strs ss =>
    simp only [Val.lenErr, or_eq_none, countErr_eq_none] at hl
    simp only [Val.wr, List.length_append, u16be_length] at hk
    simp only [Val.kind, Val.wr, rdField]
    by_cases h1 : k < 2
    · rw [take_append_lt _ _ _ (by rw [u16be_length]; omega), rdU16_short _ (by simp; omega),
        Res.trunc_bind]
    · rw [take_append_ge _ _ _ (by rw [u16be_length]; omega), rdU16_u16be _ _ hl.1, Res.ok_bind,
        Nat.toUInt16, UInt16.toNat_ofNat', Nat.mod_eq_of_lt (by omega), u16be_length,
        rdStrs_take _ hl.2 hu _ (by omega), Res.trunc_bind]
  | execs xs =>
    simp only [Val.lenErr, or_eq_none, countErr_eq_none] at hl
    simp only [Val.wr, List.length_append, u16be_length] at hk
    simp only [Val.kind, Val.wr, rdField]
    by_cases h1 : k < 2
    · rw [take_append_lt _ _ _ (by rw [u16be_length]; omega), rdU16_short _ (by simp; omega),
        Res.trunc_bind]
    · rw [take_append_ge _ _ _ (by rw [u16be_length]; omega), rdU16_u16be _ _ hl.1, Res.ok_bind,
        Nat.toUInt16, UInt16.toNat_ofNat', Nat.mod_eq_of_lt (by omega), u16be_length,
        rdExecRows_take _ hl.2 hu _ (by omega), Res.trunc_bind]
  | str s =>
    simp only [Val.lenErr, strErr_eq_none] at hl
    simp only [Val.kind, Val.wr, rdField] at *
    rw [rdStr_take _ _ hl hk, Res.trunc_bind]
  | code c =>
    cases c with
    | none =>
      simp only [Val.wr, List.length_cons, List.length_nil] at hk
      match k, hk with
      | 0, _ => rfl
    | some c =>
      simp only [Val.wr, List.length_cons, u32be_length] at hk
      match k, hk with
      | 0, _ => rfl
      | k + 1, hk =>
        simp only [Val.kind, Val.wr, rdField, List.take_succ_cons, rdCode]
        rw [rdU32_short _ (by simp; omega)]
        rfl
  | pairs ps =>
    simp only [Val.lenErr, or_eq_none, countErr_eq_none] at hl
    simp only [Val.wr, List.length_append, u16be_length] at hk
    simp only [Val.kind, Val.wr, rdField]
    by_cases h1 : k < 2
    · rw [take_append_lt _ _ _ (by rw [u16be_length]; omega), rdU16_short _ (by simp; omega),
        Res.trunc_bind]
    · rw [take_append_ge _ _ _ (by rw [u16be_length]; omega), rdU16_u16be _ _ hl.1, Res.ok_bind,
        Nat.toUInt16, UInt16.toNat_ofNat', Nat.mod_eq_of_lt (by omega), u16be_length,
        rdPairs_take _ hl.2 hu _ (by omega), Res.trunc_bind]
  | entries es =>
    simp only [Val.lenErr, or_eq_none, countErr_eq_none] at hl
    simp only [Val.wr, List.length_append, u16be_length] at hk
    simp only [Val.kind, Val.wr, rdField]
    by_cases h1 : k < 2
    · rw [take_append_lt _ _ _ (by rw [u16be_length]; omega), rdU16_short _ (by simp; omega),
        Res.trunc_bind]
    · rw [take_append_ge _ _ _ (by rw [u16be_length]; omega), rdU16_u16be _ _ hl.1, Res.ok_bind,
        Nat.toUInt16, UInt16.toNat_ofNat', Nat.mod_eq_of_lt (by omega), u16be_length,
        rdEntries_take _ hl.2 hu _ (by omega), Res.trunc_bind]
  | pidPairs ps =>
    simp only [Val.lenErr, or_eq_none, countErr_eq_none] at hl
    simp only [Val.wr, List.length_append, u16be_length] at hk
    simp only [Val.kind, Val.wr, rdField]
    by_cases h1 : k < 2
    · rw [take_append_lt _ _ _ (by rw [u16be_length]; omega), rdU16_short _ (by simp; omega),
        Res.trunc_bind]
    · rw [take_append_ge _ _ _ (by rw [u16be_length]; omega), rdU16_u16be _ _ hl.1, Res.ok_bind,
        Nat.toUInt16, UInt16.toNat_ofNat', Nat.mod_eq_of_lt (by omega), u16be_length,
        rdPidPairs_take _ hl.2 hu _ (by omega), Res.trunc_bind]

theorem rdFields_take (vs : List Val) (hl : valsErr vs = none) (hu : valsUtf8 vs = true)
    (k : Nat) (hk : k < (wrVals vs).length) : rdFields (vs.map Val.kind) ((wrVals vs).take k) = .trunc := by
  induction vs generalizing k with
  | nil => simp [wrVals] at hk
  | cons v vs ih =>
    simp only [valsErr, or_eq_none] at hl
    simp only [valsUtf8, Bool.and_eq_true] at hu
    simp only [wrVals, List.length_append] at hk
    simp only [List.map_cons, rdFields, wrVals]
    by_cases h1 : k < v.wr.length
    · rw [take_append_lt _ _ _ h1, rdField_take v hl.1 hu.1 k h1, Res.trunc_bind]
    · rw [take_append_ge _ _ _ (by omega), rdField_wr v _ hl.1, ite_eq_left hu.1, Res.ok_bind,
        ih hl.2 hu.2 _ (by omega), Res.trunc_bind]

/-- `Truncated(op)`: a well-formed frame's body cut anywhere inside its closed
fields, past `req`, under a length field that claims just that much, is
`truncated` of its own op; a cut before `req` ends is `truncated 0`
(`decode_truncated_zero_iff`). A string cut short is truncated, never bad. -/
theorem decode_truncated_of_cut (f : Frame) (hf : f.WF) (k : Nat) (h4 : 4 ≤ k)
    (hk : k < (wrVals f.vals.1).length) (r : Bytes) :
    decode (Clu.Wire.Frame.encode f.op ((wrVals f.vals.1).take k) ++ r) =
      .error (.truncated f.op) := by
  obtain ⟨hl, hu, hm⟩ := hf
  simp only [Frame.lenErr, or_eq_none] at hl
  simp only [Frame.utf8Ok, Bool.and_eq_true] at hu
  have hlen : ((wrVals f.vals.1).take k).length = k := by simp; omega
  have hb : (wrVals f.vals.1).length ≤ f.fieldBytes.length := by
    simp [Frame.fieldBytes]
  have hmax : k + 1 ≤ maxFrame := by simp only [Frame.bodyLen] at hm; omega
  have hp := Clu.Wire.Frame.parse_encode maxFrame f.op ((wrVals f.vals.1).take k) r
    (by rw [hlen]; exact hmax) (by rw [hlen]; simp only [maxFrame] at hmax; omega)
  rw [decode, decodeWith_of_parse layout _ _ _ _ hp]
  have hd : decodeFieldsWith layout f.op ((wrVals f.vals.1).take k) = .error (.truncated f.op) := by
    unfold decodeFieldsWith
    have h4' : ¬ ((wrVals f.vals.1).take k).length < 4 := by omega
    rw [ite_eq_right h4', layout_op]
    simp only [rdFields_take _ hl.1 hu.1 k hk]
  rw [hd]

/-! ## Long frames: the boundary facts the vectors pin -/

theorem bodyLen_kill (q : UInt32) (n : Bytes) : (Frame.kill q n).bodyLen = n.length + 7 := by
  simp [Frame.bodyLen, Frame.fieldBytes, Frame.vals, wrVals, Val.wr, wrStr, wrLast, u32be, u16be]

theorem bodyLen_write_plain (n d : Bytes) :
    (Frame.write n d []).bodyLen = n.length + d.length + 7 := by
  simp [Frame.bodyLen, Frame.fieldBytes, Frame.vals, wrVals, Val.wr, wrStr, wrLast, LastVal.wr,
    u32be, u16be]

theorem encodeChecked_kill (q : UInt32) (n : Bytes) :
    encodeChecked (.kill q n) =
      if n.length < 65536 then
        (if maxFrame < n.length + 7 then .error (.oversized (n.length + 7))
         else .ok (encode (.kill q n)))
      else .error (.strTooLong n.length) := by
  unfold encodeChecked
  have hl : (Frame.kill q n).lenErr = strErr n := by
    simp only [Frame.lenErr, Frame.vals, valsErr, Val.lenErr, lastErr]
    cases strErr n <;> rfl
  rw [hl, bodyLen_kill]
  unfold strErr
  by_cases h : n.length < 65536 <;> simp [h]

theorem encode_kill_head (q : UInt32) (n : Bytes) :
    (encode (.kill q n)).take 11 =
      u32be (n.length + 7) ++ [0x08] ++ u32be q.toNat ++ u16be n.length := by
  have hb := bodyLen_kill q n
  simp only [Frame.bodyLen] at hb
  simp only [encode, Clu.Wire.Frame.encode, hb, Frame.op]
  simp only [Frame.fieldBytes, Frame.vals, wrVals, Val.wr, wrStr, wrLast, List.append_nil]
  simp [u32be, u16be]

theorem encodeChecked_write_plain (n d : Bytes) (hn : n.length < 65536) :
    encodeChecked (.write n d []) =
      if maxFrame < n.length + d.length + 7 then .error (.oversized (n.length + d.length + 7))
      else .ok (encode (.write n d [])) := by
  unfold encodeChecked
  have hl : (Frame.write n d []).lenErr = none := by
    simp [Frame.lenErr, Frame.vals, valsErr, Val.lenErr, lastErr, LastVal.lenErr, Option.or,
      strErr, hn]
  rw [hl, bodyLen_write_plain]

theorem encode_write_plain_head (n d : Bytes) :
    (encode (.write n d [])).take (11 + n.length) =
      u32be (n.length + d.length + 7) ++ [0x04, 0, 0, 0, 0] ++ u16be n.length ++ n := by
  have h : 7 + n.length + d.length = n.length + d.length + 7 := by omega
  rw [write_v3_layout, v3Write, h]
  have hl : (u32be (n.length + d.length + 7) ++ [0x04, 0, 0, 0, 0] ++ u16be n.length ++ n).length =
      11 + n.length := by simp [u32be, u16be]; omega
  rw [List.take_append_of_le_length (by omega), List.take_of_length_le (by omega)]

theorem encodeChecked_createEnv_many (q : UInt32) (n c : Bytes) (co ro : UInt16)
    (e : List (Bytes × Bytes)) (hn : n.length < 65536) (hc : c.length < 65536)
    (he : 65536 ≤ e.length) :
    encodeChecked (.createEnv q n c co ro e) = .error (.tooMany e.length) := by
  have hce : countErr e.length = some (.tooMany e.length) := by
    unfold countErr; simp; omega
  simp [encodeChecked, Frame.lenErr, Frame.vals, valsErr, Val.lenErr, Option.or, strErr, hn, hc,
    hce]

theorem encodeChecked_entries_many (q : UInt32) (es : List Entry) (x : Option (List Ext))
    (s : Option (List UInt64)) (he : 65536 ≤ es.length) :
    encodeChecked (.entries q es x s) = .error (.tooMany es.length) := by
  have hce : countErr es.length = some (.tooMany es.length) := by
    unfold countErr; simp; omega
  simp [encodeChecked, Frame.lenErr, Frame.vals, valsErr, Val.lenErr, Option.or, hce]

theorem pairsErr_empties (k : Nat) : pairsErr (List.replicate k (([] : Bytes), ([] : Bytes))) = none := by
  induction k with
  | zero => rfl
  | succ k ih => simp [List.replicate_succ, pairsErr, strErr, ih, Option.or]

theorem wrPairs_empties_length (k : Nat) :
    (wrPairs (List.replicate k (([] : Bytes), ([] : Bytes)))).length = 4 * k := by
  induction k with
  | zero => rfl
  | succ k ih => simp [List.replicate_succ, wrPairs, wrStr, u16be, ih]; omega

theorem encodeChecked_createEnv_empties (q : UInt32) (n c : Bytes) (co ro : UInt16) (k : Nat)
    (hn : n.length < 65536) (hc : c.length < 65536) (hk : k < 65536)
    (hm : n.length + c.length + 4 * k + 15 ≤ maxFrame) :
    encodeChecked (.createEnv q n c co ro (List.replicate k ([], []))) =
        .ok (encode (.createEnv q n c co ro (List.replicate k ([], [])))) ∧
      (encode (.createEnv q n c co ro (List.replicate k ([], [])))).length =
        n.length + c.length + 4 * k + 19 := by
  have hb : (Frame.createEnv q n c co ro (List.replicate k ([], []))).bodyLen =
      n.length + c.length + 4 * k + 15 := by
    simp [Frame.bodyLen, Frame.fieldBytes, Frame.vals, wrVals, Val.wr, wrStr, wrLast, u32be,
      u16be, wrPairs_empties_length]
    omega
  have hl : (Frame.createEnv q n c co ro (List.replicate k ([], []))).lenErr = none := by
    have hce : countErr k = none := by unfold countErr; simp [hk]
    simp [Frame.lenErr, Frame.vals, valsErr, Val.lenErr, lastErr, Option.or, strErr, hn, hc, hce,
      pairsErr_empties]
  refine ⟨?_, ?_⟩
  · unfold encodeChecked
    rw [hl, hb]
    simp only
    rw [ite_eq_right (by omega)]
  · rw [encode_length, hb]

/-- The first bytes of a CREATE_ENV: its header, op, `req`, size, name, cwd and
env count, whatever the pairs. -/
theorem encode_createEnv_head (q : UInt32) (n c : Bytes) (co ro : UInt16)
    (e : List (Bytes × Bytes)) :
    (encode (.createEnv q n c co ro e)).take (19 + n.length + c.length) =
      u32be (Frame.createEnv q n c co ro e).bodyLen ++ [0x11] ++ u32be q.toNat ++
        u16be co.toNat ++ u16be ro.toNat ++ wrStr n ++ wrStr c ++ u16be e.length := by
  have hl : (u32be (Frame.createEnv q n c co ro e).bodyLen ++ [0x11] ++ u32be q.toNat ++
      u16be co.toNat ++ u16be ro.toNat ++ wrStr n ++ wrStr c ++ u16be e.length).length =
      19 + n.length + c.length := by
    simp [u32be, u16be, wrStr]; omega
  have he : encode (.createEnv q n c co ro e) =
      (u32be (Frame.createEnv q n c co ro e).bodyLen ++ [0x11] ++ u32be q.toNat ++
        u16be co.toNat ++ u16be ro.toNat ++ wrStr n ++ wrStr c ++ u16be e.length) ++ wrPairs e := by
    simp only [encode, Clu.Wire.Frame.encode, Frame.op, Frame.bodyLen, Frame.fieldBytes, Frame.vals,
      wrVals, Val.wr, wrLast, List.append_nil, List.append_assoc, List.cons_append, List.nil_append]
  rw [he, List.take_append_of_le_length (by omega), List.take_of_length_le (by omega)]

theorem entriesErr_empties (k : Nat) :
    entriesErr (List.replicate k (⟨[], false, 0, []⟩ : Entry)) = none := by
  induction k with
  | zero => rfl
  | succ k ih => simp [List.replicate_succ, entriesErr, strErr, ih, Option.or]

theorem wrEntries_empties_length (k : Nat) :
    (wrEntries (List.replicate k (⟨[], false, 0, []⟩ : Entry))).length = 13 * k := by
  induction k with
  | zero => rfl
  | succ k ih => simp [List.replicate_succ, wrEntries, wrEntry, wrStr, u16be, u64be, u32be, ih]; omega

theorem encodeChecked_entries_empties (q : UInt32) (k : Nat) (hk : k < 65536)
    (hm : 13 * k + 7 ≤ maxFrame) :
    encodeChecked (.entries q (List.replicate k ⟨[], false, 0, []⟩) none none) =
        .ok (encode (.entries q (List.replicate k ⟨[], false, 0, []⟩) none none)) ∧
      (encode (.entries q (List.replicate k ⟨[], false, 0, []⟩) none none)).length = 13 * k + 11 := by
  have hb : (Frame.entries q (List.replicate k ⟨[], false, 0, []⟩) none none).bodyLen = 13 * k + 7 := by
    simp [Frame.bodyLen, Frame.fieldBytes, Frame.vals, wrVals, Val.wr, wrLast, LastVal.wr, u32be,
      u16be, wrEntries_empties_length]
  have hl : (Frame.entries q (List.replicate k ⟨[], false, 0, []⟩) none none).lenErr = none := by
    have hce : countErr k = none := by unfold countErr; simp [hk]
    simp [Frame.lenErr, Frame.vals, valsErr, Val.lenErr, lastErr, LastVal.lenErr, Option.or, hce,
      entriesErr_empties]
  refine ⟨?_, ?_⟩
  · unfold encodeChecked
    rw [hl, hb]
    simp only
    rw [ite_eq_right (by omega)]
  · rw [encode_length, hb]

theorem encode_entries_head (q : UInt32) (es : List Entry) (x : Option (List Ext))
    (s : Option (List UInt64)) :
    (encode (.entries q es x s)).take 11 =
      u32be (Frame.entries q es x s).bodyLen ++ [0x84] ++ u32be q.toNat ++ u16be es.length := by
  have he : encode (.entries q es x s) =
      (u32be (Frame.entries q es x s).bodyLen ++ [0x84] ++ u32be q.toNat ++ u16be es.length) ++
        (wrEntries es ++ wrLast (some (.optExtsStall x s))) := by
    simp only [encode, Clu.Wire.Frame.encode, Frame.op, Frame.bodyLen, Frame.fieldBytes, Frame.vals,
      wrVals, Val.wr, List.append_nil, List.append_assoc, List.cons_append, List.nil_append]
  have hl : (u32be (Frame.entries q es x s).bodyLen ++ [0x84] ++ u32be q.toNat ++
      u16be es.length).length = 11 := by simp [u32be, u16be]
  rw [he, List.take_append_of_le_length (by omega), List.take_of_length_le (by omega)]

/-- PID_ENTRIES' session list past a `u16` count is refused, whatever the exec
list holds. -/
theorem encodeChecked_pidEntries_many (q : UInt32) (ss xs : List (Bytes × UInt32))
    (h : 65536 ≤ ss.length) :
    encodeChecked (.pidEntries q ss xs) = .error (.tooMany ss.length) := by
  have hce : countErr ss.length = some (.tooMany ss.length) := by
    unfold countErr; simp; omega
  simp [encodeChecked, Frame.lenErr, Frame.vals, valsErr, Val.lenErr, Option.or, hce]

theorem pidPairsErr_empties (k : Nat) :
    pidPairsErr (List.replicate k (([] : Bytes), (0 : UInt32))) = none := by
  induction k with
  | zero => rfl
  | succ k ih => simp [List.replicate_succ, pidPairsErr, strErr, ih, Option.or]

theorem wrPidPairs_empties_length (k : Nat) :
    (wrPidPairs (List.replicate k (([] : Bytes), (0 : UInt32)))).length = 6 * k := by
  induction k with
  | zero => rfl
  | succ k ih => simp [List.replicate_succ, wrPidPairs, wrPidPair, wrStr, u16be, u32be, ih]; omega

/-- As many rows as a `u16` counts are sent, all of them. -/
theorem encodeChecked_pidEntries_empties (q : UInt32) (k : Nat) (hk : k < 65536)
    (hm : 6 * k + 9 ≤ maxFrame) :
    encodeChecked (.pidEntries q (List.replicate k ([], 0)) []) =
        .ok (encode (.pidEntries q (List.replicate k ([], 0)) [])) ∧
      (encode (.pidEntries q (List.replicate k ([], 0)) [])).length = 6 * k + 13 := by
  have hb : (Frame.pidEntries q (List.replicate k ([], 0)) []).bodyLen = 6 * k + 9 := by
    simp [Frame.bodyLen, Frame.fieldBytes, Frame.vals, wrVals, Val.wr, wrLast, u32be,
      u16be, wrPidPairs_empties_length, wrPidPairs]
  have hl : (Frame.pidEntries q (List.replicate k ([], 0)) []).lenErr = none := by
    simp [Frame.lenErr, Frame.vals, valsErr, Val.lenErr, lastErr, Option.or, countErr, hk,
      pidPairsErr_empties, pidPairsErr]
  refine ⟨?_, ?_⟩
  · unfold encodeChecked
    rw [hl, hb]
    simp only
    rw [ite_eq_right (by omega)]
  · rw [encode_length, hb]

theorem encode_pidEntries_head (q : UInt32) (ss xs : List (Bytes × UInt32)) :
    (encode (.pidEntries q ss xs)).take 11 =
      u32be (Frame.pidEntries q ss xs).bodyLen ++ [0x8c] ++ u32be q.toNat ++ u16be ss.length := by
  have he : encode (.pidEntries q ss xs) =
      (u32be (Frame.pidEntries q ss xs).bodyLen ++ [0x8c] ++ u32be q.toNat ++ u16be ss.length) ++
        (wrPidPairs ss ++ (u16be xs.length ++ wrPidPairs xs)) := by
    simp only [encode, Clu.Wire.Frame.encode, Frame.op, Frame.bodyLen, Frame.fieldBytes, Frame.vals,
      wrVals, Val.wr, wrLast, List.append_nil, List.append_assoc, List.cons_append, List.nil_append]
  have hl : (u32be (Frame.pidEntries q ss xs).bodyLen ++ [0x8c] ++ u32be q.toNat ++
      u16be ss.length).length = 11 := by simp [u32be, u16be]
  rw [he, List.take_append_of_le_length (by omega), List.take_of_length_le (by omega)]

/-- An extension block past a `u16` count is refused, like the rows. -/
theorem encodeChecked_ext_many (q : UInt32) (es : List Entry) (xs : List Ext)
    (s : Option (List UInt64)) (hes : es.length < 65536) (hee : entriesErr es = none)
    (hx : 65536 ≤ xs.length) :
    encodeChecked (.entries q es (some xs) s) = .error (.tooMany xs.length) := by
  have hce : countErr es.length = none := by unfold countErr; simp [hes]
  have hcx : countErr xs.length = some (.tooMany xs.length) := by
    unfold countErr; simp; omega
  simp [encodeChecked, Frame.lenErr, Frame.vals, valsErr, Val.lenErr, lastErr, LastVal.lenErr,
    Option.or, hce, hee, hcx]

theorem extsErr_empties (k : Nat) : extsErr (List.replicate k (⟨[], 0, []⟩ : Ext)) = none := by
  induction k with
  | zero => rfl
  | succ k ih => simp [List.replicate_succ, extsErr, strErr, ih, Option.or]

theorem wrExts_empties_length (k : Nat) :
    (wrExts (List.replicate k (⟨[], 0, []⟩ : Ext))).length = 12 * k := by
  induction k with
  | zero => rfl
  | succ k ih => simp [List.replicate_succ, wrExts, wrExt, wrStr, u16be, u64be, u32be, ih]; omega

theorem encodeChecked_ext_empties (q : UInt32) (k : Nat) (hk : k < 65536)
    (hm : 12 * k + 9 ≤ maxFrame) :
    encodeChecked (.entries q [] (some (List.replicate k ⟨[], 0, []⟩)) none) =
        .ok (encode (.entries q [] (some (List.replicate k ⟨[], 0, []⟩)) none)) ∧
      (encode (.entries q [] (some (List.replicate k ⟨[], 0, []⟩)) none)).length = 12 * k + 13 := by
  have hb : (Frame.entries q [] (some (List.replicate k ⟨[], 0, []⟩)) none).bodyLen = 12 * k + 9 := by
    simp [Frame.bodyLen, Frame.fieldBytes, Frame.vals, wrVals, Val.wr, wrLast, LastVal.wr, u32be,
      u16be, wrEntries, wrExts_empties_length]
  have hl : (Frame.entries q [] (some (List.replicate k ⟨[], 0, []⟩)) none).lenErr = none := by
    simp [Frame.lenErr, Frame.vals, valsErr, Val.lenErr, lastErr, LastVal.lenErr, stallErr,
      Option.or, entriesErr, countErr, extsErr_empties, hk]
  refine ⟨?_, ?_⟩
  · unfold encodeChecked
    rw [hl, hb]
    simp only
    rw [ite_eq_right (by omega)]
  · rw [encode_length, hb]

/-- The first bytes of an ENTRIES reply with no rows: its header, op, `req`,
the row count 0 and the extension block's count, whatever the records. -/
theorem encode_ext_head (q : UInt32) (xs : List Ext) :
    (encode (.entries q [] (some xs) none)).take 13 =
      u32be (Frame.entries q [] (some xs) none).bodyLen ++ [0x84] ++ u32be q.toNat ++ u16be 0 ++
        u16be xs.length := by
  have he : encode (.entries q [] (some xs) none) =
      (u32be (Frame.entries q [] (some xs) none).bodyLen ++ [0x84] ++ u32be q.toNat ++ u16be 0 ++
        u16be xs.length) ++ wrExts xs := by
    simp only [encode, Clu.Wire.Frame.encode, Frame.op, Frame.bodyLen, Frame.fieldBytes, Frame.vals,
      wrVals, Val.wr, wrLast, LastVal.wr, wrEntries, List.length_nil, List.append_nil,
      List.append_assoc, List.cons_append, List.nil_append]
  have hl : (u32be (Frame.entries q [] (some xs) none).bodyLen ++ [0x84] ++ u32be q.toNat ++
      u16be 0 ++ u16be xs.length).length = 13 := by simp [u32be, u16be]
  rw [he, List.take_append_of_le_length (by omega), List.take_of_length_le (by omega)]

/-- These bools are their byte `!= 0`: ATTACH `binding`, BOOL, BYTES and
UPGRADE_RESULT `ok`, a LIST row's `attached`; and EXIT's flag reads a code after
any nonzero byte. The v8 exec bools (EXEC_STARTED and EXEC_WATCHING `ok`,
EXEC_PAGE_DATA `found` and `ended`) are read the same way, and are covered by
vectors, not by this theorem. Only 0 and 1 are ever written. -/
theorem bool_fields_lenient (x : UInt8) (q : UInt32) (i : UInt8) (co ro : UInt16)
    (n c d e : Bytes) (ms : UInt64) (code : UInt32) (r : Bytes)
    (hn : n.length < 65536) (hc : c.length < 65536) (hvn : validUtf8 n = true)
    (hvc : validUtf8 c = true) :
    Frame.ofVals 0x03 [.u32 q, .u8 i, .u16 co, .u16 ro, .u8 x, .str n, .str c] none =
        .attach q n i co ro c (x != 0) ∧
      Frame.ofVals 0x82 [.u32 q, .u8 x] none = .bool q (x != 0) ∧
      Frame.ofVals 0x83 [.u32 q, .u8 x] (some (.tail d)) = .bytes q (x != 0) d ∧
      Frame.ofVals 0x86 [.u32 q, .u8 x, .str e] none = .upgradeResult q (x != 0) e ∧
      rdEntries 1 (wrStr n ++ (x :: (u64be ms.toNat ++ (wrStr c ++ r)))) =
        .ok [⟨n, x != 0, ms, c⟩] r ∧
      (x ≠ 0 → rdCode (x :: (u32be code.toNat ++ r)) = .ok (some code) r) := by
  refine ⟨rfl, rfl, rfl, rfl, ?_, ?_⟩
  · simp only [rdEntries, rdStr_wrStr _ _ hn, ite_eq_left hvn, Res.ok_bind, rdU8, rdU64_u64be,
      rdStr_wrStr _ _ hc, ite_eq_left hvc]
  · intro hx
    simp only [rdCode, hx, ite_false, rdU32_u32be, Res.ok_bind]

/-! ## v7: the LIST extension block -/

/-- v6 ENTRIES layout equality: a reply without the extension block is byte for
byte the v6 reply. -/
theorem entries_v6_layout (q : UInt32) (es : List Entry) :
    encode (.entries q es none none) = v6Entries q es := by
  simp [encode, v6Entries, Frame.op, Frame.fieldBytes, Frame.vals, wrVals, Val.wr, wrLast,
    LastVal.wr]

/-- The pre-v7 ENTRIES body is a prefix of every later one: the extension block,
and the stall block after it, are appended after the rows, and nothing before
them moves. -/
theorem entries_v6_body_prefix (q : UInt32) (es : List Entry) (xs : List Ext)
    (s : Option (List UInt64)) :
    (Frame.entries q es none none).body <+: (Frame.entries q es (some xs) s).body :=
  ⟨(LastVal.optExtsStall (some xs) s).wr, by
    simp [Frame.body, Frame.fieldBytes, Frame.vals, wrLast, LastVal.wr, Frame.op]⟩

/-- A reader from before v7 — a v6 agent that adopted a newer daemon — decodes
a v7, v8 or v9 ENTRIES reply to the rows it knows, consumes the whole frame,
and so stays in step with the stream. -/
theorem entries_read_before_v7 (vv : Nat) (h2 : 2 ≤ vv) (h7 : vv < 7) (q : UInt32)
    (es : List Entry) (xs : List Ext) (s : Option (List UInt64)) (r : Bytes)
    (hf : (Frame.entries q es (some xs) s).WF) :
    decodeAt vv (encode (.entries q es (some xs) s) ++ r) =
      .frame (.entries q es none none) (encode (.entries q es (some xs) s)).length := by
  obtain ⟨hl, hu, hm⟩ := hf
  have hw : (Frame.entries q es (some xs) s).fieldBytes.length + 1 < 2 ^ 32 := by
    simp only [Frame.bodyLen, maxFrame] at hm; omega
  have hp := Clu.Wire.Frame.parse_encode maxFrame 0x84 _ r hm hw
  rw [decodeAt, encode, show (Frame.entries q es (some xs) s).op = 0x84 from rfl,
    decodeWith_of_parse _ _ _ _ _ hp]
  have hla : layoutAt vv 0x84 = some ⟨[.u32, .entries], none⟩ := by
    have h7' : ¬ 7 ≤ vv := by omega
    simp [layoutAt, opInfo, openSince, h2, h7, h7']
  simp only [Frame.lenErr, or_eq_none] at hl
  simp only [Frame.utf8Ok, Bool.and_eq_true] at hu
  have hv : [Field.u32, .entries] = ([Val.u32 q, .entries es]).map Val.kind := rfl
  have hf : rdFields [.u32, .entries] (Frame.entries q es (some xs) s).fieldBytes =
      .ok [.u32 q, .entries es] (wrLast (some (.optExtsStall (some xs) s))) := by
    rw [hv]
    exact (rdFields_wrVals [Val.u32 q, .entries es] _ hl.1).trans (ite_eq_left hu.1)
  rw [decodeFields_ok _ _ _ _ _ _ none _ hla (fieldBytes_length _) hf rfl]
  simp only [Frame.ofVals, List.getD, asOptExts, asOptStall]
  congr 1

/-- A reply from a daemon before v7 — the v6 bytes, written without the v7
encoder — decodes to its rows with no extension block. -/
theorem entries_v6_decodes_none (q : UInt32) (es : List Entry) (r : Bytes)
    (hf : (Frame.entries q es none none).WF) :
    decode (v6Entries q es ++ r) = .frame (.entries q es none none) (v6Entries q es).length := by
  rw [← entries_v6_layout]
  exact decode_encode_wf _ r hf

theorem rdExts_take (xs : List Ext) (h : extsErr xs = none) (hu : extsUtf8 xs = true) (k : Nat)
    (hk : k < (wrExts xs).length) : rdExts xs.length ((wrExts xs).take k) = .trunc := by
  induction xs generalizing k with
  | nil => simp [wrExts] at hk
  | cons x xs ih =>
    obtain ⟨fg, act, cwd⟩ := x
    simp only [extsErr, or_eq_none, strErr_eq_none] at h
    simp only [extsUtf8, Bool.and_eq_true] at hu
    simp only [wrExts, wrExt, List.length_append, u64be_length] at hk
    simp only [wrExts, wrExt, List.length_cons, rdExts, List.append_assoc]
    by_cases h1 : k < (wrStr fg).length
    · rw [take_append_lt _ _ _ h1, rdStr_take _ _ h.1 h1, Res.trunc_bind]
    · rw [take_append_ge _ _ _ (by omega), rdStr_wrStr _ _ h.1, ite_eq_left hu.1, Res.ok_bind]
      by_cases h2 : k - (wrStr fg).length < 8
      · rw [take_append_lt _ _ _ (by rw [u64be_length]; omega), rdU64_short _ (by simp; omega),
          Res.trunc_bind]
      · rw [take_append_ge _ _ _ (by rw [u64be_length]; omega), rdU64_u64be, Res.ok_bind,
          u64be_length]
        by_cases h3 : k - (wrStr fg).length - 8 < (wrStr cwd).length
        · rw [take_append_lt _ _ _ h3, rdStr_take _ _ h.2.1 h3, Res.trunc_bind]
        · rw [take_append_ge _ _ _ (by omega), rdStr_wrStr _ _ h.2.1, ite_eq_left hu.2.1,
            Res.ok_bind, ih h.2.2 hu.2.2 _ (by omega), Res.trunc_bind]

/-- The extension block cut anywhere is truncated: the count, a string's
length, the `u64` or a string's bytes. -/
theorem rdLast_exts_take (xs : List Ext) (hc : xs.length < 65536) (h : extsErr xs = none)
    (hu : extsUtf8 xs = true) (k : Nat) (h0 : 0 < k)
    (hk : k < (u16be xs.length ++ wrExts xs).length) :
    rdLast (some .optExts) ((u16be xs.length ++ wrExts xs).take k) = .trunc := by
  match k, h0 with
  | 1, _ => rfl
  | k + 2, _ =>
    simp only [List.length_append, u16be_length] at hk
    rw [take_append_ge _ _ _ (by rw [u16be_length]; omega), u16be_length,
      show k + 2 - 2 = k from by omega]
    obtain ⟨a, b, hab⟩ : ∃ a b, u16be xs.length ++ (wrExts xs).take k =
        a :: b :: (wrExts xs).take k := ⟨_, _, rfl⟩
    have hw : u16be xs.length ++ (wrExts xs).take k =
        u16be xs.length ++ ((wrExts xs).take k ++ []) := by simp
    rw [hab, rdLast, ← hab, hw, rdU16_u16be _ _ hc, Res.ok_bind, Nat.toUInt16,
      UInt16.toNat_ofNat', Nat.mod_eq_of_lt (by omega), List.append_nil,
      rdExts_take _ h hu _ (by omega), Res.trunc_bind]

/-- The same cut read by the v9 decoder, which reads the stall block after a
whole extension block: a cut extension block is still truncated. -/
theorem rdLast_extsStall_take (xs : List Ext) (hc : xs.length < 65536) (h : extsErr xs = none)
    (hu : extsUtf8 xs = true) (k : Nat) (h0 : 0 < k)
    (hk : k < (u16be xs.length ++ wrExts xs).length) :
    rdLast (some .optExtsStall) ((u16be xs.length ++ wrExts xs).take k) = .trunc := by
  match k, h0 with
  | 1, _ => rfl
  | k + 2, _ =>
    simp only [List.length_append, u16be_length] at hk
    rw [take_append_ge _ _ _ (by rw [u16be_length]; omega), u16be_length,
      show k + 2 - 2 = k from by omega]
    obtain ⟨a, b, hab⟩ : ∃ a b, u16be xs.length ++ (wrExts xs).take k =
        a :: b :: (wrExts xs).take k := ⟨_, _, rfl⟩
    have hw : u16be xs.length ++ (wrExts xs).take k =
        u16be xs.length ++ ((wrExts xs).take k ++ []) := by simp
    rw [hab, rdLast, ← hab, hw, rdU16_u16be _ _ hc, Res.ok_bind, Nat.toUInt16,
      UInt16.toNat_ofNat', Nat.mod_eq_of_lt (by omega), List.append_nil,
      rdExts_take _ h hu _ (by omega), Res.trunc_bind]

/-- As for HELLO_OK's `build_version`: ENTRIES' extension block is optional only as a whole.
A reply whose block is cut short — its count, or any record — is truncated,
never read as a reply without one. -/
theorem entries_ext_cut (q : UInt32) (es : List Entry) (xs : List Ext) (k : Nat) (r : Bytes)
    (hf : (Frame.entries q es (some xs) none).WF) (h0 : 0 < k)
    (hk : k < (u16be xs.length ++ wrExts xs).length) :
    decode (Clu.Wire.Frame.encode 0x84
        ((Frame.entries q es none none).fieldBytes ++ (u16be xs.length ++ wrExts xs).take k) ++ r) =
      .error (.truncated 0x84) := by
  obtain ⟨hl, hu, hm⟩ := hf
  simp only [Frame.lenErr, or_eq_none] at hl
  simp only [Frame.utf8Ok, Bool.and_eq_true] at hu
  have hl2 : countErr xs.length = none ∧ extsErr xs = none := by
    have := hl.2
    simp only [Frame.vals, lastErr, LastVal.lenErr, or_eq_none, stallErr] at this
    exact ⟨this.1, this.2.1⟩
  have hu2 : extsUtf8 xs = true := hu.2
  rw [countErr_eq_none] at hl2
  have hlen : ((u16be xs.length ++ wrExts xs).take k).length = k := by
    simp only [List.length_take]; omega
  have hfb : (Frame.entries q es none none).fieldBytes.length +
      (u16be xs.length ++ wrExts xs).length =
      (Frame.entries q es (some xs) none).fieldBytes.length := by
    simp [Frame.fieldBytes, Frame.vals, wrLast, LastVal.wr]
  have hw : ((Frame.entries q es none none).fieldBytes ++
      (u16be xs.length ++ wrExts xs).take k).length + 1 ≤ maxFrame := by
    simp only [List.length_append, hlen]; simp only [Frame.bodyLen] at hm; omega
  have hw' : ((Frame.entries q es none none).fieldBytes ++
      (u16be xs.length ++ wrExts xs).take k).length + 1 < 2 ^ 32 := by
    simp only [maxFrame] at hw; omega
  have hp := Clu.Wire.Frame.parse_encode maxFrame 0x84 _ r hw hw'
  rw [decode, decodeWith_of_parse layout _ _ _ _ hp]
  have hv : [Field.u32, .entries] = ([Val.u32 q, .entries es]).map Val.kind := rfl
  have hfields : rdFields [.u32, .entries]
      ((Frame.entries q es none none).fieldBytes ++ (u16be xs.length ++ wrExts xs).take k) =
      .ok [.u32 q, .entries es] ((u16be xs.length ++ wrExts xs).take k) := by
    rw [hv]
    simp only [Frame.fieldBytes, Frame.vals, wrLast, LastVal.wr, List.append_nil]
    exact (rdFields_wrVals [Val.u32 q, .entries es] _ hl.1).trans (ite_eq_left hu.1)
  have h4 := fieldBytes_length (Frame.entries q es none none)
  rw [decodeFields_last_trunc layout 0x84 _ ⟨[.u32, .entries], some .optExtsStall⟩ _ _ rfl
    (by simp only [List.length_append]; omega) hfields
    (rdLast_extsStall_take xs hl2.1 hl2.2 hu2 k h0 hk)]

/-- The v7 bump adds no op: a v7 daemon accepts exactly what a v6 one does. -/
theorem knownOps_v7 : knownOps 7 = knownOps 6 := by
  decide

/-- `supports_list_ext` is upward-closed, and v7 introduced it. -/
theorem listExt_gate (v w : Nat) (h : v ≤ w) :
    (supportsListExt v = true → supportsListExt w = true) ∧
      supportsListExt 7 = true ∧ supportsListExt 6 = false := by
  simp only [supportsListExt, decide_eq_true_eq]
  refine ⟨fun hv => by omega, by decide, by decide⟩

/-- The gates are the layout table's: a reader at `v` reads ENTRIES' extension
block exactly when a daemon at `v` sends it, and its stall block after it
exactly when a daemon at `v` sends that. -/
theorem listExt_gate_layout (v : Nat) (hv : 2 ≤ v) :
    layoutAt v 0x84 =
      if supportsListStall v then layout 0x84
      else if supportsListExt v then some ⟨[.u32, .entries], some .optExts⟩
      else some ⟨[.u32, .entries], none⟩ := by
  by_cases h9 : 9 ≤ v
  · have h7 : ¬ v < 7 := by omega
    have h9' : ¬ v < 9 := by omega
    simp [layoutAt, layout, opInfo, openSince, stallSince, supportsListExt, supportsListStall, hv,
      h9, h7, h9']
  · by_cases h7 : 7 ≤ v
    · have h7' : ¬ v < 7 := by omega
      have h9' : v < 9 := by omega
      simp [layoutAt, layout, opInfo, openSince, stallSince, supportsListExt, supportsListStall,
        hv, h9, h7, h7', h9']
    · have h7' : v < 7 := by omega
      simp [layoutAt, layout, opInfo, openSince, stallSince, supportsListExt, supportsListStall,
        hv, h9, h7, h7']

/-- The daemon's LIST reply has the form it has had since v9: every row with its extension
record and its stall, one of each per row in the rows' order. Rows, records
and stalls are read together (`registry.rs` `list_rows`), so their counts
cannot differ. -/
theorem dispatch_list_rows (o : Oracle) (q : UInt32) :
    dispatch o (.list q) = some (listReplyAt protoVersion q o.rows) ∧
      (o.rows.map (·.2.1)).length = (o.rows.map Prod.fst).length ∧
      (o.rows.map (·.2.2)).length = (o.rows.map Prod.fst).length := by
  simp [dispatch, listReplyAt, supportsListExt, supportsListStall, protoVersion]

/-- Pairing recovers what the daemon listed, row for row. -/
theorem pairExt_rows (rows : List (Entry × Ext)) :
    pairExt (rows.map Prod.fst) (some (rows.map Prod.snd)) =
      rows.map fun p => (p.1, some p.2) := by
  simp only [pairExt, List.length_map, ite_true]
  induction rows with
  | nil => rfl
  | cons p ps ih => simp only [List.map_cons, List.zip_cons_cons, ih]

/-- A reply without the block — a daemon before v7 — lists every row with no
extension: the agent then reports what it reported before v7. A block whose
count is not the rows' is dropped whole, never paired off by one. -/
theorem pairExt_absent (es : List Entry) (xs : List Ext) (h : xs.length ≠ es.length) :
    pairExt es none = es.map (·, none) ∧ pairExt es (some xs) = es.map (·, none) := by
  simp [pairExt, h]

/-- Pairing the extension records of rows that carry a stall as well. -/
theorem pairExt_rows3 (rows : List (Entry × Ext × UInt64)) :
    pairExt (rows.map Prod.fst) (some (rows.map (·.2.1))) =
      rows.map fun p => (p.1, some p.2.1) := by
  simp only [pairExt, List.length_map, ite_true]
  induction rows with
  | nil => rfl
  | cons p ps ih => simp only [List.map_cons, List.zip_cons_cons, ih]

/-- End to end: the daemon's LIST reply, through the codec, lists exactly the
daemon's rows, each with its extension and its stall. -/
theorem list_end_to_end (o : Oracle) (q : UInt32) (r : Frame) (b : Bytes)
    (hr : dispatch o (.list q) = some r) (hw : r.WF) :
    decode (encode r ++ b) = .frame r (encode r).length ∧
      r.listing = o.rows.map (fun p => (p.1, some p.2.1)) ∧
      r.stalls = o.rows.map (fun p => some p.2.2) := by
  refine ⟨decode_encode_wf r b hw, ?_⟩
  simp only [dispatch, Option.some.injEq] at hr
  subst hr
  exact ⟨pairExt_rows3 o.rows, by simp [Frame.stalls, pairStall]⟩

/-- Across the window: what this build lists from a daemon at `v` — every row,
with its extension exactly when the daemon is v7 or newer. -/
theorem listing_at (v : Nat) (q : UInt32) (rows : List (Entry × Ext × UInt64)) :
    (listReplyAt v q rows).listing =
      rows.map fun p => (p.1, if supportsListExt v then some p.2.1 else none) := by
  by_cases h : supportsListExt v = true
  · simp only [listReplyAt, h, ite_true, Frame.listing, pairExt_rows3]
  · simp only [listReplyAt, h, Bool.false_eq_true, ite_false, Frame.listing, pairExt,
      List.map_map]
    rfl

/-! ## v9: the LIST stall block -/

/-- v8 ENTRIES layout equality: a reply with the extension block and no stall
block is byte for byte the v7/v8 reply. -/
theorem entries_v8_layout (q : UInt32) (es : List Entry) (xs : List Ext) :
    encode (.entries q es (some xs) none) = v8Entries q es xs := by
  simp [encode, v8Entries, Frame.op, Frame.fieldBytes, Frame.vals, wrVals, Val.wr, wrLast,
    LastVal.wr]

/-- The v8 ENTRIES body is a prefix of the v9 body: the stall block is appended
after the extension block, and nothing before it moves. -/
theorem entries_v8_body_prefix (q : UInt32) (es : List Entry) (xs : List Ext)
    (ss : List UInt64) :
    (Frame.entries q es (some xs) none).body <+: (Frame.entries q es (some xs) (some ss)).body :=
  ⟨u16be ss.length ++ wrStalls ss, by
    simp [Frame.body, Frame.fieldBytes, Frame.vals, wrLast, LastVal.wr, Frame.op]⟩

/-- The extension block read by a v7 or v8 peer, whatever follows it. -/
theorem rdLast_exts_prefix (xs : List Ext) (t : Bytes) (hc : xs.length < 65536)
    (h : extsErr xs = none) (hu : extsUtf8 xs = true) :
    rdLast (some .optExts) (u16be xs.length ++ (wrExts xs ++ t)) =
      .ok (some (.optExts (some xs))) t := by
  obtain ⟨a, b, hab⟩ : ∃ a b, u16be xs.length ++ (wrExts xs ++ t) = a :: b :: (wrExts xs ++ t) :=
    ⟨_, _, rfl⟩
  rw [hab, rdLast, ← hab, rdU16_u16be _ _ hc, Res.ok_bind, Nat.toUInt16, UInt16.toNat_ofNat',
    Nat.mod_eq_of_lt (by omega), rdExts_wrExts _ _ h, ite_eq_left hu]
  rfl

/-- A reader from v7 or v8 — an agent that adopted a v9 daemon — decodes a v9
ENTRIES reply to the rows and records it knows, consumes the whole frame, and
so stays in step with the stream. -/
theorem entries_read_before_v9 (vv : Nat) (h7 : 7 ≤ vv) (h9 : vv < 9) (q : UInt32)
    (es : List Entry) (xs : List Ext) (s : Option (List UInt64)) (r : Bytes)
    (hf : (Frame.entries q es (some xs) s).WF) :
    decodeAt vv (encode (.entries q es (some xs) s) ++ r) =
      .frame (.entries q es (some xs) none) (encode (.entries q es (some xs) s)).length := by
  obtain ⟨hl, hu, hm⟩ := hf
  have hw : (Frame.entries q es (some xs) s).fieldBytes.length + 1 < 2 ^ 32 := by
    simp only [Frame.bodyLen, maxFrame] at hm; omega
  have hp := Clu.Wire.Frame.parse_encode maxFrame 0x84 _ r hm hw
  rw [decodeAt, encode, show (Frame.entries q es (some xs) s).op = 0x84 from rfl,
    decodeWith_of_parse _ _ _ _ _ hp]
  have hla : layoutAt vv 0x84 = some ⟨[.u32, .entries], some .optExts⟩ := by
    have h2 : 2 ≤ vv := by omega
    have h7' : ¬ vv < 7 := by omega
    simp [layoutAt, opInfo, openSince, stallSince, h2, h7', h9]
  simp only [Frame.lenErr, or_eq_none] at hl
  simp only [Frame.utf8Ok, Bool.and_eq_true] at hu
  have hl2 : countErr xs.length = none ∧ extsErr xs = none := by
    have := hl.2
    simp only [Frame.vals, lastErr, LastVal.lenErr, or_eq_none] at this
    exact ⟨this.1, this.2.1⟩
  rw [countErr_eq_none] at hl2
  have hu2 : extsUtf8 xs = true := hu.2
  have hv : [Field.u32, .entries] = ([Val.u32 q, .entries es]).map Val.kind := rfl
  have hf : rdFields [.u32, .entries] (Frame.entries q es (some xs) s).fieldBytes =
      .ok [.u32 q, .entries es] (wrLast (some (.optExtsStall (some xs) s))) := by
    rw [hv]
    exact (rdFields_wrVals [Val.u32 q, .entries es] _ hl.1).trans (ite_eq_left hu.1)
  obtain ⟨t, ht⟩ : ∃ t, wrLast (some (.optExtsStall (some xs) s)) =
      u16be xs.length ++ (wrExts xs ++ t) := by
    cases s with
    | none => exact ⟨[], by simp [wrLast, LastVal.wr]⟩
    | some ss => exact ⟨_, rfl⟩
  rw [ht] at hf
  rw [decodeFields_ok _ _ _ _ _ _ _ _ hla (fieldBytes_length _) hf
    (rdLast_exts_prefix xs t hl2.1 hl2.2 hu2)]
  simp only [Frame.ofVals, List.getD, asOptExts, asOptStall]
  congr 1

/-- A reply from a daemon before v9 — the v8 bytes, written without the v9
encoder — decodes to its rows and records with no stall block. -/
theorem entries_v8_decodes_no_stall (q : UInt32) (es : List Entry) (xs : List Ext) (r : Bytes)
    (hf : (Frame.entries q es (some xs) none).WF) :
    decode (v8Entries q es xs ++ r) =
      .frame (.entries q es (some xs) none) (v8Entries q es xs).length := by
  rw [← entries_v8_layout]
  exact decode_encode_wf _ r hf

theorem rdStalls_take (ss : List UInt64) (k : Nat) (hk : k < (wrStalls ss).length) :
    rdStalls ss.length ((wrStalls ss).take k) = .trunc := by
  induction ss generalizing k with
  | nil => simp [wrStalls] at hk
  | cons x xs ih =>
    simp only [wrStalls, List.length_append, u64be_length] at hk
    simp only [wrStalls, List.length_cons, rdStalls]
    by_cases h1 : k < 8
    · rw [take_append_lt _ _ _ (by rw [u64be_length]; omega), rdU64_short _ (by simp; omega),
        Res.trunc_bind]
    · rw [take_append_ge _ _ _ (by rw [u64be_length]; omega), rdU64_u64be, Res.ok_bind,
        u64be_length, ih _ (by omega), Res.trunc_bind]

/-- The stall block cut anywhere is truncated: its count or a value. -/
theorem rdStallBlock_take (ss : List UInt64) (hc : ss.length < 65536) (k : Nat) (h0 : 0 < k)
    (hk : k < (u16be ss.length ++ wrStalls ss).length) :
    rdStallBlock ((u16be ss.length ++ wrStalls ss).take k) = .trunc := by
  match k, h0 with
  | 1, _ => rfl
  | k + 2, _ =>
    simp only [List.length_append, u16be_length] at hk
    rw [take_append_ge _ _ _ (by rw [u16be_length]; omega), u16be_length,
      show k + 2 - 2 = k from by omega]
    obtain ⟨a, b, hab⟩ : ∃ a b, u16be ss.length ++ (wrStalls ss).take k =
        a :: b :: (wrStalls ss).take k := ⟨_, _, rfl⟩
    have hw : u16be ss.length ++ (wrStalls ss).take k =
        u16be ss.length ++ ((wrStalls ss).take k ++ []) := by simp
    rw [hab, rdStallBlock, ← hab, hw, rdU16_u16be _ _ hc, Res.ok_bind, Nat.toUInt16,
      UInt16.toNat_ofNat', Nat.mod_eq_of_lt (by omega), List.append_nil,
      rdStalls_take _ _ (by omega), Res.trunc_bind]

/-- The stall block, too, is optional only as a whole. After a whole
extension block, a stall block cut short — its count, or any value — is
truncated, never read as a reply without one. -/
theorem entries_stall_cut (q : UInt32) (es : List Entry) (xs : List Ext) (ss : List UInt64)
    (k : Nat) (r : Bytes) (hf : (Frame.entries q es (some xs) (some ss)).WF) (h0 : 0 < k)
    (hk : k < (u16be ss.length ++ wrStalls ss).length) :
    decode (Clu.Wire.Frame.encode 0x84
        ((Frame.entries q es (some xs) none).fieldBytes ++
          (u16be ss.length ++ wrStalls ss).take k) ++ r) =
      .error (.truncated 0x84) := by
  obtain ⟨hl, hu, hm⟩ := hf
  simp only [Frame.lenErr, or_eq_none] at hl
  simp only [Frame.utf8Ok, Bool.and_eq_true] at hu
  have hl2 : xs.length < 65536 ∧ extsErr xs = none ∧ ss.length < 65536 := by
    have := hl.2
    simp only [Frame.vals, lastErr, LastVal.lenErr, or_eq_none, stallErr, countErr_eq_none] at this
    exact this
  have hu2 : extsUtf8 xs = true := hu.2
  have hlen : ((u16be ss.length ++ wrStalls ss).take k).length = k := by
    simp only [List.length_take]; omega
  have hfb : (Frame.entries q es (some xs) none).fieldBytes.length +
      (u16be ss.length ++ wrStalls ss).length =
      (Frame.entries q es (some xs) (some ss)).fieldBytes.length := by
    simp [Frame.fieldBytes, Frame.vals, wrLast, LastVal.wr] <;> omega
  have hw : ((Frame.entries q es (some xs) none).fieldBytes ++
      (u16be ss.length ++ wrStalls ss).take k).length + 1 ≤ maxFrame := by
    simp only [List.length_append, hlen]; simp only [Frame.bodyLen] at hm; omega
  have hw' : ((Frame.entries q es (some xs) none).fieldBytes ++
      (u16be ss.length ++ wrStalls ss).take k).length + 1 < 2 ^ 32 := by
    simp only [maxFrame] at hw; omega
  have hp := Clu.Wire.Frame.parse_encode maxFrame 0x84 _ r hw hw'
  rw [decode, decodeWith_of_parse layout _ _ _ _ hp]
  have hv : [Field.u32, .entries] = ([Val.u32 q, .entries es]).map Val.kind := rfl
  have hfields : rdFields [.u32, .entries]
      ((Frame.entries q es (some xs) none).fieldBytes ++ (u16be ss.length ++ wrStalls ss).take k) =
      .ok [.u32 q, .entries es]
        (u16be xs.length ++ (wrExts xs ++ (u16be ss.length ++ wrStalls ss).take k)) := by
    rw [hv]
    simp only [Frame.fieldBytes, Frame.vals, wrLast, LastVal.wr, List.append_assoc]
    exact (rdFields_wrVals [Val.u32 q, .entries es] _ hl.1).trans (ite_eq_left hu.1)
  have hlast : rdLast (some .optExtsStall)
      (u16be xs.length ++ (wrExts xs ++ (u16be ss.length ++ wrStalls ss).take k)) = .trunc := by
    obtain ⟨a, b, hab⟩ : ∃ a b, u16be xs.length ++
        (wrExts xs ++ (u16be ss.length ++ wrStalls ss).take k) =
        a :: b :: (wrExts xs ++ (u16be ss.length ++ wrStalls ss).take k) := ⟨_, _, rfl⟩
    rw [hab, rdLast, ← hab, rdU16_u16be _ _ hl2.1, Res.ok_bind, Nat.toUInt16,
      UInt16.toNat_ofNat', Nat.mod_eq_of_lt (by omega), rdExts_wrExts _ _ hl2.2.1,
      ite_eq_left hu2, Res.ok_bind, rdStallBlock_take _ hl2.2.2 k h0 hk, Res.trunc_bind]
  have h4 := fieldBytes_length (Frame.entries q es (some xs) none)
  rw [decodeFields_last_trunc layout 0x84 _ ⟨[.u32, .entries], some .optExtsStall⟩ _ _ rfl
    (by simp only [List.length_append]; omega) hfields hlast]

/-- A stall block without the extension block is refused, never sent: the
receiver would read it as the extension block. -/
theorem encodeChecked_stall_without_ext (q : UInt32) (es : List Entry) (ss : List UInt64)
    (hes : es.length < 65536) (hee : entriesErr es = none) :
    encodeChecked (.entries q es none (some ss)) = .error .stallWithoutExt := by
  have hce : countErr es.length = none := by unfold countErr; simp [hes]
  simp [encodeChecked, Frame.lenErr, Frame.vals, valsErr, Val.lenErr, lastErr, LastVal.lenErr,
    Option.or, hce, hee]

/-- A stall block past a `u16` count is refused, like the rows and the records. -/
theorem encodeChecked_stall_many (q : UInt32) (es : List Entry) (xs : List Ext)
    (ss : List UInt64) (hes : es.length < 65536) (hee : entriesErr es = none)
    (hxs : xs.length < 65536) (hxe : extsErr xs = none) (hs : 65536 ≤ ss.length) :
    encodeChecked (.entries q es (some xs) (some ss)) = .error (.tooMany ss.length) := by
  have hce : countErr es.length = none := by unfold countErr; simp [hes]
  have hcx : countErr xs.length = none := by unfold countErr; simp [hxs]
  have hcs : countErr ss.length = some (.tooMany ss.length) := by
    unfold countErr; simp; omega
  simp [encodeChecked, Frame.lenErr, Frame.vals, valsErr, Val.lenErr, lastErr, LastVal.lenErr,
    stallErr, Option.or, hce, hee, hcx, hxe, hcs]

theorem wrStalls_zeros_length (k : Nat) :
    (wrStalls (List.replicate k (0 : UInt64))).length = 8 * k := by
  induction k with
  | zero => rfl
  | succ k ih => simp [List.replicate_succ, wrStalls, u64be, u32be, ih]; omega

theorem encodeChecked_stall_zeros (q : UInt32) (k : Nat) (hk : k < 65536)
    (hm : 8 * k + 11 ≤ maxFrame) :
    encodeChecked (.entries q [] (some []) (some (List.replicate k 0))) =
        .ok (encode (.entries q [] (some []) (some (List.replicate k 0)))) ∧
      (encode (.entries q [] (some []) (some (List.replicate k 0)))).length = 8 * k + 15 := by
  have hb : (Frame.entries q [] (some []) (some (List.replicate k 0))).bodyLen = 8 * k + 11 := by
    simp [Frame.bodyLen, Frame.fieldBytes, Frame.vals, wrVals, Val.wr, wrLast, LastVal.wr, u32be,
      u16be, wrEntries, wrExts, wrStalls_zeros_length]
  have hl : (Frame.entries q [] (some []) (some (List.replicate k 0))).lenErr = none := by
    simp [Frame.lenErr, Frame.vals, valsErr, Val.lenErr, lastErr, LastVal.lenErr, stallErr,
      Option.or, entriesErr, extsErr, countErr, hk]
  refine ⟨?_, ?_⟩
  · unfold encodeChecked
    rw [hl, hb]
    simp only
    rw [ite_eq_right (by omega)]
  · rw [encode_length, hb]

/-- The first bytes of an ENTRIES reply with no rows and no records: its header,
op, `req`, the two zero counts and the stall block's count, whatever the
stalls. -/
theorem encode_stall_head (q : UInt32) (ss : List UInt64) :
    (encode (.entries q [] (some []) (some ss))).take 15 =
      u32be (Frame.entries q [] (some []) (some ss)).bodyLen ++ [0x84] ++ u32be q.toNat ++
        u16be 0 ++ u16be 0 ++ u16be ss.length := by
  have he : encode (.entries q [] (some []) (some ss)) =
      (u32be (Frame.entries q [] (some []) (some ss)).bodyLen ++ [0x84] ++ u32be q.toNat ++
        u16be 0 ++ u16be 0 ++ u16be ss.length) ++ wrStalls ss := by
    simp only [encode, Clu.Wire.Frame.encode, Frame.op, Frame.bodyLen, Frame.fieldBytes, Frame.vals,
      wrVals, Val.wr, wrLast, LastVal.wr, wrEntries, wrExts, List.length_nil, List.append_nil,
      List.append_assoc, List.cons_append, List.nil_append]
  have hl : (u32be (Frame.entries q [] (some []) (some ss)).bodyLen ++ [0x84] ++ u32be q.toNat ++
      u16be 0 ++ u16be 0 ++ u16be ss.length).length = 15 := by simp [u32be, u16be]
  rw [he, List.take_append_of_le_length (by omega), List.take_of_length_le (by omega)]

/-- The v9 bump adds no op: a v9 daemon accepts exactly what a v8 one does. -/
theorem knownOps_v9 : knownOps 9 = knownOps 8 := by
  decide

/-- `supports_list_stall` is upward-closed, and v9 introduced it. -/
theorem listStall_gate (v w : Nat) (h : v ≤ w) :
    (supportsListStall v = true → supportsListStall w = true) ∧
      supportsListStall 9 = true ∧ supportsListStall 8 = false := by
  simp only [supportsListStall, decide_eq_true_eq]
  refine ⟨fun hv => by omega, by decide, by decide⟩

/-- Pairing recovers each listed row's stall. -/
theorem pairStall_rows (rows : List (Entry × Ext × UInt64)) :
    pairStall (rows.map Prod.fst) (some (rows.map (·.2.2))) = rows.map fun p => some p.2.2 := by
  simp [pairStall]

/-- A reply without the stall block — a daemon before v9 — pairs every row
with no stall; one whose count is not the rows' is dropped whole. -/
theorem pairStall_absent (es : List Entry) (ss : List UInt64) (h : ss.length ≠ es.length) :
    pairStall es none = es.map (fun _ => none) ∧ pairStall es (some ss) = es.map (fun _ => none) := by
  simp [pairStall, h]

/-- Across the window: each row's stall from a daemon at `v`, exactly when the
daemon is v9 or newer. -/
theorem stalls_at (v : Nat) (q : UInt32) (rows : List (Entry × Ext × UInt64)) :
    (listReplyAt v q rows).stalls =
      rows.map fun p => if supportsListStall v then some p.2.2 else none := by
  by_cases h : supportsListStall v = true <;> simp [listReplyAt, h, Frame.stalls, pairStall]

end Clu.Mux.Proto

namespace Clu.Mux.Proto

/-! ## v8: the exec op -/

/-- Every v8 op is unknown to a peer below v8. A v7 daemon drops the connection
on an exec request — so a client never sends one there (`version_safe_send`,
`execOps_gate`) — and a v7 client drops it on an exec reply or event, which is
why the daemon sends EXEC_CHUNK and EXEC_END only to a connection that started
or watches that exec: only a v8 client can have done either. -/
theorem v8_ops_unknown_before_v8 (v : Nat) (hv : v < 8) (op : UInt8) (i : OpInfo)
    (hi : opInfo op = some i) (h8 : i.since = 8) : layoutAt v op = none := by
  simp only [layoutAt, hi, h8]
  split <;> first | rfl | omega

/-- The v8 ops are exactly the exec op's: seven requests, four replies, two
events, all introduced at v8. -/
theorem v8_ops :
    allOps.filter (fun op => (opInfo op).map (·.since) == some 8) =
      execOps ++ [0x87, 0x88, 0x89, 0x8a, 0xe3, 0xe4] := by
  decide

/-- An exec is never listed as a SESSION — the session LIST reply is a function of the session rows alone, so
two daemons that hold the same sessions answer LIST alike whatever execs either
runs or retains — and it is visible as an EXEC, in EXEC_LIST's reply, which
lists the execs and nothing else.

Model-level: it holds of the `Oracle` by construction (LIST and EXEC_LIST read
disjoint fields). That the daemon keeps execs out of its session registry is
tested, not proved: clud-mux `tests/exec_op.rs`
(`a_pipe_exec_streams_ends_and_pages_and_is_never_a_session`,
`nothing_typed_by_the_execs_id_reaches_its_terminal`). -/
theorem exec_never_a_session (o o' : Oracle) (q : UInt32) (h : o'.rows = o.rows) :
    dispatch o' (.list q) = dispatch o (.list q) ∧
      dispatch o (.execList q) = some (.execEntries q o.execs) := by
  refine ⟨?_, rfl⟩
  simp only [dispatch, h]

/-- The exec requests are answered with the reply kinds the op table names,
and the one-way EXEC_UNWATCH with nothing. -/
theorem exec_replies :
    execOps.map expectedReply = [some 0x87, some 0x88, some 0x89, none, some 0x82, some 0x8a,
      some 0x83] := by
  decide

end Clu.Mux.Proto
