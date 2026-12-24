/-!
# Bytes

Byte strings as `List UInt8`, and the big-endian `u32` codec every wire format
uses. Arithmetic is written as sums of products so `omega` closes it.
-/

namespace Clu

abbrev Bytes := List UInt8

/-- Big-endian value of four bytes (Rust `u32::from_be_bytes`). -/
def be32 (b0 b1 b2 b3 : UInt8) : Nat :=
  b0.toNat * 16777216 + b1.toNat * 65536 + b2.toNat * 256 + b3.toNat

/-- The four big-endian bytes of `n mod 2^32` (Rust `(n as u32).to_be_bytes()`,
JS `DataView.setUint32(_, n, false)`): both truncate to 32 bits. -/
def u32be (n : Nat) : Bytes :=
  [(n / 16777216 % 256).toUInt8, (n / 65536 % 256).toUInt8,
   (n / 256 % 256).toUInt8, (n % 256).toUInt8]

theorem u32be_length (n : Nat) : (u32be n).length = 4 := rfl

theorem be32_lt (b0 b1 b2 b3 : UInt8) : be32 b0 b1 b2 b3 < 2 ^ 32 := by
  have := b0.toNat_lt; have := b1.toNat_lt; have := b2.toNat_lt; have := b3.toNat_lt
  simp only [be32]
  omega

theorem be32_digits (n : Nat) :
    be32 (n / 16777216 % 256).toUInt8 (n / 65536 % 256).toUInt8
      (n / 256 % 256).toUInt8 (n % 256).toUInt8 = n % 2 ^ 32 := by
  simp only [be32, Nat.toUInt8, UInt8.toNat_ofNat']
  omega

theorem u32be_be32 (b0 b1 b2 b3 : UInt8) : u32be (be32 b0 b1 b2 b3) = [b0, b1, b2, b3] := by
  have := b0.toNat_lt; have := b1.toNat_lt; have := b2.toNat_lt; have := b3.toNat_lt
  simp only [u32be, be32, List.cons.injEq, and_true]
  refine ⟨?_, ?_, ?_, ?_⟩ <;> apply UInt8.toNat_inj.mp <;> simp [Nat.toUInt8] <;> omega

/-- Big-endian value of two bytes (Rust `u16::from_be_bytes`). -/
def be16 (b0 b1 : UInt8) : Nat := b0.toNat * 256 + b1.toNat

/-- The two big-endian bytes of `n mod 2^16` (Rust `(n as u16).to_be_bytes()`). -/
def u16be (n : Nat) : Bytes := [(n / 256 % 256).toUInt8, (n % 256).toUInt8]

theorem u16be_length (n : Nat) : (u16be n).length = 2 := rfl

theorem be16_lt (b0 b1 : UInt8) : be16 b0 b1 < 2 ^ 16 := by
  have := b0.toNat_lt; have := b1.toNat_lt
  simp only [be16]
  omega

theorem be16_digits (n : Nat) :
    be16 (n / 256 % 256).toUInt8 (n % 256).toUInt8 = n % 2 ^ 16 := by
  simp only [be16, Nat.toUInt8, UInt8.toNat_ofNat']
  omega

/-- Big-endian value of eight bytes (Rust `u64::from_be_bytes`). -/
def be64 (b0 b1 b2 b3 b4 b5 b6 b7 : UInt8) : Nat :=
  be32 b0 b1 b2 b3 * 4294967296 + be32 b4 b5 b6 b7

/-- The eight big-endian bytes of `n mod 2^64` (Rust `(n as u64).to_be_bytes()`). -/
def u64be (n : Nat) : Bytes := u32be (n / 4294967296) ++ u32be n

theorem u64be_length (n : Nat) : (u64be n).length = 8 := rfl

theorem be64_digits (n : Nat) :
    be64 (n / 4294967296 / 16777216 % 256).toUInt8 (n / 4294967296 / 65536 % 256).toUInt8
      (n / 4294967296 / 256 % 256).toUInt8 (n / 4294967296 % 256).toUInt8
      (n / 16777216 % 256).toUInt8 (n / 65536 % 256).toUInt8
      (n / 256 % 256).toUInt8 (n % 256).toUInt8 = n % 2 ^ 64 := by
  simp only [be64, be32_digits]
  omega

private def hexDigit (n : Nat) : Char :=
  if n < 10 then Char.ofNat (48 + n) else Char.ofNat (87 + n)

/-- Lowercase hex, two digits per byte. -/
def hex (b : Bytes) : String :=
  String.join (b.map fun x => String.ofList [hexDigit (x.toNat / 16), hexDigit (x.toNat % 16)])

end Clu
