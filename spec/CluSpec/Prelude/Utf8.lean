import CluSpec.Prelude.Bytes

/-!
# UTF-8

Well-formed UTF-8 over `Bytes`, written structurally so the kernel can decide
it. `String` is not used: in Lean 4.34 its validation is compiled code the
kernel does not see.
-/

namespace Clu

/-- A continuation byte, `0x80..=0xBF`. -/
def isCont (b : UInt8) : Bool := 0x80 ≤ b && b ≤ 0xBF

/-- The second byte of a three-byte sequence led by `a`: `E0` excludes the
overlong forms (`A0..BF`), `ED` excludes the surrogates U+D800..U+DFFF
(`80..9F`). -/
def second3 (a c : UInt8) : Bool :=
  if a = 0xE0 then 0xA0 ≤ c && c ≤ 0xBF
  else if a = 0xED then 0x80 ≤ c && c ≤ 0x9F
  else isCont c

/-- The second byte of a four-byte sequence led by `a`: `F0` excludes the
overlong forms (`90..BF`), `F4` stops at U+10FFFF (`80..8F`). -/
def second4 (a c : UInt8) : Bool :=
  if a = 0xF0 then 0x90 ≤ c && c ≤ 0xBF
  else if a = 0xF4 then 0x80 ≤ c && c ≤ 0x8F
  else isCont c

/-- Well-formed UTF-8 (Unicode 15, Table 3-7), which is exactly what Rust's
`String::from_utf8` accepts: no overlong form, no surrogate, nothing past
U+10FFFF, no lead byte `C0`, `C1` or `F5..FF`, no stray continuation byte and
no sequence cut short. -/
def validUtf8 : Bytes → Bool
  | [] => true
  | a :: rest =>
    if a < 0x80 then validUtf8 rest
    else if 0xC2 ≤ a && a ≤ 0xDF then
      match rest with
      | c1 :: r => isCont c1 && validUtf8 r
      | [] => false
    else if 0xE0 ≤ a && a ≤ 0xEF then
      match rest with
      | c1 :: c2 :: r => second3 a c1 && isCont c2 && validUtf8 r
      | _ => false
    else if 0xF0 ≤ a && a ≤ 0xF4 then
      match rest with
      | c1 :: c2 :: c3 :: r => second4 a c1 && isCont c2 && isCont c3 && validUtf8 r
      | _ => false
    else false

theorem validUtf8_nil : validUtf8 [] = true := rfl

end Clu
