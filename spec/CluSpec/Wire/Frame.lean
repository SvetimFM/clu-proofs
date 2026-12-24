import CluSpec.Prelude.Bytes

/-!
# Frame envelope

`[len:4 BE][type:1][payload:len-1]`: `len` counts the type byte and the
payload, never itself. Executable spec of `clud_protocol::parse_frame` /
`encode_frame` (agent-rs/crates/clud-protocol/src/lib.rs) and clu-client
`encodeFrame` and `takeFrame` (app/clu-client/src/wire-frame.ts).

The size cap is a parameter `max`: every theorem holds for any cap, and each
stack instantiates its own (`rsMax` for agent-rs and for the web client's
sessions, 64 KiB for the web client before a session exists).
-/

namespace Clu.Wire.Frame

/-- agent-rs `MAX_MESSAGE_SIZE` (100 MiB). -/
def rsMax : Nat := 100 * 1024 * 1024

inductive Err
  | oversized (len : Nat)
  | emptyFrame
  deriving Repr, DecidableEq

inductive Parse
  | incomplete
  | error (e : Err)
  | frame (type : UInt8) (payload : Bytes) (consumed : Nat)
  deriving Repr, DecidableEq

/-- Decode the frame at the head of `b`. Checks run in the order the contract
fixes: a short header is incomplete; an oversized length is an error as soon as
the header is present; a legal length with a short body is incomplete; a zero
length is an error. -/
def parse (max : Nat) : Bytes → Parse
  | b0 :: b1 :: b2 :: b3 :: rest =>
    let len := be32 b0 b1 b2 b3
    if len > max then .error (.oversized len)
    else if hs : rest.length < len then .incomplete
    else if hz : len = 0 then .error .emptyFrame
    else
      let body := rest.take len
      .frame (body[0]'(by simp only [body, List.length_take]; omega)) (body.drop 1) (4 + len)
  | _ => .incomplete

/-- Encode one frame. The length field is `(1 + |p|) mod 2^32`, as Rust's
`as u32` and JS `setUint32` both truncate. -/
def encode (t : UInt8) (p : Bytes) : Bytes :=
  u32be (p.length + 1) ++ t :: p

/-- The length field of a buffer holding a full header. -/
def header? : Bytes → Option Nat
  | b0 :: b1 :: b2 :: b3 :: _ => some (be32 b0 b1 b2 b3)
  | _ => none

end Clu.Wire.Frame
