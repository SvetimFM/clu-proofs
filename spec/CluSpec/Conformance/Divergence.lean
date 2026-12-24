/-!
# Divergence ledger

Known differences between the spec and a stack, or between stacks. A signed-off
difference is an entry in `ledger`, which names the stack, the surface, the
theorem that characterizes the difference (a `*_breaks` / `*_not_total`
statement) and the tracking issue. The ones not signed off yet are described in
`ledger`'s docstring, so an empty `ledger` does not mean there are none.

`clu-audit` checks that every theorem named by an entry exists, and audits its
axioms. It reads `ledger` from its definition without running it, so `ledger`
stays a list literal of `⟨"…", "…", "…", "…"⟩` entries. The change that fixes a
difference removes its entry and turns the theorem into the positive statement.
-/

namespace Clu.Conformance.Divergence

structure Entry where
  stack : String
  surface : String
  /-- Fully qualified name of the characterizing theorem. -/
  characterization : String
  issue : String

/-- No entries yet. The differences below are known and wait for sign-off.

**The frame envelope** (`Clu.Wire.Frame`): three differences. The agent's
`parse_frame` and the web client's `takeFrame` give the spec's verdict on every
fixture input, and the agent's `encode_frame` and the web client's
`encodeFrame` give the spec's bytes.

* The encoders check no size, and the round trip needs one: `parse_encode`
  assumes the payload is within the receiver's cap, and nothing on the sending
  side makes that true. A payload past the cap leaves as a frame the receiver
  refuses (`Clu.Wire.Frame.encode_breaks_roundtrip`). This is a reliability
  limit, and it is open. The receiver closes the connection, so whatever was in
  flight is lost and the message never arrives; it is not read as something
  else. A carrier can have a lower limit than the receiver: the relay refuses a
  WebSocket message over 10 MiB.
* The iOS app's decoder is not bound to this spec yet (surface
  `wire.frame.ios`). Its cap is 10 MiB, and it answers a length it refuses the
  way it answers a frame that has not fully arrived. It therefore does not close
  at the bad header but when its receive buffer reaches its own limit.
* The retired TypeScript agent's `parseMessage` also returns the same null for
  oversized, zero-length and incomplete input (surface `wire.frame.agent-ts`).
  It is no longer shipped and will not be bound.

**The sessiond protocol** (`Clu.Mux.Proto`): four leniencies. The spec states
each as the policy it is, so none is a mismatch between the spec and the agent,
but each lets the decoder accept bytes the encoder never writes
(`Clu.Mux.Proto.canonical_breaks`). They are harmless: both ends are the same
user's processes on one machine, and what is accepted decodes to the frame the
bytes plainly mean.

* A bool, and EXIT's `has_code` flag, is any nonzero byte
  (`Clu.Mux.Proto.bool_fields_lenient`, `Clu.Mux.Proto.decode_bool_lenient`, and
  a vector for each field). Only 0 and 1 are ever written.
* A one-way request or an event is read whatever `req` it carries
  (`Clu.Mux.Proto.decode_detach_ignores_req`; vectors `detach_req_five`,
  `data_req_nine`, `exit_req_nine`, `size_req_nine`). 0 is written.
* WRITE_ATTR (0x0f) with an empty `conn_id` decodes to the same frame as WRITE
  (0x04), since the empty id means "unattributed" (vector
  `write_attr_empty_conn`). The empty id is never a viewer: ATTACH refuses it
  (`Clu.Mux.Slot.attach_empty_refused`), so such a write moves nothing
  (`Clu.Mux.Slot.unattributed_write_inert`).
* Bytes after a layout's last field are ignored, and a raw tail takes them as
  data (`Clu.Mux.Proto.decode_trailing`). This is what lets a new version append
  a field that an older reader skips
  (`Clu.Mux.Proto.helloOk_read_before_v5`).

**Remote execution** (`Clu.Mux.Exec`): three things a result cannot say. None
affects how a command runs.

* `exit 124` and a timeout have the same state and code, and so do `exit 1` and
  a command that could not be started; only the error text tells them apart
  (`Clu.Mux.Exec.remoteExec_code_collides`).
* A Windows exit code is a `u32`. Past 2^31 it is sent as a negative `i32`; the
  spec's code is the `u32`.
* On Unix a command's stdout and stderr share one pipe, so the output is in the
  order written. On Windows they are two pipes, merged in arrival order.

**Not differences.** These theorems describe earlier versions of the code and
stay as regression guards: `Clu.Mux.Proto.version_safe_send_breaks`,
`Clu.Mux.Proto.reqOfLegacy_breaks`, `Clu.Mux.Proto.routing_breaks_legacy` and
`Clu.Mux.Slot.grace_only_timer_breaks`. `Clu.Wire.Frame.incomplete_not_live` is
a fact about the format: some incomplete inputs can only become oversized. -/
def ledger : List Entry := []

end Clu.Conformance.Divergence
