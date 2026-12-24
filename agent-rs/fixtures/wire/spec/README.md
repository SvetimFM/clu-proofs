# Lean-spec fixtures

Every file here is emitted by the Lean spec in `spec/` and is never edited by
hand. After a spec change:

```sh
cd spec && lake exe clu-vectors --bless
```

CI (`quality.yml` job `spec`) runs `lake exe clu-vectors --check` and fails
when a file differs from what the spec produces, or when this directory holds
a file the spec does not emit (this README aside). A parameterized surface is
instantiated for agent-rs.

`frame.json`'s `encodeLong` cases are too long to carry: each gives the
payload's length and `head`, the frame's first five bytes. The payload is
`0, 1, …, 255, 0, …` (byte i is i mod 256), and every binding builds it itself.
`mux_proto.json`'s `encodeLong` cases name a `shape` and a count `n` instead
(`spec/Vectors/Main.lean`, `LongShape`), and give the wire's length and first
bytes, or the encoder's refusal. Its strings are hex, so a case can carry bytes
that are not UTF-8. An ENTRIES frame's `ext` is `null` when the reply has no
v7 extension block (a daemon before v7), and its `stall` is `null` when it has
no v9 stall block (a daemon before v9); `pairExt` gives each row with its
record, or `null`, and `pairStall` each row's stall, or `null`.
`encodeRefused` holds frames the checked encoder refuses at any size, with the
refusal (`stall_without_ext` carries no number); `stallUnknown` is the stall a
daemon sends for a row it could not measure. `mux_stall.json`'s looks give the
bytes waiting, the bytes written so far and whether the queue is saturated. `mux_arbiter.json`'s `ringLong` and `trimLong` cases are
too long to carry the same way: `ringLong` chunk i is `pushes[i]` bytes of
value i, and `trimLong`'s log is `logLen` bytes `a`. `mux_exec.json`'s `longTraces` write a
byte string as `[len, byte]`: `len` bytes of that value. `mux_spool.json`'s
`push_len` ops push that many counting bytes, `(offset + i) mod 251` from the
stream's length so far. `mux_proto.json`'s v8 exec frames render an EXEC_END's
or an EXEC_LIST row's outcome as `outcome`, since `kind` is the frame's tag.

| File | Spec | Bindings |
| --- | --- | --- |
| `frame.json` | `CluSpec.Wire.Frame`, `max` = `MAX_MESSAGE_SIZE` | `agent-rs/crates/clud-wire-vectors/tests/spec_frame.rs`, `app/__tests__/spec/frame.spec.test.ts` |
| `mux_proto.json` | `CluSpec.Mux.Proto`, `max` = clud-mux `MAX_FRAME` | `agent-rs/crates/clud-wire-vectors/tests/spec_mux_proto.rs` |
| `mux_arbiter.json` | `CluSpec.Mux.Arbiter`, `.Slot`, `.Ring`; `constants` = clud-mux's | `agent-rs/crates/clud-wire-vectors/tests/spec_mux_arbiter.rs` |
| `mux_exec.json` | `CluSpec.Mux.Exec`: exec-op traces, the REMOTE_EXEC mapping and FSM table | `agent-rs/crates/clud-wire-vectors/tests/spec_mux_exec.rs` |
| `mux_spool.json` | `CluSpec.Mux.Spool`: the exec spool's push/forget traces and pages, `evictTo` at the daemon's sizes; `defaults` = clud-mux's | `agent-rs/crates/clud-wire-vectors/tests/spec_mux_spool.rs` |
| `mux_capture.json` | `CluSpec.Mux.Capture`: text capture (P8) from grid rows | `agent-rs/crates/clud-wire-vectors/tests/spec_mux_capture.rs` |
| `mux_stall.json` | `CluSpec.Mux.Stall`: the input-stall state over traces of looks at a terminal's input queue | `agent-rs/crates/clud-wire-vectors/tests/spec_mux_stall.rs` |

A binding test that cannot read its fixture fails; it never skips. The bar
these files serve is `.claude/rules/formal-verification.md`.
