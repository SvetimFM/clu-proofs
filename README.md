# Clu proofs

The Lean 4 proofs behind [CluTerm](https://cluterm.com), so you can check them yourself.

```sh
./check.sh
```

It needs [elan](https://github.com/leanprover/elan) (the Lean installer), `git` and Python 3. There is no Mathlib and there are no other packages to download.

## What is proved

**The message format and the terminal core** ([`spec/`](spec)). 306 named theorems, listed in [`theorems.txt`](spec/theorems.txt); [`statements.txt`](spec/statements.txt) has each one written out in full.

| Part | In plain words |
| --- | --- |
| [Frames](spec/CluSpec/Wire/FrameProofs.lean) | What one side writes, the other side reads back unchanged, for any message under the size limit. |
| [Terminal protocol](spec/CluSpec/Mux/ProtoProofs.lean) | The same for every terminal message, and older versions keep working. |
| [Screen size](spec/CluSpec/Mux/ArbiterProofs.lean), [viewers](spec/CluSpec/Mux/SlotProofs.lean) | Who sets the size when several screens watch one terminal, and that they settle on one answer. |
| [Replay](spec/CluSpec/Mux/RingProofs.lean), [saved output](spec/CluSpec/Mux/SpoolProofs.lean) | A page of old output is an exact slice and never hides a gap. |
| [Running a command](spec/CluSpec/Mux/ExecProofs.lean) | One command ends in exactly one outcome. |
| [Text capture](spec/CluSpec/Mux/CaptureProofs.lean), [stalls](spec/CluSpec/Mux/StallProofs.lean) | The last lines of a terminal, and when a program has stopped reading. |

**The remote connector** ([`formal/remote-mcp/`](formal/remote-mcp)). 132 theorems on how an outside assistant is let in to your computer. The attacker in this model controls both relays and has stolen a computer’s login token. It can also be cluterm.com itself, with two exceptions. Whoever can change cluterm.com’s DNS can get a certificate for your computer’s address; that leaves a public trace, and your computer watches for it. And cluterm.com serves the dashboard where you press Allow, so the proofs assume it serves honest code. The [README](formal/remote-mcp/README.md) lists every theorem and every assumption.

## What is not proved

- **The program itself.** The proofs are about a specification. The shipped Rust and TypeScript are *tested* against it: the spec writes test cases ([`agent-rs/fixtures/wire/spec/`](agent-rs/fixtures/wire/spec)), and [these tests](agent-rs/crates/clud-wire-vectors/tests) replay them against the real code.
- **That you can rerun those tests.** The ones for the terminal are here to read. The connector's are not. All of them need the agent's source, which is not public yet, so for that step you have our word.
- **Most of CluTerm.** We listed 218 parts. 13 are specified and tested, and none is finished by our own standard. [`surfaces.json`](spec/surfaces.json) names them, with what each one still misses.
- **The cryptography.** AES-GCM, X25519 and the other primitives are used, not proved.

## What the check does

1. Refuses `sorry`, `admit`, `native_decide`, declared axioms and redefined notation.
2. Builds every proof.
3. Lists the axioms each theorem rests on, and refuses any beyond Lean's own three.
4. For `spec/`, compares each listed theorem, and every definition it rests on, with `statements.txt`. A weakened theorem fails.
5. Replays every declaration in `spec/` through Lean's kernel.
6. Regenerates the test cases and refuses any difference from the ones here.

These files are copied from our private repository at the commit in [`SOURCE_COMMIT`](SOURCE_COMMIT).

## Licence

[AGPL-3.0-or-later](LICENSE). Found a hole? Please open an issue. For anything a user could be hurt by, see [cluterm.com/security](https://cluterm.com/security).
