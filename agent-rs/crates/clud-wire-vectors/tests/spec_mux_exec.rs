//! The exec op's pure core, `clud_session_pty::exec::ExecMachine`, and its
//! REMOTE_EXEC mapping against the Lean spec `CluSpec.Mux.Exec`.
//!
//! The fixture `fixtures/wire/spec/mux_exec.json` is emitted by the spec
//! (`cd spec && lake exe clu-vectors --bless`) and never hand-edited. Bytes are
//! hex; in `longTraces` a byte string is `[len, byte]`, `len` bytes of that
//! value. Rust keeps times, offsets and the cap as `u64` and codes as `u32`;
//! the map to the spec's `Nat` is the inclusion, and the spec proves every
//! number the machine computes fits a `u64` (`Clu.Conformance.MuxExec`), so
//! the comparison drops nothing.
//!
//! What is bound here:
//! - `ExecMachine::step`, `next_wake` and `end_by` along every trace: the
//!   effects, the whole state, the next wake and the promised end after each
//!   step;
//! - `ExecOutcome::remote_exec` on every outcome case (the REMOTE_EXEC
//!   state and exit code);
//! - `clud_remote_exec_fsm::is_valid_transition` on all 100 state pairs (the
//!   spec's `fsmValid`, which the mapping's theorems are stated over).

mod common;
use common::fixtures::spec;

use clud_remote_exec_fsm::{is_valid_transition, RemoteExecState};
use clud_session_pty::exec::{
    ExecCfg, ExecEffect, ExecEnd, ExecEvent, ExecMachine, ExecOutcome, ExecPhase, ExecStatus,
    StopWhy,
};
use serde_json::Value;

fn fixture() -> Value {
    spec("mux_exec.json")
}

fn cases<'a>(fx: &'a Value, key: &str) -> &'a [Value] {
    let cases = fx[key]
        .as_array()
        .unwrap_or_else(|| panic!("mux_exec.json `{key}` is not an array"));
    assert!(!cases.is_empty(), "mux_exec.json `{key}` is empty");
    cases
}

fn num(v: &Value, key: &str) -> u64 {
    v[key]
        .as_u64()
        .unwrap_or_else(|| panic!("fixture field `{key}` is not a u64: {v}"))
}

fn code(v: &Value, key: &str) -> u32 {
    u32::try_from(num(v, key)).unwrap_or_else(|_| panic!("fixture field `{key}` is not a u32: {v}"))
}

fn flag(v: &Value, key: &str) -> bool {
    v[key]
        .as_bool()
        .unwrap_or_else(|| panic!("fixture field `{key}` is not a bool: {v}"))
}

fn kind(v: &Value) -> &str {
    v["kind"].as_str().unwrap_or_else(|| panic!("no kind: {v}"))
}

/// A byte string: hex, or (long traces) `[len, byte]`.
fn bytes(v: &Value) -> Vec<u8> {
    match v {
        Value::String(h) => hex::decode(h).unwrap_or_else(|e| panic!("bad hex {h}: {e}")),
        Value::Array(a) => vec![
            u8::try_from(a[1].as_u64().unwrap()).unwrap();
            usize::try_from(a[0].as_u64().unwrap()).unwrap()
        ],
        other => panic!("not a byte string: {other}"),
    }
}

fn text(v: &Value) -> String {
    String::from_utf8(bytes(v)).expect("fixture error text is UTF-8")
}

fn status(v: &Value) -> ExecStatus {
    match kind(v) {
        "exited" => ExecStatus::Exited(code(v, "code")),
        "signaled" => ExecStatus::Signaled(code(v, "signal")),
        other => panic!("unknown status {other}"),
    }
}

fn outcome(v: &Value) -> ExecOutcome {
    match kind(v) {
        "exited" => ExecOutcome::Exited(code(v, "code")),
        "signaled" => ExecOutcome::Signaled(code(v, "signal")),
        "timed_out" => ExecOutcome::TimedOut,
        "cancelled" => ExecOutcome::Cancelled,
        "spawn_failed" => ExecOutcome::SpawnFailed(text(&v["error"])),
        other => panic!("unknown outcome {other}"),
    }
}

fn event(v: &Value) -> ExecEvent {
    match kind(v) {
        "spawned" => ExecEvent::Spawned,
        "spawn_failed" => ExecEvent::SpawnFailed(text(&v["error"])),
        "chunk" => ExecEvent::Chunk(bytes(&v["bytes"])),
        "eof" => ExecEvent::Eof,
        "drained" => ExecEvent::Drained,
        "exited" => ExecEvent::Exited(status(&v["status"])),
        "cancel" => ExecEvent::Cancel,
        "timer" => ExecEvent::Timer,
        other => panic!("unknown event {other}"),
    }
}

fn why(v: &Value) -> StopWhy {
    match v.as_str().unwrap() {
        "deadline" => StopWhy::Deadline,
        "cancel" => StopWhy::Cancel,
        other => panic!("unknown stop reason {other}"),
    }
}

fn phase(v: &Value) -> ExecPhase {
    match kind(v) {
        "spawning" => ExecPhase::Spawning {
            cancel_at: v["cancelAt"].as_u64(),
        },
        "running" => ExecPhase::Running,
        "stopping" => ExecPhase::Stopping {
            why: why(&v["why"]),
            since: num(v, "since"),
        },
        "ended" => ExecPhase::Ended(outcome(&v["outcome"])),
        other => panic!("unknown phase {other}"),
    }
}

fn cfg_of(v: &Value) -> ExecCfg {
    ExecCfg {
        deadline_ms: num(v, "deadline"),
        kill_grace_ms: num(v, "killGrace"),
        drain_grace_ms: num(v, "drainGrace"),
        cap: num(v, "cap"),
    }
}

fn state_of(cfg: ExecCfg, v: &Value) -> ExecMachine {
    ExecMachine {
        cfg,
        phase: phase(&v["phase"]),
        reaped: if v["reaped"].is_null() {
            None
        } else {
            Some((status(&v["reaped"]["status"]), num(&v["reaped"], "at")))
        },
        out_done: flag(v, "outDone"),
        off: num(v, "off"),
        truncated: flag(v, "truncated"),
    }
}

fn effect(v: &Value) -> ExecEffect {
    match kind(v) {
        "emit" => ExecEffect::Emit {
            off: num(v, "off"),
            bytes: bytes(&v["bytes"]),
        },
        "kill" => ExecEffect::Kill {
            hard: flag(v, "hard"),
        },
        "finish" => {
            let e = &v["end"];
            ExecEffect::Finish(ExecEnd {
                outcome: outcome(&e["outcome"]),
                total: num(e, "total"),
                truncated: flag(e, "truncated"),
                complete: flag(e, "complete"),
            })
        }
        other => panic!("unknown effect {other}"),
    }
}

fn follow(t: &Value) {
    let name = t["name"].as_str().unwrap();
    let cfg = cfg_of(&t["cfg"]);
    let mut m = ExecMachine::new(cfg);
    for (i, st) in t["steps"].as_array().unwrap().iter().enumerate() {
        let now = num(st, "now");
        let fx = m.step(event(&st["event"]), now);
        let want: Vec<ExecEffect> = st["effects"]
            .as_array()
            .unwrap()
            .iter()
            .map(effect)
            .collect();
        let at = format!("{name} step {i} ({} at {now})", kind(&st["event"]));
        assert_eq!(fx, want, "{at}: effects");
        assert_eq!(m, state_of(cfg, &st["state"]), "{at}: state");
        assert_eq!(m.next_wake(), st["wake"].as_u64(), "{at}: next wake");
        assert_eq!(m.end_by(), st["endBy"].as_u64(), "{at}: end by");
    }
    // The contract's outcome (`firstCause`) is the one the machine has
    // committed to: ended with, stopping for, or draining after a reap with.
    let committed = match (&m.phase, m.reaped) {
        (ExecPhase::Ended(o), _) => Some(o.clone()),
        (
            ExecPhase::Stopping {
                why: StopWhy::Deadline,
                ..
            },
            _,
        ) => Some(ExecOutcome::TimedOut),
        (
            ExecPhase::Stopping {
                why: StopWhy::Cancel,
                ..
            },
            _,
        ) => Some(ExecOutcome::Cancelled),
        (ExecPhase::Running, Some((status, _))) => Some(status.outcome()),
        _ => None,
    };
    let cause = match &t["cause"] {
        Value::Null => None,
        c => Some(outcome(c)),
    };
    assert_eq!(committed, cause, "{name}: firstCause");
}

#[test]
fn the_exec_machine_follows_every_trace() {
    let fx = fixture();
    for t in cases(&fx, "traces") {
        follow(t);
    }
}

#[test]
fn the_exec_machine_follows_the_long_traces() {
    let fx = fixture();
    for t in cases(&fx, "longTraces") {
        follow(t);
    }
}

fn fsm_state(name: &str) -> RemoteExecState {
    serde_json::from_value(Value::String(name.to_string()))
        .unwrap_or_else(|e| panic!("unknown REMOTE_EXEC state {name}: {e}"))
}

#[test]
fn the_remote_exec_mapping_matches_the_spec() {
    let fx = fixture();
    for c in cases(&fx, "remoteExec") {
        let o = outcome(&c["outcome"]);
        let (state, exit) = o.remote_exec();
        assert_eq!(
            state.wire_name(),
            c["state"].as_str().unwrap(),
            "{c}: state"
        );
        assert_eq!(u64::from(exit), num(c, "code"), "{c}: exit code");
        // The state named is a real FSM state, and a terminal one.
        assert!(fsm_state(state.wire_name()).is_terminal(), "{c}: terminal");
    }
}

#[test]
fn the_remote_exec_fsm_table_matches_the_spec() {
    let fx = fixture();
    let table = cases(&fx, "fsm");
    assert_eq!(table.len(), 100, "every pair of the ten states");
    for c in table {
        let from = fsm_state(c["from"].as_str().unwrap());
        let to = fsm_state(c["to"].as_str().unwrap());
        assert_eq!(is_valid_transition(from, to), flag(c, "valid"), "{c}");
    }
}
