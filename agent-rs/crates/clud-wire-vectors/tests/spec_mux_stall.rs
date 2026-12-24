//! `clud_mux::stall::InputStall` against the Lean spec `CluSpec.Mux.Stall`:
//! the "not responding" signal's per-session state.
//!
//! The fixture `fixtures/wire/spec/mux_stall.json` is emitted by the spec
//! (`cd spec && lake exe clu-vectors --bless`) and never hand-edited: traces
//! of looks at a terminal's input queue — bytes waiting, bytes written so far,
//! saturated or not; `null`: the OS would not say — each at a time in ms, with
//! the stall each look reports and whether a stall runs after it. The times are
//! offsets on one `Instant`, the clock `observe` takes.

mod common;
use common::fixtures::{s, spec};

use std::time::{Duration, Instant};

use clud_mux::stall::InputStall;
use clud_mux::InputQueue;
use serde_json::Value;

fn queue(v: &Value) -> Option<InputQueue> {
    (!v.is_null()).then(|| InputQueue {
        raw: v["raw"].as_bool().expect("raw"),
        unread: u32::try_from(v["unread"].as_u64().expect("unread")).expect("a u32 count"),
        written: v["written"].as_u64().expect("written"),
        saturated: v["saturated"].as_bool().expect("saturated"),
    })
}

#[test]
fn stall_matches_spec() {
    let fx = spec("mux_stall.json");
    let traces = fx["traces"].as_array().expect("traces");
    assert!(!traces.is_empty());
    let base = Instant::now();
    for trace in traces {
        let name = s(trace, "name");
        let looks = trace["looks"].as_array().expect("looks");
        let want_ms = trace["stall_ms"].as_array().expect("stall_ms");
        let want_stalled = trace["stalled"].as_array().expect("stalled");
        assert_eq!(looks.len(), want_ms.len(), "{name}");
        let mut state = InputStall::default();
        for (i, look) in looks.iter().enumerate() {
            let at = base + Duration::from_millis(look["at"].as_u64().expect("at"));
            let ms = state.observe(queue(&look["queue"]), at);
            assert_eq!(Some(ms), want_ms[i].as_u64(), "{name}: look {i}");
            assert_eq!(
                Some(state.stalled()),
                want_stalled[i].as_bool(),
                "{name}: stalled after look {i}"
            );
        }
    }
}
