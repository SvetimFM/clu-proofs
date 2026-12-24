//! `clud_mux::capture::capture_text_rows` against the Lean spec
//! `CluSpec.Mux.Capture` (clumux parity P8).
//!
//! The fixture `fixtures/wire/spec/mux_capture.json` is emitted by the spec
//! (`cd spec && lake exe clu-vectors --bless`) and never hand-edited: rows as
//! `[text (hex), wrapped]`, the lines asked for, whether soft-wrapped rows are
//! joined, and the lines the capture must return.

mod common;
use common::fixtures::{s, spec};

use clud_mux::capture::capture_text_rows;
use serde_json::Value;

fn unhex(v: &Value) -> String {
    let bytes = hex::decode(v.as_str().expect("hex string")).expect("hex");
    String::from_utf8(bytes).expect("a row is UTF-8 text")
}

#[test]
fn capture_matches_spec() {
    let fx = spec("mux_capture.json");
    let cases = fx["cases"].as_array().expect("cases");
    assert!(!cases.is_empty());
    for case in cases {
        let name = s(case, "name");
        let rows: Vec<(String, bool)> = case["rows"]
            .as_array()
            .expect("rows")
            .iter()
            .map(|r| (unhex(&r[0]), r[1].as_bool().expect("wrapped")))
            .collect();
        let lines = usize::try_from(case["lines"].as_u64().expect("lines")).unwrap();
        let join = case["join"].as_bool().expect("join");
        let want: Vec<String> = case["out"]
            .as_array()
            .expect("out")
            .iter()
            .map(unhex)
            .collect();
        assert_eq!(capture_text_rows(&rows, lines, join), want, "{name}");
    }
}
