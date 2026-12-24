//! `clud_protocol`'s frame codec against the Lean spec `CluSpec.Wire.Frame`.
//!
//! The fixture `fixtures/wire/spec/frame.json` is emitted by the spec
//! (`cd spec && lake exe clu-vectors --bless`) and never hand-edited. A Rust
//! result is compared through `alphaRs` (spec/CluSpec/Conformance/Abstraction.lean),
//! a proven bijection: `Ok(Incomplete)` is `incomplete`, `Err(Oversized(l))`
//! is `oversized l`, `Err(EmptyFrame)` is `empty`, `Ok(Frame { .. })` is
//! `frame`. The fixture is instantiated at `max = MAX_MESSAGE_SIZE`.

mod common;
use common::fixtures::{hexb, s, spec};

use clud_protocol::{
    __fuzz_parse_frame, encode_frame, parse_frame, ParseResult, ProtocolError, MAX_MESSAGE_SIZE,
};
use serde_json::{json, Map, Value};

fn fixture() -> Value {
    spec("frame.json")
}

fn cases<'a>(fx: &'a Value, key: &str) -> &'a [Value] {
    let cases = fx[key]
        .as_array()
        .unwrap_or_else(|| panic!("frame.json `{key}` is not an array"));
    assert!(!cases.is_empty(), "frame.json `{key}` is empty");
    cases
}

/// `parse_frame`'s result in the fixture's rendering (`Verdict.ofParse ∘ alphaRs`).
fn verdict(buf: &[u8]) -> Value {
    match parse_frame(buf) {
        Ok(ParseResult::Incomplete) => json!({ "verdict": "incomplete" }),
        Ok(ParseResult::Frame {
            msg_type,
            payload,
            consumed,
        }) => json!({
            "verdict": "frame",
            "type": msg_type,
            "payload": hex::encode(payload),
            "consumed": consumed,
        }),
        Err(ProtocolError::Oversized(len)) => json!({ "verdict": "oversized", "len": len }),
        Err(ProtocolError::EmptyFrame) => json!({ "verdict": "empty" }),
    }
}

#[test]
fn fixture_is_instantiated_at_max_message_size() {
    let max = fixture()["max"].as_u64().expect("frame.json `max`");
    assert_eq!(
        usize::try_from(max).unwrap(),
        MAX_MESSAGE_SIZE,
        "frame.json was emitted for a different cap than clud_protocol::MAX_MESSAGE_SIZE"
    );
}

#[test]
fn parse_frame_matches_spec() {
    let fx = fixture();
    for case in cases(&fx, "parse") {
        let name = s(case, "name");
        let input = hexb(case, "input");
        let mut want: Map<String, Value> = case.as_object().expect("parse case").clone();
        want.remove("name");
        want.remove("input");
        assert_eq!(verdict(&input), Value::Object(want), "{name}");
        // The fuzz oracle asserts `consumed_bounds` on every frame it walks.
        __fuzz_parse_frame(&input);
    }
}

fn msg_type(case: &Value, name: &str) -> u8 {
    case["type"]
        .as_u64()
        .and_then(|t| u8::try_from(t).ok())
        .unwrap_or_else(|| panic!("{name}: `type` is not a byte"))
}

#[test]
fn encode_frame_matches_spec() {
    let fx = fixture();
    for case in cases(&fx, "encode") {
        let name = s(case, "name");
        let msg_type = msg_type(case, name);
        let payload = hexb(case, "payload");
        let frame = encode_frame(msg_type, &payload);
        assert_eq!(hex::encode(&frame), s(case, "frame"), "{name}");
        // `parse_encode`: every fixture payload is within the cap, so the
        // encoding parses back to exactly what was encoded.
        assert_eq!(
            parse_frame(&frame).expect("encoded frame parses"),
            ParseResult::Frame {
                msg_type,
                payload: &payload,
                consumed: frame.len(),
            },
            "{name}: round trip"
        );
    }
}

/// Lengths that set the header's top two bytes. The fixture carries only the
/// payload's length and `head`, the length field and type byte
/// (`encode_head`); the payload is `0, 1, …, 255, 0, …`. Slices are compared
/// with `assert!` so a failure does not print megabytes.
#[test]
fn encode_frame_matches_spec_long() {
    const HEAD: usize = 5;
    let fx = fixture();
    for case in cases(&fx, "encodeLong") {
        let name = s(case, "name");
        let msg_type = msg_type(case, name);
        let len = case["payloadLen"]
            .as_u64()
            .and_then(|n| usize::try_from(n).ok())
            .unwrap_or_else(|| panic!("{name}: `payloadLen` is not a length"));
        let payload: Vec<u8> = (0..=u8::MAX).cycle().take(len).collect();
        let frame = encode_frame(msg_type, &payload);
        assert_eq!(frame.len(), HEAD + len, "{name}: frame length");
        assert_eq!(hex::encode(&frame[..HEAD]), s(case, "head"), "{name}: head");
        assert!(frame[HEAD..] == payload[..], "{name}: payload");
        match parse_frame(&frame) {
            Ok(ParseResult::Frame {
                msg_type: t,
                payload: p,
                consumed,
            }) => assert!(
                t == msg_type && p == &payload[..] && consumed == frame.len(),
                "{name}: round trip"
            ),
            other => panic!("{name}: round trip gave {other:?}"),
        }
    }
}
