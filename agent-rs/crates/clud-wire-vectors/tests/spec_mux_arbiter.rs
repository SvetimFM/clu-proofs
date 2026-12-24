//! `clud_mux`'s grid arbiter, viewer slot and byte rings against the Lean
//! spec `CluSpec.Mux.Arbiter`, `CluSpec.Mux.Slot` and `CluSpec.Mux.Ring`.
//!
//! The fixture `fixtures/wire/spec/mux_arbiter.json` is emitted by the spec
//! (`cd spec && lake exe clu-vectors --bless`) and never hand-edited. Ids and
//! bytes are hex. A Rust viewer map is a `HashMap`; the spec's is a list with
//! no repeated id, in whatever order the spec built it. The two are compared
//! as maps: every spec function is invariant under reordering its list
//! (`gridSize_perm`, `activeViewer_perm`, `largestViewer_perm`, and
//! `Clu.Conformance.MuxArbiter.step_perm` for the slot), so the order is all
//! a map comparison drops, and nothing the spec answers depends on it.
//!
//! What is bound here:
//! - the constants;
//! - `classify_resize` over the lease's boundary partition;
//! - `clamp_grid` and `admits_create`;
//! - `active_viewer`, `grid_size` and `largest_viewer` on every map case, each
//!   built in several insertion orders;
//! - `SlotArbiter::step` and `next_wake` along every trace, comparing the
//!   effects, the whole state and the next wake after each step;
//! - at every state a trace reaches, the empty id is never a viewer, and
//!   an ATTACH with it or an unattributed WRITE changes nothing;
//! - `RingBuffer` (small caps and the real one) and `trim_log` (small caps and
//!   the real one).

mod common;
use common::fixtures::{hexb, spec};

use std::collections::{HashMap, VecDeque};

use clud_mux::mux::{
    active_viewer, admits_create, clamp_grid, classify_resize, grid_size, largest_viewer, trim_log,
    ArbiterEffects, ArbiterEvent, ResizeOutcome, RingBuffer, SlotArbiter, ViewerSize,
    MAX_CONCURRENT, MIN_GRID_DIM, RESIZE_OWNER_LEASE_MS, RING_BUFFER_MAX, VIEWER_JOIN_GRACE_MS,
};
use clud_mux::SCROLLBACK_LOG_BYTES;
use serde_json::Value;

fn fixture() -> Value {
    spec("mux_arbiter.json")
}

fn cases<'a>(fx: &'a Value, key: &str) -> &'a [Value] {
    let cases = fx[key]
        .as_array()
        .unwrap_or_else(|| panic!("mux_arbiter.json `{key}` is not an array"));
    assert!(!cases.is_empty(), "mux_arbiter.json `{key}` is empty");
    cases
}

fn num(v: &Value, key: &str) -> u64 {
    v[key]
        .as_u64()
        .unwrap_or_else(|| panic!("fixture field `{key}` is not a number: {v}"))
}

fn u16_of(v: &Value, key: &str) -> u16 {
    u16::try_from(num(v, key)).unwrap_or_else(|_| panic!("fixture field `{key}` is not a u16: {v}"))
}

fn flag(v: &Value, key: &str) -> bool {
    v[key]
        .as_bool()
        .unwrap_or_else(|| panic!("fixture field `{key}` is not a bool: {v}"))
}

fn id(v: &Value, key: &str) -> String {
    String::from_utf8(hexb(v, key))
        .unwrap_or_else(|e| panic!("fixture field `{key}` is not UTF-8: {e}"))
}

fn pair(v: &Value) -> Option<(u16, u16)> {
    if v.is_null() {
        return None;
    }
    let a = v.as_array().unwrap_or_else(|| panic!("not a pair: {v}"));
    Some((
        u16::try_from(a[0].as_u64().unwrap()).unwrap(),
        u16::try_from(a[1].as_u64().unwrap()).unwrap(),
    ))
}

fn viewers(v: &Value) -> Vec<(String, ViewerSize)> {
    v.as_array()
        .unwrap_or_else(|| panic!("viewers is not an array: {v}"))
        .iter()
        .map(|e| {
            (
                id(e, "id"),
                ViewerSize {
                    cols: u16_of(e, "cols"),
                    rows: u16_of(e, "rows"),
                    joined_at_ms: num(e, "joinedAt"),
                    binding: flag(e, "binding"),
                    last_input_ms: num(e, "lastInput"),
                },
            )
        })
        .collect()
}

/// The same entries inserted in three orders. A `HashMap`'s iteration order
/// does not follow insertion, but its hasher seed differs per map, so each
/// of these iterates differently.
fn maps_of(entries: &[(String, ViewerSize)]) -> Vec<HashMap<String, ViewerSize>> {
    let forward: HashMap<_, _> = entries.iter().cloned().collect();
    let backward: HashMap<_, _> = entries.iter().rev().cloned().collect();
    let mut rotated_entries = entries.to_vec();
    if !rotated_entries.is_empty() {
        rotated_entries.rotate_left(1);
    }
    let rotated: HashMap<_, _> = rotated_entries.into_iter().collect();
    vec![forward, backward, rotated]
}

#[test]
fn constants_match_the_spec() {
    let fx = fixture();
    let c = &fx["constants"];
    assert_eq!(num(c, "leaseMs"), RESIZE_OWNER_LEASE_MS);
    assert_eq!(num(c, "graceMs"), VIEWER_JOIN_GRACE_MS);
    assert_eq!(num(c, "minGridDim"), u64::from(MIN_GRID_DIM));
    assert_eq!(num(c, "maxConcurrent"), MAX_CONCURRENT as u64);
    assert_eq!(num(c, "ringBufferMax"), RING_BUFFER_MAX as u64);
    assert_eq!(num(c, "scrollbackLogBytes"), SCROLLBACK_LOG_BYTES as u64);
}

#[test]
fn classify_resize_matches_the_spec() {
    let fx = fixture();
    for c in cases(&fx, "classify") {
        let got = classify_resize(
            flag(c, "owner"),
            num(c, "now"),
            num(c, "joined"),
            num(c, "lease"),
        );
        let got = match got {
            ResizeOutcome::Claim => "claim",
            ResizeOutcome::Grace => "grace",
            ResizeOutcome::Suppress => "suppress",
        };
        assert_eq!(got, c["outcome"].as_str().unwrap(), "classify {c}");
    }
}

#[test]
fn clamp_and_capacity_match_the_spec() {
    let fx = fixture();
    for c in cases(&fx, "clamp") {
        assert_eq!(
            Some(clamp_grid(u16_of(c, "cols"), u16_of(c, "rows"))),
            pair(&c["out"]),
            "clamp {c}"
        );
    }
    for c in cases(&fx, "admits") {
        let live = usize::try_from(num(c, "live")).unwrap();
        let in_flight = usize::try_from(num(c, "inFlight")).unwrap();
        let cap = usize::try_from(num(c, "cap")).unwrap();
        assert_eq!(
            admits_create(live, in_flight, cap),
            flag(c, "admits"),
            "admits {c}"
        );
    }
}

#[test]
fn the_arbiter_functions_match_the_spec_in_every_map_order() {
    let fx = fixture();
    for c in cases(&fx, "maps") {
        let name = c["name"].as_str().unwrap();
        let entries = viewers(&c["viewers"]);
        let owner = id(c, "owner");
        let now = num(c, "now");
        let active = c["active"]
            .as_str()
            .map(|h| String::from_utf8(hex::decode(h).unwrap()).expect("active id is UTF-8"));
        let grid = pair(&c["grid"]);
        let largest = id(c, "largest");
        for m in maps_of(&entries) {
            assert_eq!(
                active_viewer(&m).map(str::to_owned),
                active,
                "{name}: active_viewer"
            );
            assert_eq!(grid_size(&m, &owner, now), grid, "{name}: grid_size");
            assert_eq!(largest_viewer(&m), largest, "{name}: largest_viewer");
        }
    }
}

/// The fixture's event; `conn` is its connection id, decoded.
fn event<'a>(e: &Value, conn: &'a str) -> ArbiterEvent<'a> {
    match e["kind"].as_str().unwrap() {
        "attach" => ArbiterEvent::Attach {
            conn,
            cols: u16_of(e, "cols"),
            rows: u16_of(e, "rows"),
            binding: flag(e, "binding"),
        },
        "detach_viewer" => ArbiterEvent::DetachViewer { conn },
        "detach" => ArbiterEvent::Detach,
        "write" => ArbiterEvent::Write { conn },
        "resize" => ArbiterEvent::Resize {
            conn,
            cols: u16_of(e, "cols"),
            rows: u16_of(e, "rows"),
        },
        "settle" => ArbiterEvent::Settle,
        other => panic!("unknown event kind {other}"),
    }
}

/// A trace step's connection id, decoded (`""` for an event without one).
fn step_conn(st: &Value) -> String {
    match st["event"].get("conn") {
        Some(_) => id(&st["event"], "conn"),
        None => String::new(),
    }
}

fn state_of(v: &Value) -> SlotArbiter {
    SlotArbiter {
        viewers: viewers(&v["viewers"]).into_iter().collect(),
        grid_owner: id(v, "owner"),
        owner_lease_until_ms: num(v, "leaseUntil"),
        last_applied: pair(&v["lastApplied"]),
        last_echoed_viewers: v["lastEchoed"].as_u64().map(|n| n as usize),
        pty_size: pair(&v["ptySize"]).unwrap(),
        resize_deferred: flag(v, "deferred"),
    }
}

#[test]
fn the_viewer_slot_follows_every_trace() {
    let fx = fixture();
    for t in cases(&fx, "traces") {
        let name = t["name"].as_str().unwrap();
        let pty = pair(&t["pty"]).unwrap();
        let mut slot = SlotArbiter::new(pty);
        for (i, st) in t["steps"].as_array().unwrap().iter().enumerate() {
            let now = num(st, "now");
            let conn = step_conn(st);
            let ev = event(&st["event"], &conn);
            let fx = slot.step(ev, now);
            let want = ArbiterEffects {
                resize: pair(&st["resize"]),
                echo: st["echo"].as_array().map(|a| {
                    (
                        u16::try_from(a[0].as_u64().unwrap()).unwrap(),
                        u16::try_from(a[1].as_u64().unwrap()).unwrap(),
                        a[2].as_u64().unwrap() as usize,
                    )
                }),
            };
            assert_eq!(fx, want, "{name} step {i} ({}): effects", st["event"]);
            assert_eq!(
                slot,
                state_of(&st["state"]),
                "{name} step {i} ({}): state",
                st["event"]
            );
            assert_eq!(
                slot.next_wake(now),
                st["wake"].as_u64(),
                "{name} step {i} ({}): next wake",
                st["event"]
            );
        }
    }
}

/// `Clu.Mux.Slot.reachable_no_empty_viewer`, `attach_empty_refused` and
/// `unattributed_write_inert`: at every state a trace reaches, the empty id
/// is not a viewer, and on a copy of that state an ATTACH with it (sized or
/// not) or an unattributed WRITE has no effect and leaves the state as it
/// was. The `b16` traces must be in the fixture, so a fixture that lost them
/// cannot pass.
#[test]
fn the_empty_id_is_never_a_viewer_and_an_unattributed_write_is_inert() {
    let fx = fixture();
    let traces = cases(&fx, "traces");
    for want in ["b16_empty_id_refused", "b16_empty_id_among_viewers"] {
        assert!(
            traces.iter().any(|t| t["name"] == want),
            "mux_arbiter.json lost the trace {want}"
        );
    }
    let probes = [
        ArbiterEvent::Write { conn: "" },
        ArbiterEvent::Attach {
            conn: "",
            cols: 120,
            rows: 40,
            binding: true,
        },
        ArbiterEvent::Attach {
            conn: "",
            cols: 0,
            rows: 0,
            binding: false,
        },
    ];
    for t in traces {
        let name = t["name"].as_str().unwrap();
        let mut slot = SlotArbiter::new(pair(&t["pty"]).unwrap());
        for (i, st) in t["steps"].as_array().unwrap().iter().enumerate() {
            let now = num(st, "now");
            let conn = step_conn(st);
            slot.step(event(&st["event"], &conn), now);
            assert!(
                !slot.viewers.contains_key(""),
                "{name} step {i} ({}): the empty id is a viewer",
                st["event"]
            );
            for probe in probes {
                let mut copy = slot.clone();
                assert_eq!(
                    copy.step(probe, now),
                    ArbiterEffects::default(),
                    "{name} step {i}: {probe:?} had an effect"
                );
                assert_eq!(copy, slot, "{name} step {i}: {probe:?} changed the slot");
            }
        }
    }
}

#[test]
fn the_replay_ring_matches_the_spec() {
    let fx = fixture();
    for c in cases(&fx, "ring") {
        let name = c["name"].as_str().unwrap();
        let mut r = RingBuffer::with_cap(usize::try_from(num(c, "cap")).unwrap());
        for p in c["pushes"].as_array().unwrap() {
            r.push(&hex::decode(p.as_str().unwrap()).unwrap());
        }
        let want: Vec<Vec<u8>> = c["chunks"]
            .as_array()
            .unwrap()
            .iter()
            .map(|h| hex::decode(h.as_str().unwrap()).unwrap())
            .collect();
        assert_eq!(r.chunks(), &want[..], "{name}: chunks");
        assert_eq!(r.len_bytes() as u64, num(c, "total"), "{name}: total");
        let drained = r.drain();
        assert_eq!(
            drained,
            c["drain"].as_str().map(|h| hex::decode(h).unwrap()),
            "{name}: drain"
        );
        assert!(r.is_empty(), "{name}: drain empties the ring");
    }
    for c in cases(&fx, "ringLong") {
        let name = c["name"].as_str().unwrap();
        let mut r = RingBuffer::new();
        for (i, n) in c["pushes"].as_array().unwrap().iter().enumerate() {
            r.push(&vec![i as u8; n.as_u64().unwrap() as usize]);
        }
        let kept: Vec<(u64, u64)> = r
            .chunks()
            .iter()
            .map(|ch| (ch.len() as u64, u64::from(ch.first().copied().unwrap_or(0))))
            .collect();
        let want: Vec<(u64, u64)> = c["kept"]
            .as_array()
            .unwrap()
            .iter()
            .map(|k| (k[0].as_u64().unwrap(), k[1].as_u64().unwrap()))
            .collect();
        assert_eq!(kept, want, "{name}: kept");
        assert_eq!(r.len_bytes() as u64, num(c, "total"), "{name}: total");
    }
    for c in cases(&fx, "fromContents") {
        let bytes = hexb(c, "bytes");
        let r = RingBuffer::from_contents_with_cap(&bytes, usize::try_from(num(c, "cap")).unwrap());
        let want: Vec<Vec<u8>> = c["chunks"]
            .as_array()
            .unwrap()
            .iter()
            .map(|h| hex::decode(h.as_str().unwrap()).unwrap())
            .collect();
        assert_eq!(r.chunks(), &want[..], "fromContents {c}");
        assert_eq!(r.contents(), bytes, "fromContents is lossless: {c}");
    }
}

#[test]
fn the_scrollback_trim_matches_the_spec() {
    let fx = fixture();
    for c in cases(&fx, "trim") {
        let name = c["name"].as_str().unwrap();
        let mut log: VecDeque<u8> = hexb(c, "log").into_iter().collect();
        trim_log(
            &mut log,
            &hexb(c, "chunk"),
            usize::try_from(num(c, "cap")).unwrap(),
        );
        assert_eq!(
            log.into_iter().collect::<Vec<u8>>(),
            hexb(c, "out"),
            "{name}"
        );
    }
    for c in cases(&fx, "trimLong") {
        let name = c["name"].as_str().unwrap();
        let mut log: VecDeque<u8> = std::iter::repeat_n(b'a', num(c, "logLen") as usize).collect();
        trim_log(&mut log, &hexb(c, "chunk"), SCROLLBACK_LOG_BYTES);
        let out: Vec<u8> = log.into_iter().collect();
        assert_eq!(out.len() as u64, num(c, "outLen"), "{name}: length");
        assert_eq!(
            &out[out.len().saturating_sub(8)..],
            &hexb(c, "outTail")[..],
            "{name}: tail"
        );
    }
}
