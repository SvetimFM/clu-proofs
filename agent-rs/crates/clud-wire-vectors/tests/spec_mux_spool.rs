//! `clud_mux::spool` against the Lean spec `CluSpec.Mux.Spool`.
//!
//! The fixture `fixtures/wire/spec/mux_spool.json` is emitted by the spec
//! (`cd spec && lake exe clu-vectors --bless`) and never hand-edited. Each
//! trace — pushes, long pushes of counting bytes and `forget`s, under the
//! trace's quota and segment size — is replayed on the Rust spool in every
//! storage mode that has those eviction parameters: spilled to 0600 segment
//! files at several memory-tail sizes (from 1 byte, everything on disk, to the
//! quota, everything in memory until eviction) and, where the segment is one
//! byte, memory-only. After every op the first retained offset, the stream's
//! length and every page the fixture asks for must be the spec's: the storage
//! is below the abstraction, so no mode may change a page.

mod common;
use common::fixtures::{hexb, s, spec};

use clud_mux::spool::{evict_to, Spool, SpoolCfg, DEFAULT_MEM_CAP, DEFAULT_QUOTA, DEFAULT_SEG};
use serde_json::Value;

fn fixture() -> Value {
    spec("mux_spool.json")
}

fn num(v: &Value, key: &str) -> u64 {
    v[key]
        .as_u64()
        .unwrap_or_else(|| panic!("fixture field `{key}` is not a number: {v}"))
}

fn cases<'a>(fx: &'a Value, key: &str) -> &'a [Value] {
    let cases = fx[key]
        .as_array()
        .unwrap_or_else(|| panic!("mux_spool.json `{key}` is not an array"));
    assert!(!cases.is_empty(), "mux_spool.json `{key}` is empty");
    cases
}

/// The spec's `counting`: `(from + i) mod 251`.
fn counting(from: u64, n: u64) -> Vec<u8> {
    (0..n).map(|i| ((from + i) % 251) as u8).collect()
}

fn private_dir() -> tempfile::TempDir {
    let d = tempfile::tempdir().expect("tempdir");
    #[cfg(unix)]
    {
        use std::os::unix::fs::PermissionsExt as _;
        std::fs::set_permissions(d.path(), std::fs::Permissions::from_mode(0o700)).unwrap();
    }
    d
}

#[test]
fn defaults_are_the_rust_constants() {
    let d = &fixture()["defaults"];
    assert_eq!(num(d, "quota"), DEFAULT_QUOTA, "DEFAULT_QUOTA");
    assert_eq!(num(d, "seg"), DEFAULT_SEG, "DEFAULT_SEG");
    assert_eq!(num(d, "mem_cap"), DEFAULT_MEM_CAP, "DEFAULT_MEM_CAP");
}

#[test]
fn evict_to_matches_spec() {
    let fx = fixture();
    for c in cases(&fx, "evictTo") {
        assert_eq!(
            evict_to(
                num(c, "quota"),
                num(c, "seg"),
                num(c, "emitted"),
                num(c, "first")
            ),
            num(c, "to"),
            "{c}"
        );
    }
}

/// The storage modes whose eviction parameters are a trace's `(quota, seg)`.
fn modes(quota: u64, seg: u64, dir: &std::path::Path) -> Vec<(String, SpoolCfg)> {
    let mut out = Vec::new();
    for mem_cap in [1, (quota / 2).max(1), quota] {
        out.push((
            format!("spilled, {mem_cap}-byte tail"),
            SpoolCfg {
                quota,
                seg,
                mem_cap,
                dir: Some(dir.to_path_buf()),
            },
        ));
    }
    if seg == 1 {
        out.push((
            "memory only".to_string(),
            SpoolCfg {
                quota,
                seg,
                mem_cap: quota,
                dir: None,
            },
        ));
    }
    out
}

#[test]
fn traces_match_spec_in_every_storage_mode() {
    let fx = fixture();
    for trace in cases(&fx, "traces") {
        let name = s(trace, "name");
        let ops = trace["ops"].as_array().expect("ops");
        let after = trace["after"].as_array().expect("after");
        assert_eq!(ops.len(), after.len(), "{name}: one state per op");
        let dir = private_dir();
        for (i, (mode, cfg)) in modes(num(trace, "quota"), num(trace, "seg"), dir.path())
            .into_iter()
            .enumerate()
        {
            let mut spool = Spool::new(cfg, &format!("{name}-{i}"));
            for (step, (op, want)) in ops.iter().zip(after).enumerate() {
                if op.get("push").is_some() {
                    spool.push(&hexb(op, "push"));
                } else if op.get("push_len").is_some() {
                    let bytes = counting(spool.emitted(), num(op, "push_len"));
                    spool.push(&bytes);
                } else {
                    spool.forget(num(op, "forget"));
                }
                let at = format!("{name} ({mode}), after op {step}");
                assert_eq!(spool.first(), num(want, "first"), "{at}: first");
                assert_eq!(spool.emitted(), num(want, "emitted"), "{at}: emitted");
                for q in want["pages"].as_array().expect("pages") {
                    let page = spool.page(num(q, "off"), num(q, "max"));
                    let asked = format!("{at}: page({}, {})", num(q, "off"), num(q, "max"));
                    assert_eq!(page.start, num(q, "start"), "{asked}: start");
                    assert!(page.data == hexb(q, "data"), "{asked}: data");
                    assert_eq!(page.first, num(q, "first"), "{asked}: first");
                    assert_eq!(page.emitted, num(q, "emitted"), "{asked}: emitted");
                }
            }
        }
    }
}
