//! `clud_mux`'s sessiond protocol against the Lean spec `CluSpec.Mux.Proto`.
//!
//! The fixture `fixtures/wire/spec/mux_proto.json` is emitted by the spec
//! (`cd spec && lake exe clu-vectors --bless`) and never hand-edited. A Rust
//! result is compared in the fixture's own rendering, which is
//! `Verdict.ofDecode ∘ alphaRs` for `decode` and `render` for a frame
//! (spec/CluSpec/Conformance/Abstraction.lean, namespace `Clu.Conformance.Mux`),
//! both proven lossless. Strings are rendered as hex, so the fixture can carry
//! bytes that are not UTF-8.
//!
//! What is bound here: `decode` (every error class, the trailing-byte policy,
//! every op byte), `encode` (the checked encoder, including the length
//! boundaries it refuses), the version gates, `client::frame_for` (the
//! emission gate, at every version from one below the window to one past it),
//! `client::req_of` (reply routing), the reply kind a live `MuxDaemon` sends
//! for every client frame — the v8 exec requests included, which start and
//! query real execs — `proto::pair_ext` (a LIST row with its v7 extension),
//! `proto::pair_stall` (a LIST row's v9 stall), and the UTF-8 rule against
//! `String::from_utf8`.

mod common;
use common::fixtures::{hexb, s, spec};

use clud_mux::client::{frame_for, req_of, DaemonError, DaemonMuxClient};
use clud_mux::daemon::MuxDaemon;
use clud_mux::proto::{
    decode, is_compatible, pair_ext, pair_stall, supports_attributed_write, supports_create_env,
    supports_exec, supports_list_ext, supports_list_stall, supports_task_pids, supports_upgrade,
    supports_viewer_colors, EncodeError, Entry, EntryExt, ExecRow, MuxFrame, MuxProtoError,
    MAX_FRAME, MIN_COMPAT_VERSION, PROTO_VERSION, STALL_UNKNOWN,
};
use serde_json::{json, Map, Value};
use tokio::io::{AsyncReadExt, AsyncWriteExt};

fn fixture() -> Value {
    spec("mux_proto.json")
}

fn cases<'a>(fx: &'a Value, key: &str) -> &'a [Value] {
    let cases = fx[key]
        .as_array()
        .unwrap_or_else(|| panic!("mux_proto.json `{key}` is not an array"));
    assert!(!cases.is_empty(), "mux_proto.json `{key}` is empty");
    cases
}

fn hx(b: &[u8]) -> Value {
    Value::String(hex::encode(b))
}

fn num(v: &Value, key: &str) -> u64 {
    v[key]
        .as_u64()
        .unwrap_or_else(|| panic!("fixture field `{key}` is not a number: {v}"))
}

fn text(v: &Value, key: &str) -> String {
    String::from_utf8(hexb(v, key))
        .unwrap_or_else(|e| panic!("fixture field `{key}` is not UTF-8: {e}"))
}

/// A frame in the fixture's rendering (`render`): its variant's name and the
/// Rust fields, strings and bytes as hex, EXIT's code as the `i32`.
fn render(f: &MuxFrame) -> Value {
    match f {
        MuxFrame::Hello { req, version } => {
            json!({"kind": "hello", "req": req, "version": version})
        }
        MuxFrame::Create {
            req,
            name,
            cwd,
            cols,
            rows,
        } => json!({"kind": "create", "req": req, "name": hx(name.as_bytes()),
            "cwd": hx(cwd.as_bytes()), "cols": cols, "rows": rows}),
        MuxFrame::Attach {
            req,
            name,
            index,
            cols,
            rows,
            conn_id,
            binding,
        } => json!({"kind": "attach", "req": req, "name": hx(name.as_bytes()), "index": index,
            "cols": cols, "rows": rows, "conn_id": hx(conn_id.as_bytes()), "binding": binding}),
        MuxFrame::Write {
            name,
            data,
            conn_id,
        } => json!({"kind": "write", "name": hx(name.as_bytes()), "data": hx(data),
            "conn_id": hx(conn_id.as_bytes())}),
        MuxFrame::Resize {
            name,
            cols,
            rows,
            conn_id,
        } => json!({"kind": "resize", "name": hx(name.as_bytes()), "cols": cols, "rows": rows,
            "conn_id": hx(conn_id.as_bytes())}),
        MuxFrame::SetColors {
            name,
            fg_r,
            fg_g,
            fg_b,
            bg_r,
            bg_g,
            bg_b,
        } => json!({"kind": "set_colors", "name": hx(name.as_bytes()), "fg_r": fg_r, "fg_g": fg_g,
            "fg_b": fg_b, "bg_r": bg_r, "bg_g": bg_g, "bg_b": bg_b}),
        MuxFrame::ListPids { req } => json!({"kind": "list_pids", "req": req}),
        MuxFrame::Detach { name } => json!({"kind": "detach", "name": hx(name.as_bytes())}),
        MuxFrame::DetachViewer { name, conn_id } => json!({"kind": "detach_viewer",
            "name": hx(name.as_bytes()), "conn_id": hx(conn_id.as_bytes())}),
        MuxFrame::Kill { req, name } => {
            json!({"kind": "kill", "req": req, "name": hx(name.as_bytes())})
        }
        MuxFrame::List { req } => json!({"kind": "list", "req": req}),
        MuxFrame::Capture { req, name } => {
            json!({"kind": "capture", "req": req, "name": hx(name.as_bytes())})
        }
        MuxFrame::Has { req, name } => {
            json!({"kind": "has", "req": req, "name": hx(name.as_bytes())})
        }
        MuxFrame::IsAttached { req, name } => {
            json!({"kind": "is_attached", "req": req, "name": hx(name.as_bytes())})
        }
        MuxFrame::DrainRing { req, name } => {
            json!({"kind": "drain_ring", "req": req, "name": hx(name.as_bytes())})
        }
        MuxFrame::Shutdown { req } => json!({"kind": "shutdown", "req": req}),
        MuxFrame::HelloOk {
            req,
            version,
            pid,
            sessions,
            build_version,
        } => json!({"kind": "hello_ok", "req": req, "version": version, "pid": pid,
            "sessions": sessions,
            "build_version": build_version.as_ref().map(|b| hex::encode(b.as_bytes()))}),
        MuxFrame::CreateEnv {
            req,
            name,
            cwd,
            cols,
            rows,
            env,
        } => json!({"kind": "create_env", "req": req, "name": hx(name.as_bytes()),
            "cwd": hx(cwd.as_bytes()), "cols": cols, "rows": rows,
            "env": env.iter().map(|(k, v)| json!([hx(k.as_bytes()), hx(v.as_bytes())]))
                .collect::<Vec<_>>()}),
        MuxFrame::Upgrade { req } => json!({"kind": "upgrade", "req": req}),
        MuxFrame::UpgradeResult { req, ok, error } => json!({"kind": "upgrade_result", "req": req,
            "ok": ok, "error": hx(error.as_bytes())}),
        MuxFrame::Bool { req, ok } => json!({"kind": "bool", "req": req, "ok": ok}),
        MuxFrame::Bytes { req, ok, data } => {
            json!({"kind": "bytes", "req": req, "ok": ok, "data": hx(data)})
        }
        MuxFrame::Entries {
            req,
            entries,
            ext,
            stall,
        } => json!({"kind": "entries", "req": req,
            "entries": entries.iter().map(render_row).collect::<Vec<_>>(),
            "ext": ext.as_ref().map(|xs| xs.iter().map(render_ext).collect::<Vec<_>>()),
            "stall": stall}),
        MuxFrame::Ok { req } => json!({"kind": "ok", "req": req}),
        MuxFrame::Data { index, data } => json!({"kind": "data", "index": index, "data": hx(data)}),
        MuxFrame::Exit { name, index, code } => json!({"kind": "exit", "name": hx(name.as_bytes()),
            "index": index, "code": code}),
        MuxFrame::Size {
            index,
            name,
            cols,
            rows,
            viewers,
        } => json!({"kind": "size", "index": index, "name": hx(name.as_bytes()), "cols": cols,
            "rows": rows, "viewers": viewers}),
        MuxFrame::ExecStart {
            req,
            id,
            mode,
            flags,
            cols,
            rows,
            timeout_ms,
            kill_grace_ms,
            drain_grace_ms,
            program,
            args,
            cwd,
            env,
        } => json!({"kind": "exec_start", "req": req, "id": hx(id.as_bytes()), "mode": mode,
            "flags": flags, "cols": cols, "rows": rows, "timeout_ms": timeout_ms,
            "kill_grace_ms": kill_grace_ms, "drain_grace_ms": drain_grace_ms,
            "program": hx(program.as_bytes()),
            "args": args.iter().map(|a| hx(a.as_bytes())).collect::<Vec<_>>(),
            "cwd": hx(cwd.as_bytes()),
            "env": env.iter().map(|(k, v)| json!([hx(k.as_bytes()), hx(v.as_bytes())])).collect::<Vec<_>>()}),
        MuxFrame::ExecPage { req, id, off, max } => json!({"kind": "exec_page", "req": req,
            "id": hx(id.as_bytes()), "off": off, "max": max}),
        MuxFrame::ExecWatch { req, id } => {
            json!({"kind": "exec_watch", "req": req, "id": hx(id.as_bytes())})
        }
        MuxFrame::ExecUnwatch { id } => json!({"kind": "exec_unwatch", "id": hx(id.as_bytes())}),
        MuxFrame::ExecCancel { req, id } => {
            json!({"kind": "exec_cancel", "req": req, "id": hx(id.as_bytes())})
        }
        MuxFrame::ExecList { req } => json!({"kind": "exec_list", "req": req}),
        MuxFrame::ExecText {
            req,
            id,
            lines,
            join,
        } => json!({"kind": "exec_text", "req": req, "id": hx(id.as_bytes()), "lines": lines,
            "join": join}),
        MuxFrame::ExecStarted { req, ok, error } => json!({"kind": "exec_started", "req": req,
            "ok": ok, "error": hx(error.as_bytes())}),
        MuxFrame::ExecPageData {
            req,
            found,
            first,
            emitted,
            ended,
            start,
            data,
        } => json!({"kind": "exec_page_data", "req": req, "found": found, "first": first,
            "emitted": emitted, "ended": ended, "start": start, "data": hx(data)}),
        MuxFrame::ExecWatching {
            req,
            ok,
            from,
            redraw,
        } => json!({"kind": "exec_watching", "req": req, "ok": ok, "from": from,
            "redraw": hx(redraw)}),
        MuxFrame::ExecEntries { req, execs } => json!({"kind": "exec_entries", "req": req,
            "execs": execs.iter().map(render_exec_row).collect::<Vec<_>>()}),
        MuxFrame::PidEntries {
            req,
            session_pids,
            exec_pids,
        } => json!({"kind": "pid_entries", "req": req,
            "session_pids": render_pid_pairs(session_pids),
            "exec_pids": render_pid_pairs(exec_pids)}),
        MuxFrame::ExecChunk { id, off, data } => json!({"kind": "exec_chunk",
            "id": hx(id.as_bytes()), "off": off, "data": hx(data)}),
        MuxFrame::ExecEnd {
            id,
            outcome,
            code,
            total,
            complete,
            error,
        } => json!({"kind": "exec_end", "id": hx(id.as_bytes()), "outcome": outcome, "code": code,
            "total": total, "complete": complete, "error": hx(error.as_bytes())}),
    }
}

/// An EXEC_LIST row as the fixture writes it (`execRowJson`).
fn render_exec_row(x: &ExecRow) -> Value {
    json!({"id": hx(x.id.as_bytes()), "program": hx(x.program.as_bytes()), "mode": x.mode,
        "state": x.state, "started_ms": x.started_ms, "emitted": x.emitted, "first": x.first,
        "watchers": x.watchers, "outcome": x.outcome, "code": x.code})
}

fn unrender_exec_row(x: &Value) -> ExecRow {
    ExecRow {
        id: text(x, "id"),
        program: text(x, "program"),
        mode: u8f(x, "mode"),
        state: u8f(x, "state"),
        started_ms: num(x, "started_ms"),
        emitted: num(x, "emitted"),
        first: num(x, "first"),
        watchers: u32f(x, "watchers"),
        outcome: u8f(x, "outcome"),
        code: u32f(x, "code"),
    }
}

/// LIST_PIDS/PID_ENTRIES' rows as the fixture writes them (`pidPairsLit` /
/// `rvalJson`'s `.pidPairs` case): `[[name_hex, pid], ...]`.
fn render_pid_pairs(ps: &[(String, u32)]) -> Value {
    Value::Array(
        ps.iter()
            .map(|(name, pid)| json!([hx(name.as_bytes()), pid]))
            .collect(),
    )
}

fn unrender_pid_pairs(v: &Value) -> Vec<(String, u32)> {
    v.as_array()
        .expect("pid pairs is an array")
        .iter()
        .map(|p| {
            let pair = p.as_array().expect("a pid pair is a 2-element array");
            let name = String::from_utf8(hex::decode(pair[0].as_str().expect("hex")).expect("hex"))
                .expect("UTF-8");
            let pid = u32::try_from(pair[1].as_u64().expect("pid")).expect("pid fits u32");
            (name, pid)
        })
        .collect()
}

fn texts(v: &Value) -> Vec<String> {
    v.as_array()
        .expect("an array of hex strings")
        .iter()
        .map(|h| {
            String::from_utf8(hex::decode(h.as_str().expect("hex")).expect("hex")).expect("UTF-8")
        })
        .collect()
}

/// A LIST row as the fixture writes it (`rowJson`).
fn render_row((name, attached, created_ms, cwd): &Entry) -> Value {
    json!({"name": hx(name.as_bytes()), "attached": attached, "created_ms": created_ms,
        "cwd": hx(cwd.as_bytes())})
}

/// A v7 record as the fixture writes it (`extJson`).
fn render_ext(x: &EntryExt) -> Value {
    json!({"fg": hx(x.fg.as_bytes()), "activity_at": x.activity_at_ms,
        "fg_cwd": hx(x.fg_cwd.as_bytes())})
}

fn unrender_row(e: &Value) -> Entry {
    (
        text(e, "name"),
        boolf(e, "attached"),
        num(e, "created_ms"),
        text(e, "cwd"),
    )
}

fn unrender_ext(x: &Value) -> EntryExt {
    EntryExt {
        fg: text(x, "fg"),
        activity_at_ms: num(x, "activity_at"),
        fg_cwd: text(x, "fg_cwd"),
    }
}

fn unrender_rows(v: &Value) -> Vec<Entry> {
    v.as_array()
        .expect("`entries` is an array")
        .iter()
        .map(unrender_row)
        .collect()
}

/// `null` is "no block" (a daemon before v7), an array is the block.
fn unrender_exts(v: &Value) -> Option<Vec<EntryExt>> {
    (!v.is_null()).then(|| {
        v.as_array()
            .expect("`ext` is null or an array")
            .iter()
            .map(unrender_ext)
            .collect()
    })
}

/// `null` is "no stall block" (a daemon before v9), an array is the block.
fn unrender_stalls(v: &Value) -> Option<Vec<u64>> {
    (!v.is_null()).then(|| {
        v.as_array()
            .expect("`stall` is null or an array")
            .iter()
            .map(|x| x.as_u64().expect("a stall is a u64"))
            .collect()
    })
}

fn u32f(v: &Value, key: &str) -> u32 {
    u32::try_from(num(v, key)).unwrap_or_else(|_| panic!("`{key}` is not a u32: {v}"))
}
fn u16f(v: &Value, key: &str) -> u16 {
    u16::try_from(num(v, key)).unwrap_or_else(|_| panic!("`{key}` is not a u16: {v}"))
}
fn u8f(v: &Value, key: &str) -> u8 {
    u8::try_from(num(v, key)).unwrap_or_else(|_| panic!("`{key}` is not a u8: {v}"))
}
fn boolf(v: &Value, key: &str) -> bool {
    v[key]
        .as_bool()
        .unwrap_or_else(|| panic!("`{key}` is not a bool: {v}"))
}

/// The Rust frame a fixture object names: `render`'s inverse (`unrender`).
fn unrender(v: &Value) -> MuxFrame {
    match s(v, "kind") {
        "hello" => MuxFrame::Hello {
            req: u32f(v, "req"),
            version: u32f(v, "version"),
        },
        "create" => MuxFrame::Create {
            req: u32f(v, "req"),
            name: text(v, "name"),
            cwd: text(v, "cwd"),
            cols: u16f(v, "cols"),
            rows: u16f(v, "rows"),
        },
        "attach" => MuxFrame::Attach {
            req: u32f(v, "req"),
            name: text(v, "name"),
            index: u8f(v, "index"),
            cols: u16f(v, "cols"),
            rows: u16f(v, "rows"),
            conn_id: text(v, "conn_id"),
            binding: boolf(v, "binding"),
        },
        "write" => MuxFrame::Write {
            name: text(v, "name"),
            data: hexb(v, "data"),
            conn_id: text(v, "conn_id"),
        },
        "resize" => MuxFrame::Resize {
            name: text(v, "name"),
            cols: u16f(v, "cols"),
            rows: u16f(v, "rows"),
            conn_id: text(v, "conn_id"),
        },
        "set_colors" => MuxFrame::SetColors {
            name: text(v, "name"),
            fg_r: u8f(v, "fg_r"),
            fg_g: u8f(v, "fg_g"),
            fg_b: u8f(v, "fg_b"),
            bg_r: u8f(v, "bg_r"),
            bg_g: u8f(v, "bg_g"),
            bg_b: u8f(v, "bg_b"),
        },
        "list_pids" => MuxFrame::ListPids {
            req: u32f(v, "req"),
        },
        "detach" => MuxFrame::Detach {
            name: text(v, "name"),
        },
        "detach_viewer" => MuxFrame::DetachViewer {
            name: text(v, "name"),
            conn_id: text(v, "conn_id"),
        },
        "kill" => MuxFrame::Kill {
            req: u32f(v, "req"),
            name: text(v, "name"),
        },
        "list" => MuxFrame::List {
            req: u32f(v, "req"),
        },
        "capture" => MuxFrame::Capture {
            req: u32f(v, "req"),
            name: text(v, "name"),
        },
        "has" => MuxFrame::Has {
            req: u32f(v, "req"),
            name: text(v, "name"),
        },
        "is_attached" => MuxFrame::IsAttached {
            req: u32f(v, "req"),
            name: text(v, "name"),
        },
        "drain_ring" => MuxFrame::DrainRing {
            req: u32f(v, "req"),
            name: text(v, "name"),
        },
        "shutdown" => MuxFrame::Shutdown {
            req: u32f(v, "req"),
        },
        "hello_ok" => MuxFrame::HelloOk {
            req: u32f(v, "req"),
            version: u32f(v, "version"),
            pid: u32f(v, "pid"),
            sessions: u32f(v, "sessions"),
            build_version: (!v["build_version"].is_null()).then(|| text(v, "build_version")),
        },
        "create_env" => MuxFrame::CreateEnv {
            req: u32f(v, "req"),
            name: text(v, "name"),
            cwd: text(v, "cwd"),
            cols: u16f(v, "cols"),
            rows: u16f(v, "rows"),
            env: v["env"]
                .as_array()
                .expect("`env` is an array")
                .iter()
                .map(|p| {
                    let pair = json!({"k": p[0], "v": p[1]});
                    (text(&pair, "k"), text(&pair, "v"))
                })
                .collect(),
        },
        "upgrade" => MuxFrame::Upgrade {
            req: u32f(v, "req"),
        },
        "upgrade_result" => MuxFrame::UpgradeResult {
            req: u32f(v, "req"),
            ok: boolf(v, "ok"),
            error: text(v, "error"),
        },
        "bool" => MuxFrame::Bool {
            req: u32f(v, "req"),
            ok: boolf(v, "ok"),
        },
        "bytes" => MuxFrame::Bytes {
            req: u32f(v, "req"),
            ok: boolf(v, "ok"),
            data: hexb(v, "data"),
        },
        "entries" => MuxFrame::Entries {
            req: u32f(v, "req"),
            entries: unrender_rows(&v["entries"]),
            ext: unrender_exts(&v["ext"]),
            stall: unrender_stalls(&v["stall"]),
        },
        "ok" => MuxFrame::Ok {
            req: u32f(v, "req"),
        },
        "data" => MuxFrame::Data {
            index: u8f(v, "index"),
            data: hexb(v, "data"),
        },
        "exit" => MuxFrame::Exit {
            name: text(v, "name"),
            index: u8f(v, "index"),
            code: v["code"]
                .as_i64()
                .map(|c| i32::try_from(c).expect("`code` is an i32")),
        },
        "size" => MuxFrame::Size {
            index: u8f(v, "index"),
            name: text(v, "name"),
            cols: u16f(v, "cols"),
            rows: u16f(v, "rows"),
            viewers: u32f(v, "viewers"),
        },
        "exec_start" => MuxFrame::ExecStart {
            req: u32f(v, "req"),
            id: text(v, "id"),
            mode: u8f(v, "mode"),
            flags: u8f(v, "flags"),
            cols: u16f(v, "cols"),
            rows: u16f(v, "rows"),
            timeout_ms: num(v, "timeout_ms"),
            kill_grace_ms: num(v, "kill_grace_ms"),
            drain_grace_ms: num(v, "drain_grace_ms"),
            program: text(v, "program"),
            args: texts(&v["args"]),
            cwd: text(v, "cwd"),
            env: v["env"]
                .as_array()
                .expect("`env` is an array")
                .iter()
                .map(|p| {
                    let kv = texts(p);
                    (kv[0].clone(), kv[1].clone())
                })
                .collect(),
        },
        "exec_page" => MuxFrame::ExecPage {
            req: u32f(v, "req"),
            id: text(v, "id"),
            off: num(v, "off"),
            max: u32f(v, "max"),
        },
        "exec_watch" => MuxFrame::ExecWatch {
            req: u32f(v, "req"),
            id: text(v, "id"),
        },
        "exec_unwatch" => MuxFrame::ExecUnwatch { id: text(v, "id") },
        "exec_cancel" => MuxFrame::ExecCancel {
            req: u32f(v, "req"),
            id: text(v, "id"),
        },
        "exec_list" => MuxFrame::ExecList {
            req: u32f(v, "req"),
        },
        "exec_text" => MuxFrame::ExecText {
            req: u32f(v, "req"),
            id: text(v, "id"),
            lines: u32f(v, "lines"),
            join: boolf(v, "join"),
        },
        "exec_started" => MuxFrame::ExecStarted {
            req: u32f(v, "req"),
            ok: boolf(v, "ok"),
            error: text(v, "error"),
        },
        "exec_page_data" => MuxFrame::ExecPageData {
            req: u32f(v, "req"),
            found: boolf(v, "found"),
            first: num(v, "first"),
            emitted: num(v, "emitted"),
            ended: boolf(v, "ended"),
            start: num(v, "start"),
            data: hexb(v, "data"),
        },
        "exec_watching" => MuxFrame::ExecWatching {
            req: u32f(v, "req"),
            ok: boolf(v, "ok"),
            from: num(v, "from"),
            redraw: hexb(v, "redraw"),
        },
        "exec_entries" => MuxFrame::ExecEntries {
            req: u32f(v, "req"),
            execs: v["execs"]
                .as_array()
                .expect("`execs` is an array")
                .iter()
                .map(unrender_exec_row)
                .collect(),
        },
        "pid_entries" => MuxFrame::PidEntries {
            req: u32f(v, "req"),
            session_pids: unrender_pid_pairs(&v["session_pids"]),
            exec_pids: unrender_pid_pairs(&v["exec_pids"]),
        },
        "exec_chunk" => MuxFrame::ExecChunk {
            id: text(v, "id"),
            off: num(v, "off"),
            data: hexb(v, "data"),
        },
        "exec_end" => MuxFrame::ExecEnd {
            id: text(v, "id"),
            outcome: u8f(v, "outcome"),
            code: u32f(v, "code"),
            total: num(v, "total"),
            complete: boolf(v, "complete"),
            error: text(v, "error"),
        },
        other => panic!("unknown frame kind `{other}`"),
    }
}

/// `decode`'s result in the fixture's rendering (`Verdict.ofDecode ∘ alphaRs`).
fn verdict(buf: &[u8]) -> Value {
    match decode(buf) {
        Ok(None) => json!({"verdict": "incomplete"}),
        Ok(Some((f, consumed))) => {
            json!({"verdict": "frame", "frame": render(&f), "consumed": consumed})
        }
        Err(MuxProtoError::Oversized(len)) => json!({"verdict": "oversized", "len": len}),
        Err(MuxProtoError::UnknownOp(op)) => json!({"verdict": "unknown_op", "op": op}),
        Err(MuxProtoError::Truncated(op)) => json!({"verdict": "truncated", "op": op}),
        Err(MuxProtoError::BadString(op)) => json!({"verdict": "bad_string", "op": op}),
    }
}

fn without(case: &Value, keys: &[&str]) -> Value {
    let mut m: Map<String, Value> = case.as_object().expect("case is an object").clone();
    for k in keys {
        m.remove(*k);
    }
    Value::Object(m)
}

fn encode_error(v: &Value) -> EncodeError {
    let (k, n) = v
        .as_object()
        .and_then(|m| m.iter().next())
        .unwrap_or_else(|| panic!("`refused` is not a one-key object: {v}"));
    let n = || usize::try_from(n.as_u64().expect("refusal length")).unwrap();
    match k.as_str() {
        "string_too_long" => EncodeError::StringTooLong(n()),
        "too_many_items" => EncodeError::TooManyItems(n()),
        "oversized" => EncodeError::Oversized(n()),
        "stall_without_ext" => EncodeError::StallWithoutExt,
        other => panic!("unknown refusal `{other}`"),
    }
}

#[test]
fn fixture_constants_are_the_rust_constants() {
    let fx = fixture();
    assert_eq!(
        usize::try_from(num(&fx, "max")).unwrap(),
        MAX_FRAME,
        "mux_proto.json was emitted for a different cap than clud_mux::proto::MAX_FRAME"
    );
    assert_eq!(u32f(&fx, "proto"), PROTO_VERSION, "PROTO_VERSION");
    assert_eq!(
        u32f(&fx, "minCompat"),
        MIN_COMPAT_VERSION,
        "MIN_COMPAT_VERSION"
    );
    assert_eq!(num(&fx, "stallUnknown"), STALL_UNKNOWN, "STALL_UNKNOWN");
}

#[test]
fn decode_matches_spec() {
    let fx = fixture();
    for case in cases(&fx, "decode") {
        let name = s(case, "name");
        let input = hexb(case, "input");
        assert_eq!(verdict(&input), without(case, &["name", "input"]), "{name}");
    }
}

/// Every op byte, and the known-ops column for this build's own version: an op
/// is known to a v6 daemon exactly when the decoder has a layout for it and a
/// client sends it.
#[test]
fn op_sweep_matches_spec() {
    let fx = fixture();
    let versions: Vec<u64> = fx["versions"]
        .as_array()
        .expect("versions")
        .iter()
        .map(|v| v.as_u64().expect("version"))
        .collect();
    let current = versions
        .iter()
        .position(|v| *v == u64::from(PROTO_VERSION))
        .expect("the table covers PROTO_VERSION");
    let sweep = cases(&fx, "opSweep");
    assert_eq!(sweep.len(), 256, "every op byte");
    for case in sweep {
        let byte = u8f(case, "byte");
        let input = [0, 0, 0, 5, byte, 0, 0, 0, 1];
        assert_eq!(
            verdict(&input),
            without(case, &["byte", "known"]),
            "op {byte:#04x}"
        );
        let known = case["known"][current].as_bool().expect("known");
        let decodes = !matches!(decode(&input), Err(MuxProtoError::UnknownOp(_)));
        assert_eq!(
            known,
            decodes && byte < 0x80,
            "op {byte:#04x}: knownOps({PROTO_VERSION}) against the decoder"
        );
    }
}

#[test]
fn encode_matches_spec() {
    let fx = fixture();
    for case in cases(&fx, "encode") {
        let name = s(case, "name");
        let frame = unrender(&case["frame"]);
        assert_eq!(render(&frame), case["frame"], "{name}: render ∘ unrender");
        let wire = frame
            .encode()
            .unwrap_or_else(|e| panic!("{name}: encode refused: {e}"));
        assert_eq!(hex::encode(&wire), s(case, "wire"), "{name}");
        // `encodeChecked_roundtrip`: what the encoder emits decodes back.
        assert_eq!(
            decode(&wire),
            Ok(Some((frame, wire.len()))),
            "{name}: round trip"
        );
    }
}

/// The length boundaries, built by shape (the fixture carries none of these
/// payloads). `assert!` on slices so a failure does not print megabytes.
#[test]
fn encode_long_matches_spec() {
    let fx = fixture();
    for case in cases(&fx, "encodeLong") {
        let name = s(case, "name");
        let n = usize::try_from(num(case, "n")).unwrap();
        let frame = match s(case, "shape") {
            "kill_name" => MuxFrame::Kill {
                req: 1,
                name: "a".repeat(n),
            },
            "write_data" => MuxFrame::Write {
                name: "x".into(),
                data: (0..=u8::MAX).cycle().take(n).collect(),
                conn_id: String::new(),
            },
            "env_pairs" => MuxFrame::CreateEnv {
                req: 1,
                name: "x".into(),
                cwd: "/".into(),
                cols: 0,
                rows: 0,
                env: vec![(String::new(), String::new()); n],
            },
            "entry_rows" => MuxFrame::Entries {
                req: 1,
                entries: vec![(String::new(), false, 0, String::new()); n],
                ext: None,
                stall: None,
            },
            "ext_rows" => MuxFrame::Entries {
                req: 1,
                entries: Vec::new(),
                ext: Some(vec![EntryExt::default(); n]),
                stall: None,
            },
            "stall_rows" => MuxFrame::Entries {
                req: 1,
                entries: Vec::new(),
                ext: Some(Vec::new()),
                stall: Some(vec![0; n]),
            },
            "pid_rows" => MuxFrame::PidEntries {
                req: 1,
                session_pids: vec![(String::new(), 0); n],
                exec_pids: Vec::new(),
            },
            other => panic!("{name}: unknown shape `{other}`"),
        };
        match (frame.encode(), case.get("refused")) {
            (Err(e), Some(want)) => assert_eq!(e, encode_error(want), "{name}"),
            (Ok(wire), None) => {
                assert_eq!(
                    wire.len(),
                    usize::try_from(num(case, "len")).unwrap(),
                    "{name}: length"
                );
                let head = hexb(case, "head");
                assert!(head.len() >= 11, "{name}: the fixture pins a real head");
                assert!(wire[..head.len()] == head[..], "{name}: head");
                match decode(&wire) {
                    Ok(Some((back, used))) => {
                        assert!(back == frame && used == wire.len(), "{name}: round trip")
                    }
                    other => panic!(
                        "{name}: round trip gave {:?}",
                        other.map(|o| o.map(|p| p.1))
                    ),
                }
            }
            (got, want) => panic!(
                "{name}: encode gave {:?}, the spec says {want:?}",
                got.map(|w| w.len())
            ),
        }
    }
}

#[test]
fn gates_match_spec() {
    let fx = fixture();
    for case in cases(&fx, "gates") {
        let v = u32f(case, "v");
        assert_eq!(
            is_compatible(v),
            boolf(case, "compatible"),
            "is_compatible({v})"
        );
        assert_eq!(
            supports_attributed_write(v),
            boolf(case, "attributed_write"),
            "supports_attributed_write({v})"
        );
        assert_eq!(
            supports_upgrade(v),
            boolf(case, "upgrade"),
            "supports_upgrade({v})"
        );
        assert_eq!(
            supports_create_env(v),
            boolf(case, "create_env"),
            "supports_create_env({v})"
        );
        assert_eq!(
            supports_list_ext(v),
            boolf(case, "list_ext"),
            "supports_list_ext({v})"
        );
        assert_eq!(supports_exec(v), boolf(case, "exec"), "supports_exec({v})");
        assert_eq!(
            supports_list_stall(v),
            boolf(case, "list_stall"),
            "supports_list_stall({v})"
        );
        assert_eq!(
            supports_viewer_colors(v),
            boolf(case, "viewer_colors"),
            "supports_viewer_colors({v})"
        );
        assert_eq!(
            supports_task_pids(v),
            boolf(case, "task_pids"),
            "supports_task_pids({v})"
        );
    }
}

/// Frames the checked encoder refuses whatever their size: a v9 stall block
/// with no v7 block before it, which the peer would read as that block.
#[test]
fn encode_refused_matches_spec() {
    let fx = fixture();
    for case in cases(&fx, "encodeRefused") {
        let name = s(case, "name");
        let frame = unrender(&case["frame"]);
        assert_eq!(render(&frame), case["frame"], "{name}: render ∘ unrender");
        assert_eq!(
            frame.encode(),
            Err(encode_error(&case["refused"])),
            "{name}"
        );
    }
}

/// `pairExt`: a LIST row with its v7 extension — by position when the block
/// matches the rows, none for every row when there is no block (a daemon
/// before v7) or one of another length.
#[test]
fn pair_ext_matches_spec() {
    let fx = fixture();
    for case in cases(&fx, "pairExt") {
        let name = s(case, "name");
        let got = pair_ext(unrender_rows(&case["entries"]), unrender_exts(&case["ext"]));
        let rendered: Vec<Value> = got
            .iter()
            .map(|(e, x)| json!({"entry": render_row(e), "ext": x.as_ref().map(render_ext)}))
            .collect();
        assert_eq!(Value::Array(rendered), case["listing"], "{name}");
    }
}

/// `pairStall`: a LIST row's v9 stall — by position when the block matches the
/// rows, none for every row when there is no block (a daemon before v9) or one
/// of another length.
#[test]
fn pair_stall_matches_spec() {
    let fx = fixture();
    for case in cases(&fx, "pairStall") {
        let name = s(case, "name");
        let got = pair_stall(
            &unrender_rows(&case["entries"]),
            unrender_stalls(&case["stall"]),
        );
        assert_eq!(json!(got), case["stalls"], "{name}");
    }
}

/// `negotiated`: the version a client drives a daemon at is the daemon's own,
/// clamped to this build's. Bound to the real adopter, `hello_accepting_newer`,
/// against a daemon that answers HELLO with each tabled version: one below the
/// floor is refused, and every other is stored clamped — so `frame_for` never
/// sees a version above this build's.
#[tokio::test(flavor = "multi_thread")]
async fn negotiated_version_is_the_clients_clamp() {
    let fx = fixture();
    for case in cases(&fx, "gates") {
        let v = u32f(case, "v");
        let (client_end, daemon_end) = tokio::io::duplex(16 * 1024);
        tokio::spawn(async move {
            let (mut rd, mut wr) = tokio::io::split(daemon_end);
            let mut buf = Vec::new();
            let mut chunk = [0u8; 1024];
            loop {
                let n = match rd.read(&mut chunk).await {
                    Ok(0) | Err(_) => return,
                    Ok(n) => n,
                };
                buf.extend_from_slice(&chunk[..n]);
                while let Ok(Some((frame, used))) = decode(&buf) {
                    buf.drain(..used);
                    if let MuxFrame::Hello { req, .. } = frame {
                        let reply = MuxFrame::HelloOk {
                            req,
                            version: v,
                            pid: 1,
                            sessions: 0,
                            build_version: Some("0.0.0-spec".into()),
                        };
                        if wr.write_all(&reply.encode().unwrap()).await.is_err() {
                            return;
                        }
                    }
                }
            }
        });
        let client = DaemonMuxClient::connect_stream(
            client_end,
            std::sync::Arc::new(|_, _| {}),
            std::sync::Arc::new(|_, _, _| {}),
            std::sync::Arc::new(|_, _, _, _, _| {}),
        );
        let adopted = client.hello_accepting_newer().await;
        if v < MIN_COMPAT_VERSION {
            assert!(
                matches!(adopted, Err(DaemonError::VersionSkew { .. })),
                "v{v}: below the floor is refused, got {adopted:?}"
            );
        } else {
            adopted.unwrap_or_else(|e| panic!("v{v}: {e}"));
            assert_eq!(
                client.daemon_version(),
                u32f(case, "negotiated"),
                "v{v}: the stored version is negotiated({v})"
            );
        }
    }
}

/// `frame_for` at every tabled version, and version-safe send on the Rust side:
/// every op it puts on the wire at a version in the window is known to a daemon
/// of that version (the spec's `knownOps`, from `opSweep`).
#[test]
fn frame_for_matches_spec() {
    let fx = fixture();
    let versions: Vec<u64> = fx["versions"]
        .as_array()
        .expect("versions")
        .iter()
        .map(|v| v.as_u64().expect("version"))
        .collect();
    let sweep = cases(&fx, "opSweep");
    for case in cases(&fx, "frameFor") {
        let name = s(case, "name");
        for out in case["out"].as_array().expect("out") {
            let v = u32f(out, "v");
            let got = frame_for(unrender(&case["frame"]), v);
            assert_eq!(
                got.as_ref().map(render).unwrap_or(Value::Null),
                out["frame"],
                "{name} at v{v}"
            );
            let Some(frame) = got else { continue };
            let wire = frame.encode().expect("a gated frame encodes");
            assert_eq!(u64::from(wire[4]), num(out, "op"), "{name} at v{v}: op");
            if let Some(i) = versions.iter().position(|x| *x == u64::from(v)) {
                assert_eq!(
                    sweep[usize::from(wire[4])]["known"][i].as_bool(),
                    Some(true),
                    "{name}: op {:#04x} sent to a v{v} daemon that does not know it",
                    wire[4]
                );
            }
        }
    }
}

#[test]
fn req_of_matches_spec() {
    let fx = fixture();
    for case in cases(&fx, "reqOf") {
        let name = s(case, "name");
        let frame = unrender(&case["frame"]);
        assert_eq!(
            req_of(&frame).map(Value::from).unwrap_or(Value::Null),
            case["req"],
            "{name}"
        );
    }
}

/// `validUtf8` is Rust's own rule.
#[test]
fn utf8_matches_std() {
    let fx = fixture();
    for case in cases(&fx, "utf8") {
        let bytes = hexb(case, "bytes");
        assert_eq!(
            String::from_utf8(bytes.clone()).is_ok(),
            boolf(case, "valid"),
            "{}",
            hex::encode(&bytes)
        );
    }
}

/// A test client on a live daemon: frames out, the next non-event frame in.
struct Wire {
    stream: tokio::io::DuplexStream,
    buf: Vec<u8>,
}

impl Wire {
    async fn send(&mut self, wire: &[u8]) {
        self.stream.write_all(wire).await.expect("write to daemon");
    }

    /// The next frame that is not a DATA/EXIT/SIZE event: a shell a CREATE
    /// spawned broadcasts its output to every client.
    async fn reply(&mut self) -> (u8, MuxFrame) {
        loop {
            if let Some((frame, used)) = decode(&self.buf).expect("the daemon's stream decodes") {
                let op = self.buf[4];
                self.buf.drain(..used);
                // Events: a shell's output, and an exec's (this connection
                // started it, so it is subscribed).
                if (0xe0..=0xe4).contains(&op) {
                    continue;
                }
                return (op, frame);
            }
            let mut chunk = [0u8; 16 * 1024];
            let n = tokio::time::timeout(
                std::time::Duration::from_secs(10),
                self.stream.read(&mut chunk),
            )
            .await
            .expect("the daemon answers")
            .expect("read from daemon");
            assert!(n > 0, "the daemon closed the stream while a reply was due");
            self.buf.extend_from_slice(&chunk[..n]);
        }
    }
}

/// `dispatch_reply_op` and `routing_end_to_end` against a live `MuxDaemon`:
/// every request is answered by the reply op the contract table promises,
/// carrying its `req` (routed by `req_of`), and a one-way request by nothing.
#[tokio::test(flavor = "multi_thread")]
async fn daemon_replies_match_spec() {
    // The fixture's CREATE / CREATE_ENV frames start real shells: the
    // in-process daemon's `$CLUDCODE_SHELL`, else the developer's `$SHELL`
    // with their startup files, and the frames' bytes carry no env of ours.
    // Pin a plain /bin/sh with a private history (and ZDOTDIR) instead.
    #[cfg(unix)]
    {
        let private =
            std::env::temp_dir().join(format!("cludtest-spec-mux-{}", std::process::id()));
        let _ = std::fs::create_dir_all(&private);
        std::env::set_var("CLUDCODE_SHELL", "/bin/sh");
        std::env::set_var("HISTFILE", private.join("history"));
        std::env::set_var("ZDOTDIR", &private);
    }
    let fx = fixture();
    let (client_end, daemon_end) = tokio::io::duplex(256 * 1024);
    let daemon = MuxDaemon::new();
    let d = daemon.clone();
    tokio::spawn(async move { d.serve_stream(daemon_end).await });
    let mut wire = Wire {
        stream: client_end,
        buf: Vec::new(),
    };
    let replies = cases(&fx, "replies");
    let (last, rest): (Vec<&Value>, Vec<&Value>) = replies
        .iter()
        .partition(|c| s(&c["frame"], "kind") == "shutdown");
    let mut created: Vec<String> = Vec::new();
    for case in rest.into_iter().chain(last) {
        let name = s(case, "name");
        let frame = unrender(&case["frame"]);
        if s(&case["frame"], "kind") == "shutdown" {
            // Every shell a CREATE started goes before SHUTDOWN closes the link.
            for (i, session) in created.iter().enumerate() {
                let kill = MuxFrame::Kill {
                    req: 60_000 + u32::try_from(i).unwrap(),
                    name: session.clone(),
                };
                wire.send(&kill.encode().unwrap()).await;
                assert_eq!(wire.reply().await.0, 0x85, "cleanup kill of {session}");
            }
        }
        if let MuxFrame::Create { name: n, .. } | MuxFrame::CreateEnv { name: n, .. } = &frame {
            created.push(n.clone());
        }
        wire.send(&hexb(case, "wire")).await;
        match case["reply_op"].as_u64() {
            Some(op) => {
                let (got, reply) = wire.reply().await;
                assert_eq!(u64::from(got), op, "{name}: reply op");
                assert_eq!(
                    req_of(&reply),
                    Some(u32f(&case["frame"], "req")),
                    "{name}: reply req"
                );
            }
            None => {
                // One-way: the next reply must be the probe's, not this frame's.
                let probe = MuxFrame::Has {
                    req: 59_999,
                    name: "cc-spec-probe".into(),
                };
                wire.send(&probe.encode().unwrap()).await;
                let (got, reply) = wire.reply().await;
                assert!(
                    got == 0x82 && req_of(&reply) == Some(59_999),
                    "{name}: a one-way request was answered: {reply:?}"
                );
            }
        }
    }
}
