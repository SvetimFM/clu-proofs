#!/usr/bin/env python3
"""Hold README.md to the audit and the vectors.

    lake env lean RemoteMcp/Audit.lean > axioms.txt
    python3 scripts/readme-counts.py axioms.txt    # check; exit 1 on any difference
    python3 scripts/readme-counts.py --write       # rewrite the counts block

Checks, all of them every time:
  * the counts block between the two markers in README.md is what the audit list
    and vectors/*.json say today;
  * every theorem named like a headline (V1_..., KA2_..., T17_...) in the proofs
    is in RemoteMcp/Audit.lean;
  * README.md names every audited theorem, and names no theorem that is not audited;
  * with an audit output file: the audit really reported one line per audited
    theorem, each resting only on Lean's own three axioms.
Standard library only.
"""
import json
import pathlib
import re
import sys

ROOT = pathlib.Path(__file__).resolve().parent.parent
BEGIN = "<!-- counts: written by scripts/readme-counts.py -->"
END = "<!-- /counts -->"
HEADLINE = r"[A-Z]{1,3}\d+[a-z]?_[A-Za-z0-9_]+'?"
CORE = {"propext", "Classical.choice", "Quot.sound"}


def audited():
    text = (ROOT / "RemoteMcp/Audit.lean").read_text()
    names = [n.rsplit(".", 1)[-1] for n in re.findall(r"^#print axioms (\S+)", text, re.M)]
    dup = {n for n in names if names.count(n) > 1}
    if dup:
        sys.exit(f"RemoteMcp/Audit.lean lists twice: {sorted(dup)}")
    return names


def vectors(name):
    return json.loads((ROOT / "vectors" / name).read_text())


def steps(traces):
    return sum(len(t["steps"]) for t in traces)


def counts_block():
    tr = vectors("device_as_traces.json")["traces"]
    con = [c["trace"] for c in vectors("device_consent_vectors.json")["cases"]]
    sc = [c["trace"] for c in vectors("device_scope_vectors.json")["cases"]]
    enum = sum(t["name"].startswith("enum ") for t in tr)
    edited = sum(t["name"].startswith("V6 ") and any(
        s["request"]["kind"] == "set_permissions" for s in t["steps"]) for t in tr)
    ag = vectors("agent_vectors.json")
    ed_calls = sum(c["edited"] for c in ag["calls"])
    rest = {f: vectors(f) for f in ("consent_vectors.json", "assistant_vectors.json")}

    def sizes(v):
        return ", ".join(f"{k} {len(v[k])}" for k in v if isinstance(v[k], list))

    rows = [
        f"**{len(audited())} theorems** are audited.",
        "",
        "| Vector file | What is in it |",
        "|---|---|",
        f"| `device_as_traces.json` | {len(tr)} traces, {steps(tr)} steps: {len(tr) - enum} written scenarios "
        f"({edited} of them edit a grant's permissions) and {enum} traces that try every 3-step sequence "
        "over 8 operations |",
        f"| `device_consent_vectors.json` | {len(con)} cases, {steps(con)} steps: who may answer a consent prompt, and when |",
        f"| `device_scope_vectors.json` | {len(sc)} cases, {steps(sc)} steps: each `scope` through the whole sign-in, then every tool call |",
        f"| `agent_vectors.json` | {sizes(ag)} ({ed_calls} of the calls on an edited grant) |",
        *(f"| `{f}` | {sizes(v)} |" for f, v in rest.items()),
    ]
    return "\n".join(rows)


def main(argv):
    readme = ROOT / "README.md"
    text = readme.read_text()
    if text.count(BEGIN) != 1 or text.count(END) != 1:
        sys.exit(f"README.md needs exactly one {BEGIN} … {END}")
    head, rest = text.split(BEGIN)
    block, tail = rest.split(END)
    want = f"\n{counts_block()}\n"
    if argv == ["--write"]:
        readme.write_text(head + BEGIN + want + END + tail)
        print("README.md counts written")
        return
    problems = []
    if block != want:
        problems.append("the counts block is out of date: run scripts/readme-counts.py --write\n"
                        f"--- README.md{block}--- now{want}")
    names = audited()
    proofs = "\n".join(p.read_text() for p in sorted((ROOT / "RemoteMcp").rglob("*.lean")))
    for n in sorted(set(re.findall(rf"^theorem ({HEADLINE})", proofs, re.M)) - set(names)):
        problems.append(f"{n} is proved but not in RemoteMcp/Audit.lean")
    said = set(re.findall(r"`([A-Za-z0-9_]+'?)`", text))
    for n in names:
        if n not in said:
            problems.append(f"README.md does not name the audited theorem {n}")
    for n in sorted(said - set(names)):
        if re.fullmatch(HEADLINE, n):
            problems.append(f"README.md names {n}, which is not an audited theorem")
    for path in argv:
        out = pathlib.Path(path).read_text()
        got = {n.rsplit(".", 1)[-1]: ax for n, ax in re.findall(
            r"'([^\s]+)' (does not depend on any axioms|depends on axioms: \[[^\]]*\])", out)}
        for n in sorted(set(names) ^ set(got)):
            problems.append(f"the audit output and RemoteMcp/Audit.lean disagree about {n}")
        for n, ax in got.items():
            used = set(re.findall(r"[\w.]+", ax.partition("[")[2]))
            if used - CORE:
                problems.append(f"{n} rests on {sorted(used - CORE)}")
    if problems:
        sys.exit("\n".join(problems))
    print(f"README.md agrees with the audit ({len(names)} theorems) and the vectors")


main(sys.argv[1:])
