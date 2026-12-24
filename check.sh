#!/usr/bin/env bash
# Checks every proof in this repository. ./check.sh [spec|connector]; no argument runs both.
set -euo pipefail
cd "$(dirname "$0")"
command -v lake >/dev/null || { echo "Install elan first: https://github.com/leanprover/elan" >&2; exit 2; }

no_escape_hatches() { # not even in a comment
  if grep -rnE --include='*.lean' "$2" $1 --exclude-dir=.lake; then echo "FAIL: a way around the proofs, above" >&2; exit 1; fi
}
same_as_committed() {
  if ! diff -r "$1" "$2"; then echo "FAIL: regenerated test cases differ in $2" >&2; exit 1; fi
}

spec() {
  no_escape_hatches spec '\b(sorry|admit|native_decide|bv_decide|implemented_by|extern|unsafe|skipKernelTC|ofReduceBool|ofReduceNat|axiom)\b'
  # Nothing may redefine what a statement's symbols mean, or run code while the proofs build.
  no_escape_hatches 'spec/CluSpec spec/KernelVectors' '^\s*((local|scoped|private)\s+)*((infix[lr]?|postfix|notation|syntax|declare_syntax_cat|binder_predicate|macro|macro_rules|elab|elab_rules|run_cmd|run_elab|run_meta|initialize|builtin_initialize)\b|prefix\s*(:|$|--|/-))'
  cd spec
  lake build
  local audit; audit=$(mktemp)
  if ! lake exe clu-audit > "$audit"; then grep -A20 FAIL "$audit" >&2; echo "FAIL: the audit, above" >&2; exit 1; fi
  tail -1 "$audit"
  lake env leanchecker CluSpec KernelVectors
  lake exe clu-vectors --check
}

connector() {
  no_escape_hatches formal/remote-mcp '\b(sorry|admit|native_decide)\b|^\s*(private\s+)?axiom\s'
  cd formal/remote-mcp
  lake build
  local axioms before count
  axioms=$(lake env lean RemoteMcp/Audit.lean)
  if printf '%s' "$axioms" | tr '\n' ' ' | grep -oE 'depends on axioms: \[[^]]*\]' | sed 's/.*\[//; s/\]//' | tr ',' '\n' | tr -d ' ' | grep -vxE 'propext|Classical\.choice|Quot\.sound'; then
    echo "FAIL: a theorem rests on the axiom above" >&2; exit 1
  fi
  count=$(printf '%s\n' "$axioms" | grep -cE 'depends on axioms|does not depend on any axioms')
  if [ "$count" -lt 132 ]; then echo "FAIL: $count theorems audited, 132 expected" >&2; exit 1; fi
  echo "connector: $count theorems rest only on Lean's own axioms"
  before=$(mktemp -d); cp vectors/*.json "$before/"
  lake exe gen-vectors
  same_as_committed "$before" vectors
  printf '%s\n' "$axioms" > "$before/axioms.txt"
  python3 scripts/readme-counts.py "$before/axioms.txt"
}

case "${1:-both}" in
  spec) spec ;;
  connector) connector ;;
  both) (spec); (connector) ;;
  *) echo "usage: ./check.sh [spec|connector]" >&2; exit 2 ;;
esac
echo "OK: ${1:-both}"
