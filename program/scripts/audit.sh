#!/usr/bin/env bash
# Mechanical checks behind PROOFS.md's claims. Exits non-zero on any failure.
#  1. The proofs build (the kernel checks every theorem), and every instruction runs successfully under the
#     witness handler on the inputs in witness/ (LaunchpadProofs/WitnessRuns.lean, re-run here).
#  2. No escape hatch in the launchpad's proof sources, nor in the program source the proofs unfold and lean-svm
#     compiles (Launchpad/Program.lean and the LeanAmm helpers it reuses): sorry, admit, axiom, native_decide,
#     implemented_by, extern, unsafe, partial def, opaque. Comments are stripped first, so a word in prose
#     does not count, and nothing in code is missed.
#  3. Every theorem in the LaunchpadProofs and Launchpad namespaces, found by walking the environment
#     (scripts/AxiomsAll.lean), rests on propext, Classical.choice and Quot.sound only.
#  4. The same of the main theorems scripts/Axioms.lean prints for a reader. (lean-amm's own
#     LeanAmm.Verify entries are listed there for comparison and are known to also rest on bv_decide's
#     native certificates; they are not used by LaunchpadProofs.)
set -euo pipefail
cd "$(dirname "$0")/.."
LAKE=${LAKE:-lake}

echo "== build"
$LAKE build LaunchpadProofs

echo "== the witness handler's runs (re-run: the build caches them)"
$LAKE env lean LaunchpadProofs/WitnessRuns.lean

echo "== escape hatches"
python3 - LaunchpadProofs Launchpad/Verify.lean Launchpad/Program.lean LeanAmm/Program.lean LeanAmm/Math.lean <<'PY'
import os, re, sys
files = []
for a in sys.argv[1:]:
    if os.path.isdir(a):
        files += [os.path.join(r, f) for r, _, fs in os.walk(a) for f in fs if f.endswith(".lean")]
    else:
        files.append(a)
def strip(src):
    out, i, depth, n = [], 0, 0, len(src)
    while i < n:
        if src.startswith("/-", i):
            depth += 1; i += 2; continue
        if depth and src.startswith("-/", i):
            depth -= 1; i += 2; continue
        if depth:
            out.append("\n" if src[i] == "\n" else " "); i += 1; continue
        if src.startswith("--", i):
            while i < n and src[i] != "\n": i += 1
            continue
        if src[i] == '"':
            j = i + 1
            while j < n and src[j] != '"':
                j += 2 if src[j] == "\\" else 1
            out.append(" " * (j + 1 - i)); i = j + 1; continue
        out.append(src[i]); i += 1
    return "".join(out)
bad = re.compile(r"\b(sorry|admit|axiom|native_decide|implemented_by|extern|unsafe|opaque)\b|^\s*partial\s+def\b", re.M)
found = 0
for f in sorted(files):
    code = strip(open(f).read())
    for k, line in enumerate(code.split("\n"), 1):
        if bad.search(line):
            print(f"{f}:{k}: {line.strip()}"); found += 1
if found:
    print("FAIL: escape hatch found above"); sys.exit(1)
print(f"none, in {len(files)} files")
PY

echo "== axioms, every theorem"
$LAKE env lean scripts/AxiomsAll.lean

echo "== axioms, the main theorems"
OUT=$($LAKE env lean scripts/Axioms.lean 2>&1)
python3 - "$OUT" <<'EOF'
import re, sys
out = sys.argv[1]
ok = {"propext", "Classical.choice", "Quot.sound"}
bad = []
n = 0
for m in re.finditer(r"'([^']+)' (depends on axioms: \[([^\]]*)\]|does not depend on any axioms)", out, re.S):
    name = m.group(1)
    if not (name.startswith("LaunchpadProofs.") or name.startswith("Launchpad.")):
        continue
    n += 1
    axs = {a.strip() for a in (m.group(3) or "").split(",") if a.strip()}
    if axs - ok:
        bad.append((name, sorted(axs - ok)))
if n == 0:
    print("FAIL: no launchpad theorems found in the axiom report"); sys.exit(1)
for name, extra in bad:
    print(f"FAIL: {name} also rests on {extra}")
if bad: sys.exit(1)
print(f"{n} launchpad theorems: standard axioms only")
EOF
echo "== audit passed"
