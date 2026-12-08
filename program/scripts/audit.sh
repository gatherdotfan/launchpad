#!/usr/bin/env bash
# Mechanical checks behind PROOFS.md's claims. Exits non-zero on any failure.
#  1. The proofs build (the kernel checks every theorem).
#  2. No escape hatch in the launchpad's proof sources: sorry, admit, axiom, native_decide,
#     implemented_by, extern, unsafe, partial def, opaque.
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

echo "== escape hatches"
SRC="LaunchpadProofs Launchpad/Verify.lean"
if grep -rnwE 'sorry|admit|axiom|native_decide|implemented_by|extern|unsafe|opaque' $SRC \
    | grep -vE '^\S+:[0-9]+:\s*(--|/-|\*)' | grep -v 'axioms only' ; then
  echo "FAIL: escape hatch found above"; exit 1
fi
if grep -rnE '^\s*partial\s+def' $SRC; then echo "FAIL: partial def"; exit 1; fi
echo "none"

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
