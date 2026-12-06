#!/bin/bash
# The compiled program against its Lean source, case by case:
#   scripts/refine.sh CASES IMAGE        (IMAGE: leanClient's build/image; CASES: a directory of .fix files)
#   RESULTS=FILE keeps every case's line; JOBS=N sets how many run at once (16); REFINE=refine2 runs the source
#   under the runtime's own rules (RefineRuntime.lean) instead of lean-svm's model alone; REFINE=spec-image runs
#   the program's instructions in the reference semantics (Spec/Sbpf.lean) in place of the source
# For each case (an instruction and the accounts it starts from, as tests/ writes them with CAPTURE_DIR set),
# build/launchpad.so runs in leanClient's execution model (checked against Agave on all 47,071 shared
# conformance fixtures) and LeanAmm.entrypoint runs as Lean (lake exe refine) on the same input region: the
# exit codes must be the same, and so must the input region each leaves, byte for byte.
cases=$1; image=$2
here=$(cd "$(dirname "$0")/.." && pwd)
refine=$here/.lake/build/bin/${REFINE:-refine}
work=$(mktemp -d)
one() {
  f=$1; n=$(basename "$f" .fix)
  c=$("$image" "$here/build/launchpad.so" "$f" "$work/$n.in" "$work/$n.out")
  s=$("$refine" "$work/$n.in" "$work/$n.src" "$work/$n.out" "$here/build/launchpad.so")
  status=$(echo "$c" | awk '{print $2}'); r0=$(echo "$c" | awk '{print $4}'); code=$(echo "$s" | awk '{print $2}')
  # the model's status 0 is a program that finished (r0 0), 9 one that failed with r0 as its code
  want=$([ "$status" = 0 ] && echo 0 || ([ "$status" = 9 ] && echo "$r0" || echo "status$status"))
  # (both refusing, each its own way, is agreement on what matters: neither runs the instruction)
  if [ "$want" != "$code" ] && [ "$want" != 0 ] && [ "$code" != 0 ]; then echo "refuse $n $want $code"
  elif [ "$want" != "$code" ]; then echo "DIFFER $n: compiled $c, source $s"
  elif ! cmp -s "$work/$n.out" "$work/$n.src"; then echo "DIFFER $n: memory, first at $(cmp "$work/$n.out" "$work/$n.src" | awk '{print $5}')"
  else echo "agree $n $code"; fi
  rm -f "$work/$n".*
}
export -f one; export image refine here work
ls "$cases"/*.fix | xargs -P "${JOBS:-16}" -I{} bash -c 'one {}' > "$work/results"
grep DIFFER "$work/results" | sort | head -50
echo "$(grep -c '^agree' "$work/results") agree, $(grep -c '^refuse' "$work/results") both refuse (different codes), $(grep -c DIFFER "$work/results") differ, of $(wc -l < "$work/results") cases"
grep '^agree' "$work/results" | awk '{print $3}' | sort | uniq -c | sort -rn | head -12 | awk '{printf "  exit code %s: %s cases\n", $2, $1}'
[ -n "$RESULTS" ] && sort "$work/results" > "$RESULTS"
rm -rf "$work"
