#!/bin/bash
# lean-svm's example programs against their Lean source, as scripts/refine.sh does for the AMM:
#   scripts/refine-ex.sh CASES IMAGE     (CASES: NAME-NNNNN[...].fix, as svm-runner writes them with
#                                         scripts/svm-runner-capture.patch applied and CAPTURE_DIR set)
# Each case runs as build/lsvm/build/NAME.so in leanClient's execution model and as the example's Lean
# entrypoint (lake exe refine-ex): same exit and the same bytes taken back, or a difference. RUNNER=spec-image
# runs the program's instructions in the reference semantics (Spec/Sbpf.lean) in place of the source.
cases=$1; image=$2; here=$(cd "$(dirname "$0")/.." && pwd); work=$(mktemp -d)
one() {
  f=$1; n=$(basename "$f" .fix); prog=$(echo "$n" | sed -E 's/-[0-9]{5}.*//')
  c=$("$image" "$here/build/lsvm/build/$prog.so" "$f" "$work/$n.in" "$work/$n.out")
  arg=$([ "$RUNNER" = spec-image ] && echo "$here/build/lsvm/build/$prog.so" || echo "$prog")
  s=$("$here/.lake/build/bin/${RUNNER:-refine-ex}" "$work/$n.in" "$work/$n.src" "$work/$n.out" "$arg")
  status=$(echo "$c" | awk '{print $2}'); r0=$(echo "$c" | awk '{print $4}'); code=$(echo "$s" | awk '{print $2}')
  want=$([ "$status" = 0 ] && echo 0 || ([ "$status" = 9 ] && echo "$r0" || echo "status$status"))
  if [ "$want" != "$code" ] && [ "$want" != 0 ] && [ "$code" != 0 ]; then echo "refuse $n $want $code"
  elif [ "$want" != "$code" ]; then echo "DIFFER $n: compiled $c, source $s"
  elif ! cmp -s "$work/$n.out" "$work/$n.src"; then echo "DIFFER $n: memory, first at $(cmp "$work/$n.out" "$work/$n.src" | awk '{print $5}')"
  else echo "agree $n $code"; fi
  rm -f "$work/$n".*
}
export -f one; export image here work RUNNER
ls "$cases"/*.fix | xargs -P "${JOBS:-4}" -I{} bash -c 'one {}' | sort > "$work/results"
grep -v '^agree' "$work/results" | head -40
echo "$(grep -c '^agree' "$work/results") agree, $(grep -c '^refuse' "$work/results") both refuse (different codes), $(grep -c DIFFER "$work/results") differ, of $(wc -l < "$work/results") cases"
[ -n "$RESULTS" ] && cp "$work/results" "$RESULTS"; rm -rf "$work"
