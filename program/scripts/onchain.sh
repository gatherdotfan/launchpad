#!/bin/sh
# Does the program at this address run the code the proofs are about? Compares what runs on chain with
# build/launchpad.so, which `make` builds from this commit after `lake build` has checked the theorems in
# LeanAmm/ (the arithmetic); the bytecode proof is checked separately (`lake build AmmProofs.Deployed`).
# Expected on chain: the build's bytes, then only zeros (a program's account can be larger than its code).
#   scripts/onchain.sh <PROGRAM> [URL]      (SOLANA=path/to/solana if it is not on PATH)
set -eu
P=${1:?usage: scripts/onchain.sh <PROGRAM> [URL]}
URL=${2:-mainnet-beta}
D=$(mktemp)
trap 'rm -f "$D"' EXIT
"${SOLANA:-solana}" program dump "$P" "$D" --url "$URL" >/dev/null
n=$(wc -c < build/launchpad.so)
built=$(sha256sum < build/launchpad.so | cut -c1-64)
chain=$(head -c "$n" "$D" | sha256sum | cut -c1-64)
rest=$(tail -c +"$((n + 1))" "$D" | tr -d '\000' | wc -c)
echo "built from this commit: $built"
echo "running on chain:       $chain"
if [ "$built" = "$chain" ] && [ "$rest" -eq 0 ]; then
  echo "the same program: the theorems in LeanAmm/Verify.lean and LeanAmm/Math.lean are about the code at $P"
else
  echo "a different program from this commit's build"
  exit 1
fi
