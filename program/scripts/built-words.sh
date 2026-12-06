#!/bin/sh
# Are the instruction words the bytecode proof is about (AmmSpec/Built/lean_amm.lean) build/launchpad.so's? The kit's
# spec-gen decodes the build again, and its code, constants and entry are compared with the committed module's.
# A script's check, not the kernel's.
set -eu
KIT=${KIT:-.lake/packages/lean-solana-kit}
words() { sed -n '/code := #\[/,/entry :=/p' "$1" | grep -o '0x[0-9a-f]\{16\}\|ro := .*\|entry := .*'; }
node "$KIT/scripts/spec-gen.mjs" build/launchpad.so lean_amm > build/launchpad.words.lean
if [ "$(words build/launchpad.words.lean)" = "$(words AmmSpec/Built/lean_amm.lean)" ]; then
  echo "AmmSpec/Built/lean_amm.lean holds build/launchpad.so's $(words AmmSpec/Built/lean_amm.lean | grep -c 0x) instruction words, constants and entry"
else
  echo "AmmSpec/Built/lean_amm.lean does not hold build/launchpad.so's words" >&2; exit 1
fi
