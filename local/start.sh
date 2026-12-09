#!/usr/bin/env bash
# Starts a local validator with the launchpad program and sets the protocol up on it (local/bootstrap.mjs):
# a LEAN stand-in, Config, the LEAN/SOL pool, test wallets. Everything it makes (ledger, keys, config) is in
# local/.state/, which git ignores. The ledger is capped at Solana's minimum (50M shreds): run the validator only
# while you need it, and stop it after. `bash local/stop.sh` stops it; RESET=0 keeps the old ledger.
set -euo pipefail
cd "$(dirname "$0")/.."
STATE=local/.state
mkdir -p "$STATE"
chmod 700 "$STATE"

if [ ! -f program/build/launchpad.so ]; then
  echo "building the program (make -C program build/launchpad.so)"
  make -C program build/launchpad.so
fi

if [ -f "$STATE/validator.pid" ] && kill -0 "$(cat "$STATE/validator.pid")" 2>/dev/null; then
  echo "a validator is already running (pid $(cat "$STATE/validator.pid")); bash local/stop.sh first"
  exit 1
fi

# the program's address and its upgrade authority (the local admin), made once
node -e 'import("./local/lib.mjs").then(m => { m.keyOf("program"); m.keyOf("admin"); })'
PROGRAM=$(solana-keygen pubkey "$STATE/keys/program.json")
ADMIN=$(solana-keygen pubkey "$STATE/keys/admin.json")

RESET_FLAG=--reset
[ "${RESET:-1}" = "0" ] && RESET_FLAG=
echo "starting solana-test-validator: program $PROGRAM, upgrade authority $ADMIN"
nohup solana-test-validator $RESET_FLAG --quiet --ledger "$STATE/ledger" \
  --upgradeable-program "$PROGRAM" program/build/launchpad.so "$ADMIN" \
  --limit-ledger-size 50000000 --slots-per-epoch 432000 > "$STATE/validator.log" 2>&1 &
echo $! > "$STATE/validator.pid"

for i in $(seq 1 60); do
  if solana -u http://127.0.0.1:8899 cluster-version >/dev/null 2>&1; then break; fi
  sleep 1
done
solana -u http://127.0.0.1:8899 cluster-version >/dev/null || { echo "the validator didn't start: see $STATE/validator.log"; exit 1; }

node local/bootstrap.mjs
