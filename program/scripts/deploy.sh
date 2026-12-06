#!/bin/sh
# Deploys build/launchpad.so and points the market page at it. Run it yourself: it spends SOL from your
# wallet (about 0.14 SOL of rent for the program, plus fees; the upload buffer's rent comes back).
#
#   WALLET=~/.config/solana/id.json URL=mainnet-beta scripts/deploy.sh
#
# Needs the Solana CLI 4.x (`solana --version`): older ones do not know sBPF v3. The program's address
# is keys/program.json, made on the first run; keep that file (it is not committed). Your wallet is the
# upgrade authority. To make the program immutable for good, once you trust it:
#   solana program set-upgrade-authority <PROGRAM> --final --keypair $WALLET --url $URL
set -eu
cd "$(dirname "$0")/.."
URL=${URL:-mainnet-beta}
WALLET=${WALLET:-$HOME/.config/solana/id.json}
SOLANA=${SOLANA:-solana}
case "$($SOLANA --version)" in
  "solana-cli 4."*|"solana-cli 5."*) ;;
  *) echo "the Solana CLI must be 4.x or later (SOLANA=/path/to/solana): $($SOLANA --version)"; exit 1 ;;
esac
[ -f build/launchpad.so ] || { echo "build/launchpad.so is missing: run make first"; exit 1; }
[ -f "$WALLET" ] || { echo "no wallet keypair at $WALLET: set WALLET to the file of the wallet that pays"; exit 1; }
mkdir -p keys
[ -f keys/program.json ] || ${SOLANA}-keygen new --no-bip39-passphrase --silent -o keys/program.json 2>/dev/null || solana-keygen new --no-bip39-passphrase --silent -o keys/program.json
PROGRAM=$(solana-keygen pubkey keys/program.json)
echo "program  $PROGRAM"
echo "wallet   $(solana-keygen pubkey "$WALLET") on $URL, $($SOLANA balance --keypair "$WALLET" --url "$URL")"
$SOLANA program deploy build/launchpad.so --program-id keys/program.json --keypair "$WALLET" --url "$URL" \
  --with-compute-unit-price 50000 --max-sign-attempts 30 --use-rpc
perl -pi -e "s|program: \"[^\"]*\"|program: \"$PROGRAM\"|" ../web/config.js
[ "$URL" = mainnet-beta ] || perl -pi -e "s|cluster: \"[^\"]*\"|cluster: \"$URL\"|" ../web/config.js
echo "deployed: $PROGRAM, and ../web/config.js points at it"
