#!/usr/bin/env bash
# Stops the local validator started by local/start.sh.
cd "$(dirname "$0")/.."
PIDF=local/.state/validator.pid
if [ -f "$PIDF" ] && kill -0 "$(cat "$PIDF")" 2>/dev/null; then
  kill "$(cat "$PIDF")" && echo "stopped the validator"
else
  echo "no validator running"
fi
rm -f "$PIDF"
