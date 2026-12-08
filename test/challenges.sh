#!/usr/bin/env bash
# Generates the challenge of every ladder in ladders.toml (with bound 1/3) and checks that it
# compiles with no message other than the expected `sorry` warning. Run after `lake build`.
set -euo pipefail
cd "$(dirname "$0")/.."
dir=$(mktemp -d)
status=0
for ladder in $(python3 -c 'import tomllib; print(*tomllib.load(open("ladders.toml","rb"))["ladders"])'); do
  python3 scripts/challenge.py print "$ladder" 1/3 > "$dir/$ladder.lean"
  out=$(lake env lean "$dir/$ladder.lean" 2>&1 || true)
  if [[ $(grep -c . <<<"$out") == 1 && $out == *"declaration uses \`sorry\`"* ]]; then
    echo "ok    $ladder"
  else
    echo "FAIL  $ladder"; echo "$out"; status=1
  fi
done
rm -rf "$dir"
exit $status
