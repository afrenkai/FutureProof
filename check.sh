#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
mkdir -p .lake/checks

case ${1:-quick} in
  quick) ;;
  *) echo 'Usage: bash check.sh [quick]' >&2; exit 2 ;;
esac

lake build FutureProof Benchmarks
eval "$(lake env sh -c 'printf "export LEAN_PATH=%q\nLEAN_BIN=%q\n" "$LEAN_PATH" "$(which lean)"')"
sed -n '/^```lean$/,/^```$/{ /^```/!p; }' README.md | "$LEAN_BIN" --stdin
"$LEAN_BIN" benchmarks/Benchmarks/RadixChecks.lean > .lake/checks/radix.log
