#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
mkdir -p .lake/checks

check_repairs() {
  local output
  output=$(mktemp -d "$PWD/.lake/repairs.XXXXXX")
  echo "Repair logs in $output"
  node benchmarks/repair/data/test-entries.mjs
  node benchmarks/repair/data/test-audit.mjs
  for suite in pipeline language batch; do
    node "benchmarks/repair/test-$suite.mjs" "$PWD" "$output/$suite"
  done
}

case ${1:-quick} in
  repairs) check_repairs; exit ;;
  quick|full) ;;
  *) echo 'Usage: bash check.sh [quick|repairs|full]' >&2; exit 2 ;;
esac

if ! bash blueprint/build.sh >.lake/checks/build.log 2>&1; then
  tail -40 .lake/checks/build.log >&2
  exit 1
fi
echo "Lean targets and blueprint declarations passed. Log in .lake/checks/build.log"
timeout 90s lake env lean -j1 tests/Backend/WorkerProgress.lean
lake env lean -DmaxRecDepth=100000 benchmarks/NativeDecisionTree.lean
lake env lean benchmarks/ForwardNative.lean
if lake env lean --json --stdin < tests/Frontend/DiagnosticRanges.lean.in > .lake/checks/ranges.jsonl; then
  echo "Invalid declarations unexpectedly compiled" >&2
  exit 1
fi
node tests/Frontend/check-ranges.mjs < .lake/checks/ranges.jsonl
sed -n '/^```lean$/,/^```$/{ /^```/!p; }' README.md | lake env lean --stdin
node blueprint/check-links.mjs
node benchmarks/generate-radix-replay.mjs
lake env lean .lake/benchmarks/radix/ReplayChecks.lean > .lake/checks/radix.log
if [[ ${1:-quick} == full ]]; then
  check_repairs
  bash benchmarks/run-plan-search.sh
  bash benchmarks/run-forward.sh
fi
