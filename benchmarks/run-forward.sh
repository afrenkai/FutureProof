#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")/.."
output=${1:-.lake/benchmarks/forward}
mkdir -p "$output"
lake build FutureProof.Forward > "$output/build.log"
lake env lean --version > "$output/lean-version.txt"
for round in {0..9}; do
  case $((round % 3)) in
    0) modes=(parallel sequential native) ;;
    1) modes=(native parallel sequential) ;;
    2) modes=(sequential native parallel) ;;
  esac
  for mode in "${modes[@]}"; do
    source=examples/sde_ode.lean
    if [[ $mode == native ]]; then source=benchmarks/ForwardNative.lean; fi
    parallel=false
    if [[ $mode == parallel ]]; then parallel=true; fi
    echo "Round $round  $mode"
    uv run --no-project benchmarks/time_process.py lake env lean -j4 -Dfutureproof.maxWorkers=4 \
      -Dfutureproof.parallel="$parallel" "$source" > "$output/$mode-$round.log" 2>&1
  done
done
node --input-type=module - "$output" <<'JS' | tee "$output/summary.json"
import { readFileSync } from 'node:fs';
import { median, pairedInterval } from './benchmarks/proof-statistics.mjs';

function samples(mode) {
  return Array.from({ length: 9 }, (element, index) => {
    const log = readFileSync(`${process.argv[2]}/${mode}-${index + 1}.log`, 'utf8');
    return JSON.parse(log.match(/^FUTUREPROOF_MEASUREMENT (.+)$/m)[1]).wallSeconds;
  });
}
const parallel = samples('parallel');
const summary = { parallelMedianSeconds: median(parallel) };
for (const mode of ['native', 'sequential']) {
  const baseline = samples(mode);
  summary[mode] = {
    medianSeconds: median(baseline),
    speedup: median(baseline) / median(parallel),
    confidence95: pairedInterval(baseline, parallel),
  };
}
console.log(JSON.stringify(summary, null, 2));
JS
