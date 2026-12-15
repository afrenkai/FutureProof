#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")/.."
output=${1:-.lake/benchmarks/warm}
mkdir -p "$output"
if [[ ${2:-} == history ]]; then
  lake build FutureProof:shared > "$output/build.log"
  export LEAN_NUM_THREADS=12
  lake env lean --version > "$output/lean-version.txt"
  grep Cpus_allowed_list /proc/self/status > "$output/affinity.txt"
  for family in lower root stirling; do
    directory="$output/$family"
    node benchmarks/repair/history.mjs "$directory" "$family"
    options=()
    if [[ ${3:-default} == default ]]; then options+=(default); fi
    timeout 500s lake env lean --run benchmarks/WarmRepair.lean --replay "$directory/edits.jsonl" "${options[@]}" > "$directory/times.jsonl"
    node benchmarks/repair/history.mjs "$directory" "$family" report
  done
  exit 0
fi
if [[ ${2:-} == moments || ${2:-} == retry ]]; then
  lake build FutureProof:shared BenchmarkFixtures.ProofTiming > "$output/build.log"
  node benchmarks/moments/generate.mjs "$output" 32 "${2/moments/edits}"
  export LEAN_NUM_THREADS=12
  args=("$output" "${3:-default}" "$2")
else
  lake build FutureProof FutureProof.Forward > "$output/build.log"
  export LEAN_NUM_THREADS=8
  args=()
fi
lake env lean --version > "$output/lean-version.txt"
grep Cpus_allowed_list /proc/self/status > "$output/affinity.txt"
timeout 300s lake env lean --run benchmarks/WarmRepair.lean 12 "${args[@]}" > "$output/edits.jsonl"
node --input-type=module - "$output" "${2:-forward}" "${3:-default}" <<'JS'
import assert from 'node:assert/strict';
import { readFileSync, writeFileSync } from 'node:fs';
import { join } from 'node:path';
import { median, pairedInterval } from './benchmarks/proof-statistics.mjs';

const output = process.argv[2];
const read = name => readFileSync(join(output, name), 'utf8').trim();
const edits = read('edits.jsonl').split('\n').map(line => JSON.parse(line));
const retry = process.argv[3] === "retry";
const staged = retry || process.argv[3] === "moments";
const reference = retry ? "retained" : staged ? "staged" : "radix";
const modes = retry ? ["retained","declarations","recheck","last"] : staged ? ["staged","declarations","ordinary","last"] : ['serial','fifo','radix','native'];
assert.equal(edits.length, 52);
const samples = {};
const medians = {};
const medianCycleMs = {};
for (const mode of modes) {
  const rows = edits.filter(row => row.mode === mode);
  assert.deepEqual(rows.map(row => row.round), Array.from({length:13}, (value,index) => index));
  assert(rows.every(row => row.fixedNs > 0 && row.brokenNs > 0));
  samples[mode] = rows.slice(1).map(row => row.fixedNs / 1e6);
  medians[mode] = median(samples[mode]);
  medianCycleMs[mode] = median(rows.slice(1).map(row => (row.brokenNs + row.fixedNs) / 1e6));
}
const comparisons = modes.filter(mode => mode !== reference).map(baseline => ({
  baseline, speedup: medians[baseline] / medians[reference],
  ...pairedInterval(samples[baseline], samples[reference]),
}));
const report = {toolchain:read('lean-version.txt'), affinity:read('affinity.txt'), threads:staged ? 12 : 8, reportDelayMs:process.argv[4] === "immediate" ? 0 : 200,
  workload:retry ? "momentTableFourInputs" : staged ? "momentTable" : "forwardTransport", rounds:12, warmups:1, medianFixedMs:medians, medianCycleMs, comparisons, edits};
writeFileSync(join(output, 'summary.json'), JSON.stringify(report,null,2) + '\n');
console.log(medians, medianCycleMs, comparisons);
JS
