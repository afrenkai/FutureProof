#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")/../.."
output=${1:-.lake/benchmarks/repair-throughput}
mkdir -p "$output"
lake build FutureProof BenchmarkFixtures.RadixPass > "$output/build.log"
lake env lean --version > "$output/lean-version.txt"
grep Cpus_allowed_list /proc/self/status > "$output/affinity.txt"
export LEAN_NUM_THREADS=1
for round in {0..8}; do
  order=(1 4)
  if ((round % 2)); then order=(4 1); fi
  for workers in "${order[@]}"; do
    node benchmarks/repair/check.mjs "$PWD" benchmarks/repair/oracle.jsonl \
      "$output/$workers-$round" --workers "$workers" --origin oracle --expect 8
  done
done
node benchmarks/repair/summarize-throughput.mjs "$output"
