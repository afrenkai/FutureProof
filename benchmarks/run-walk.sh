#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")/.."
output=${1:-.lake/benchmarks/walk}
mkdir -p "$output"
lake build futureproofWalk > "$output/build.log"
lake env lean --version > "$output/lean-version.txt"
lscpu > "$output/cpu.txt"
cpus=${WALK_CPUS:-$(lscpu -p=CPU,CORE,SOCKET | awk -F, '!/^#/ && !used[$2,$3]++ {print $1; if (++count == 4) exit}' | paste -sd,)}
echo "$cpus" > "$output/affinity.txt"
export LEAN_NUM_THREADS=4
for round in {0..12}; do
  taskset -c "$cpus" .lake/build/bin/futureproofWalk "$round" 8192 1024 > "$output/$round.jsonl"
done
node benchmarks/summarize-walk.mjs "$output"
