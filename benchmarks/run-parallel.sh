#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")/.."
output=${1:-.lake/benchmarks}

bash benchmarks/moments/run.sh "$output/moments" 8 32
bash benchmarks/run-walk.sh "$output/walk"
cpus=$(<"$output/walk/affinity.txt")
taskset -c "$cpus" bash benchmarks/repair/run-throughput.sh "$output/repair-throughput"
