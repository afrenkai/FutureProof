#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")/../.."
output=$(realpath -m "${1:-.lake/benchmarks/moments}")
threads=${2:-8}
degree=${3:-32}
mkdir -p "$output"
lake build FutureProof:shared BenchmarkFixtures.ProofTiming > "$output/build.log"
node benchmarks/moments/generate.mjs "$output" "$degree"
cp benchmarks/moments/Trace.lean "$output/"
export LEAN_PATH="$PWD/.lake/build/lib/lean:$output"
export LEAN_NUM_THREADS=$threads
plugin="$PWD/.lake/build/lib/libfutureproof_FutureProof.so"
(
  cd "$output"
  lean -o Moments.olean Moments.lean
  lean -o Trace.olean Trace.lean
)
lean --version > "$output/lean-version.txt"
lscpu > "$output/cpu.txt"
grep Cpus_allowed_list /proc/self/status > "$output/affinity.txt"
options=(-j"$threads" --plugin="$plugin" -Dfutureproof.maxWorkers="$threads")
for parallel in true false; do
  lean "${options[@]}" -Dfutureproof.parallel="$parallel" "$output/trace.lean" > "$output/trace-$parallel.log"
done
modes=(futureproof declarations repair local serial serialRepair)
for round in {0..12}; do
  echo "Round $round"
  for offset in {0..5}; do
    index=$(((round + offset) % 6))
    if (( round > 6 )); then index=$((5 - index)); fi
    mode=${modes[index]}
    parallel=true
    case "$mode" in
      serial) file=futureproof; parallel=false ;;
      serialRepair) file=repair; parallel=false ;;
      *) file=$mode ;;
    esac
    timeout 90s uv run --no-project --python 3.12 benchmarks/time_process.py \
      lean "${options[@]}" -Dfutureproof.parallel="$parallel" "$output/$file.lean" \
      > "$output/$mode-$round.log" 2>&1
  done
done
node benchmarks/moments/summarize.mjs "$output" "$threads" "$degree"
