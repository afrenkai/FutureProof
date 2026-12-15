set -eu
cd "$(dirname "$0")/.."
benchmark_rounds=8
benchmark_threads=4
benchmark_workers=4
if [ "$#" -ge 1 ]; then benchmark_rounds=$1; fi
if [ "$#" -ge 2 ]; then benchmark_threads=$2; fi
if [ "$#" -ge 3 ]; then benchmark_workers=$3; fi
benchmark_output="benchmarks/results/proof-cpu-$(date -u +%Y%m%dT%H%M%SZ)"
if [ "$#" -ge 4 ]; then benchmark_output=$4; fi
test "$benchmark_rounds" -ge 4
test "$benchmark_threads" -ge 1
test "$benchmark_workers" -ge 1
mkdir -p "$benchmark_output"
lake build FutureProof BenchmarkFixtures > "$benchmark_output/build.txt" 2>&1
lake env lean --version > "$benchmark_output/lean-version.txt"
lscpu > "$benchmark_output/cpu.txt"

run_case() {
  benchmark_mode=$1
  benchmark_round=$2
  benchmark_parallel=false
  case "$benchmark_mode" in
    futureproof-sequential) benchmark_file=benchmarks/DecisionTreeBenchmarks.lean ;;
    futureproof-parallel) benchmark_file=benchmarks/DecisionTreeBenchmarks.lean; benchmark_parallel=true ;;
    lean-have) benchmark_file=benchmarks/NativeDecisionTree.lean ;;
    lean-declarations) benchmark_file=benchmarks/NativeDecisionTreeDeclarations.lean ;;
  esac
  benchmark_log="$benchmark_output/$benchmark_mode-round-$benchmark_round.txt"
  if uv run --no-project benchmarks/time_process.py \
      lake env lean -DmaxRecDepth=100000 -j"$benchmark_threads" -Dfutureproof.parallel="$benchmark_parallel" \
      -Dfutureproof.maxWorkers="$benchmark_workers" -Dfutureproof.timing=true "$benchmark_file" \
      > "$benchmark_log" 2>&1; then
    printf '%s round=%s checked\n' "$benchmark_mode" "$benchmark_round"
  else
    cat "$benchmark_log"
    return 1
  fi
}

for benchmark_mode in futureproof-sequential futureproof-parallel lean-have lean-declarations; do
  run_case "$benchmark_mode" warmup
done
benchmark_round=1
while [ "$benchmark_round" -le "$benchmark_rounds" ]; do
  case "$((benchmark_round % 4))" in
    1) benchmark_order='futureproof-sequential futureproof-parallel lean-have lean-declarations' ;;
    2) benchmark_order='futureproof-parallel lean-have lean-declarations futureproof-sequential' ;;
    3) benchmark_order='lean-have lean-declarations futureproof-sequential futureproof-parallel' ;;
    0) benchmark_order='lean-declarations futureproof-sequential futureproof-parallel lean-have' ;;
  esac
  for benchmark_mode in $benchmark_order; do
    run_case "$benchmark_mode" "$benchmark_round"
  done
  benchmark_round=$((benchmark_round + 1))
done
node benchmarks/summarize-proof-cpu.mjs "$benchmark_output" "$benchmark_rounds" "$benchmark_threads" "$benchmark_workers"
