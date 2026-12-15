set -eu
lake build FutureProof BenchmarkFixtures
mkdir -p .lake/benchmarks/native
benchmark_modes=(dsl-sequential dsl-parallel lean-have lean-declarations)
for benchmark_round in 1 2 3; do
  for benchmark_offset in 0 1 2 3; do
    benchmark_index=$(((benchmark_round + benchmark_offset - 1) % 4))
    benchmark_mode=${benchmark_modes[$benchmark_index]}
    case "$benchmark_mode" in
      dsl-sequential)
        benchmark_file=benchmarks/DecisionTreeBenchmarks.lean
        benchmark_parallel=false
        ;;
      dsl-parallel)
        benchmark_file=benchmarks/DecisionTreeBenchmarks.lean
        benchmark_parallel=true
        ;;
      lean-have)
        benchmark_file=benchmarks/NativeDecisionTree.lean
        benchmark_parallel=false
        ;;
      lean-declarations)
        benchmark_file=benchmarks/NativeDecisionTreeDeclarations.lean
        benchmark_parallel=false
        ;;
    esac
    benchmark_log=".lake/benchmarks/native/$benchmark_mode-round-$benchmark_round.txt"
    if {
      printf 'workload=synthetic-decision-tree-stress arithmetic_padding=true mode=%s round=%s threads=4 workers=4\n' "$benchmark_mode" "$benchmark_round"
      time -p lake env lean -DmaxRecDepth=100000 -j4 -Dfutureproof.parallel="$benchmark_parallel" -Dfutureproof.maxWorkers=4 "$benchmark_file"
    } > "$benchmark_log" 2>&1; then
      cat "$benchmark_log"
    else
      cat "$benchmark_log"
      exit 1
    fi
  done
done
