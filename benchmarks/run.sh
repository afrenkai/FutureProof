set -eu
lake build FutureProof BenchmarkFixtures
mkdir -p .lake/benchmarks
lake env lean benchmarks/Graph.lean > .lake/benchmarks/graph.txt 2>&1
cat .lake/benchmarks/graph.txt
for benchmark_file in benchmarks/Benchmarks.lean benchmarks/DecisionTreeBenchmarks.lean; do
  for benchmark_round in 1 2 3; do
    if [ "$benchmark_round" = 2 ]; then
      benchmark_modes="false true"
    else
      benchmark_modes="true false"
    fi
    for benchmark_mode in $benchmark_modes; do
      benchmark_log=".lake/benchmarks/${benchmark_file##*/}-round-$benchmark_round-parallel-$benchmark_mode.txt"
      printf "%s round=%s parallel=%s\n" "$benchmark_file" "$benchmark_round" "$benchmark_mode"
      if { time -p lake env lean -j4 -Dfutureproof.parallel="$benchmark_mode" -Dfutureproof.timing=true "$benchmark_file"; } > "$benchmark_log" 2>&1; then
        cat "$benchmark_log"
      else
        cat "$benchmark_log"
        exit 1
      fi
    done
  done
done
