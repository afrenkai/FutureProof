set -eu
TIMEFORMAT='%3R %3U %3S'
node benchmarks/generate-radix-replay.mjs
lake build Repair.RadixHoles BenchmarkFixtures.HoleReplay
lake env lean .lake/benchmarks/radix/ReplayChecks.lean > .lake/benchmarks/radix/replay-checks.log
lake env lean --version > .lake/benchmarks/radix/toolchain.txt
for round in 1 2 3; do
  case "$round" in
    1) configurations='dsl-1 dsl-2 dsl-4 dsl-8 native-1 native-2 native-4 native-8 monolithic-1 monolithic-8' ;;
    2) configurations='monolithic-8 monolithic-1 native-8 native-4 native-2 native-1 dsl-8 dsl-4 dsl-2 dsl-1' ;;
    3) configurations='native-4 dsl-4 native-1 dsl-1 native-8 dsl-8 native-2 dsl-2 monolithic-8 monolithic-1' ;;
  esac
  for configuration in $configurations; do
    workers="${configuration##*-}"
    parallel=true
    if [ "$workers" = 1 ]; then parallel=false; fi
    case "$configuration" in
      dsl-*) proof_source=.lake/benchmarks/radix/RadixHoles.lean ;;
      native-*) proof_source=.lake/benchmarks/radix/RadixNative.lean ;;
      monolithic-*) proof_source=.lake/benchmarks/radix/RadixMonolithic.lean ;;
    esac
    { time timeout -k 2 60 lake env lean -j8 -DmaxHeartbeats=200000 -Dfutureproof.searchHeartbeats=2000 -Dfutureproof.timing=true -Dfutureproof.parallel="$parallel" -Dfutureproof.maxWorkers="$workers" "$proof_source" > ".lake/benchmarks/radix/$configuration-$round.log" 2>&1; } 2> ".lake/benchmarks/radix/$configuration-$round.time"
    printf '%s round %s: ' "$configuration" "$round"
    cat ".lake/benchmarks/radix/$configuration-$round.time"
  done
done
node benchmarks/summarize-radix.mjs
