set -eu
TIMEFORMAT='%3R %3U %3S'
mkdir -p .lake/benchmarks/plan
for round in 1 2 3; do
  case "$round" in
    1) configurations='parallel sequential native' ;;
    2) configurations='native parallel sequential' ;;
    3) configurations='sequential native parallel' ;;
  esac
  for configuration in $configurations; do
    proof_source=benchmarks/Plan.lean
    case "$configuration" in
      parallel) options='-Dfutureproof.parallel=true' ;;
      sequential) options='-Dfutureproof.parallel=false' ;;
      native) options=''; proof_source=benchmarks/PlanNative.lean ;;
    esac
    { time timeout -k 2 60 lake env lean -j4 -DmaxHeartbeats=200000 -Dfutureproof.searchHeartbeats=2000 -Dfutureproof.maxWorkers=4 -Dfutureproof.timing=true $options "$proof_source" > ".lake/benchmarks/plan/$configuration-$round.log" 2>&1; } 2> ".lake/benchmarks/plan/$configuration-$round.time"
    printf '%s round %s: ' "$configuration" "$round"
    cat ".lake/benchmarks/plan/$configuration-$round.time"
  done
done
