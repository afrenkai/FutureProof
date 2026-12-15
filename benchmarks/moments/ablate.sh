#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")/../.."
output=$(realpath -m "${1:-.lake/benchmarks/dispatch}")
mkdir -p "$output"
lake build FutureProof:shared BenchmarkFixtures.ProofTiming > "$output/build.log"
node benchmarks/moments/generate.mjs "$output" 32
cp benchmarks/moments/Trace.lean "$output/"
export LEAN_PATH="$PWD/.lake/build/lib/lean:$output" LEAN_NUM_THREADS=8
plugin="$PWD/.lake/build/lib/libfutureproof_FutureProof.so"
lean --version > "$output/lean-version.txt"
lscpu > "$output/cpu.txt"
grep Cpus_allowed_list /proc/self/status > "$output/affinity.txt"
cd "$output"
lean -o Moments.olean Moments.lean
lean -o Trace.olean Trace.lean
cd - >/dev/null
modes=(serial fifo serialScan radix comparison two four six local declarations reverse nativeSix)
rounds=${#modes[@]}
if [[ ${2:-} == paired ]]; then
  export LEAN_NUM_THREADS=12
  modes=(six declarations)
  rounds=32
elif [[ ${2:-} == native ]]; then
  export LEAN_NUM_THREADS=12
  modes=(six declarations twelve reverse longFirst four)
  rounds=18
fi
for ((round=0; round<=$rounds; round++)); do
  echo "Round $round"
  for ((offset=0; offset<${#modes[@]}; offset++)); do
    mode=${modes[(round + offset) % ${#modes[@]}]}
    order=radix
    workers=8
    threads=$LEAN_NUM_THREADS
    file=compact
    case "$mode" in
      serial) workers=1 ;;
      two) workers=2 ;;
      four) workers=4 ;;
      six) workers=6 ;;
      twelve) workers=12 ;;
      longFirst) workers=6; order=longFirst ;;
      nativeSix) threads=6; file=declarations ;;
      local|declarations|reverse) file=$mode ;;
      *) order=$mode ;;
    esac
    options=(-j"$threads" --plugin="$plugin" -Dfutureproof.maxWorkers="$workers" -Dfutureproof.repairOrder="$order")
    if [[ $round == 0 && $file == compact ]]; then
      timeout 90s lean "${options[@]}" "$output/compactTrace.lean" > "$output/$mode-trace.log"
    fi
    timeout 90s uv run --no-project --python 3.12 benchmarks/time_process.py \
      lean "${options[@]}" "$output/$file.lean" > "$output/$mode-$round.log" 2>&1
  done
done
node benchmarks/moments/dispatch.mjs "$output" "${2:-}"
