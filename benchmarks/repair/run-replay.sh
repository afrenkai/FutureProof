#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")/../.."
out=$(realpath -m "${1:-.lake/model-replay}")
mkdir -p "$out"
export LEAN_NUM_THREADS=12
runner=benchmarks/repair/replay.mjs
measure_replay() {
  timeout 600s lake env lean --run benchmarks/WarmRepair.lean --replay "$out/$1.jsonl" > "$out/$2.jsonl"
}
case ${2:-prepare} in
  prepare)
    lake build FutureProof:shared BenchmarkFixtures.RadixPass > "$out/build.log"
    lake env node "$runner" "$out" audit
    node benchmarks/repair/prepare.mjs "$PWD" benchmarks/repair/fixtures/TypedHoles.lean "$out/typed.jsonl"
    cat benchmarks/repair/cases.jsonl "$out/typed.jsonl" > "$out/project-cases.jsonl"
    (cd benchmarks/repair && uv run --no-project --python 3.12 --with pydantic -m data.prompts "$out/project-cases.jsonl") > "$out/project.jsonl"
    ;;
  replay|fallback)
    if [[ $2 == fallback ]]; then
      mkdir -p "$out/fallback"
      cp "$out"/{audit,answers,control-results}.jsonl "$out/fallback/"
      out="$out/fallback"
      node "$runner" "$out" prepare grind
    else
      node "$runner" "$out" prepare
      node "$runner" "$out" control
      measure_replay control control-results
    fi
    measure_replay files measurements
    node "$runner" "$out" report
    ;;
  project)
    node "$runner" "$out" project
    node benchmarks/repair/check.mjs "$PWD" "$out/project-candidates.jsonl" "$out/verified" \
      --cases "$out/project-cases.jsonl" --origin model --workers 4
    ;;
  *) echo 'Expected prepare, replay, fallback or project' >&2; exit 2 ;;
esac
