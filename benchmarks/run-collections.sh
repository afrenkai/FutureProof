#!/usr/bin/env bash
set -eu
project_dir=$(CDPATH= cd -- "$(dirname -- "$0")/.." && pwd)
cd "$project_dir"
lake build FutureProof
lake env lean -j"${1:-4}" --run benchmarks/CollectionRuntime.lean
