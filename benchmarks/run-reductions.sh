set -eu
cd "$(dirname "$0")/.."
threads="${1:-4}"
lake build FutureProof
lake env lean -j"$threads" --run benchmarks/ReductionRuntime.lean
