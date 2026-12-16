# Checking supplied APRIL repairs

[Reproduction archive](../FutureProof-preprint.tar.gz) · [All 30 outcomes](audit.csv) · [Proof sizes](manifest.csv) · [25 paired results](summary.csv) · [Figure](repairs.pdf)

We selected 17 validation and 13 training rows by hand from the [APRIL dataset](https://huggingface.co/datasets/uw-math-ai/APRIL/tree/4e3075279b4aedfb28fe435d08a8caf76272586d). The one-based row numbers were fixed before measuring the pairs. We sought distinct single-theorem corrections beginning with two or more consecutive named and explicitly typed local claims, with Mathlib context and syntax the converter could handle. These are purposively chosen examples. The separate four-case pilot used test rows and contributes no timings here.

The preflight ran the broken version and supplied correction separately with Lean 4.37.0-rc2. Missing imports were supplied and workbook problems opened Real. Exit code 0 means acceptance and 1 means failure. Three corrected scripts (val466, train8328, train8339) ran tactics after the goal closed. In val485 linear arithmetic failed. Both adapted versions also failed on these four. The broken val790 already checked. The remaining 25 showed the expected failure followed by success and passed both adapted axiom audits.

Both timed versions put parameters in the same section and include them explicitly. Lean keeps the supplied proof body. FutureProof extracts only the leading uninterrupted block of typed claims, retaining each proof and the remaining tactics. A comment at the outer indentation can end the block. This happened in val499. No performance-based retranslation took place.

The 87 extracted names each occur once more as replacement labels. Body counts exclude headers and the harness. Lines exclude blank lines. The lexical proxy counts runs of letters, digits, underscores and apostrophes, the operators `:=`, `->`, `=>`, `<;>` and every remaining nonspace character, including comments. It is sensitive to formatting and differs from Lean's tokenizer.

## Reproduce from the extracted archive

Extract the archive into an empty directory and run these commands from its root. The row list is in `benchmarks/april/selection.csv` inside the archive. Use Node, Bash, the pinned Lake environment with Mathlib built, and the following commands. Each run needs a fresh working directory.

    set -euo pipefail
    work=$(mktemp -d)
    base=https://huggingface.co/datasets/uw-math-ai/APRIL/resolve/4e3075279b4aedfb28fe435d08a8caf76272586d
    for split in val train; do
      curl -fLsS "$base/$split/lme_$split.jsonl" -o "$work/lme_$split.jsonl"
    done
    lake build Benchmarks.Depth
    node benchmarks/april/generate.mjs "$work" "$work/input"
    bash benchmarks/april/check-inputs.sh "$work/input" "$work/status"
    tail -n +2 "$work/input/manifest.csv" | cut -d, -f1 > "$work/all"
    bash benchmarks/april/pair.sh "$work/input" 0 "$work/all" > "$work/attempt.lean"
    lake env lean -j 4 "$work/attempt.lean" > "$work/attempt.log" 2>&1 || test "$?" = 1
    mkdir "$work/results"
    node benchmarks/april/eligible.mjs "$work/input" "$work/status" "$work/attempt.log" "$work/results"
    bash benchmarks/april/time.sh "$work/input" "$work/results"
    node benchmarks/april/summary.mjs "$work/results"

The combined preflight is expected to fail on the four cases above. Its timer lines are used only as markers of completed checks. The timed runs each start a fresh process, warm both methods on trivial proofs, rotate the case order by seven positions and alternate the first method per case. The monotonic clock covers the declaration through kernel acceptance, excluding imports, section setup and the subsequent axiom audit. Raw round files contain nanoseconds. Each ratio divides the Lean median by the FutureProof median. The median of the 25 ratios was 1.050. These are repeated observations on one laptop.

Regenerate the plot by running `pdflatex repairs.tex` in this directory with the desired summary.csv.
