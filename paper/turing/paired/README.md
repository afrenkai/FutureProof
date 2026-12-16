# Two-method Turing benchmark

[Results](results.md) · [Figure](paired.pdf) · [Quartiles and medians](summary.csv) · [Paired raw times](samples.csv)

These are fresh runs of just two methods after removing the repair scheduling selector. Ordinary Lean uses named local `have` steps. FutureProof fills one theorem with the same named statements and proofs. Each tactic can see the preceding statements. Neither arm splits the proof into separate user declarations. Both use the same imports, balanced conjunction, Lean release and thread budget.

Each group of four lemmas contains a list identity proved by simplification, a congruence proved by `grind` and two inequalities proved by `omega`. Constants vary across 16 groups. The statements are independent. This synthetic experiment measures the cost of checking supplied proofs. It cannot establish a library-wide speedup, an effect of radix sorting in isolation or a benefit to readers.

## Protocol

Each Slurm job reserved 32 CPUs on one shared node. We varied Lean's thread budget and the FutureProof worker cap together. The five parallel budgets were 2, 4, 8, 16 and 32. At one thread FutureProof runs serially. CPU affinity remained at the allocation level. The jobs ran sequentially on two x86-64 models with one allocation each.

Each budget has six paired rounds. Each pair used a fresh Lean process. Ordinary Lean and FutureProof each warmed up on four mixed lemmas. The measured methods then ran in the same process with distinct names. Lean went first in three rounds and FutureProof in three. Budgets rotated across rounds. The harness enabled Lean's asynchronous elaboration. FutureProof's fill command controls its own parallelism, using the original worker backend and the automatic cost-based radix policy.

The monotonic clock starts before each measured declaration and stops once the checked kernel environment contains the theorem. Imports, warm-ups and a subsequent axiom audit are excluded. A failed elaboration or audit fails the job. The raw timing files contain nanoseconds including warm-ups. The paired CSV excludes warm-ups. Quartiles are the medians of the lower and upper halves. Ratios use unrounded medians. The figure shows the medians and interquartile ranges. Six rounds on one allocation per host support descriptive comparisons.

## Reproduce

Extract the [reproduction archive](../../FutureProof-preprint.tar.gz) into an empty directory. Use that directory as the repository root for the commands below.

From the repository root, run `bash benchmarks/prepare-final.sh /tmp/fp-paired`. This stages the Lean sources, pinned toolchain and generated proofs without the unused Mathlib dependency. Copy the staged directory to Turing. With Slurm on PATH and LEAN_ROOT set to Lean 4.37.0-rc2, run in that directory

    amd=$(sbatch --parsable --constraint=EPYC-9654 benchmarks/final.sbatch)
    sbatch --constraint=6767P --dependency=afterok:$amd benchmarks/final.sbatch

Copy the CPU files, Slurm logs and timing files into a fresh results directory. To regenerate the included summaries and figure from the repository root, run

    tar xzf paper/turing/paired/raw.tar.gz -C paper/turing/paired
    node benchmarks/final-summary.mjs paper/turing/paired 2790445 2790446
    cd paper/turing/paired
    pdflatex paired.tex

For a new run, use the new job IDs in AMD then Intel order and check the axis limits.
