# Size and work per claim

[Uninstrumented medians](summary.csv) · [Profiled medians](phases.csv) · [Primary thread experiment](../paired/README.md)

Each allocation used eight CPUs and eight Lean threads. Job 2790641 varied the number of claims and the number of mixed scripts at fixed size. Job 2790674 added small cases. Both used EPYC 9654 CPUs. Job 2790694 repeated just the 256-claim mixed workload on a Xeon 6767P. Keep allocations separate, including the overlapping points. Four fresh processes per cell each warm both methods on four mixed claims, then time one pair in alternating order. Each proof ends with a balanced conjunction, or the single claim for size one. Active claims take the first entries of the repeating simplification, congruence, arithmetic, arithmetic sequence. The rest prove numeral equalities by reflexivity. Small prefixes change tactic composition as well as size.

Only the extra profile runs use Lean's profiler at threshold zero and FutureProof's internal clock. Each row reports independent medians across four observations. Preparation includes the return expression. Queue construction is subtracted from the combined jobs clock to give worker execution and joining. Assembly wraps the result in local bindings. The check column uses Lean's final type checking event between the phase message and the end of the measured declaration. Other time is the per-run residual, including command processing and instrumentation. Component medians need not add to the total. The profiler changes elapsed time. Do not subtract profiled components from uninstrumented results.

Extract the [reproduction archive](../../FutureProof-preprint.tar.gz) into an empty directory. Use that directory as the repository root for the commands below.

Stage with `bash benchmarks/prepare-crossover.sh /tmp/fp-size` and copy that directory to Turing. In the staged directory with LEAN_ROOT pointing to the pinned distribution, run

    main=$(sbatch --parsable --constraint=EPYC-9654 benchmarks/crossover.sbatch)
    sbatch --constraint=EPYC-9654 --dependency=afterok:$main benchmarks/crossover.sbatch small
    sbatch --constraint=6767P --dependency=afterok:$main benchmarks/crossover.sbatch largest

Copy times, profile, CPU and Slurm outputs into a new results directory. Optionally compress the profile text files with gzip. From the repository root run `node benchmarks/crossover-summary.mjs RESULTS_DIRECTORY`. Raw paired times are nanoseconds and summary times are milliseconds. Ratios divide the Lean median by the FutureProof median.

To regenerate the published summaries from the archived runs, start at the repository root.

    tar xzf paper/turing/crossover/raw.tar.gz -C paper/turing/crossover
    node benchmarks/crossover-summary.mjs paper/turing/crossover
