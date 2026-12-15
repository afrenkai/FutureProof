# FutureProof release checklist

Updated 2026-12-15. Start with [the guide](README.md). Run `bash check.sh` after compiler changes and `bash check.sh full` for repair and benchmark runs. A passing check covers the implemented tests. Remaining v1 requirements are listed below.

## Release requirements

Finish every P0 and P1 item before releasing v1. Public examples and owned
stochastic proofs must use FutureProof; compiler internals and imported libraries may
use Lean. Feature coverage, diagnostics, display and repair behavior must be
documented and tested. Proofs must pass kernel and transitive axiom checks,
without admissions, unsafe shortcuts or disabled checking.

Speedup claims require at least seven balanced runs, equal work or results,
comparable CPU budgets, raw logs and a paired confidence interval above one.
Report losses and ties. Synthetic trees and oracle repairs do not establish
representative proof-repair or model performance. P2 research is outside v1.

## P0 — Parallel repair and paper

- [x] R05 Use parallel prefix scans to pack ready obligations and compute stable radix bucket offsets across chunks. Connect proof filling to dispatch using dependencies available before elaboration. Preserve lexical scope, result order, serial fallback, failed repair rejection and axiom checks.
- [x] R06 Test actual dispatch, ties, multiple bytes, dependent bindings, partial repairs and worker overlap. Use mathematical examples including forward transport.
- [x] R07 Compare serial, FIFO parallel, comparison sort, serial-scan radix and parallel-scan radix repair with identical fixes and matched native Lean controls. Measure scaling, end-to-end latency, CPU, uncertainty, wins and losses.
- [x] R08 Measure warm edits separately from batch throughput. Distinguish supplied fixes from model search, and brevity from readability.
- [x] R09 If verified, write and render paper/fp.tex with editable figures, evidence, limitations and reproducibility details. Keep the radix algorithm separate from the example theorem.
- [x] R10 Consolidate historical logs without losing raw data or breaking references.
- [x] R11 Compare the repair scheduler with separate native Lean declarations using all twelve hardware threads. Record CPU cost, checked latency and process time for the [worker sweep](benchmarks/results/pipeline-2026-12-15/native12.json) and [independent pairs](benchmarks/results/pipeline-2026-12-15/paired12.json).
- [x] R12 Stage fixed facts in a private theorem and check named inputs on retry. Compare with ordinary filling and two native declaration orders under [default](benchmarks/results/pipeline-2026-12-15/stage-default.json) and [immediate](benchmarks/results/pipeline-2026-12-15/stage-immediate.json) diagnostic reporting.
- [x] R13 Infer repair inputs in source order from typed holes or failed top-level facts. Retain audited successes across candidate rounds with proof_try. Compare four-input retries with rechecking and both native declaration orders under [default](benchmarks/results/pipeline-2026-12-15/retry-default.json) and [immediate](benchmarks/results/pipeline-2026-12-15/retry-immediate.json) reporting.

Evidence is in [dispatch](benchmarks/results/scan-repair-2026-12-15/summary.json) and [warm edits](benchmarks/results/scan-repair-2026-12-15/warm.json). Run `bash benchmarks/moments/ablate.sh` and `bash benchmarks/run-warm.sh` separately. The scan-specific interval includes one. Historical run directories keep per-run text files in `raw-logs.tar.gz`. The paper (`paper/fp.tex`) uses [editable pipeline artwork](design/repair-pipeline.drawio) and an inline vector scaling plot.

## P0 — Language

- [ ] L04 Cover dependent results, coercions, optional callbacks, first-class methods, non-first receivers, higher-order interface lookup, inherited fields, aliases and shadowing in calls and displayed expressions. [Scoped calls](tests/Frontend/ScopedInterfaces.lean) now exercise non-first receivers and higher-order lookup. Extend coverage across coercions and inherited fields.
- [ ] L06 Define and test the standard library: collections, optional/results, IO/recovery, state/reader/resources, logic/equality, numbers, algebra/calculus and measure/probability. Specify purity and parallel execution. [Traversal](examples/Examples/TraverseA.lean), [state and reader](tests/Backend/StateReader.lean) and [resource failure paths](tests/Backend/ResourceEffects.lean) have executable coverage.

## P0 — Foundations and tooling

- [ ] T01 Complete DSL errors and exact ranges for aliases, universes, selected interfaces, termination, dependent fields, library failures, Unicode and nested repairs. [Seven exact ranges](tests/Frontend/DiagnosticRanges.lean.in) are tested with backend details disabled. Termination currently highlights the declaration.
- [ ] T02 Make displayed goals, contexts and hovers parse and type-check as FutureProof, including qualified names and public library forms. [Display checks](tests/Frontend/Printing.lean) now include nested defaults, optional callbacks, dependent vectors, state and reader.
- [ ] T03 [Edited declarations](tests/Repair/RepairPipeline.lean) and [cancellation](tests/Backend/Plan.lean) are checked. Verify editor cache invalidation across files. Dependent data must stay ordered; independent proofs must remain checkable; unfinished required work must prevent publication.
- [ ] T04 Run full builds, focused semantic tests, proof-hole rejection and transitive axiom audits for the completed language.

## P0 — Documentation and release

- [ ] D03 Finish the quickstart, examples, Doob walkthrough, feature matrix, legacy forms, errors, repair workflow and limitations. The [guide](README.md) covers the main workflows. Expand the legacy syntax and compiler reference.
- [ ] D06 Extend [the release command](check.sh) as the remaining P0 and P1 work lands.

## P1 — Performance

- [x] P06 Replay three Mathlib migration edits in integer roots and Stirling's formula. Compare warm corrections and broken-to-accepted checks against native local proofs, separate declarations and conditional helpers. [Results](benchmarks/results/mathlib-repair-2026-12-15/summary.json). The upstream fixes and repair boundaries are supplied.
- [ ] P07 Profile losses before choosing optimizations: granularity, batching, shared contexts/imports, cancellation, nested worker limits, allocation, lookahead, tiling, prefix/scatter or radix scheduling. Measure each change in a new matched run. Reducer dispatch specialization is measured in benchmarks/results/reducer-dispatch-2026-11-02/; parallel cheap reduction and one scan control still lose. Remaining candidates include task overhead, simplification contexts, closed-compute validation and the serial universe-inference fallback.
- [ ] P08 Show repeatable wins for representative parallel proof construction/repair and pure computation against the strongest measured native baseline. Native separate declarations currently win the synthetic proof comparison.

## P1 — Repair evaluation

- [ ] R05 Reproduce a published repair benchmark with compiler-checked ground truth and theorem-level splits. The [APRIL audit](benchmarks/results/published-audit-2026-11-05/protocol.json) covers counts and split metadata. Check 101 identical proof pairs and the Lean 4.22.0-rc4 migration before testing automatic repairs at matched budgets.

## P2 — Research

- [ ] X01 Integrate infilling dLLMs with explicit context, token and hardware budgets; compare with native Lean repair. LLaDA/iLLaDA work belongs here.
- [ ] X03 Evaluate repair training/RL after validating data, licenses, splits and the published baseline.
- [x] X05 Run DiffusionGemma on Turing, replay the same tactic pairs in four layouts and measure a fixed-tactic control. [Results](benchmarks/results/diffusiongemma-2026-12-15/summary.json). The 500 claims come from five templates. Historical repair remains open.
- [ ] X04 Extend the [single GPU Slurm runner](benchmarks/repair/diffusion.sbatch) to distributed workers.

## Completed

- [x] D07 Update [the HTML blueprint](blueprint/README.md), source links and dependency graph. Check referenced declarations with checkdecls.

- [x] L03 Scope/export/use, validated configuration and explicit universe/type arguments, with repair/editor checks and a separate backend reference. See [modules](src/FutureProof/Frontend/Modules.lean) and [universes](src/FutureProof/Backend/Universes.lean).

- [x] R01 Fixed-source recipe/radix controls and 40 typed repairs audited through FutureProof; duplicate/unknown candidates rejected. benchmarks/repair/data/test-audit.mjs; benchmarks/repair/test-pipeline.mjs.

- [x] L07 Modern FutureProof/DHT exports and legacy consumers, with DSL repair feedback. tests/Integration/Modules/; benchmarks/repair/test-batch.mjs.
- [x] R03 Complete-declaration, syntax, latency/CPU and candidate metrics with explicit provenance. benchmarks/repair/check.mjs; benchmarks/repair/batch.mjs.
- [x] R04 Bounded generation batches, feedback rounds and concurrent checks validated with fixtures. benchmarks/repair/test-batch.mjs. X05 measures prompted generation and X01 covers infilling.

- [x] R02 Current FutureProof prompts and DSL feedback; 8 recipe and 40 typed fixtures checked. benchmarks/repair/data/test_prompts.py; benchmarks/repair/test-pipeline.mjs.

- [x] F01 Owned DHT foundations ported; 37 original theorem signatures and transitive axioms checked. tests/Integration/StochasticContracts.lean.

- [x] B01 Core functions, lambdas, calls, data types, interfaces, effects, collections, proof recipes and filling. tests/.
- [x] B02 Proof workers, dependency reconstruction, stable collection operations, reductions and scans. src/FutureProof/Backend/Scheduling/Workers.lean; src/FutureProof/Runtime.lean.
- [x] B03 Equality transport, relational chains, equivalences, almost-everywhere vocabulary, aliases and scoped interfaces. tests/Backend/EqualityValues.lean; tests/Backend/Logic.lean; tests/Integration/RelationChains.lean; tests/Frontend/ScopedInterfaces.lean.
- [x] B04 Finite-horizon stochastic Doob transform with explicit assumptions and axiom audits. See [DHT](examples/DHT.lean).
- [x] B05 FutureProof Diffusion API and independent transform/integral-bridge obligations. examples/DHT/Diffusion.lean; tests/Integration/StochasticGraphs.lean.
- [x] L01 Feature matrix with linked checks and explicit gaps. README.md.
- [x] L02 Generic function and impl universe inference, specialization, recursion and repair. tests/Frontend/UniverseInference.lean. Unresolved headers use serial proof checking; its cost remains P07 work.
- [x] L05 Immutable authoring examples, returned branches and explicit effects; mutable forms documented as legacy. tests/Backend/FunctionalCore.lean; tests/Frontend/Negative.lean; tests/Backend/Effects.lean; README.md.
- [x] F02 Doob theorem, assumptions and proof components documented from compiled source. blueprint/src/content.tex.
- [x] F03 Stochastic graph tests parse actual sources and check independent work, failures, waiting and non-publication. tests/Integration/StochasticGraphs.lean.
- [x] P01 Benchmark reporting: metadata, raw logs, wall/CPU/RSS, balanced order, dispersion and paired intervals. benchmarks/results/.
- [x] P02 Synthetic decision tree versus sequential FutureProof, native local proofs and native asynchronous declarations. benchmarks/results/proof-cpu-2026-11-02/.
- [x] P03 Ten-mode import/solver/layout controls, 100 measured processes and 10 warmups. benchmarks/results/proof-controls-2026-11-02/.
- [x] P04 Thread/worker scaling and small, dependent and kernel-reduction controls; 264 measured processes and 31 warmups. benchmarks/proof-scaling.mjs.
- [x] P05 Native collection controls in compiled and evaluator scopes; 64 measured processes, 8 warmups and 1,920 operation samples, with equivalence proofs and full-result checks. benchmarks/collection-performance.mjs.
- [x] D01 Syntax and compiled examples for aliases, scoped interfaces, equality/relations, numeric types and almost-everywhere reasoning. tests/Frontend/Syntax.lean.
- [x] D02 FutureProof.Math API and its Lean/mathlib implementation boundary. src/FutureProof/Math.lean.
- [x] D04 Benchmark methods, results, uncertainty, losses and raw/source downloads published. benchmarks/results/; benchmarks/proof-scaling.mjs; benchmarks/collection-performance.mjs.
- [x] D05 Link the checklist and guide, compile the examples and build the HTML blueprint.

