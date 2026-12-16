# FutureProof — Paper TL;DR, Architecture & Measurements

Target length: **3 pages** (tight workshop/short-paper cut; also scales to **6–8 pages** with full DSL grammar & `ScanPlan` proofs).

---

## 1. Core Thesis (1 Paragraph)

**FutureProof** (~3,897 LOC of Lean 4 across 13 source files) is a PL-style programming and verification DSL embedded in Lean 4 that separates *how proofs and parallel programs are orchestrated* from *what Lean's kernel trusts*. First, inside `proof` / `theorem` blocks, `let` bindings remain sequential (later types may depend on earlier values) while explicitly typed `Prop` obligations act as concurrency barriers: each proposition immediately adds a local hypothesis for downstream steps while its proof checks concurrently across a thread pool (`runJobs`), and `derive` / `fill` extend this to goal decomposition (`all`, `induction`), speculative solver racing (`any`), and radix-ordered draft repair. Second, for executable code, `parallelizeCollections` rewrites standard `List`/`Array`/`Vector` pipelines (`map`, `filter`, `filterMap`, `flatMap`, `bind`, `reduce`, `scan`) into `@[reducible]` aliases that keep specifications sequential in proofs while `@[csimp]` theorems in `Runtime.lean` swap in divide-and-conquer `Task.spawn` implementations at compilation time. All elaboration produces ordinary Lean terms checked by Lean's unmodified kernel (`auditProof` permits only `propext`, `Quot.sound`, and `Classical.choice`).

---

## 2. Threading vs. Unix `fork()` & Where Overhead Comes From

FutureProof does **not** use OS `fork()` or child processes (`IO.Process.spawn`):
- **Elaboration workers** (`startWorker` / `runJobs` in `src/FutureProof/Backend/Core.lean`) use `BaseIO.asTask` (`Core.wrapAsync`), `Std.Channel`, and `IO.CancelToken` inside **one Lean OS process**.
- **Runtime collection workers** (`transform`, `reduceChunks`, `buildScanPlan`, `renderScanPlan`, `renderScanRoot` in `src/FutureProof/Runtime.lean`) use Lean's `Task.spawn` inside the **same heap**.

**Four concrete overhead sources observed empirically:**
1. **`lake env` workspace resolution (~880 ms/cmd)**: `lakefile.toml` still lists `mathlib`, so calling `lake env lean` spends ~880 ms resolving the workspace on every invocation even though `src/` and `benchmarks/` import zero Mathlib files. Caching `LEAN_PATH` once (`eval "$(lake env sh -c ...)"`) cuts [RadixChecks.lean](file:///home/afrenk/Projects/StochasticFuturesProofs/benchmarks/Benchmarks/RadixChecks.lean) from `1296 ms` to `750 ms`.
2. **Loading `Lean` metaprogramming `.olean`s (~400–520 ms)**: Direct `lean` takes ~250–308 ms for `Init` and `332 ms` for `FutureProof.Runtime` alone (after moving `sourceExpression` to `meta`), while `import FutureProof` takes `829 ms` because elaborators/delaborators load `Lean`'s `Elab`/`Meta`/`PrettyPrinter` `.olean`s.
3. **Lean CLI thread flag (`-j`) & shared-process contention**: Bare `lean --stdin` runs with a single worker thread in Lean's `TaskManager` unless `-j <N>` is passed (`heavy8` `w=4`: `1946 ms` without `-j 6` vs `500 ms` with `-j 6`). Back-to-back top-level `theorem` declarations in one file also overlap background `Elab.async` kernel checks onto the same pool, and in-kernel `decide`/`rfl` reductions (`bigCompute`) contend on shared runtime/kernel state (`362 ms -> 482 ms`).
4. **Slice copying (`Array.extract` + `++`) vs. per-element compute**: In `Runtime.lean`, recursive splits allocate `Array.extract` slices and concatenate with `++`. On light `Mat2` operations (`12.5–40.3 ms` sequentially via Lean stdlib at 500k), copying outweighs parallelism (`23.9–30.5 ms` reduce; `80.2–102.4 ms` scan), whereas on heavier per-element work (`hash128`, `328.8 ms` via `Array.map` at 500k) compiled `@[csimp] mapArray` scales to `134.3 ms` (**2.45×**).

---

## 3. Suggested 3–10 Page Paper Outline

1. **Introduction (~1 page)**
   - Problem: Interactive theorem provers couple sequential checking order to syntactic step order and parallel execution pollutes equational proofs.
   - Contribution: (i) PL-style DSL over Lean 4 (`src/FutureProof/Frontend/Language.lean`), (ii) typed-proposition concurrency barriers + speculative `derive` + `plan`/`fill` draft repair, (iii) `@[csimp]` spec-to-parallel collection runtime including a verified two-pass tree `ScanPlan`, and (iv) no kernel modifications.
2. **Surface Language & Bidirectional Pretty-Printing (~1–1.5 pages)**
   - Brace-delimited `fn`, `mutual`, `struct`, `enum`, `interface`/`impl`, `theorem`, `match`/`case`, `if/else`, list comprehensions, `array`/`tuple`/`vec`, `result`/`success`/`failure`, `io`/`state`/`reader`, and named/optional/grouped calls (`Frontend/Language.lean`, `Backend/Declarations.lean`, `Backend/Functions.lean`, `Backend/Calls.lean`).
   - Custom delaborators (`Backend/Printing.lean`) and structured diagnostics (`Frontend/Diagnostics.lean`) keep errors and `plan` outputs in DSL syntax.
3. **Concurrent Proof Elaboration, `derive`, and `plan`/`fill` Repair (~1.5–2 pages)**
   - `lowerProof` (`Backend/Proof.lean`): serial `let` value elaboration vs. `withLocalDeclD` + isolated `prepareJob` closures for `Prop` bindings, assembled by `assemble`.
   - `runJobs` (`Backend/Core.lean`): bounded worker pool (`maxWorkers`), conditional `Environment.replayConsts` only when stage-2 constants changed, snapshot error checks (`validateSnapshots`), and `sealProof` (`mkAuxTheorem` / `Closure.mkValueTypeClosure`).
   - `derive` (`Backend/Recipes.lean`): `all { ... }` (n-ary `And`/`Iff`), `induction { ... }`, `any { ... }` (racing with `stop := Except.isOk` + `CancelToken`), and 9 leaf solvers (`assumption`, `reflexive`, `compute`, `simplify`, `simplify goal`, `simplify goal only`, `rewrite`, `arithmetic`, `using`).
   - `plan` / `fill` (`Backend/Repair.lean`, `Backend/Core.lean`): capturing `DraftScope` in info trees (`hole`), patching by step name / `at N` / `return`, and `repairQueue` scheduling using `dependencies`, `packReady`, and multi-worker `radixOrder` (`prefixOffsets` + `scatterDigit`).
4. **Verified Parallel Collection Runtime via `@[csimp]` (~1.5 pages)**
   - `parallelizeCollections` (`Backend/Calls.lean`) rewrites 17 standard collection operations (`Collections.operationPairs` in `Runtime.lean`) into `FutureProof.Collections.*` parameterized by `Execution(workers, minChunkSize)`.
   - `@[reducible]` sequential models vs. `@[csimp]` parallel runtime (`transform_eq`, `reduceChunks_eq`, `reduceTree_eq`, `scanLeaf_eq`, `buildScanPlan_total`, `renderScanPlan_eq`, `renderScanRoot_eq`, `scanTree_eq`, `shiftPrefixes_eq_runtime`).
5. **Evaluation & Trusted Computing Base (~1–1.5 pages)**
   - Case study: `RadixPass`, `RadixRepair`, and `RadixChecks` (proving permutation, length preservation, chunking, stability, idempotence via `fill`, pairwise ordering, and `packReady`/`radixOrder` worker-count invariance).
   - Runtime and elaboration measurements below (including break-even analysis).
   - TCB: Unmodified Lean 4 kernel (`check` -> `Lean.collectAxioms` allowing only `propext`, `Quot.sound`, `Classical.choice`) plus Lean's standard `@[csimp]` / `Task.spawn` compilation model.

---

## 4. Reproducible Measurements

Reproduce anytime with:

```bash
bash benchmarks/measure.sh
```

**Environment (observed):**
- Toolchain: Lean `4.37.0-rc2` (`x86_64-unknown-linux-gnu`, `Release`)
- CPU: `AMD Ryzen 5 PRO 4650U with Radeon Graphics` (Zen 2, 6 physical cores / 12 threads; AVX2, no AVX-512)

### A. Compiled Native Execution: Lean Stdlib vs. FutureProof (`@[csimp]` & `radixOrder`, `.lake/build/bin/bench`)

`bench` compiles natively ([Measure.lean](file:///home/afrenk/Projects/StochasticFuturesProofs/benchmarks/Benchmarks/Measure.lean), `[[lean_exe]]`) so `@[csimp]` replaces sequential `Collections` specs with parallel `Task.spawn` implementations.

| Workload | `N = 100,000` (ms/iter) | `N = 500,000` (ms/iter) | vs. Lean Stdlib Baseline |
| --- | ---: | ---: | --- |
| **Lean stdlib `Array.map`** (`hash128`) | `66.61` | `328.82` | `1.00×` (baseline) |
| FutureProof `@[csimp] mapArray` (`w=2`) | `40.67` (**1.64×**) | `209.89` (**1.57×**) | 2 chunks |
| FutureProof `@[csimp] mapArray` (`w=4`) | `26.30` (**2.53×**) | `134.28` (**2.45×**) | 4 chunks (`depth = 2`) |
| FutureProof `@[csimp] mapArray` (`w=6`) | `32.21` (**2.07×**) | `135.10` (**2.43×**) | `log2(6) = 2` -> 4 chunks |
| **Lean stdlib `Array.foldl`** (`Mat2`) | `2.61` | `12.50` | `1.00×` (baseline) |
| FutureProof `@[csimp] reduceArray` (`w=2..6`) | `5.61–6.90` | `23.88–30.54` | `Array.extract` slice copy > 13 ms work |
| **Lean stdlib `List.scanl`** (`Mat2`) | `7.96` | `40.26` | `1.00×` (baseline) |
| FutureProof `@[csimp] scanArray` (`w=2..6`) | `17.79–19.99` | `80.21–102.40` | Tree-scan alloc > 40 ms work |
| **Lean stdlib `Array.qsort`** (`comparisonOrder`) | `25.00` | `157.45` | `1.00×` (baseline) |
| FutureProof `radixOrder` (`w=1`) | `9.48` (**2.64×**) | `76.24` (**2.07×**) | Single-worker radix sort |
| FutureProof `radixOrder` (`w=4` / `w=6`) | `11.13` / `11.38` | `64.22` / `62.68` (**2.51×**) | 6-worker beats `Array.qsort` **2.51×** |

### B. Proof Elaboration: Native Lean 4 vs. FutureProof (`Elab.async = false`, `lean -j 6`)

| Workload | Baseline / Config | Wall Time | Notes / Speedup vs. Lean 4 |
| --- | --- | ---: | --- |
| **Native Lean 4 `heavy8`** (`by have h1...; exact`) | Sequential in-theorem | **881 ms** | `1.00×` (Lean elaborates `have` steps serially) |
| FutureProof `heavy8` (`8x arithmetic []`) | `parallel=true, maxWorkers=2` | **619 ms** | **1.42×** faster than Native Lean 4 |
| FutureProof `heavy8` (`8x arithmetic []`) | `parallel=true, maxWorkers=4` | **500 ms** | **1.76×** faster than Native Lean 4 |
| FutureProof `heavy8` (`8x arithmetic []`) | `parallel=true, maxWorkers=6` | **468 ms** | **1.88×** faster than Native Lean 4 |
| **Native Lean 4 `by decide`** (`4x range(1200)`, `maxRecDepth 100000`) | Sequential in-theorem | **754 ms** | Requires explicit `maxRecDepth` override |
| FutureProof `bigCompute` (`derive { compute }`) | `parallel=false` | **362 ms** | **2.08×** faster (`mkDecideProof` + `zetaReduce`) |
| FutureProof `bigCompute` (`derive { compute }`) | `parallel=true, maxWorkers=4` | **482 ms** | **1.56×** faster than Native Lean, slower than serial FutureProof |
| **Native Lean 4 `first \| ...`** (2 fast-failing + 1 `simp`) | Sequential tactics | **22 ms** | Baseline |
| FutureProof `derive { any { ... } }` (`w=4`) | Parallel branch race | **29 ms** | Sub-5 ms failing branches < thread setup |
| FutureProof `fill` (4 `simplify` holes) | `radix` / `comparison` / `fifo` | `47 / 28 / 43 ms` | 4-hole draft |
| **Native Lean 4 12-step** (`by have h1...; exact`) | Sequential in-theorem (`-j 6`) | **3407 ms** | `1.00×` (`simp_all` sees all prior hyps) |
| FutureProof `fill` 12-hole (`parallel=false, fifo`) | Serial (`w=1`) | **2656 ms** | **1.28×** vs Native Lean (isolated step scope) |
| FutureProof `fill` 12-hole (`w=2, radix`) | Parallel (`w=2`) | **1274 ms** | **2.67×** vs Native Lean 4 |
| FutureProof `fill` 12-hole (`w=4, radix`) | Parallel (`w=4`) | **875 ms** | **3.89×** vs Native Lean 4 |
| FutureProof `fill` 12-hole (`w=6, radix`) | Parallel (`w=6`) | **808 ms** | **4.22×** vs Native Lean 4 (**3.29×** vs serial `fill`) |
| FutureProof `fill` 12-hole (`w=6, fifo`) | Parallel (`w=6`) | **849 ms** | **4.01×** vs Native Lean 4 |

**Two effects in 12-hole `fill` (`3407 ms -> 2656 ms -> 808 ms`):**
1. **Context isolation (`1.28×` even serially):** In Native Lean 4's `have h1 ...; simp_all`, each step sees all prior hypotheses (`h1..hk`), slowing `simp_all` + `omega` as blocks grow; FutureProof elaborates steps in isolated local closures and seals obligations (`sealProof`).
2. **Parallel `fill` (`4.22×` over Lean 4, `3.29×` over serial `fill`):** Dispatching the 12 filled holes across 6 workers (`radix` ordering `808 ms` vs `fifo` `849 ms`) scales cleanly across cores.

### C. End-to-End Fixture CLI Runs (cached `LEAN_PATH`, `lean -j 6`)

| Command | Observed Wall-Clock Runs (ms) | Notes |
| --- | --- | --- |
| `lean -j 6 -Dfutureproof.parallel=false benchmarks/Benchmarks/RadixRepair.lean` | `3308, 3359, 3353` | Most work is sequential top-level `theorem`s/`check`s |
| `lean -j 6 -Dfutureproof.parallel=true -Dfutureproof.maxWorkers=6 benchmarks/Benchmarks/RadixRepair.lean` | `3471, 3398, 3386` | Only `passIdempotent` uses a 2-step `fill` |
| `lean -j 6 benchmarks/Benchmarks/RadixChecks.lean` | `750` | Compare `1296 ms` with `lake env` per call |

---

## 5. Module Map (`src/` = 3,897 LOC)

| File | LOC | Role |
| --- | ---: | --- |
| `src/FutureProof.lean` | 95 | Top-level `theorem`, `proof`, `hole`, `plan`, `fill`, `check`, `reject` elaborators |
| `src/FutureProof/Frontend/Syntax.lean` | 44 | Shared parser combinators (`dslSyntax`, `positionalValue`) and internal syntax markers |
| `src/FutureProof/Frontend/Diagnostics.lean` | 151 | Structured `Diagnostic`, token registry, error trapping (`withDiagnostic`, `withCommandDiagnostic`) |
| `src/FutureProof/Frontend/Language.lean` | 519 | Built-in types/abbrevs (`io`, `result`, `list`, `vec`, etc.), proof statements, quantifiers, `proofRecipe` |
| `src/FutureProof/Runtime.lean` | 583 | `@[csimp]` parallel `Collections` + `ScanPlan` correctness proofs + `operationPairs` |
| `src/FutureProof/Backend/Core.lean` | 295 | `runJobs`, `startWorker`, `repairQueue`, `radixOrder`, `prefixOffsets`, `dependencies`, `DraftScope` |
| `src/FutureProof/Backend/Calls.lean` | 599 | Call signatures, named/grouped/zero-arg calls, `parallelizeCollections` |
| `src/FutureProof/Backend/Proof.lean` | 166 | `lowerProof`, `prepareJob`, `assemble`, `elaborateProof` |
| `src/FutureProof/Backend/Recipes.lean` | 288 | `derive` search (`all`, `any`, `induction`), leaf solvers, `sealProof`, `validateSnapshots` |
| `src/FutureProof/Backend/Functions.lean` | 204 | `fn`, `mutual`, `match`/`case`, `decreases` termination clauses |
| `src/FutureProof/Backend/Declarations.lean` | 203 | `type`, `enum`, `struct`, `interface`, `impl`, `using(...)`, mixed/named calls |
| `src/FutureProof/Backend/Repair.lean` | 234 | `plan` draft inspection (`Draft.render`), `fill` patching, `auditProof` (`check`) |
| `src/FutureProof/Backend/Printing.lean` | 516 | DSL delaborators for types, lambdas, applications, records, `match`, `if`, and local `let` bindings |

---

## 6. Tight 3-Page Cut & Additional Baby Repair Experiments/Proofs

### Suggested 3-Page Structure
1. **Intro & Core Idea (~0.75 pp):** Typed-`Prop` concurrency barriers + `@[csimp]` spec-to-parallel runtime with unmodified Lean 4 kernel (`check`).
2. **Design (~1.25 pp):**
   - `lowerProof` + `runJobs` + `derive` (`all`, `any`, `induction`) + `plan`/`fill` (`repairQueue`, `radixOrder`).
   - `parallelizeCollections` + `@[csimp]` `Runtime.lean` (`transform`, `reduceTree`, Blelloch `ScanPlan`).
3. **Evaluation & TCB (~1.0 pp):**
   - **Table 1 (Compiled Runtime vs. Lean Stdlib):** `@[csimp] mapArray` (`hash128` **2.53×**), `radixOrder` (`Array.qsort` **2.51–2.64×**), `Mat2` slice-copy break-even.
   - **Table 2 (Elaboration & Repair vs. Native Lean 4):** `heavy8` (**1.88×**), `bigCompute` (`by decide` **2.08×** serial / **1.56×** parallel + contention note), `fill` 12-hole (**4.22×**).
   - **Verified Scheduler & Pass Case Study (`RadixRepair`):** `passPermutation`..`passOrdered`, `packingIndependent`, `radixScanIndependent`, and `check` axiom audit.

### Optional Extra Baby Benchmarks / Proofs (if needed before submission)
- **64+ hole scheduler crossover (`smallCutoff := 64` in `Core.lean`):** A 64- or 128-hole synthetic draft mixing shallow (`reflexive`/`simplify`) and deeper (`arithmetic`) obligations plus `wave 1` dependents to test `radixOrder` vs. `comparisonOrder` vs. `fifo` past the cutoff (unrun here because `.elan` was not mounted when attempted).
- **Incremental `plan` -> partial `fill` loop:** A broken multi-step theorem (like `passOrdered` with 2 holes/failures) showing `plan` reporting all obligations in one pass (`Draft.render`) and `fill` patching only those 2 slots while verified siblings re-check concurrently.
- **Extra baby proofs for the repair scheduler:**
  - **Wave monotonicity (`dependencies` in `Core.lean`):** If step `j` references step `i < j`, then `wave[i] < wave[j]`, guaranteeing prerequisites sit in an earlier wave than dependents.
  - **Draft soundness (`onlyDraftHoles` / `auditProof`):** `plan` permits only tagged `FutureProof.draftHole` `sorryAx` terms while drafting; `fill` + `check` forbids any `sorryAx` and restricts transitive axioms to `propext`, `Quot.sound`, `Classical.choice`.
