# FutureProof

FutureProof is a proof language embedded in Lean. Write a proof as a sequence of named facts. Lean can check independent evidence concurrently and checks the final theorem in its kernel.

## Start here

Use the toolchain pinned in [lean-toolchain](lean-toolchain). From the repository root, run `lake build`. To check your own file, run `lake env lean MyProof.lean`.

```lean
import FutureProof
open FutureProof

theorem fork(
    P : prop, Q : prop, R : prop,
    seed : P, left : P implies Q, right : P implies R
) -> Q and R {
  leftProof : Q = left(seed);
  rightProof : R = right(seed);
  return both(leftProof, rightProof);
}

check fork
```

Each typed proposition gives later steps a statement they can use immediately. The two workers can check `left(seed)` and `right(seed)` independently. The final expression pairs their results. A failed obligation rejects the declaration. Data stays in lexical order because later types can depend on its value.

Use `derive { all { … } }` for conjunctions or equivalences, `any` for the first successful alternative, and `induction` for a recipe applied to every case.

## Closed calculations

For a costly closed proposition, try `by decide +kernel`. Lean checks the calculation in an auxiliary theorem. The following small example exercises the merge of two worker proofs.

```lean
theorem arithmeticPair -> (37 * 13 = 481) ∧ (17 * 19 = 323) {
  firstProduct : (37 * 13 = 481) = (by decide +kernel);
  secondProduct : (17 * 19 = 323) = (by decide +kernel);
  return ⟨firstProduct, secondProduct⟩;
}

check arithmeticPair
```

For a block dominated by such decisions, also time it with `set_option futureproof.parallel false in` immediately before the theorem. Worker results that introduce declarations require extra work during the merge. See the [matched comparison with ordinary Lean](paper/turing/decision/README.md).

## Repair a proof

Prefix a declaration containing `hole` with `plan` to inspect its obligations without publishing it. Replace `plan` with `fill` and supply evidence by name or step index.

```lean
fill
theorem repaired -> True {
  evidence : True = hole;
  return evidence;
} with { evidence = True.intro; }

check repaired
```

For a failed call, check the reported expected type, then the available bindings. Enable `set_option futureproof.backendErrors true` to inspect Lean's original error. `check` permits only `propext`, `Classical.choice` and `Quot.sound` transitively.

## Verify

The checks use Lean and Lake. Run from the project root:

| Command | Scope |
|---|---|
| `bash check.sh` | Build `FutureProof` and `Benchmarks`, check the README Lean blocks, and replay `RadixChecks.lean` |
| `bash check.sh quick` | Same Lean-native verification suite |

Set `futureproof.parallel` to `false` for source-order alternatives and serial proof jobs. `futureproof.maxWorkers` bounds workers per block, `futureproof.searchHeartbeats` bounds solver leaves and `futureproof.timing` reports preparation, proof jobs and term assembly. The separate queue timer is included in the proof jobs interval.

Parallel `fill` blocks use cost-based radix ordering automatically. The scheduler looks at tactic syntax and starts search tactics first, then arithmetic and decisions, simplification, and other terms. Equal priorities keep their source order. No annotations are needed. The experimental `futureproof.asyncLemmas` option uses Lean theorem branches for typed propositions.

## Paper and measurements

[Paper PDF](paper/fp.pdf) · [Preprint source](paper/fp.tex) · [Thread scaling](paper/turing/paired/README.md) · [Size, crossover and profiling](paper/turing/crossover/README.md) · [APRIL corrections](paper/april/README.md)

Run `cd paper && latexmk -pdf fp.tex` to build the preprint from the included figures. The [reproduction archive](paper/FutureProof-preprint.tar.gz) contains the benchmark harness, scripts and data. Extract it into an empty directory and run the measurement instructions from there.
