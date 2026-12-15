# FutureProof

FutureProof is a proof language embedded in Lean. Write a proof as a sequence of named facts. Lean can check independent evidence concurrently and checks the final theorem in its kernel.

## Start here

Use the toolchain pinned in [lean-toolchain](lean-toolchain). From the repository root, run `lake build` and open [examples/Examples.lean](examples/Examples.lean). To check your own file, run `lake env lean MyProof.lean`.

```lean
import FutureProof
open FutureProof

proof_theorem fork(
    P : prop, Q : prop, R : prop,
    seed : P, left : P implies Q, right : P implies R
) : Q and R := proof {
  const leftProof : Q from left(seed);
  const rightProof : R from right(seed);
  both(leftProof, rightProof)
}

#check_proof_axioms fork
```

Each typed proposition gives later steps a statement they can use immediately. The two workers can check `left(seed)` and `right(seed)` independently. The final expression pairs their results. A failed obligation rejects the declaration. Data stays in lexical order because later types can depend on its value.

Use `derive { all { … } }` for conjunctions or equivalences, `any` for the first successful alternative, and `induction` for a recipe applied to every case. [Search examples](tests/Backend/Plan.lean) include failure and cancellation. Older examples use `solve` and explicit `return`. Both forms remain supported.

## Read the stochastic proofs

- [Forward transport](examples/sde_ode.lean) uses the [shared definitions](src/FutureProof/Forward.lean) of diffusivity, flux, velocity and density-based marginals. Differentiate the flux and use positivity to cancel the density in velocity times density. Together with the assumed forward equation this gives the pointwise continuity equation. The theorem does not construct a solution or establish equality of path laws.
- [Doob transform](examples/DHT.lean) starts with the generator identity. For the finite-horizon result, jump to `stochasticDoobHTransform`. The backward equation gives harmonicity, which feeds the measure change and shifted noise integral. A separate drift calculation completes the transformed dynamics. [Diffusion.lean](examples/DHT/Diffusion.lean) connects those steps to the underlying stochastic model. The assumptions are part of the theorem signature.

## Repair a proof

Prefix a declaration containing `hole` with `#proof_plan` to inspect its obligations without publishing it. Replace the inspection command with `proof_fill` and supply evidence by name or by the reported path. The [repair tests](tests/Repair/RepairPipeline.lean) check that editing a signature changes the available context.

```lean
proof_fill
proof_theorem repaired() : True := proof {
  const evidence : True from hole;
  evidence
} with { evidence from True.intro; }

#check_proof_axioms repaired
```

For a failed call, check the reported expected and received types, then the available bindings. Enable `set_option futureproof.backendErrors true` to inspect Lean's original error or `set_option futureproof.diagnosticsJson true` for structured diagnostics. An axiom audit permits only `propext`, `Classical.choice` and `Quot.sound` transitively.

## Find the implementation

| Question | Start here | Checks |
|---|---|---|
| How does a block become a proof? | [Parse](src/FutureProof/Frontend/Proof.lean) → [prepare](src/FutureProof/Backend/Proof/Preparation.lean) → [schedule](src/FutureProof/Backend/Scheduling/Workers.lean) → [assemble](src/FutureProof/Backend/Proof/Assembly.lean) | [Graph](tests/Backend/Graph.lean), [worker progress](tests/Backend/WorkerProgress.lean) |
| How are recipes checked? | [Branching](src/FutureProof/Backend/Recipes.lean) and [solver leaves](src/FutureProof/Backend/Recipes/Solvers.lean) | [Universe inference](tests/Frontend/UniverseInference.lean) |
| How are calls interpreted and displayed? | [Calls](src/FutureProof/Backend/Calls.lean), [printing](src/FutureProof/Backend/Printing.lean), [diagnostics](src/FutureProof/Frontend/Diagnostics.lean) | [Callbacks](tests/Backend/CallContracts.lean), [scoped interfaces](tests/Frontend/ScopedInterfaces.lean), [display](tests/Frontend/Printing.lean) |
| How do drafts work? | [Commands](src/FutureProof.lean) and [planning](src/FutureProof/Backend/Repair.lean) | [Declaration planning](tests/Repair/DeclarationPlanning.lean) |
| Which library operations are available? | [Collections](src/FutureProof/Frontend/Collections.lean), [effects](src/FutureProof/Backend/Effects.lean), [math](src/FutureProof/Math.lean) | [Traversal](examples/Examples/TraverseA.lean), [state and reader](tests/Backend/StateReader.lean), [resources](tests/Backend/ResourceEffects.lean), [calculus](tests/Integration/Math.lean) |

Pure collection operations can use parallel chunks. IO follows the explicitly composed actions. Resource release runs after a successful acquisition, including when consumption fails. A function with unresolved universe levels keeps proof checking serial while its body constrains the signature.

## Verify and measure

The checks use Lake, uv, Node.js 22 or newer and GNU timeout. Run these from the project root.

| Command | Scope |
|---|---|
| `bash check.sh` | Build the libraries, examples and tests, check the HTML [blueprint](blueprint/README.md) and links, exercise workers on one thread and check native proofs |
| `bash check.sh repairs` | Run repair fixtures |
| `bash check.sh full` | Also run repair fixtures, the three-round search smoke test and the forward transport comparison |
| `bash benchmarks/run-forward.sh` | Compare parallel FutureProof, serial FutureProof and [native Lean](benchmarks/ForwardNative.lean) with the same definitions, hypotheses, two flux identities and axiom checks |

The forward benchmark uses four Lean threads, one warmup per mode and nine measured rounds in rotating order. Logs under `.lake/benchmarks/forward/` include wall time, CPU time and peak memory. The summary reports median wall time and paired bootstrap intervals for baseline time divided by parallel time. Run on an idle machine for performance claims. A single theorem and supplied repair answers cannot establish general speedups or model quality.

Set `futureproof.parallel` to `false` for source-order alternatives and serial proof jobs. `futureproof.maxWorkers` bounds workers per block, `futureproof.searchHeartbeats` bounds solver leaves and `futureproof.timing` reports elaboration time. See [remaining work](TODO.md) and [historical measurements](benchmarks/results).
