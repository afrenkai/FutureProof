## Proof syntax

Given a proof of `P` and implications `P → Q` and `Q → R`, both theorems prove `R`. In Lean, each claim appears alongside its proof. In FutureProof, the `with` block supplies the proofs by name.

```lean
import FutureProof

theorem leanChain (P Q R : Prop)
    (p : P) (f : P → Q) (g : Q → R) : R := by
  have h : Q := f p
  have k : R := g h
  exact k

fill theorem futureChain(
    P : prop, Q : prop, R : prop,
    p : P, f : P implies Q, g : Q implies R
) -> R {
  h : Q;
  k : R;
  return k;
} with {
  h = f(p);
  k = g(h);
}
```

The proof of `k` needs the statement `h : Q`. It can therefore be checked while Lean is still checking `f(p)`. Both proofs must succeed before Lean accepts the theorem.
