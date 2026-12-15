import FutureProof
import Examples.TraverseA
open FutureProof

proof_theorem swap(P: prop, Q: prop, h: P and Q) : Q and P :=
  both(second(h), first(h))

proof_theorem fork(
    P: prop, Q: prop, R: prop, S: prop,
    seed: P, advance: P implies Q,
    f: Q implies R, g: Q implies S
) : R and S := proof {
  shared : Q := advance(seed);
  left : R := f(shared);
  right : S := g(shared);
  both(left, right)
}

proof_theorem numerical(n: nat) : (n equals n) and (n equals n) :=
  both(same(n), same(n))

proof_stage interval (lo : 2 ≤ 5) (hi : 5 ≤ 8) : 2 ≤ 8 :=
  Nat.le_trans(lo, hi)

proof_finish interval with {
  lo := by omega;
  hi := by omega;
}

theorem native_example (p q : Prop) (h : p ∧ q) : q ∧ p :=
  proof {
    const pproof = first(h);
    const qproof = second(h);
    both(qproof, pproof)
  }

#proof_graph (fun (seed R S : Prop) (initial : seed) (f : seed → R) (g : seed → S) => proof {
  shared : seed := initial;
  left : R := f(shared);
  right : S := g(shared);
  both(left, right)
})

example : (#[1, 2, 3].foldl (fun total value => total + value) 0) = 6 := rfl

example :
    (let entries : Array (Nat × Nat) := #[]; entries.push (1, 2)).size = 1 := rfl

example : Nat.add(2, 3) + 4 = 9 := rfl

