import FutureProof
open FutureProof

namespace DeclarativePlanTests

def oddSum : Nat → Nat
  | 0 => 0
  | n + 1 => oddSum n + 2 * n + 1

proof_theorem sumOfOdds() returns (forall n : nat, oddSum(n) equals n * n) {
  any {
    simplify [oddSum];
    induction { arithmetic [oddSum] };
    compute;
  }
}

proof_theorem tenThousandOdds() returns (oddSum(10000) equals 100000000) {
  any {
    compute;
    using sumOfOdds(10000);
  }
}

proof_theorem appendLengths(xs : list[nat], ys : list[nat])
    returns ((xs ++ ys).length equals xs.length + ys.length) {
  any {
    reflexive;
    simplify [];
    using List.length_append;
  }
}

proof_theorem additionFormula() returns (forall n : nat, n + 0 equals n) {
  induction { simplify [] }
}

end DeclarativePlanTests

proof_theorem independentArithmetic(n : nat) returns ((((((n + 1 = 1 + n ∧ n + 2 = 2 + n) ∧ (n + 3 = 3 + n ∧ n + 4 = 4 + n)) ∧ ((n + 5 = 5 + n ∧ n + 6 = 6 + n) ∧ (n + 7 = 7 + n ∧ n + 8 = 8 + n))) ∧ (((n + 9 = 9 + n ∧ n + 10 = 10 + n) ∧ (n + 11 = 11 + n ∧ n + 12 = 12 + n)) ∧ ((n + 13 = 13 + n ∧ n + 14 = 14 + n) ∧ (n + 15 = 15 + n ∧ n + 16 = 16 + n)))) ∧ ((((n + 17 = 17 + n ∧ n + 18 = 18 + n) ∧ (n + 19 = 19 + n ∧ n + 20 = 20 + n)) ∧ ((n + 21 = 21 + n ∧ n + 22 = 22 + n) ∧ (n + 23 = 23 + n ∧ n + 24 = 24 + n))) ∧ (((n + 25 = 25 + n ∧ n + 26 = 26 + n) ∧ (n + 27 = 27 + n ∧ n + 28 = 28 + n)) ∧ ((n + 29 = 29 + n ∧ n + 30 = 30 + n) ∧ (n + 31 = 31 + n ∧ n + 32 = 32 + n)))))) {
  all { all { all { all { all { simplify [Nat.add_comm]; simplify [Nat.add_comm]; }; all { simplify [Nat.add_comm]; simplify [Nat.add_comm]; }; }; all { all { simplify [Nat.add_comm]; simplify [Nat.add_comm]; }; all { simplify [Nat.add_comm]; simplify [Nat.add_comm]; }; }; }; all { all { all { simplify [Nat.add_comm]; simplify [Nat.add_comm]; }; all { simplify [Nat.add_comm]; simplify [Nat.add_comm]; }; }; all { all { simplify [Nat.add_comm]; simplify [Nat.add_comm]; }; all { simplify [Nat.add_comm]; simplify [Nat.add_comm]; }; }; }; }; all { all { all { all { simplify [Nat.add_comm]; simplify [Nat.add_comm]; }; all { simplify [Nat.add_comm]; simplify [Nat.add_comm]; }; }; all { all { simplify [Nat.add_comm]; simplify [Nat.add_comm]; }; all { simplify [Nat.add_comm]; simplify [Nat.add_comm]; }; }; }; all { all { all { simplify [Nat.add_comm]; simplify [Nat.add_comm]; }; all { simplify [Nat.add_comm]; simplify [Nat.add_comm]; }; }; all { all { simplify [Nat.add_comm]; simplify [Nat.add_comm]; }; all { simplify [Nat.add_comm]; simplify [Nat.add_comm]; }; }; }; }; }
}

proof_theorem sharedArithmetic(n : nat) returns
    ((n + 11 equals 11 + n) and (n + 11 equals 11 + n)) {
  all { simplify [Nat.add_comm]; simplify [Nat.add_comm]; }
}

run_cmd do
  let standardAxioms := #[`propext, `Quot.sound, `Classical.choice]
  for declaration in #[`DeclarativePlanTests.sumOfOdds, `DeclarativePlanTests.tenThousandOdds,
      `DeclarativePlanTests.appendLengths, `DeclarativePlanTests.additionFormula,
      `independentArithmetic, `sharedArithmetic] do
    let axioms ← Lean.collectAxioms declaration
    unless axioms.all standardAxioms.contains do
      throwError "unexpected axiom dependency in {declaration}: {axioms}"
