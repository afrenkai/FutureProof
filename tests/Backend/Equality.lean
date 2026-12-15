import FutureProof.Math

open Lean Elab Term FutureProof

namespace EqualityTests

fn weightedSum(left : real, right : real, weight : real) returns(real) {
  return left + weight * right;
}

proof_theorem rewriteGroupedFunction(left : real, right : real, weight : real,
    first : left equals 2, second : right equals 3)
    returns(weightedSum(left, right, weight) equals 2 + weight * 3) {
  return derive { rewrite [weightedSum, first, second] };
}

proof_theorem rewriteWithEvidence(left : real, right : real, weight : real,
    first : left equals 2, second : right equals 3, nonnegative : 0 <= 2 + weight * 3)
    returns(0 <= weightedSum(left, right, weight)) {
  return derive { rewrite [weightedSum, first, second] using nonnegative };
}

proof_theorem connectedChain(first : real, second : real, third : real, fourth : real,
    firstStep : first equals second, secondStep : second equals third,
    thirdStep : third equals fourth) returns(first equals fourth) {
  return chain { firstStep; secondStep; thirdStep; };
}

proof_theorem expectedNumericType(value : real, zeroValue : 0 equals value)
    returns(0 equals value) {
  return chain { same(0); zeroValue; };
}

proof_theorem inferredChain(first : real, second : real, third : real,
    firstStep : first equals second, secondStep : second equals third)
    returns(first equals third) {
  const combined = chain { firstStep; secondStep; };
  return combined;
}

proof_theorem parallelRewrites(first : real, second : real,
    firstStep : first equals 2, secondStep : second equals 3)
    returns((first + 1 equals 2 + 1) and (second + 1 equals 3 + 1)) {
  solve left : first + 1 equals 2 + 1 from derive { rewrite [firstStep] };
  solve right : second + 1 equals 3 + 1 from derive { rewrite [secondStep] };
  return both(left, right);
}

#check_failure (chain { truth; } : True)
#check_failure (chain { same(1); same(2); } : 1 equals 2)
#check_failure (chain { same(1); } : 1 equals 2)
#check_failure (derive { rewrite [] } : 1 equals 2)
#check_failure (derive { rewrite [] using truth } : False)
#check_failure (lambda (value : real): (derive { rewrite [div_self] } : value / value equals 1))

run_cmd Command.liftTermElabM do
  let source ← `(chain { same(1); same(2); same(3); })
  let good ← `(chain { same(1); same(1); same(1); })
  let value ← withoutErrToSorry <| ensureComplete good (← Term.elabTermEnsuringType good none)
  let rendered ← withOptions (fun options => (options.setBool `futureproof.pretty true).setBool `pp.proofs true) do
    return (← PrettyPrinter.ppExpr value).pretty
  unless diagnosticContains rendered "chain" && !diagnosticContains rendered "Eq.trans" do
    throwError "equality chains exposed the backend: {rendered}"
  let failed ← try
    discard <| withoutErrToSorry (Term.elabTermEnsuringType source none)
    pure false
  catch error =>
    pure (error.toMessageData.hasTag (· == `FutureProof.diagnostic))
  unless failed do throwError "a disconnected equality chain escaped DSL diagnostics"

#check_proof_axioms rewriteGroupedFunction
#check_proof_axioms rewriteWithEvidence
#check_proof_axioms connectedChain
#check_proof_axioms expectedNumericType
#check_proof_axioms inferredChain
#check_proof_axioms parallelRewrites

proof_theorem reverseRewrite(first : real, second : real, relation : first equals second,
    positive : 0 < second) returns(0 < first) {
  return derive { rewrite [relation] using positive };
}

proof_theorem mappedReal(first : real, second : real, relation : first equals second)
    returns(2 * first + 1 equals 2 * second + 1) {
  return mapEquality(lambda (value : real): 2 * value + 1, relation);
}

proof_theorem twoIndependentEqualities(first : real, second : real,
    firstRelation : first equals 2, secondRelation : second equals 3)
    returns((first + 1) * (second + 1) equals 3 * 4) {
  solve left : first + 1 equals 2 + 1 from mapEquality(lambda (value : real): value + 1, firstRelation);
  solve right : second + 1 equals 3 + 1 from mapEquality(lambda (value : real): value + 1, secondRelation);
  return chain {
    combineEqualities(lambda (left : real, right : real): left * right, left, right);
    algebra [];
  };
}

proof_theorem transferPositive(first : real, second : real, relation : first equals second,
    positive : 0 < first) returns(0 < second) {
  return substitute(lambda (value : real): 0 < value, relation, positive);
}

#check_proof_axioms reverseRewrite
#check_proof_axioms mappedReal
#check_proof_axioms twoIndependentEqualities
#check_proof_axioms transferPositive

run_cmd Command.liftTermElabM do
  let samples : Array (Term × String) := #[
    (← `(lambda (first : real, second : real, relation : first equals second): Eq.symm(relation)), "reverseEquality"),
    (← `(lambda (reverseEquality : nat, first : nat, second : nat, relation : first equals second):
      Eq.symm(relation)), "reverseEquality"),
    (← `(lambda (first : real, second : real, relation : first equals second):
      congrArg(lambda (value : real): value + 1, relation)), "mapEquality"),
    (← `(lambda (first : real, second : real, firstRelation : first equals 2, secondRelation : second equals 3):
      congrArg₂(lambda (left : real, right : real): left * right, firstRelation, secondRelation)), "combineEqualities"),
    (← `(lambda (first : nat, second : nat, relation : first equals second, values : vec<nat, first>):
      Eq.ndrec (motive := fun size : Nat => Vector Nat size) values relation), "substitute"),
    (← `(lambda (first : nat, second : nat, relation : first equals second, offset : nat):
      (Eq.ndrec (motive := fun value : Nat => forall extra : Nat, first + extra = value + extra)
        (fun extra => Eq.refl (first + extra)) relation) offset), "substitute")
  ]
  for (source, expectedName) in samples do
    let value ← withoutErrToSorry <| ensureComplete source (← Term.elabTermEnsuringType source none)
    let rendered ← withOptions (fun options => (options.setBool `futureproof.pretty true).setBool `pp.proofs true) do
      return (← PrettyPrinter.ppExpr value).pretty
    unless diagnosticContains rendered expectedName &&
        !diagnosticContains rendered "congrArg" && !diagnosticContains rendered "Eq.symm" &&
        !diagnosticContains rendered "Eq.ndrec" do
      throwError "an equality operation exposed the backend: {rendered}"
    let .ok printed := Parser.runParserCategory (← getEnv) `term rendered
      | throwError "an equality operation printed invalid FutureProof: {rendered}"
    discard <| withoutErrToSorry <| ensureComplete printed
      (← Term.elabTermEnsuringType printed (some (← Lean.Meta.inferType value)))

end EqualityTests
