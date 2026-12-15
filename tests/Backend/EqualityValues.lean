import FutureProof

open FutureProof

namespace EqualityValueTests

proof_theorem reverseDirection(first : nat, second : nat, relation : first equals second)
    returns(second equals first) {
  return reverseEquality(relation);
}

proof_theorem mapThroughFunction(first : nat, second : nat, relation : first equals second)
    returns(first + 7 equals second + 7) {
  return mapEquality(lambda (value : nat): value + 7, relation);
}

proof_theorem combineFunctions(
    first : fn(nat) returns(nat), second : fn(nat) returns(nat),
    firstArgument : nat, secondArgument : nat,
    sameFunction : first equals second, sameArgument : firstArgument equals secondArgument)
    returns(first(firstArgument) equals second(secondArgument)) {
  return combineEqualities(lambda (function : fn(nat) returns(nat), value : nat): function(value),
    sameFunction, sameArgument);
}

proof_theorem firstClassReversal(first : nat, second : nat, relation : first equals second)
    returns(second equals first) {
  const flip : fn(first equals second) returns(second equals first) from reverseEquality;
  return flip(relation);
}

fn reindex(length : nat, otherLength : nat, sameLength : length equals otherLength,
    values : vec<nat, length>) returns(vec<nat, otherLength>) {
  return substitute(lambda (size : nat): vec<nat, size>, sameLength, values);
}

proof_theorem substituteUnderBinders(first : nat, second : nat, relation : first equals second)
    returns(forall (offset : nat), first + offset equals second + offset) {
  return substitute(
    lambda (value : nat): forall (offset : nat), first + offset equals value + offset,
    relation, lambda (offset : nat): same(first + offset));
}

proof_fill fn repairedReindex(length : nat, otherLength : nat,
    sameLength : length equals otherLength, values : vec<nat, length>)
    returns(vec<nat, otherLength>) {
  return hole;
} with {
  return from substitute(lambda (size : nat): vec<nat, size>, sameLength, values);
}

#guard reindex(2, 2, same(2), vec<4, 5>) equals vec<4, 5>
#guard repairedReindex(2, 2, same(2), vec<4, 5>) equals vec<4, 5>
#check_failure reindex(2, 3, same(2), vec<4, 5>)
#check_failure combineEqualities(lambda (left : nat, right : nat): left + right, same(1), truth)
#check_failure reverseEquality(truth)

#check_proof_axioms reverseDirection
#check_proof_axioms mapThroughFunction
#check_proof_axioms combineFunctions
#check_proof_axioms firstClassReversal
#check_proof_axioms reindex
#check_proof_axioms substituteUnderBinders
#check_proof_axioms repairedReindex
#check_proof_axioms FutureProof.reverseEquality
#check_proof_axioms FutureProof.mapEquality
#check_proof_axioms FutureProof.combineEqualities
#check_proof_axioms FutureProof.substitute

run_cmd Lean.Elab.Command.liftTermElabM do
  let source ← `(reindex(2, 3, same(2), vec<4, 5>))
  let translated ← try
    discard <| Lean.Elab.Term.withoutErrToSorry
      (ensureComplete source (← Lean.Elab.Term.elabTermEnsuringType source none))
    pure false
  catch error =>
    pure (error.toMessageData.hasTag (· == `FutureProof.diagnostic))
  unless translated do throwError "a deferred dependent argument escaped FutureProof diagnostics"

end EqualityValueTests
