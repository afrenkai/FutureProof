import Repair.DeclarationPlanning
open Lean Elab Term Meta FutureProof

namespace ArithmeticTests

proof_theorem subtractionDecreases(value : nat, nonzero : not (value equals 0))
    returns(value - 1 < value) {
  return derive { arithmetic [] };
}
#check_proof_axioms subtractionDecreases

proof_theorem successorLarger(value : nat) returns(value < value + 1) {
  return derive { arithmetic [] };
}
#check_proof_axioms successorLarger

abbrev Number := Nat
abbrev Signed := Int

proof_theorem customAlias(value : Number, nonzero : not (value equals 0)) returns(value - 1 < value) {
  return derive { arithmetic [] };
}
#check_proof_axioms customAlias

proof_theorem signedAlias(value : Signed, nonnegative : value >= 0) returns(value + 1 > 0) {
  return derive { arithmetic [] };
}
#check_proof_axioms signedAlias

proof_theorem callbackMetadata(value : nat, bound : fn(value : nat = 3) returns(value < value + 1))
    returns(value < value + 1) {
  return derive { arithmetic [bound()] };
}
#check_proof_axioms callbackMetadata

run_cmd Command.liftTermElabM do
  let comparison ← elabType (← `((3 : nat) < 4))
  let rendered ← diagnosticExpression comparison
  unless diagnosticContains rendered " < " && !diagnosticContains rendered "LT.lt" do
    throwError "Comparison goals exposed their typeclass representation: {rendered}"

run_cmd Command.withScope (fun scope => {scope with opts := Elab.async.set scope.opts false}) do
  DeclarationPlanningTests.rejectsText
    "proof_theorem impossibleArithmetic(value : nat) returns(value < value) { return derive { arithmetic [] }; }"
    `impossibleArithmetic "dsl.proof_failed"
  DeclarationPlanningTests.rejectsText
    "proof_theorem unknownArithmeticRule(value : nat) returns(value equals value) { return derive { arithmetic [missingRule] }; }"
    `unknownArithmeticRule "dsl.unknown_name"

end ArithmeticTests
