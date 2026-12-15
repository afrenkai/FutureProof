import FutureProof.Math

open FutureProof
noncomputable section

namespace MathTests

fn affine(value : real) returns(real) {
  return 2 * value + 1;
}

proof_theorem expandFunction(value : real) returns(affine(value) equals value + value + 1) {
  return algebra [affine];
}

proof_theorem polynomialConsequence(first : real, second : real,
    related : second equals first + 1)
    returns(second ^ 2 equals first ^ 2 + 2 * first + 1) {
  return algebra [related];
}

proof_theorem cancelPositive(value : real, positive : 0 < value)
    returns(value / value equals 1) {
  return algebra [positive];
}

proof_theorem realWitness(value : real) returns(exists (other : real), value equals other) {
  return witness(value, same(value));
}

proof_theorem identityDerivative(point : real)
    returns(derivative(lambda (value : real): value, point) equals 1) {
  return differentiate [];
}

proof_theorem constantDerivative(value : real, point : real)
    returns(derivative(lambda (argument : real): value, point) equals 0) {
  return differentiate [];
}

proof_theorem productDerivative(first : fn(real) returns(real),
    second : fn(real) returns(real), point : real,
    firstRegular : differentiableAt(first, point),
    secondRegular : differentiableAt(second, point))
    returns(derivative(lambda (value : real): first(value) * second(value), point) equals
      derivative(first, point) * second(point) + first(point) * derivative(second, point)) {
  return differentiate [firstRegular, secondRegular];
}

proof_theorem logDerivative(field : fn(real) returns(real), point : real,
    regular : differentiableAt(field, point), positive : 0 < field(point))
    returns(derivative(lambda (value : real): log(field(value)), point) equals
      derivative(field, point) / field(point)) {
  return differentiate [regular, positive];
}

proof_theorem quotientDerivative(first : fn(real) returns(real),
    second : fn(real) returns(real), point : real,
    firstRegular : differentiableAt(first, point),
    secondRegular : differentiableAt(second, point), positive : 0 < second(point))
    returns(derivative(lambda (value : real): first(value) / second(value), point) equals
      (derivative(first, point) * second(point) - first(point) * derivative(second, point)) /
        second(point) ^ 2) {
  return differentiate [firstRegular, secondRegular, positive];
}

#check_failure (algebra [] : (0 : real) equals 1)
#check_failure (algebra [] : forall (value : real), value / value equals 1)
#check_failure (algebra [1] : (1 : real) equals 1)
#check_failure (differentiate [1] : (1 : real) equals 1)
#check_failure (lambda (field : fn(real) returns(real), point : real):
  (differentiate [] : derivative(field, point) equals 0))

section Diagnostics

open Lean Elab Term Meta

def expectMathDiagnostic (source : Term) (goal : Expr) (code : String) : TermElabM Unit := do
  let failure? ← try
    discard <| withoutErrToSorry (elabTermEnsuringType source (some goal))
    pure (none : Option Exception)
  catch error => pure (some error)
  let some caughtError := failure? | throwError "an invalid math proof was accepted"
  let message ← caughtError.toMessageData.toString
  unless caughtError.toMessageData.hasTag (· == `FutureProof.diagnostic) && diagnosticContains message code &&
      !diagnosticContains message "HDiv" && !diagnosticContains message "FutureProof.real" do
    throwError "a math failure exposed backend vocabulary: {message}"

run_cmd Command.liftTermElabM do
  let falseGoal ← elabType (← `((0 : real) equals 1))
  expectMathDiagnostic (← `(algebra [])) falseGoal "dsl.algebra_failed"
  let validGoal ← elabType (← `((1 : real) equals 1))
  expectMathDiagnostic (← `(algebra [1])) validGoal "dsl.invalid_algebra_input"
  expectMathDiagnostic (← `(differentiate [1])) validGoal "dsl.invalid_calculus_input"
  let quotientGoal ← elabType (← `(forall (value : real), value / value equals 1))
  expectMathDiagnostic (← `(algebra [])) quotientGoal "dsl.algebra_failed"

end Diagnostics

proof_fill proof_theorem repairedPolynomial(value : real)
    returns((value + 1) ^ 2 equals value ^ 2 + 2 * value + 1) {
  solve expansion : (value + 1) ^ 2 equals value ^ 2 + 2 * value + 1 from hole;
  return expansion;
} with {
  at [0] from algebra [];
}

#check_proof_axioms expandFunction
#check_proof_axioms polynomialConsequence
#check_proof_axioms cancelPositive
#check_proof_axioms realWitness
#check_proof_axioms identityDerivative
#check_proof_axioms constantDerivative
#check_proof_axioms productDerivative
#check_proof_axioms logDerivative
#check_proof_axioms quotientDerivative
#check_proof_axioms repairedPolynomial

end MathTests
