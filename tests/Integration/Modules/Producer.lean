module

public import FutureProof.Math
public import FutureProof.Math.Measure

use FutureProof;

exports {
scope ModuleProducer {

struct Box {
  value : nat;
}

fn identityValue(implicit element : Type, value : element) returns(element) {
  return value;
}

fn boxValue(value : nat) returns(Box) {
  return Box(value = value);
}

proof_fill
fn repairedValue(value : nat) returns(nat) { return hole; }
with { return from value; }

proof_theorem incrementPositive(value : nat) returns(identityValue(value) + 1 > 0) {
  return derive { arithmetic [identityValue] };
}

proof_theorem squareExpansion(value : real) returns(
    (value + 1) ^ 2 equals value ^ 2 + 2 * value + 1) {
  return algebra [];
}

#check_proof_axioms identityValue
#check_proof_axioms boxValue
#check_proof_axioms repairedValue
#check_proof_axioms incrementPositive
#check_proof_axioms squareExpansion

}
}
