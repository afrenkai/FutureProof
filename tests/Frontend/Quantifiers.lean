import FutureProof

open FutureProof

namespace QuantifierTests

proof_theorem groupedUniversal()
    returns(forall (first : nat, second : nat), first + second equals first + second) {
  return lambda (first : nat, second : nat): same(first + second);
}

proof_theorem dependentUniversal()
    returns(forall (length : nat, values : vec<nat, length>), values equals values) {
  return lambda (length : nat, values : vec<nat, length>): same(values);
}

proof_theorem groupedExistential()
    returns(exists (first : nat, second : nat), first + second equals 3) {
  return witness(1, witness(2, same(3)));
}

proof_theorem dependentExistential()
    returns(exists (length : nat, values : vec<nat, length>), length equals 1) {
  return witness(1, witness(vec<7>, same(1)));
}

proof_theorem threeParameters()
    returns(forall (first : nat, second : nat, third : nat), first + second + third equals first + second + third) {
  return lambda (first : nat, second : nat, third : nat): same(first + second + third);
}

#check_proof_axioms groupedUniversal
#check_proof_axioms dependentUniversal
#check_proof_axioms groupedExistential
#check_proof_axioms dependentExistential
#check_proof_axioms threeParameters


proof_theorem groupedImplicit()
    returns(forall (implicit first : nat, implicit second : nat), first + second equals first + second) {
  return lambda (implicit first : nat, implicit second : nat): same(first + second);
}

proof_theorem groupedDependentImplicit()
    returns(forall (implicit length : nat, values : vec<nat, length>), values equals values) {
  return lambda (implicit length : nat, values : vec<nat, length>): same(values);
}

proof_theorem groupedInterfaces()
    returns(forall (implicit element : Type, requires equality : BEq(element), value : element),
      (value == value) equals (value == value)) {
  return lambda (implicit element : Type, requires equality : BEq(element), value : element): same(value == value);
}

#check_proof_axioms groupedImplicit
#check_proof_axioms groupedDependentImplicit
#check_proof_axioms groupedInterfaces


open Lean Elab Term Meta

run_cmd Command.liftTermElabM do
  let samples : Array (Name × Array BinderInfo) := #[
    (`groupedImplicit, #[.implicit, .implicit]),
    (`groupedDependentImplicit, #[.implicit, .default]),
    (`groupedInterfaces, #[.implicit, .instImplicit, .default])
  ]
  for (name, expectedBinders) in samples do
    let declaration ← getConstInfo (`QuantifierTests ++ name)
    forallTelescopeReducing declaration.type fun parameters result => do
      discard <| pure result
      let actualBinders ← parameters.mapM fun parameter => return (← parameter.fvarId!.getDecl).binderInfo
      unless actualBinders == expectedBinders do
        throwError "grouped quantifiers changed parameter visibility: {name}"
    let rendered ← diagnosticExpression declaration.type
    let .ok source := Parser.runParserCategory (← getEnv) `term rendered
      | throwError "grouped quantifier type is not readable FutureProof: {rendered}"
    let restored ← ensureComplete source (← Term.elabType source)
    unless ← isDefEq restored declaration.type do
      throwError "grouped quantifier display changed its type: {rendered}"

end QuantifierTests
