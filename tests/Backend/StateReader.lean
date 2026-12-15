import Backend.Effects

open Lean Elab Term Meta FutureProof FutureProof.Planning DeclarationPlanningTests

namespace StateReaderTests

universes(u);

fn bump(amount : nat) returns(state[nat, nat]) {
  return transition(lambda current: tuple(current + amount, current + amount));
}

fn stateFlow(first : nat, second : nat) returns(state[nat, nat]) {
  return bump(first).bind(lambda firstValue:
    bump(second).map(lambda secondValue: firstValue + secondValue));
}

fn readOffset(amount : nat) returns(reader[nat, nat]) {
  return reading(lambda environment: environment + amount);
}

fn readerFlow(amount : nat) returns(reader[nat, nat]) {
  return readOffset(amount).bind(lambda firstValue: readOffset(firstValue));
}

proof_theorem transitionResult(implicit store : type_at(u), implicit value : type_at(u),
    operation : fn(store) returns(tuple(value, store)), initial : store)
    returns(runState(transition(operation), initial) equals operation(initial)) {
  return same(operation(initial));
}

proof_theorem readingResult(implicit environment : type_at(u), implicit value : type_at(u),
    project : fn(environment) returns(value), context : environment)
    returns(runReader(reading(project), context) equals project(context)) {
  return same(project(context));
}

proof_theorem stateOrder(initial : nat, first : nat, second : nat) returns(
    runState(stateFlow(first, second), initial) equals
      tuple((initial + first) + ((initial + first) + second), (initial + first) + second)) {
  return same(tuple((initial + first) + ((initial + first) + second), (initial + first) + second));
}

proof_theorem readerEnvironment(initial : nat, amount : nat) returns(
    runReader(readerFlow(amount), initial) equals initial + (initial + amount)) {
  return same(initial + (initial + amount));
}

proof_fill
fn repairedState() returns(state[nat, nat]) {
  return hole;
} with { return from transition(lambda current: tuple(current + 1, current + 1)); }

proof_fill
fn repairedReader() returns(reader[nat, nat]) {
  return hole;
} with { return from reading(lambda environment: environment + 2); }

proof_theorem repairedActions() returns(
    runState(repairedState(), 3) equals tuple(4, 4) and
    runReader(repairedReader(), 3) equals 5) {
  return both(same(tuple(4, 4)), same(5));
}

run_cmd Command.liftTermElabM do
  for source in #[
      (← `(state[nat, nat])),
      (← `(StateM Nat Nat)),
      (← `(StateT Nat Id Nat))] do
    let type ← elabType source
    let printed ← diagnosticExpression type
    unless printed == "state[nat, nat]" do throwError "state display lost its type: {printed}"
    let parsed ← ofExcept <| Parser.runParserCategory (← getEnv) `term printed
    unless ← isDefEq type (← elabType parsed) do throwError "state display changed its type"
  for source in #[
      (← `(reader[nat, str])),
      (← `(ReaderM Nat String)),
      (← `(ReaderT Nat Id String))] do
    let type ← elabType source
    let printed ← diagnosticExpression type
    unless printed == "reader[nat, str]" do throwError "reader display lost its type: {printed}"
    let parsed ← ofExcept <| Parser.runParserCategory (← getEnv) `term printed
    unless ← isDefEq type (← elabType parsed) do throwError "reader display changed its type"
  for source in #[(← `(StateT Nat IO Nat)), (← `(ReaderT Nat IO Nat))] do
    let printed ← diagnosticExpression (← elabType source)
    if printed.startsWith "state[" || printed.startsWith "reader[" then
      throwError "an I/O transformer was displayed as a pure action: {printed}"

run_cmd do
  let stateDraft ← inspectText "fn stateDraft() returns(state[nat, nat]) { return hole; }"
  unless stateDraft.goal == "state[nat, nat]" && stateDraft.nodes[0]!.goal == "state[nat, nat]" do
    throwError "state repair did not retain its readable type"
  let readerDraft ← inspectText "fn readerDraft() returns(reader[nat, str]) { return hole; }"
  unless readerDraft.goal == "reader[nat, str]" do throwError "reader repair lost its type"
  rejectsText "fn missingStateType() returns(state[nat]) { return hole; }" `missingStateType "dsl.type_syntax"
  rejectsText "fn missingReaderType() returns(reader[nat]) { return hole; }" `missingReaderType "dsl.type_syntax"
  rejectsText "fn wrongState() returns(state[nat, nat]) { return 3; }" `wrongState "dsl.type_mismatch"
  rejectsText "fn wrongStateValue() returns(state[nat, nat]) { return transition(lambda current: tuple(\"bad\", current)); }" `wrongStateValue "dsl.type_mismatch"
  rejectsText "fn wrongReader() returns(reader[nat, nat]) { return reading(lambda environment: \"bad\"); }" `wrongReader "dsl.type_mismatch"

#check_proof_axioms bump
#check_proof_axioms stateFlow
#check_proof_axioms readOffset
#check_proof_axioms readerFlow
#check_proof_axioms transitionResult
#check_proof_axioms readingResult
#check_proof_axioms stateOrder
#check_proof_axioms readerEnvironment
#check_proof_axioms repairedState
#check_proof_axioms repairedReader
#check_proof_axioms repairedActions

end StateReaderTests
