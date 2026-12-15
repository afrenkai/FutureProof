import Repair.RepairPipeline

open Lean Elab Term Meta FutureProof FutureProof.Planning DraftTests DeclarationPlanningTests

namespace EffectTests

fn quotient(value : nat, divisor : nat) returns(result[nat, str]) {
  return if (divisor equals 0) { return failure("zero divisor"); }
    else { return success(value / divisor); };
}

example : quotient(6, 2).map(lambda value: value + 1) equals success(4) := rfl
example : quotient(6, 0).bind(lambda value: success(value + 1)) equals failure("zero divisor") := rfl

fn explain(value : result[nat, str]) returns(str) {
  return match (value) {
    case success(number) { return toString(number); }
    case failure(reason) { return reason; }
  };
}

example : explain(quotient(6, 2)) equals "3" := rfl
example : explain(quotient(6, 0)) equals "zero divisor" := rfl
example : recover(quotient(6, 0), lambda reason: success(reason.length)) equals success(12) := rfl

proof_theorem successMap(implicit input : Type, implicit output : Type, implicit error : Type,
    value : input, transform : fn(input) returns(output))
    returns((success(value) : result[input, error]).map(transform) equals success(transform(value))) {
  return same(success(transform(value)));
}

proof_theorem failedBind(implicit input : Type, implicit output : Type, implicit error : Type,
    reason : error, transform : fn(input) returns(result[output, error]))
    returns((failure(reason) : result[input, error]).bind(transform) equals failure(reason)) {
  return same(failure(reason));
}

fn bump(amount : nat) returns(StateM(nat, nat)) {
  return lambda current: (current + amount, current + amount);
}

example : bump(1).bind(lambda first: bump(2).map(lambda second: first + second)).run(0)
    equals (4, 3) := rfl

fn readOffset(amount : nat) returns(ReaderM(nat, nat)) {
  return lambda environment: environment + amount;
}

example : readOffset(1).bind(lambda first: readOffset(first)).run(2) equals 5 := rfl

fn record(log : IO.Ref(list[nat]), value : nat) returns(io[nat]) {
  const action : io[Unit] from log.modify(lambda values: values ++ [value]);
  return action.map(lambda completed: value + 1);
}

fn recorded() returns(io[list[nat]]) {
  const source : io[IO.Ref(list[nat])] from IO.mkRef([]);
  return source.bind(lambda log:
    record(log, 1).bind(lambda first:
      record(log, first).bind(lambda second: log.get())));
}

/-- info: [1, 2] -/
#guard_msgs in
#eval recorded()

fn recovered() returns(io[nat]) {
  return recover((throw(IO.userError("failed")) : io[nat]), lambda error: pure(error.toString().length));
}

/-- info: 6 -/
#guard_msgs in
#eval recovered()

fn freshRef() returns(io[IO.Ref(nat)]) { return IO.mkRef(3); }
fn getRef(ref : IO.Ref(nat)) returns(io[nat]) { return ref.get(); }
fn pureValue() returns(io[nat]) { return pure(7); }
fn missingEvidence() returns(io[PLift(False)]) { return throw(IO.userError("no evidence")); }

proof_fill
fn repairedEffect() returns(io[nat]) {
  const source : io[nat] from pure(3);
  return source.bind(lambda value: hole);
} with { at [1, 0, 0] from pure(value + 1); }

/-- info: 4 -/
#guard_msgs in
#eval repairedEffect()

run_cmd do
  let draft ← DraftTests.inspectSource (← `(command|
    fn effectDraft() returns(io[nat]) { return hole; }))
  unless draft.goal == "io[nat]" && draft.nodes[0]!.goal == "io[nat]" && !draft.complete do
    throwError "I/O draft goals exposed their runtime representation: {(toJson draft).compress}"
  let draft ← DraftTests.inspectSource (← `(command|
    fn resultDraft() returns(result[nat, str]) { return hole; }))
  unless draft.goal == "result[nat, str]" do throwError "result draft goal lost its readable type"

run_cmd do
  rejectsText "fn badEffect() returns(io[nat]) { return (3 : nat); }" `badEffect "dsl.type_mismatch"
  rejectsText "fn badHandler() returns(result[nat, str]) { return failure((3 : nat)); }" `badHandler "dsl.type_mismatch"
  rejectsText "proof_fill proof_theorem notEvidence() returns(False) { return hole; } with { return from missingEvidence(); }" `notEvidence "dsl.type_mismatch"
  rejectsText "#proof_graph 3" `missingGraph "dsl.graph_syntax"
  for name in #[`EffectTests.successMap, `EffectTests.failedBind] do
    unless (← Lean.collectAxioms name).isEmpty do throwError "an effect law introduced an axiom"

run_cmd do
  let initialMessages := (← get).messages
  Command.elabCommand (← `(command| #proof_graph_json proof {
    const action : io[nat] from pure(3);
    return action;
  }))
  let emitted := (← get).messages.toArray
  let some message := emitted[initialMessages.toArray.size]? | throwError "missing effect graph"
  modify fun state => {state with messages := initialMessages}
  let .ok graph := Json.parse (← message.data.toString) | throwError "effect graph is not JSON"
  let .ok nodes := graph.getArr? | throwError "effect graph has no nodes"
  let .ok goal := nodes[0]!.getObjValAs? String "goal" | throwError "effect graph has no goal"
  unless goal == "io[nat]" do throwError "graph exposed the I/O runtime representation: {goal}"


run_cmd Command.liftTermElabM do
  for source in #[
    (← `(io[nat])),
    (← `(EIO IO.Error Nat)),
    (← `(EST IO.Error IO.RealWorld Nat))
  ] do
    let type ← elabType source
    unless (← diagnosticExpression type) == "io[nat]" do
      throwError "An equivalent I/O type exposed its runtime representation"
  for source in #[
    (← `(IO)),
    (← `(EIO IO.Error)),
    (← `(EST IO.Error IO.RealWorld))
  ] do
    let type ← elabTerm source none
    unless (← diagnosticExpression type) == "io" do
      throwError "An I/O type constructor exposed its runtime representation"
  for source in #[
    (← `(EIO String Nat)),
    (← `(EST IO.Error Nat Nat)),
    (← `(EST String IO.RealWorld Nat))
  ] do
    let type ← elabType source
    if (← diagnosticExpression type) == "io[nat]" then
      throwError "A different effect was displayed as an ordinary I/O action"

run_cmd do
  let draft ← inspectText "fn nestedEffectDraft() returns(io[nat]) { const action : io[nat] from pure(3); return action.bind(lambda value: hole); }"
  unless draft.nodes.any (fun node => node.status == .open && node.goal == "io[nat]") do
    throwError "A nested I/O hole lost its readable action type"
  for node in draft.nodes do
    unless node.goal == "io[nat]" do
      throwError "A nested I/O draft exposed its runtime goal: {node.goal}"
    for fact in node.context do
      if fact.name == "action" && fact.type != "io[nat]" then
        throwError "An I/O context exposed its runtime type"
  let rejected ← inspectText "fn badNestedAction() returns(io[nat]) { const action : io[nat] from pure(3); return action.bind(lambda value: (value + 1 : nat)); }"
  let some diagnostic := rejected.nodes.findSome? (fun node => node.diagnostic)
    | throwError "A failed I/O callback has no diagnostic"
  let .ok expected := diagnostic.getObjValAs? String "expectedType"
    | throwError "A failed I/O callback has no expected type"
  unless expected == "io[nat]" do
    throwError "An I/O error exposed its runtime type: {diagnostic}"

end EffectTests
