import Backend.CallableTypes
open Lean Elab Term Meta FutureProof
namespace ZeroArgumentTests

fn number() returns(nat) { return 3; }
fn immediate() returns(nat) {
  const callback = lambda: 4;
  return callback();
}
fn parenthesized() returns(nat) {
  const callback = lambda(): 5;
  return callback();
}
example : immediate() equals 4 := rfl
example : parenthesized() equals 5 := rfl
example : (lambda: 6)() equals 6 := rfl
example : (lambda(): 7)() equals 7 := rfl

fn closures(offset : nat) returns(nat) {
  const callbacks = [lambda: offset + 1, lambda(): offset + 2];
  return callbacks[0]() + callbacks[1]();
}
example : closures(3) equals 9 := rfl

fn arrayCallbacks() returns(nat) {
  const callbacks = #[lambda: 2, lambda(): 4];
  return callbacks[0]() + callbacks[1]();
}
example : arrayCallbacks() equals 6 := rfl

fn optionalCallback() returns(nat) {
  const callback = some(lambda: 3);
  return callback.getD(lambda: 4)();
}
example : optionalCallback() equals 3 := rfl

fn mappedCallbacks() returns(nat) {
  const callbacks = [1, 2].map(lambda value: lambda: value + 1);
  return callbacks[0]() + callbacks[1]();
}
example : mappedCallbacks() equals 5 := rfl

fn nestedClosure() returns(nat) {
  const callback = lambda: lambda: 8;
  return callback()();
}
example : nestedClosure() equals 8 := rfl

proof_theorem delayedEvidence(p : prop, evidence : p) returns(p) {
  const callback : fn() returns(p) from lambda: evidence;
  return callback();
}

fn makeCounter(counter : IO.Ref nat) returns(fn() returns(io[nat])) {
  return lambda: counter.modifyGet(lambda value: (value + 1, value + 1));
}

def verifyDeferredCounter : IO Unit := do
  let counter ← IO.mkRef 0
  let callback := makeCounter(counter)
  let before ← counter.get
  unless before == 0 do throw (IO.userError "Constructing a closure executed its action")
  let action := callback()
  let deferred ← counter.get
  unless deferred == 0 do throw (IO.userError "Constructing an I/O action executed it")
  let first ← action
  let second ← callback()
  unless first == 1 && second == 2 do throw (IO.userError "Calling the closure did not create the expected actions")
#eval verifyDeferredCounter

run_cmd do
  DeclarationPlanningTests.rejectsText "fn mixedFunctionsAndNumbers() returns(nat) { const callbacks = [ZeroArgumentTests.number, (3 : nat)]; return callbacks[1](); }"
    `ZeroArgumentTests.mixedFunctionsAndNumbers "dsl.type_mismatch"
  DeclarationPlanningTests.rejectsText "fn missingCall() returns(nat) { return ZeroArgumentTests.number; }"
    `ZeroArgumentTests.missingCall "dsl.call_required"
  unless (← collectAxioms ``delayedEvidence).isEmpty do
    throwError "A delayed proof introduced an axiom"

run_cmd Lean.Elab.Command.liftTermElabM do
  let signature := (← getConstInfo ``number).type
  if ← isDefEq signature (mkConst ``Nat) then
    throwError "A function has the same kernel type as its returned data"
  unless (← diagnosticExpression signature) == "fn() returns(nat)" do
    throwError "The invocation argument leaked into a displayed function type"

proof_fill
fn repairedClosure() returns(fn() returns(nat)) {
  return lambda: proof { return hole; };
} with { at [0, 0, 0] from 9; }
example : repairedClosure()() equals 9 := rfl

run_cmd do
  let draft ← DeclarationPlanningTests.inspectText "fn pendingClosure() returns(fn() returns(nat)) { return lambda: proof { return hole; }; }"
  unless !draft.complete && draft.nodes.any (fun node => node.status == .open && node.goal == "nat") do
    throwError "An empty closure lost its typed proof hole"
  for node in draft.nodes do
    unless (node.goal.splitOn "Unit").length == 1 do
      throwError "An invocation argument leaked into a displayed goal"
    for fact in node.context do
      if fact.name.startsWith "invocation" then
        throwError "An invocation argument leaked into available facts"

fn explicitUnit(token : Unit) returns(nat) { return 5; }
fn storedUnitParameter() returns(nat) {
  const callbacks = [lambda (token : Unit): 6];
  return callbacks[0](());
}
example : explicitUnit(()) equals 5 := rfl
example : storedUnitParameter() equals 6 := rfl

run_cmd do
  DeclarationPlanningTests.rejectsText "fn differentCallGroups() returns(nat) { const callbacks = [lambda: 3, lambda (token : Unit): 4]; return callbacks[0](); }"
    `ZeroArgumentTests.differentCallGroups "dsl.function_shape"
  DeclarationPlanningTests.rejectsText "fn missingUnitArgument() returns(nat) { return ZeroArgumentTests.explicitUnit(); }"
    `ZeroArgumentTests.missingUnitArgument "dsl.argument_count"
  DeclarationPlanningTests.rejectsText "fn invalidIndex() returns(nat) { const callbacks = [lambda: 3]; return callbacks[1](); }"
    `ZeroArgumentTests.invalidIndex "dsl.index_bounds"
  DeclarationPlanningTests.rejectsText "fn escapedDependency() returns(nat) { const callbacks = [0, 1].map(lambda count: lambda: Vector.replicate(count, 3)); return 0; }"
    `ZeroArgumentTests.escapedDependency "dsl.type_mismatch"

fn triangularFactory() returns(fn(nat) returns(nat)) {
  const base : nat from 0;
  return lambda (value : nat): match (value) {
    case 0 { return base; }
    case Nat.succ(previous) { return previous + triangularFactory()(previous); }
  };
}
example : triangularFactory()(4) equals 6 := rfl
run_cmd do
  let rejected ← DeclarationPlanningTests.inspectText "fn loops() returns(nat) { return loops(); }"
  unless !rejected.complete && !rejected.declarationChecked do
    throwError "A nonterminating zero-argument function was accepted"
  let diagnostic := rejected.nodes[rejected.result]!.diagnostic.getD Json.null
  let .ok code := diagnostic.getObjValAs? String "code"
    | throwError "A termination diagnostic has no code"
  unless code == "dsl.termination" do
    throwError "A recursive empty function lost its termination diagnostic"
  if (diagnostic.compress.splitOn "invocation").length != 1 || (diagnostic.compress.splitOn "Unit").length != 1 then
    throwError "A hidden invocation argument leaked into a termination error: {diagnostic}"

end ZeroArgumentTests
