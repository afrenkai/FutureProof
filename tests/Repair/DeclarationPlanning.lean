import Backend.Interfaces
import Repair.NestedPlanning

open Lean Elab Term Meta FutureProof FutureProof.Planning

namespace DeclarationPlanningTests

def inspectText (text : String) : Command.CommandElabM Draft := do
  let .ok declaration := Parser.runParserCategory (← getEnv) `command text
    | throwError "draft fixture could not be parsed"
  let source ← liftMacroM (parseSource declaration)
  let draft ← FutureProof.Planning.inspectSource source
  if (← getEnv).contains ((← getCurrNamespace) ++ source.name.getId) then
    throwError "draft inspection exported its declaration"
  return draft

run_cmd do
  let draft ← inspectText "fn dataDraft(value : nat, extra : nat = 2) returns(nat) { return hole; }"
  unless !draft.complete && !draft.declarationChecked && draft.declarationKind == "function" &&
      draft.nodes[0]!.goal == "nat" &&
      draft.nodes[0]!.context.any (fun fact => fact.name == "value" && fact.type == "nat") do
    throwError "data function draft lost its goal or parameter context"
  let finished ← inspectText "fn finishedData(value : nat) returns(nat) { return value + 1; }"
  unless finished.complete && finished.declarationChecked do
    throwError "a complete data function did not pass declaration validation"
  let typeFunction ← inspectText "fn finishedType() returns(Type) { return list[nat]; }"
  unless typeFunction.complete && typeFunction.declarationChecked do
    throwError "a type-returning function could not be inspected"

run_cmd do
  let draft ← inspectText "fn recursiveDraft(values : list[nat]) returns(nat) { return match (values) { case [] { return hole; } case [head, *tail] { return head + recursiveDraft(tail); } }; }"
  let openNodes := draft.nodes.filter (fun node => node.status == .open)
  unless !draft.complete && openNodes.size == 1 && openNodes[0]!.goal == "nat" &&
      openNodes[0]!.context.any (fun fact => fact.name == "recursiveDraft" && fact.isRecursive) do
    throwError "a recursive draft lost its provisional function signature"
  let finished ← inspectText "fn finishedSum(values : list[nat]) returns(nat) { return match (values) { case [] { return 0; } case [head, *tail] { return head + finishedSum(tail); } }; }"
  unless finished.complete && finished.declarationChecked do
    throwError "a terminating recursive draft did not pass final validation: {(toJson finished).compress}"
  let loops ← inspectText "fn loops(value : nat) returns(nat) { return loops(value); }"
  let some diagnostic := loops.nodes[loops.result]!.diagnostic
    | throwError "a nonterminating draft has no diagnostic"
  let .ok code := diagnostic.getObjValAs? String "code" | throwError "termination diagnostic has no code"
  unless !loops.complete && !loops.declarationChecked && loops.nodes[loops.result]!.status == .failed &&
      code == "dsl.termination" do
    throwError "a recursive assumption bypassed termination checking: {(toJson loops).compress}"

proof_fill
fn repairedSum(values : list[nat]) returns(nat) {
  return match (values) {
    case [] { return hole; }
    case [head, *tail] { return head + repairedSum(tail); }
  };
} with { at [0, 0, 0] from 0; }

example : repairedSum([1, 2, 3]) equals 6 := rfl

proof_fill
fn repairedParameters(implicit element : Type, requires addition : Add(element), value : element,
    transform : fn(element) returns(element) = lambda item: item) returns(element) {
  const twice : element from hole;
  return transform(twice);
} with { twice from value + value; }

example : repairedParameters(3) equals 6 := rfl
example : repairedParameters(3, transform = lambda value: value + 1) equals 7 := rfl

proof_fill
fn repairedLambda() returns(fn(nat) returns(nat)) {
  return lambda (value : nat): proof { return hole; };
} with { at [0, 0, 0] from value + 1; }

example : repairedLambda()(3) equals 4 := rfl

interface DraftLaw { value : nat; law : value equals value; }

def expectNoDraftInstance : Command.CommandElabM Unit := do
  let result ← Command.liftTermElabM <| trySynthInstance (mkConst ``DraftLaw)
  unless result matches .none do throwError "draft inspection registered an interface implementation"

run_cmd do
  let unfinished ← inspectText "impl unfinishedLaw() returns(DraftLaw) { return DraftLaw(value = 3, law = hole); }"
  unless unfinished.declarationKind == "implementation" && !unfinished.isLocal && !unfinished.complete &&
      unfinished.nodes.any (fun node => node.status == .open && node.goal == "(3 equals 3)") do
    throwError "implementation inspection lost a typed law hole: {(toJson unfinished).compress}"
  expectNoDraftInstance
  let finished ← inspectText "impl finishedLaw() returns(DraftLaw) { return DraftLaw(value = 3, law = same(3)); }"
  unless finished.complete && finished.declarationChecked do
    throwError "a completed implementation did not pass final validation"
  expectNoDraftInstance
  let localDraft ← inspectText "local impl localLaw() returns(DraftLaw) { return DraftLaw(value = 5, law = same(5)); }"
  unless localDraft.isLocal && localDraft.complete && localDraft.declarationChecked &&
      localDraft.declarationKind == "implementation" do
    throwError "local implementation draft lost its scope"
  expectNoDraftInstance

proof_fill
impl repairedLaw() returns(DraftLaw) {
  return DraftLaw(value = 3, law = hole);
} with { at [0, 0, 0] from same(3); }

example : DraftLaw.value equals 3 := rfl

section
proof_fill
local impl repairedLocalLaw() returns(DraftLaw) {
  return DraftLaw(value = 5, law = hole);
} with { at [0, 0, 0] from same(5); }

example : DraftLaw.value equals 5 := rfl
end

example : DraftLaw.value equals 3 := rfl

def rejectsText (text : String) (name : Name) (code : String) : Command.CommandElabM Unit := do
  let .ok declaration := Parser.runParserCategory (← getEnv) `command text
    | throwError "rejection fixture could not be parsed"
  let messagesBefore := (← get).messages
  let failure ← try
    Command.elabCommand declaration
    pure none
  catch error =>
    if error.isInterrupt then throw error
    pure (some error)
  let emitted := (← get).messages.toArray
  let logged := (emitted.extract messagesBefore.toArray.size emitted.size).find? (fun message => message.severity == .error)
  modify fun state => {state with messages := messagesBefore}
  let failure := failure.or (logged.map fun message => Exception.error declaration message.data)
  let some error := failure | throwError "invalid repair was accepted: {name}"
  unless error.toMessageData.hasTag (· == `FutureProof.diagnostic) &&
      diagnosticContains (← error.toMessageData.toString) code do
    throwError "expected {code} for {name}: {error.toMessageData}"
  if (← getEnv).contains ((← getCurrNamespace) ++ name) then
    throwError "a failed repair exported its declaration: {name}"

run_cmd do
  rejectsText "#proof_plan impl nonInterface() returns(nat) { return hole; }" `nonInterface "dsl.interface_required"
  rejectsText "proof_fill fn failedFunction() returns(nat) { return hole; } with { return from True.intro; }"
    `failedFunction "dsl.type_mismatch"
  rejectsText "proof_fill fn failedRecursion(value : nat) returns(nat) { return hole; } with { return from failedRecursion(value); }"
    `failedRecursion "dsl.termination"
  rejectsText "proof_fill impl failedLaw() returns(DraftLaw) { return DraftLaw(value = 3, law = hole); } with { at [0, 0, 0] from True.intro; }"
    `failedLaw "dsl.type_mismatch"

run_cmd do
  for name in #[`DeclarationPlanningTests.repairedLaw, `DeclarationPlanningTests.repairedLocalLaw] do
    unless (← Lean.collectAxioms name).isEmpty do throwError "a repaired law introduced an axiom"

end DeclarationPlanningTests
