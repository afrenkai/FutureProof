import Frontend.ScopedDeclarations
import Frontend.Diagnostics
open Lean Elab Term Meta FutureProof FutureProof.Planning
set_option Elab.async false

namespace InterfaceDiagnosticTests

interface Display(element : Type) { render : fn(element) returns(str); }
fn showMissing(implicit element : Type, requires renderer : Display(element), value : element) returns(str) {
  return renderer.render(value);
}

interface Select(element : Type, selected : outParam(Type)) { choose : fn(element) returns(selected); }
fn selectMissing(implicit element : Type, implicit selected : Type, requires selector : Select(element, selected), value : element) returns(selected) {
  return selector.choose(value);
}

def expectRequirement (source : Term) (expected : Option Expr) (required : String)
    (code : String := "dsl.missing_implementation") : TermElabM Diagnostic :=
  withOptions (fun options => futureproof.backendErrors.set (futureproof.diagnosticsJson.set options true) false) do
    let caught ← try
      withDiagnostic "interface test" source expected do
        withoutErrToSorry do
          discard <| ensureComplete source (← elabTermEnsuringType source expected)
      pure (none : Option Exception)
    catch error =>
      if error matches .internal .. then throw error
      pure (some error)
    let some error := caught | throwError "a missing interface implementation was accepted"
    let .ok json := Json.parse (← error.toMessageData.toString) | throwError "the interface diagnostic is not JSON"
    let .ok diagnostic := (fromJson? json : Except String Diagnostic) | throwError "the interface diagnostic is incomplete"
    unless diagnostic.code == code && diagnostic.requiredInterface == some required &&
        diagnostic.expectedType == (← expected.mapM (fun goal => liftM (diagnosticExpression goal))) && diagnostic.backend.isNone do
      throwError "the diagnostic lost the interface, expected result, or backend boundary: {json}"
    unless diagnosticContains diagnostic.render s!"Required implementation: {required}" &&
        !diagnosticContains diagnostic.render "failed to synthesize" do
      throwError "the human diagnostic hid the implementation requirement or exposed Lean"
    return diagnostic

run_cmd Command.liftTermElabM do
  discard <| expectRequirement (← `(showMissing(3))) (some (mkConst ``String)) "InterfaceDiagnosticTests.Display(nat)"
  discard <| expectRequirement (← `(showMissing(([some(1)] : list[optional[nat]])))) (some (mkConst ``String))
    "InterfaceDiagnosticTests.Display(list[optional[nat]])"
  discard <| expectRequirement (← `(showMissing([]))) (some (mkConst ``String))
    "InterfaceDiagnosticTests.Display(list[unresolved])" "dsl.type_annotation_required"
  discard <| expectRequirement (← `(selectMissing(3))) none "InterfaceDiagnosticTests.Select(nat, unresolved)"
  let callback ← elabType (← `(fn(nat) returns(str)))
  discard <| expectRequirement (← `(showMissing)) (some callback) "InterfaceDiagnosticTests.Display(nat)"
  withLocalDeclD `element (mkSort (.succ .zero)) fun element =>
    withLocalDeclD `value element fun value => do
      let valueSource := mkIdent (← value.fvarId!.getDecl).userName
      let diagnostic ← expectRequirement (← `(showMissing($valueSource:ident))) (some (mkConst ``String)) "InterfaceDiagnosticTests.Display(element)"
      unless diagnostic.context.any (fun binding => binding.name == "element" && binding.type == "Type") &&
          diagnostic.context.any (fun binding => binding.name == "value" && binding.type == "element") do
        throwError "an interface diagnostic lost its local type or value"

run_cmd do
  let draft ← DeclarationHeaderTests.inspectText
    "fn failedFormat(values : list[optional[nat]]) returns(str) { return showMissing(values); }"
  unless !draft.complete && draft.nodes.any (fun node => node.status == .failed && node.goal == "str" &&
      node.diagnostic.any (fun diagnostic => (diagnostic.getObjValAs? String "requiredInterface").toOption ==
        some "InterfaceDiagnosticTests.Display(list[optional[nat]])")) do
    throwError "draft inspection lost the implementation requirement"
  for node in draft.nodes do
    if let some details := node.diagnostic then
      unless (details.getObjValAs? Nat "line").toOption == some node.line &&
          (details.getObjValAs? Nat "column").toOption == some node.column do
        throwError "an interface diagnostic did not point to its failed expression"
  unless diagnosticContains draft.render "Problem (dsl.missing_implementation)" &&
      diagnosticContains draft.render "Required implementation: InterfaceDiagnosticTests.Display(list[optional[nat]])" &&
      diagnosticContains draft.render "Hint: Pass a matching implementation" && !diagnosticContains draft.render "synthesize" do
    throwError "the human draft did not explain its failed step"

fn explicitDisplay(value : nat) returns(str) {
  const renderer : Display(nat) from Display(nat)(render = lambda item: "explicit");
  return showMissing(value, renderer = renderer);
}
#check_proof_axioms explicitDisplay

fn parameterDisplay(requires renderer : Display(nat), value : nat) returns(str) {
  return showMissing(value);
}
#check_proof_axioms parameterDisplay

proof_fill
fn repairedDisplay(value : nat) returns(str) { return showMissing(value); }
with { return from showMissing(value, renderer = Display(nat)(render = lambda item: "repaired")); }
#check_proof_axioms repairedDisplay

proof_theorem displayWorks(value : nat) returns(
    explicitDisplay(value) equals "explicit" and repairedDisplay(value) equals "repaired") {
  return derive { all { reflexive; reflexive; } };
}
#check_proof_axioms displayWorks

proof_theorem parameterDisplayWorks(requires renderer : Display(nat), value : nat)
    returns(parameterDisplay(value) equals renderer.render(value)) { reflexive }
#check_proof_axioms parameterDisplayWorks

section
local impl localDisplay() returns(Display(nat)) { return Display(nat)(render = lambda item: "local"); }
proof_theorem localDisplayWorks(value : nat) returns(showMissing(value) equals "local") { reflexive }
#check_proof_axioms localDisplayWorks
end

run_cmd Command.liftTermElabM do
  discard <| expectRequirement (← `(showMissing(3))) (some (mkConst ``String)) "InterfaceDiagnosticTests.Display(nat)"
  let source ← `(3)
  let .ok json := Json.parse (← withOptions (fun options => futureproof.diagnosticsJson.set options true) do
    let translated ← diagnosticException "test" source (some (mkConst ``Nat)) (.error source "failed to synthesize ordinary value")
    translated.toMessageData.toString) | throwError "a fallback diagnostic is not JSON"
  unless (json.getObjValAs? String "code").toOption == some "dsl.proof_failed" &&
      (json.getObjValAs? String "requiredInterface").toOption.isNone do
    throwError "ordinary synthesis was mistaken for interface resolution"

section
interface SearchLoop(index : nat) {}
local impl searchStep(implicit index : nat, requires next : SearchLoop(index + 1)) returns(SearchLoop(index)) {
  return SearchLoop(index)();
}
run_cmd Command.liftTermElabM do
  withOptions (fun options => synthInstance.maxHeartbeats.set options 1) do
    let requirement ← elabType (← `(SearchLoop(0)))
    DiagnosticTests.expectResource "using" (discard <| synthInstance requirement)
end

end InterfaceDiagnosticTests
