import Frontend.InterfaceDiagnostics

open Lean Elab Term Meta FutureProof
set_option Elab.async false

namespace OperatorDiagnosticTests

struct Token { value : nat; }

def expectBuiltin (source : Term) (expected : Option Expr) (code message : String)
    (includeBackend : Bool := false)
    : TermElabM Diagnostic :=
  withOptions (fun options => futureproof.backendErrors.set (futureproof.diagnosticsJson.set options true) includeBackend) do
    let caught ← try
      withDiagnostic "operator test" source expected do
        withoutErrToSorry do
          discard <| ensureComplete source (← elabTermEnsuringType source expected)
      pure (none : Option Exception)
    catch error =>
      if error matches .internal .. then throw error
      pure (some error)
    let some error := caught | throwError "an unsupported operation was accepted"
    let .ok json := Json.parse (← error.toMessageData.toString)
      | throwError "the operator diagnostic is not JSON"
    let .ok diagnostic := (fromJson? json : Except String Diagnostic)
      | throwError "the operator diagnostic is incomplete"
    unless diagnostic.code == code && diagnosticContains diagnostic.message message &&
        diagnostic.requiredInterface.isNone && diagnostic.backend.isSome == includeBackend &&
        diagnostic.expectedType == (← expected.mapM (fun goal => liftM (diagnosticExpression goal))) do
      throwError "an operator diagnostic lost its meaning or exposed an internal interface: {json}"
    for internalName in #["HAdd", "HSub", "HMul", "HDiv", "HMod", "HPow", "HAppend", "Neg(", "OfNat", "failed to synthesize"] do
      if !includeBackend && diagnosticContains diagnostic.render internalName then
        throwError "a backend operator name escaped: {diagnostic.render}"
    return diagnostic

run_cmd Command.liftTermElabM do
  let token : Expr := mkConst ``Token
  withLocalDeclD `left token fun left =>
    withLocalDeclD `right token fun right => do
      let leftSource := mkIdent (← left.fvarId!.getDecl).userName
      let rightSource := mkIdent (← right.fvarId!.getDecl).userName
      for entry in #[
        ((← `($leftSource:ident + $rightSource:ident)), "+"),
        ((← `($leftSource:ident - $rightSource:ident)), "-"),
        ((← `($leftSource:ident * $rightSource:ident)), "*"),
        ((← `($leftSource:ident / $rightSource:ident)), "/"),
        ((← `($leftSource:ident % $rightSource:ident)), "%"),
        ((← `($leftSource:ident ^ $rightSource:ident)), "^"),
        ((← `($leftSource:ident ++ $rightSource:ident)), "++"),
        ((← `($leftSource:ident &&& $rightSource:ident)), "&&&"),
        ((← `($leftSource:ident ||| $rightSource:ident)), "|||"),
        ((← `($leftSource:ident ^^^ $rightSource:ident)), "^^^"),
        ((← `($leftSource:ident <<< $rightSource:ident)), "<<<"),
        ((← `($leftSource:ident >>> $rightSource:ident)), ">>>")
      ] do
        let diagnostic ← expectBuiltin entry.1 (some token) "dsl.unsupported_operation"
          s!"The {entry.2} operator is not defined for OperatorDiagnosticTests.Token and OperatorDiagnosticTests.Token."
        unless diagnostic.context.any (fun binding => binding.name == "left" && binding.type == "OperatorDiagnosticTests.Token") do
          throwError "an operator diagnostic lost its input context"
      discard <| expectBuiltin (← `(-$leftSource:ident)) (some token) "dsl.unsupported_operation" "The unary - operator"
      discard <| expectBuiltin (← `($leftSource:ident < $rightSource:ident)) (some (mkSort .zero)) "dsl.unsupported_operation" "The < operator"
      discard <| expectBuiltin (← `($leftSource:ident <= $rightSource:ident)) (some (mkSort .zero)) "dsl.unsupported_operation" "The <= operator"
      discard <| expectBuiltin (← `($leftSource:ident == $rightSource:ident)) (some (mkConst ``Bool)) "dsl.unsupported_operation" "The == operator"
  discard <| expectBuiltin (← `(7)) (some (mkConst ``Bool)) "dsl.type_mismatch" "Numeric literal 7 cannot be used as bool."
  let backend ← expectBuiltin (← `(7)) (some (mkConst ``Bool)) "dsl.type_mismatch" "Numeric literal 7 cannot be used as bool." true
  unless backend.backend.any (fun detail => diagnosticContains detail "OfNat") do
    throwError "explicit backend details were lost"
  discard <| expectBuiltin (← `([] + [])) none "dsl.type_annotation_required" "input types are not specific enough"

run_cmd do
  let draft ← DeclarationPlanningTests.inspectText
    "fn repairAddition(value : bool) returns(bool) { return value + value; }"
  unless !draft.complete && draft.nodes.any (fun node => node.status == .failed &&
      node.diagnostic.any (fun diagnostic =>
        (diagnostic.getObjValAs? String "code").toOption == some "dsl.unsupported_operation" &&
        (diagnostic.getObjValAs? String "message").toOption ==
          some "The + operator is not defined for bool and bool.")) do
    throwError "repair inspection lost the readable operator diagnostic"
  DeclarationPlanningTests.rejectsText
    "fn invalidAddition(value : bool) returns(bool) { return value + value; }"
    `invalidAddition "dsl.unsupported_operation"
  DeclarationPlanningTests.rejectsText
    "fn invalidNumeral() returns(bool) { return 7; }"
    `invalidNumeral "dsl.type_mismatch"

proof_fill
fn fixedAddition(value : bool) returns(bool) { return value + value; }
with { return from value; }

proof_fill
fn fixedNumeral() returns(bool) { return 7; }
with { return from true; }

proof_theorem repairedOperators(value : bool) returns(
    fixedAddition(value) equals value and fixedNumeral() equals true) {
  return derive { all { reflexive; reflexive; } };
}
#check_proof_axioms fixedAddition
#check_proof_axioms fixedNumeral
#check_proof_axioms repairedOperators

end OperatorDiagnosticTests
