module

public import FutureProof.Frontend.Diagnostics.Rendering
public meta import FutureProof.Frontend.Diagnostics.Rendering

@[expose] public meta section

open Lean Elab Term Meta

namespace FutureProof

set_option linter.unusedVariables false in
partial def diagnosticParts (message : MessageData)
    (context? : Option MessageDataContext := none)
    (naming : NamingContext := { currNamespace := .anonymous, openDecls := [] }) : BaseIO (Array DiagnosticPart) := do
  match message with
  | .withContext context nested => diagnosticParts nested (some context) naming
  | .withNamingContext naming nested => diagnosticParts nested context? naming
  | .ofLazy thunk synthetic =>
      let dynamic ← thunk (context?.map (MessageData.mkPPContext naming))
      if let some nested := dynamic.get? MessageData then diagnosticParts nested context? naming else return #[]
  | .ofFormatWithInfos formatted =>
      for entry in formatted.infos.toArray do
        let expression? := match entry.2 with
          | .ofTermInfo info => some (info.expr, info.lctx)
          | .ofDelabTermInfo info => some (info.expr, info.lctx)
          | other => none
        if let some (expression, context) := expression? then return #[.expression expression context]
      return #[.text formatted.fmt.pretty]
  | .compose left right => return (← diagnosticParts left context? naming) ++ (← diagnosticParts right context? naming)
  | .tagged name nested =>
      if name == `FutureProof.expectedType then return #[.expectedType (← nested.toString)]
      if name == `FutureProof.actualType then return #[.actualType (← nested.toString)]
      diagnosticParts nested context? naming
  | .nest amount nested => diagnosticParts nested context? naming
  | .group nested => diagnosticParts nested context? naming
  | .ofWidget widget nested => diagnosticParts nested context? naming
  | .ofOriginatingSyntax source nested => diagnosticParts nested context? naming
  | other => return #[]

def diagnosticContains (text fragment : String) : Bool := (text.splitOn fragment).length > 1

def diagnosticRuntimeLimit (error : Exception) : Bool :=
  error.isRuntime || error.toMessageData.hasTag (fun tag =>
    tag == `runtime.maxHeartbeats || tag == `runtime.maxRecDepth)

def diagnosticInterfaceType? (requirement : Option InterfaceRequirement) : Option String :=
  (requirement.filter (fun entry => !entry.numeralInType && entry.builtin.isNone)).map (·.type)

def diagnosticTypes (message : MessageData) : MetaM (Option String × Option String) := do
  let mut expected? := none
  let mut actual? := none
  let mut label := ""
  for part in ← diagnosticParts message do
    match part with
    | .text text =>
        if diagnosticContains text "has type" then label := "actual"
        if diagnosticContains text "expected to have type" then label := "expected"
    | .expectedType value => expected? := some value
    | .actualType value => actual? := some value
    | .expression value context =>
        let rendered ← withLCtx context #[] <| diagnosticExpression value
        if label == "actual" then actual? := some rendered
        if label == "expected" then expected? := some rendered
        label := ""
  return (expected?, actual?)

set_option linter.unusedVariables false in
def diagnosticBuiltinRequirement? (className : Name) (arguments : Array Expr)
    : MetaM (Option BuiltinRequirement) := do
  if (className == ``GetElem || className == ``GetElem?) && arguments.size >= 2 then
    return some {
      code := "dsl.unsupported_operation"
      message := s!"Indexing {← diagnosticExpression arguments[0]!} with {← diagnosticExpression arguments[1]!} values is not defined."
      hint := "Use a supported index type; lists, arrays, and vectors use nat indices."
    }
  if className == ``OfNat && arguments.size == 2 then
    return some {
      code := "dsl.type_mismatch"
      message := s!"Numeric literal {← diagnosticExpression arguments[1]!} cannot be used as {← diagnosticExpression arguments[0]!}."
      hint := "Use a value of the expected type, or change the type annotation to a numeric type such as nat or int."
    }
  let operator : Option (String × Nat) := match className with
    | `HAdd => some ("+", 2)
    | `HSub => some ("-", 2)
    | `HMul => some ("*", 2)
    | `HDiv => some ("/", 2)
    | `HMod => some ("%", 2)
    | `HPow => some ("^", 2)
    | `HAppend => some ("++", 2)
    | `HAnd => some ("&&&", 2)
    | `HOr => some ("|||", 2)
    | `HXor => some ("^^^", 2)
    | `HShiftLeft => some ("<<<", 2)
    | `HShiftRight => some (">>>", 2)
    | `Neg => some ("unary -", 1)
    | `LT => some ("<", 1)
    | `LE => some ("<=", 1)
    | `BEq => some ("==", 1)
    | other => none
  let some (symbol, inputCount) := operator | return none
  if arguments.size < inputCount then return none
  let inputs ← (arguments.extract 0 inputCount).mapM diagnosticExpression
  return some {
    code := "dsl.unsupported_operation"
    message := s!"The {symbol} operator is not defined for {String.intercalate " and " inputs.toList}."
    hint := "Check the operand types; use types that support this operator or provide an implementation for your custom type."
  }

def diagnosticRequiredInterface? (message : MessageData) : MetaM (Option InterfaceRequirement) := do
  let mut pending := false
  for part in ← diagnosticParts message do
    match part with
    | .text text =>
        if diagnosticContains text "failed to synthesize" ||
            diagnosticContains text "typeclass instance problem is stuck" then pending := true
    | .expression value context =>
        if pending then
          return ← withLCtx context #[] do
            let some className ← isClass? value | return none
            let rendered ← diagnosticExpression value
            let outputs := (getOutParamPositions? (← getEnv) className).getD #[]
            withReducible <| forallTelescopeReducing value fun parameters target => do
              discard <| pure parameters
              let arguments := target.getAppArgs
              let mut unresolvedInputs := false
              for index in [:arguments.size] do
                if !outputs.contains index && (← instantiateMVars arguments[index]!).hasMVar then
                  unresolvedInputs := true
              let numeralInType := className == ``OfNat && arguments.size > 0 &&
                (← whnf arguments[0]!).isSort
              let builtin ← if numeralInType then pure none
                else diagnosticBuiltinRequirement? className arguments
              return some {type := rendered, unresolvedInputs, numeralInType, builtin}
    | .expectedType value | .actualType value => discard <| pure value
  return none

def isInterfaceScopeType : Expr → Bool
  | .mdata information body => information.getBool `FutureProof.interfaceScope || isInterfaceScopeType body
  | other => false

def diagnosticContext : MetaM (Array DiagnosticBinding) := do
  let mut bindings := #[]
  for declaration in (← getLCtx) do
    unless declaration.isImplementationDetail || isInterfaceScopeType declaration.type do
      bindings := bindings.push {
        name := declaration.userName.eraseMacroScopes.toString
        type := ← diagnosticExpression declaration.type
      }
  return bindings

end FutureProof
