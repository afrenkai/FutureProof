module

public import FutureProof.Frontend.Parameters

@[expose] public meta section

open Lean Elab Term Meta

namespace FutureProof

def markCallType (type : Expr) (arity : Nat) (declaration : Bool := false) (named : Bool := true) (zeroArguments : Bool := false) : Expr :=
  mkMData (((KVMap.empty.setNat `FutureProof.callArity arity).setBool `FutureProof.callDeclaration declaration).setBool `FutureProof.callParameterNames named |>.setBool `FutureProof.callEmpty (zeroArguments || arity == 0)) type

structure CallSignature where
  arity : Nat
  type : Expr
  named : Bool := true
  zeroArguments : Bool := false

set_option linter.unusedVariables false in
partial def callSignature? (type : Expr) (leadingCount : Nat := 0) : Option CallSignature := do
  if type.isAppOfArity ``optParam 2 then
    let signature ← callSignature? type.getAppArgs[0]! leadingCount
    return signature
  match type with
  | .mdata information body =>
      if let some (.ofNat arity) := information.find `FutureProof.callArity then
        if leadingCount == 0 || information.getBool `FutureProof.callDeclaration then
          return {arity := leadingCount + arity, type := body, named := information.getBool `FutureProof.callParameterNames, zeroArguments := information.getBool `FutureProof.callEmpty}
        none
      let signature ← callSignature? body leadingCount
      return {signature with type := mkMData information signature.type}
  | .forallE name domain body information =>
      if leadingCount == 0 && domain.isConstOf ``Unit && !body.hasLooseBVar 0 then
        return {arity := 0, type, named := false, zeroArguments := true}
      let signature ← callSignature? body (leadingCount + 1)
      return {signature with type := .forallE name domain signature.type information}
  | other => none

set_option linter.unusedVariables false in
partial def exposeCallType (type : Expr) : MetaM Expr := withIncRecDepth do
  let type ← instantiateMVars type
  if (callSignature? type).isSome then return type
  if type.isAppOfArity ``optParam 2 then return ← exposeCallType type.getAppArgs[0]!
  match type with
  | .mdata information body => return mkMData information (← exposeCallType body)
  | .letE name domain value body nondependent => exposeCallType (body.instantiate1 value)
  | .fvar identifier =>
      let declaration ← identifier.getDecl
      if let some value := declaration.value? then exposeCallType value else pure type
  | .proj structureName index record =>
      if type.hasLooseBVars then return type
      if let some projected ← reduceProj? type then exposeCallType projected else pure type
  | .app function argument =>
      if !type.hasLooseBVars then
        if let some reduced ← reduceRecMatcher? type then return ← exposeCallType reduced
      let head ← exposeCallType type.getAppFn
      let reduced := head.betaRev type.getAppRevArgs (preserveMData := true)
      if reduced != type then exposeCallType reduced else pure type
  | .const name levels =>
      let some information ← getUnfoldableConst? name | return type
      let value ← instantiateValueLevelParams information levels
      exposeCallType value
  | other => return type

def resolveCallSignature? (type : Expr) : MetaM (Option CallSignature) := do
  return callSignature? (← exposeCallType type)

set_option linter.unusedVariables false in
partial def nativeCallBoundary? (type : Expr) (count : Nat := 0) : MetaM (Option Nat) := withIncRecDepth do
  let type ← exposeCallType type
  if count > 0 && (callSignature? type).isSome then return some count
  match type.consumeMData with
  | .forallE name domain body information => nativeCallBoundary? body (count + 1)
  | .bvar index => return if count > 0 then some count else none
  | .app function argument =>
    return if count > 0 && function.getAppFn.consumeMData.isBVar then some count else none
  | other => return none

def functionValueType (type : Expr) : MetaM Expr := do
  if let some signature ← resolveCallSignature? type then
    return markCallType signature.type signature.arity false signature.named signature.zeroArguments
  return type

set_option linter.unusedVariables false in
partial def checkFunctionGroups (actual expected : Expr) : TermElabM Unit := withIncRecDepth do
  let actualCall ← resolveCallSignature? actual
  let expectedCall ← resolveCallSignature? expected
  match actualCall, expectedCall with
  | some actualCall, some expectedCall =>
      if actualCall.arity != expectedCall.arity then
        let actualType := markCallType actualCall.type actualCall.arity false actualCall.named actualCall.zeroArguments
        let expectedType := markCallType expectedCall.type expectedCall.arity false expectedCall.named expectedCall.zeroArguments
        let actualText ← diagnosticExpression actualType
        let expectedText ← diagnosticExpression expectedType
        let message : MessageData := "function call groups do not match. Received: " ++
          .tagged `FutureProof.actualType actualText ++ " Expected: " ++ .tagged `FutureProof.expectedType expectedText
        throw (.error (← getRef) (.tagged `FutureProof.callShape message))
      let rec compareInputs (actual expected : Expr) (remaining : Nat) : TermElabM Unit := do
        match remaining with
        | 0 =>
            let actual ← if actualCall.zeroArguments then do
              let .forallE name domain body information ← whnf actual
                | throwError "invalid zero-argument function signature"
              pure (body.instantiate1 (mkConst ``Unit.unit))
            else pure actual
            let expected ← if expectedCall.zeroArguments then do
              let .forallE name domain body information ← whnf expected
                | throwError "invalid zero-argument function signature"
              pure (body.instantiate1 (mkConst ``Unit.unit))
            else pure expected
            checkFunctionGroups actual expected
        | count + 1 =>
            match ← whnf actual, ← whnf expected with
            | .forallE name domain body information, .forallE expectedName expectedDomain expectedBody expectedInformation =>
                checkFunctionGroups domain expectedDomain
                withLocalDecl name information domain fun input =>
                  compareInputs (body.instantiate1 input) (expectedBody.instantiate1 input) count
            | otherActual, otherExpected => pure ()
      compareInputs actualCall.type expectedCall.type actualCall.arity
  | some actualCall, none =>
      if actualCall.arity == 0 && !(← instantiateMVars expected).consumeMData.isMVar then
        throw (.error (← getRef) (.tagged `FutureProof.callRequired "function reference requires an explicit call"))
  | otherActual, otherExpected => pure ()

set_option linter.unusedVariables false in
partial def eraseCallHead (type : Expr) : Expr :=
  match type with
  | .mdata information body =>
      if information.contains `FutureProof.callArity then eraseCallHead body
      else mkMData information (eraseCallHead body)
  | other => other

def inferCallSignature (target actual : Expr) : TermElabM Bool := do
  let .mvar identifier := target.consumeMData | return false
  let some signature ← resolveCallSignature? actual | return false
  unless ← isDefEq actual target do return false
  let inferred ← instantiateMVars target
  if inferred.consumeMData.isMVar then return false
  identifier.assign (markCallType (eraseCallHead inferred) signature.arity false signature.named signature.zeroArguments)
  return true

def retargetCallValue (value type : Expr) : MetaM Expr := do
  return mkApp2 (mkConst ``id [← getLevel type]) type value

@[term_elab callSignature]
def elaborateCallSignature : TermElab := fun source expected => do
  let count := source[1].isNatLit?.getD 0
  let mode := source[2].isNatLit?.getD 0
  let declaration := mode == 1
  let type ← elabType source[3]
  let type ← if count == 0 then mkArrow (mkConst ``Unit) type else pure type
  ensureHasType expected (markCallType type count declaration (mode != 0))

@[term_elab callValue]
def elaborateCallValue : TermElab := fun source expected => do
  let count := source[1].isNatLit?.getD 0
  let target ← expected.mapM instantiateMVars
  let unresolved := target.map Expr.consumeMData |>.filter Expr.isMVar
  let value ← elabTermEnsuringType source[2] expected (implicitLambda := false)
  let type := markCallType (← inferType value) count
  if let some target := unresolved then discard <| inferCallSignature target type
  if let some expected := expected then checkFunctionGroups type expected
  retargetCallValue value type

partial def declarationBodyType (type : Expr) : Expr :=
  match type with
  | .mdata information body =>
      if information.getBool `FutureProof.callDeclaration then body
      else if information.contains `FutureProof.callArity then type
      else mkMData information (declarationBodyType body)
  | other => other

set_option linter.unusedVariables false in
partial def exposeCallValue (value : Expr) : Expr :=
  if value.isApp && value.getAppFn.isConstOf ``id && value.getAppArgs.size >= 2 then
    let arguments := value.getAppArgs
    exposeCallValue (mkAppN arguments[1]! (arguments.extract 2 arguments.size))
  else match value with
  | .mdata information body =>
      if information.getBool `FutureProof.emptyLambda then exposeCallValue body else value
  | other => value

def lowerFunctionBody (value : Expr) : CoreM Expr :=
  Core.transform value (pre := fun expression => do
    let lowered := exposeCallValue expression
    if lowered == expression then return .continue
    return .visit lowered)

partial def declaredCallParameterCount (type : Expr) : MetaM Nat := withIncRecDepth do
  let some signature ← resolveCallSignature? type | return 0
  let count := signature.arity + if signature.zeroArguments then 1 else 0
  if count == 0 then return 0
  forallBoundedTelescope (← whnf signature.type) (some count) fun inputs output => do
    unless inputs.size == count do throwError "invalid DSL function call signature"
    return count + (← declaredCallParameterCount output)

partial def declaredCallHiddenParameters (type : Expr) : MetaM (Array Bool) := withIncRecDepth do
  let some signature ← resolveCallSignature? type | return #[]
  let count := signature.arity + if signature.zeroArguments then 1 else 0
  if count == 0 then return #[]
  forallBoundedTelescope (← whnf signature.type) (some count) fun inputs output => do
    unless inputs.size == count do throwError "invalid DSL function call signature"
    let hidden := Array.replicate signature.arity false ++ if signature.zeroArguments then #[true] else #[]
    return hidden ++ (← declaredCallHiddenParameters output)

set_option linter.unusedVariables false in
partial def applyFunctionParameters (value : Expr) (arguments : Array Expr) : Expr :=
  if arguments.isEmpty then value else
  match value with
  | .lam name domain body information =>
      applyFunctionParameters (body.instantiate1 arguments[0]!) (arguments.extract 1 arguments.size)
  | .letE name type binding body nondependent =>
      .letE name type binding (applyFunctionParameters body (arguments.map (fun argument => argument.liftLooseBVars 0 1))) nondependent
  | .mdata information body => mkMData information (applyFunctionParameters body arguments)
  | other => mkAppN value arguments

def inlineCallableBindings (value : Expr) : MetaM Expr :=
  Meta.transform value (pre := fun expression => do
    if let .letE name type binding body nondependent := expression then
      discard <| pure (name, nondependent)
      if (← withReducible (whnf type)).isForall then return .visit (body.instantiate1 binding)
    if expression.isApp && expression.getAppFn.isLambda then return .visit expression.headBeta
    return .continue)

set_option linter.unusedVariables false in
def exposeRecursiveParameters (value type : Expr) (recursiveNames : Array Name := #[]) : TermElabM Expr := do
  let references := (collectFVars {} value).fvarSet.toArray
  let localRecursion ← references.anyM fun identifier => return (← identifier.getDecl).isAuxDecl
  let declaration := (← read).declName?
  let constantRecursion := (value.find? fun expression => match expression with
    | .const name levels => declaration == some name || recursiveNames.contains name
    | other => false).isSome
  if !localRecursion && !constantRecursion then return value
  let value ← inlineCallableBindings value
  let count ← declaredCallParameterCount type
  forallBoundedTelescope (← whnf type) (some count) fun inputs output => do
    discard <| pure output
    mkLambdaFVars inputs (applyFunctionParameters value inputs)

def elaborateCallableBody (source : Syntax) (expected : Option Expr)
    (recursiveNames : Array Name := #[]) : TermElabM Expr := do
  let value ← elabTermEnsuringType source (expected.map declarationBodyType) (implicitLambda := false)
  synthesizeSyntheticMVarsNoPostponing
  let value ← instantiateMVars value
  let value ← lowerFunctionBody value
  exposeRecursiveParameters value (expected.getD (← inferType value)) recursiveNames

@[term_elab callBody]
def elaborateCallBody : TermElab := fun source expected =>
  elaborateCallableBody source[1] expected

@[term_elab zeroCall]
def elaborateZeroCall : TermElab := fun source expected => do
  let resultType ← mkFreshTypeMVar
  let functionType ← mkArrow (mkConst ``Unit) resultType
  let target ← if let some expected := expected then do
    let saved ← Term.saveState
    if ← isDefEq functionType expected then
      let .forallE name domain body information ← whnf expected
        | throwError "zero-argument function requires a function type"
      pure (body.instantiate1 (mkConst ``Unit.unit))
    else
      saved.restore (restoreInfo := true)
      pure resultType
  else pure resultType
  let invocation ← mkFreshUserName `invocation
  withLocalDecl invocation .default (mkConst ``Unit) (kind := .implDetail) fun token => do
    let guarded ← functionArgumentSource ⟨source[1]⟩
    let body ← elabTermEnsuringType guarded (some target)
    let value ← mkLambdaFVars #[token] body
    ensureHasType expected (mkMData (KVMap.empty.setBool `FutureProof.emptyLambda true) value)

structure CallInput where
  name : Name
  domain : Expr
  information : BinderInfo
  value : Expr
  hidden : Bool := false

def prepareCallInputs (type : Expr) (arity : Nat) (zeroArguments : Bool := false) : TermElabM (Array CallInput × Expr) := do
  let mut current := type
  let mut inputs : Array CallInput := #[]
  for index in [:arity] do
    discard <| pure index
    current ← whnf current
    let .forallE name domain body information := current
      | throwError "invalid DSL function call signature"
    let value ← mkFreshExprMVar domain
    inputs := inputs.push {name := name.eraseMacroScopes, domain, information, value}
    current := body.instantiate1 value
  if zeroArguments then
    let .forallE name domain body information ← whnf current
      | throwError "invalid zero-argument function signature"
    unless domain.isConstOf ``Unit && information.isExplicit do
      throwError "invalid zero-argument function signature"
    let value : Expr := mkConst ``Unit.unit
    inputs := inputs.push {name, domain, information := .implicit, value, hidden := true}
    current := body.instantiate1 value
  return (inputs, current)

end FutureProof
