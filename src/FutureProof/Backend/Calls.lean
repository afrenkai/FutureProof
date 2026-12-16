module

public import FutureProof.Backend.Core
public import FutureProof.Frontend.Language
public import FutureProof.Runtime
public meta import FutureProof.Backend.Core
public meta import FutureProof.Frontend.Language
public meta import FutureProof.Runtime

@[expose] public meta section

open Lean Elab Term Meta

register_option futureproof.collectionMinChunkSize : Nat := {
  defValue := 256
  descr := "Minimum input elements per parallel collection chunk"
}

namespace FutureProof

set_option linter.unusedVariables false

def markCallType (type : Expr) (arity : Nat) (declaration : Bool := false)
    (named : Bool := true) (zeroArguments : Bool := false) : Expr :=
  mkMData (((KVMap.empty.setNat `FutureProof.callArity arity).setBool `FutureProof.callDeclaration declaration).setBool `FutureProof.callParameterNames named |>.setBool `FutureProof.callEmpty (zeroArguments || arity == 0)) type

structure CallSignature where
  arity : Nat
  type : Expr
  named : Bool := true
  zeroArguments : Bool := false

partial def callSignature? (type : Expr) (leadingCount : Nat := 0) : Option CallSignature := do
  if type.isAppOfArity ``optParam 2 then return ← callSignature? type.getAppArgs[0]! leadingCount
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
  | _ => none

partial def exposeCallType (type : Expr) : MetaM Expr := withIncRecDepth do
  let type ← instantiateMVars type
  if (callSignature? type).isSome then return type
  if type.isAppOfArity ``optParam 2 then return ← exposeCallType type.getAppArgs[0]!
  match type with
  | .mdata information body => return mkMData information (← exposeCallType body)
  | .letE _ _ value body _ => exposeCallType (body.instantiate1 value)
  | .fvar identifier =>
      if let some value := (← identifier.getDecl).value? then exposeCallType value else pure type
  | .proj _ _ _ =>
      if type.hasLooseBVars then return type
      if let some projected ← reduceProj? type then exposeCallType projected else pure type
  | .app _ _ =>
      if !type.hasLooseBVars then
        if let some reduced ← reduceRecMatcher? type then return ← exposeCallType reduced
      let head ← exposeCallType type.getAppFn
      let reduced := head.betaRev type.getAppRevArgs (preserveMData := true)
      if reduced != type then exposeCallType reduced else pure type
  | .const name levels =>
      let some information ← getUnfoldableConst? name | return type
      exposeCallType (← instantiateValueLevelParams information levels)
  | _ => return type

def resolveCallSignature? (type : Expr) : MetaM (Option CallSignature) := do
  return callSignature? (← exposeCallType type)

partial def nativeCallBoundary? (type : Expr) (count : Nat := 0) : MetaM (Option Nat) := withIncRecDepth do
  let type ← exposeCallType type
  if count > 0 && (callSignature? type).isSome then return some count
  match type.consumeMData with
  | .forallE _ _ body _ => nativeCallBoundary? body (count + 1)
  | .bvar _ => return if count > 0 then some count else none
  | .app function _ =>
    return if count > 0 && function.getAppFn.consumeMData.isBVar then some count else none
  | _ => return none

def functionValueType (type : Expr) : MetaM Expr := do
  if let some signature ← resolveCallSignature? type then
    return markCallType signature.type signature.arity false signature.named signature.zeroArguments
  return type

def unwrapZeroArg (type : Expr) : MetaM Expr := do
  let .forallE _ _ body _ ← whnf type | throwError "invalid zero-argument function signature"
  return body.instantiate1 (mkConst ``Unit.unit)

partial def checkFunctionGroups (actual expected : Expr) : TermElabM Unit := withIncRecDepth do
  match ← resolveCallSignature? actual, ← resolveCallSignature? expected with
  | some actualCall, some expectedCall =>
      if actualCall.arity != expectedCall.arity then
        let actualText ← diagnosticExpression (markCallType actualCall.type actualCall.arity false actualCall.named actualCall.zeroArguments)
        let expectedText ← diagnosticExpression (markCallType expectedCall.type expectedCall.arity false expectedCall.named expectedCall.zeroArguments)
        throw (.error (← getRef) (.tagged `FutureProof.callShape
          s!"function call groups do not match. Received: {actualText} Expected: {expectedText}"))
      let rec compareInputs (actual expected : Expr) (remaining : Nat) : TermElabM Unit := do
        match remaining with
        | 0 =>
            let actual ← if actualCall.zeroArguments then unwrapZeroArg actual else pure actual
            let expected ← if expectedCall.zeroArguments then unwrapZeroArg expected else pure expected
            checkFunctionGroups actual expected
        | count + 1 =>
            match ← whnf actual, ← whnf expected with
            | .forallE name domain body information, .forallE _ expectedDomain expectedBody _ =>
                checkFunctionGroups domain expectedDomain
                withLocalDecl name information domain fun input =>
                  compareInputs (body.instantiate1 input) (expectedBody.instantiate1 input) count
            | _, _ => pure ()
      compareInputs actualCall.type expectedCall.type actualCall.arity
  | some actualCall, none =>
      if actualCall.arity == 0 && !(← instantiateMVars expected).consumeMData.isMVar then
        throwError "function reference requires an explicit call"
  | _, _ => pure ()

partial def eraseCallHead (type : Expr) : Expr :=
  match type with
  | .mdata information body =>
      if information.contains `FutureProof.callArity then eraseCallHead body else mkMData information (eraseCallHead body)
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
  let type ← elabType source[3]
  let type ← if count == 0 then mkArrow (mkConst ``Unit) type else pure type
  ensureHasType expected (markCallType type count (mode == 1) (mode != 0))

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
    if lowered == expression then return .continue else return .visit lowered)

partial def declaredCallHiddenParameters (type : Expr) : MetaM (Array Bool) := withIncRecDepth do
  let some signature ← resolveCallSignature? type | return #[]
  let count := signature.arity + if signature.zeroArguments then 1 else 0
  if count == 0 then return #[]
  forallBoundedTelescope (← whnf signature.type) (some count) fun inputs output => do
    unless inputs.size == count do throwError "invalid DSL function call signature"
    let hidden := Array.replicate signature.arity false ++ if signature.zeroArguments then #[true] else #[]
    return hidden ++ (← declaredCallHiddenParameters output)

def declaredCallParameterCount (type : Expr) : MetaM Nat := do
  return (← declaredCallHiddenParameters type).size

partial def applyFunctionParameters (value : Expr) (arguments : Array Expr) : Expr :=
  if arguments.isEmpty then value else
  match value with
  | .lam _ _ body _ => applyFunctionParameters (body.instantiate1 arguments[0]!) (arguments.extract 1 arguments.size)
  | .letE name type binding body nondependent =>
      .letE name type binding (applyFunctionParameters body (arguments.map (·.liftLooseBVars 0 1))) nondependent
  | .mdata information body => mkMData information (applyFunctionParameters body arguments)
  | other => mkAppN value arguments

def inlineCallableBindings (value : Expr) : MetaM Expr :=
  Meta.transform value (pre := fun expression => do
    if let .letE _ type binding body _ := expression then
      if (← withReducible (whnf type)).isForall then return .visit (body.instantiate1 binding)
    if expression.isApp && expression.getAppFn.isLambda then return .visit expression.headBeta
    return .continue)

def exposeRecursiveParameters (value type : Expr) (recursiveNames : Array Name := #[]) : TermElabM Expr := do
  let references := (collectFVars {} value).fvarSet.toArray
  let localRecursion ← references.anyM fun identifier => return (← identifier.getDecl).isAuxDecl
  let declaration := (← read).declName?
  let constantRecursion := (value.find? fun expression => match expression with
    | .const name _ => declaration == some name || recursiveNames.contains name
    | _ => false).isSome
  if !localRecursion && !constantRecursion then return value
  let value ← inlineCallableBindings value
  let count ← declaredCallParameterCount type
  forallBoundedTelescope (← whnf type) (some count) fun inputs _ =>
    mkLambdaFVars inputs (applyFunctionParameters value inputs)

def elaborateCallableBody (source : Syntax) (expected : Option Expr)
    (recursiveNames : Array Name := #[]) : TermElabM Expr := do
  let value ← elabTermEnsuringType source (expected.map declarationBodyType) (implicitLambda := false)
  synthesizeSyntheticMVarsNoPostponing
  let value ← lowerFunctionBody (← instantiateMVars value)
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
    if ← isDefEq functionType expected then unwrapZeroArg expected
    else saved.restore (restoreInfo := true); pure resultType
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
  for _ in [:arity] do
    current ← whnf current
    let .forallE name domain body information := current | throwError "invalid DSL function call signature"
    let value ← mkFreshExprMVar domain
    inputs := inputs.push {name := name.eraseMacroScopes, domain, information, value}
    current := body.instantiate1 value
  if zeroArguments then
    let .forallE name domain body information ← whnf current | throwError "invalid zero-argument function signature"
    unless domain.isConstOf ``Unit && information.isExplicit do
      throwError "invalid zero-argument function signature"
    let value : Expr := mkConst ``Unit.unit
    inputs := inputs.push {name, domain, information := .implicit, value, hidden := true}
    current := body.instantiate1 value
  return (inputs, current)

def parallelizeCollections (value : Expr) : TermElabM Expr := do
  let options ← getOptions
  let workers := futureproof.maxWorkers.get options
  if !futureproof.parallel.get options || workers < 2 then return value
  let execution := mkApp2 (mkConst ``Collections.Execution.mk)
    (mkNatLit workers) (mkNatLit (futureproof.collectionMinChunkSize.get options))
  return value.replace fun expression =>
    match expression with
    | .const name levels =>
        (Collections.parallelOperation name).map fun target => mkApp (mkConst target levels) execution
    | _ => none

def nativeApplication (function : Term) (arguments : Array Term) : Term :=
  ⟨mkNode ``Parser.Term.app #[function.raw, mkNullNode (arguments.map (·.raw))]⟩

def probeFunction (function : Term) (preserveParameters : Bool := true) : TermElabM Expr := do
  let source ← if preserveParameters && (function.raw.isIdent || function.raw.isOfKind ``Parser.Term.proj ||
      function.raw.isOfKind ``Parser.Term.explicitUniv) then `(@$function:term) else pure function
  elabTerm source none

def isRecordConstructor (value : Expr) : TermElabM Bool := do
  let value ← if ← isType value then whnf value else pure value
  let head := value.getAppFn
  if !head.isConst || (getStructureInfo? (← getEnv) head.constName!).isNone then return false
  forallTelescopeReducing (← inferType value) fun parameters result => do
    if !(← whnf result).isSort then return false
    for parameter in parameters do
      if (← parameter.fvarId!.getDecl).binderInfo.isExplicit then return false
    return true

partial def hasOptionalParameter (type : Expr) : Bool :=
  let type := type.consumeMData
  type.isForall && (type.bindingDomain!.isAppOfArity ``optParam 2 || hasOptionalParameter type.bindingBody!)

def expectedRecordConstructor? (value expected : Expr) : TermElabM (Option Expr) := do
  let target ← whnf expected
  let head := value.consumeMData.getAppFn
  unless head.isConst && target.getAppFn.isConstOf head.constName! &&
      (getStructureInfo? (← getEnv) head.constName!).isSome do return none
  let supplied := value.consumeMData.getAppArgs
  let parameters := target.getAppArgs
  if supplied.size > parameters.size then return none
  let initial ← Term.saveState
  for index in [:supplied.size] do
    unless ← isDefEq supplied[index]! parameters[index]! do
      initial.restore (restoreInfo := true)
      return none
  return some target

def canonicalCallType (type : Expr) : CoreM Expr := do
  Core.transform (← lowerFunctionBody type) (post := fun expression => return .done expression.eta)

partial def preserveFunctionReference (value type target : Expr)
    (instances : Array Expr := #[]) : TermElabM (Option Expr) := do
  let target ← instantiateMVars target
  let unresolved := target.consumeMData
  if unresolved.isMVar then discard <| inferCallSignature unresolved type
  let exposed ← exposeCallType type
  let explicit := match exposed.consumeMData with
    | .forallE _ _ _ information => information.isExplicit
    | _ => true
  if explicit then checkFunctionGroups type target
  let saved ← Term.saveState
  -- Definitional equality ignores binder visibility. A dictionary cannot serve as a callback input.
  let needsImplicit := !explicit && unresolved.isForall && unresolved.binderInfo.isExplicit
  if !needsImplicit && (← isDefEq type target) then
    checkFunctionGroups type target
    for instanceValue in instances do
      let dictionary ← synthInstance (← instantiateMVars (← inferType instanceValue))
      instanceValue.mvarId!.assign dictionary
    return some (← retargetCallValue (← ensureHasType (some target) value) target)
  saved.restore (restoreInfo := true)
  match ← whnf type with
  | .forallE _ domain body information =>
      if information.isExplicit then return none
      let argument ← mkFreshExprMVar domain
      let instances := if information.isInstImplicit then instances.push argument else instances
      let remaining := body.instantiate1 argument
      let remaining ← if let some signature ← resolveCallSignature? type then
        pure (markCallType remaining (signature.arity - 1) false signature.named signature.zeroArguments)
      else pure remaining
      preserveFunctionReference (mkApp value argument) remaining target instances
  | _ => return none

def hasCallMarker : Expr → Bool
  | .mdata info body => info.contains `FutureProof.callArity || hasCallMarker body
  | .forallE _ _ body _ => hasCallMarker body
  | _ => false

@[term_elab ident]
def elaborateCallableIdentifier : TermElab := fun source expected => do
  if (← read).inPattern then throwUnsupportedSyntax
  let candidate ← try
    match ← resolveId? source (withInfo := false) with
    | some value =>
        let type ← inferType value
        if type.isSort || type.isConstOf ``Nat || type.isConstOf ``Bool || type.isConstOf ``Int || type.isConstOf ``String then
          pure none
        else if expected.isNone && !hasCallMarker type then
          pure none
        else if (← resolveCallSignature? type).isSome then
          discard <| resolveId? source (withInfo := true)
          pure (some (value, type))
        else pure none
    | none => pure none
  catch error =>
    if error.isInterrupt then throw error else pure none
  let some (value, type) := candidate | throwUnsupportedSyntax
  withDiagnostic "function reference" source expected do
    if let some target := expected then
      if let some result ← preserveFunctionReference value type target then return result
      return ← ensureHasType expected value
    retargetCallValue value (← functionValueType type)

@[term_elab functionArgument]
def elaborateFunctionArgument : TermElab := fun source expected => do
  let valueSource : Term := ⟨source[1]⟩
  if expected.isNone && (valueSource.raw.isIdent || valueSource.raw.isOfKind ``Parser.Term.proj) then
    let initial ← Term.saveState
    let function ← try
      let value ← withoutErrToSorry (probeFunction valueSource)
      if (← resolveCallSignature? (← inferType value)).isSome then pure (some value) else pure none
    catch error =>
      if error.isInterrupt then throw error else pure none
    if let some function := function then return ← retargetCallValue function (← functionValueType (← inferType function))
    initial.restore (restoreInfo := true)
  let target ← expected.mapM fun type => return (← whnf type).consumeMData
  unless target.any Expr.isForall ||
      (target.any Expr.isMVar && (valueSource.raw.isIdent || valueSource.raw.isOfKind ``Parser.Term.proj)) do
    return ← elabTermEnsuringType valueSource expected (implicitLambda := false)
  let initial ← Term.saveState
  let result ← try
    let value ← withoutErrToSorry (probeFunction valueSource)
    let type ← inferType value
    if target.any Expr.isForall || (target.any Expr.isMVar && (hasOptionalParameter type || (← resolveCallSignature? type).isSome)) then
      preserveFunctionReference value type expected.get!
    else pure none
  catch error =>
    if error.isInterrupt || error.toMessageData.hasTag (· == `FutureProof.callShape) then throw error
    pure none
  if let some result := result then return result
  initial.restore (restoreInfo := true)
  elabTermEnsuringType valueSource expected (implicitLambda := false)

structure CallArgument where
  value : Term
  name : Option Ident := none
  deriving Inhabited

def checkCallArguments (arguments : Array CallArgument) (function : Option Expr) : TermElabM Unit := do
  let mut named := false
  let mut names : Array Name := #[]
  let mut positional := 0
  for argument in arguments do
    if let some name := argument.name then
      named := true
      let identifier := name.getId.eraseMacroScopes
      if names.contains identifier then throwErrorAt name "duplicate function argument {identifier}"
      names := names.push identifier
    else
      if named then throwErrorAt argument.value "positional argument after named argument"
      positional := positional + 1
  if let some function := function then
    forallTelescopeReducing (← inferType function) fun parameters _ => do
      let mut remaining := positional
      for parameter in parameters do
        let declaration ← parameter.fvarId!.getDecl
        if declaration.binderInfo.isExplicit && remaining > 0 then
          let name := declaration.userName.eraseMacroScopes
          if names.contains name then throwError "duplicate function argument {name}"
          remaining := remaining - 1

def CallArgument.native (argument : CallArgument) : TermElabM Term := do
  let value ← functionArgumentSource argument.value
  if let some name := argument.name then
    return ⟨(← `(Parser.Term.namedArgument| ($name:ident := $value:term))).raw⟩
  return value

def elaborateGroupedCall (source : Syntax) (function : Expr) (signature : CallSignature)
    (arguments : Array CallArgument) (expectedType : Option Expr) : TermElabM Expr := do
  checkCallArguments arguments none
  let (inputs, output) ← prepareCallInputs signature.type signature.arity signature.zeroArguments
  for argument in arguments do
    if let some name := argument.name then
      unless inputs.any (fun input => !input.hidden && input.name == name.getId.eraseMacroScopes) do
        throwErrorAt name "Invalid argument name {name.getId.eraseMacroScopes}"
  let output ← instantiateMVars output
  let appliesUnknownFunction := output.find? fun expression =>
    expression.isApp && expression.getAppFn.consumeMData.isMVar
  if let some expected := expectedType then
    unless appliesUnknownFunction.isSome do
      let saved ← Term.saveState
      unless ← isDefEq output expected do saved.restore (restoreInfo := true)
  let positional := arguments.filter (·.name.isNone)
  let mut position := 0
  let mut dictionaries : Array Expr := #[]
  for input in inputs do
    if input.hidden then continue
    let named := arguments.find? (·.name.any (·.getId.eraseMacroScopes == input.name))
    let argument ← if input.information.isExplicit && position < positional.size then do
      if named.isSome then throwErrorAt source "duplicate function argument {input.name}"
      let argument := positional[position]!
      position := position + 1
      pure (some argument)
    else pure named
    if let some argument := argument then
      let value ← elabTermEnsuringType (← functionArgumentSource argument.value) (some input.domain)
      let supplied ← instantiateMVars input.value
      if supplied.isMVar then supplied.mvarId!.assign value
      else unless ← isDefEq supplied value do throwErrorAt argument.value "Type mismatch in function argument"
    else if input.information.isInstImplicit then
      dictionaries := dictionaries.push input.value
    else if input.information.isExplicit then
      if input.domain.isAppOfArity ``optParam 2 then input.value.mvarId!.assign input.domain.getAppArgs[1]!
      else throwErrorAt source "missing function argument {input.name}"
  if position < positional.size then throwErrorAt positional[position]!.value "too many function arguments"
  synthesizeSyntheticMVarsUsingDefault
  for dictionary in dictionaries do
    let dictionary ← instantiateMVars dictionary
    if dictionary.isMVar then
      let requirement ← canonicalCallType (← instantiateMVars (← inferType dictionary))
      dictionary.mvarId!.assign (← synthInstance requirement)
  let value := mkAppN function (inputs.map (·.value))
  let output ← instantiateMVars output
  let value ← if (← resolveCallSignature? output).isSome then retargetCallValue value output else pure value
  ensureHasType expectedType value

def groupedCall? (source : Syntax) (function : Term) (arguments : Array CallArgument)
    (expectedType : Option Expr) : TermElabM (Option Expr) :=
  withSynthesize (postpone := .yes) do
    let initial ← Term.saveState
    let candidate : Option (Expr × Option CallSignature) ← try
      let value ← withoutErrToSorry (probeFunction function)
      let type ← inferType value
      let signature ← resolveCallSignature? type
      let signature : Option CallSignature ← if signature.isSome then pure signature else do
        let eligible ← match value.consumeMData.getAppFn.consumeMData with
          | .const name _ => pure (← getProjectionFnInfo? name).isNone
          | .fvar identifier => pure (← identifier.getDecl).isAuxDecl
          | _ => pure false
        if !eligible then pure none else do
          pure ((← nativeCallBoundary? type).map fun arity => ({arity, type} : CallSignature))
      pure (some (value, signature))
    catch error =>
      if error.isInterrupt then throw error else pure none
    if let some (value, some signature) := candidate then
      if arguments.any (·.name.isSome) then
        if let some expected := expectedType then
          if (← expectedRecordConstructor? value expected).isSome then
            initial.restore (restoreInfo := true)
            return none
      return some (← elaborateGroupedCall source value signature arguments expectedType)
    initial.restore (restoreInfo := true)
    return none

def elaborateCallCore (source : Syntax) (function : Term) (arguments : Array CallArgument)
    (expectedType : Option Expr) : TermElabM Expr :=
  withDiagnostic "call" source expectedType do
    if let some value ← groupedCall? source function arguments expectedType then return value
    let saved ← Term.saveState
    let value ← if arguments.isEmpty || arguments.any (·.name.isSome) then
      try pure (some (← withoutErrToSorry (probeFunction function (!arguments.isEmpty)))) catch error =>
        if error.isInterrupt then throw error
        saved.restore (restoreInfo := true)
        pure none
    else pure none
    let typeContext ← expectedType.mapM (fun type => return (← whnf type).isSort)
    let record ← if typeContext == some true then pure (some false) else value.mapM isRecordConstructor
    let contextual ← if record == some false && typeContext != some true then
        if let some functionValue := value then
          if let some expected := expectedType then expectedRecordConstructor? functionValue expected else pure none
        else pure none
      else pure none
    let constructRecord := record == some true || contextual.isSome
    checkCallArguments arguments (if constructRecord then none else value)
    if constructRecord || !arguments.isEmpty then saved.restore (restoreInfo := true)
    if constructRecord then
      let fields ← arguments.mapM fun argument => do
        let some name := argument.name | throwErrorAt argument.value "record values require named fields"
        let value ← functionArgumentSource argument.value
        `(Parser.Term.structInstField| $name:ident := $value:term)
      let recordType ← if let some target := contextual then exprToSyntax target else pure function
      return ← elabTermEnsuringType (← `({ $fields:structInstField,* : $recordType:term })) expectedType
    if arguments.isEmpty then
      if let some value := value then
        let value ← instantiateMVars value
        let type ← instantiateMVars (← inferType value)
        if value.isMVar || type.isMVar then tryPostpone
        unless type.consumeMData.isForall || ((function.raw.isIdent || function.raw.isOfKind ``Parser.Term.proj) && (value.consumeMData.getAppFn.isConst || value.consumeMData.isApp)) do
          throwErrorAt source "value is not callable"
        return ← elabAppArgs value #[] #[] expectedType (explicit := false) (ellipsis := false)
    let arguments ← arguments.mapM CallArgument.native
    let application := nativeApplication function arguments
    Term.withMacroExpansion source application <| elabTermEnsuringType application expectedType

def elaborateCall (source : Syntax) (function : Term) (arguments : Array CallArgument)
    (expectedType : Option Expr) : TermElabM Expr := do
  let value ← elaborateCallCore source function arguments expectedType
  let value ← if ← isType value then canonicalCallType value else pure value
  parallelizeCollections value

def isFunctionArgument (source : Syntax) : Bool :=
  source.isOfKind ``Parser.Term.noImplicitLambda && source[1].isOfKind ``Parser.Term.paren &&
    source[1][1].isOfKind ``functionArgument

@[term_elab Lean.Parser.Term.app]
def elaboratePositionalCall : TermElab := fun source expectedType => do
  let context ← read
  let some expansion := context.macroStack.head? | throwUnsupportedSyntax
  let comprehension := #[`pythonListComprehension, `pythonFilteredComprehension].contains expansion.before.getKind
  if comprehension && expansion.after == source then
    return ← parallelizeCollections (← Term.elabApp source expectedType)
  let call := #[`proofCall, `mixedProofCall].contains expansion.before.getKind
  unless call && expansion.after == source do throwUnsupportedSyntax
  if context.inPattern then return ← Term.elabApp source expectedType
  withDiagnostic "call" expansion.before expectedType do
    if source[1].getArgs.all (fun argument =>
        isFunctionArgument argument || (argument.isOfKind ``Parser.Term.namedArgument && isFunctionArgument argument[3])) then
      return ← Term.elabApp source expectedType
    let `($function:term($arguments:term,*)) := expansion.before
      | throwErrorAt expansion.before "invalid positional call"
    elaborateCall expansion.before function (arguments.getElems.map fun value => {value}) expectedType

end FutureProof

end
