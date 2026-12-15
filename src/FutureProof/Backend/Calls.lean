module

public import FutureProof.Backend.Calls.Contracts
public import FutureProof.Backend.Scheduling.Workers
public import FutureProof.Runtime

@[expose] public meta section

open Lean Elab Term Meta

register_option futureproof.collectionMinChunkSize : Nat := {
  defValue := 256
  descr := "Minimum input elements per parallel collection chunk"
}

namespace FutureProof

set_option linter.unusedVariables false in
def parallelizeCollections (value : Expr) : TermElabM Expr := do
  let options ← getOptions
  let workers := futureproof.maxWorkers.get options
  if !futureproof.parallel.get options || workers < 2 then return value
  let execution := mkApp2 (mkConst ``Collections.Execution.mk)
    (mkNatLit workers) (mkNatLit (futureproof.collectionMinChunkSize.get options))
  return value.replace fun expression =>
    match expression with
    | .const name levels =>
        let target := match name with
          | ``List.map => some ``Collections.mapList
          | ``List.filter => some ``Collections.filterList
          | ``List.filterMap => some ``Collections.filterMapList
          | ``List.flatMap => some ``Collections.flatMapList
          | ``List.bind => some ``Collections.bindList
          | ``Array.map => some ``Collections.mapArray
          | ``Array.filter => some ``Collections.filterArray
          | ``Array.filterMap => some ``Collections.filterMapArray
          | ``Array.flatMap => some ``Collections.flatMapArray
          | ``Array.bind => some ``Collections.bindArray
          | ``Vector.map => some ``Collections.mapVector
          | ``List.reduce => some ``Collections.reduceList
          | ``List.scan => some ``Collections.scanList
          | ``Array.reduce => some ``Collections.reduceArray
          | ``Array.scan => some ``Collections.scanArray
          | ``Vector.reduce => some ``Collections.reduceVector
          | ``Vector.scan => some ``Collections.scanVector
          | other => none
        target.map fun target => mkApp (mkConst target levels) execution
    | other => none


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
  if type.isForall then
    type.bindingDomain!.isAppOfArity ``optParam 2 || hasOptionalParameter type.bindingBody!
  else false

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
  let type ← lowerFunctionBody type
  Core.transform type (post := fun expression => return .done expression.eta)

set_option linter.unusedVariables false in
partial def preserveFunctionReference (value : Expr) (type : Expr) (target : Expr)
    (instances : Array Expr := #[]) : TermElabM (Option Expr) := do
  let target ← instantiateMVars target
  let unresolved := target.consumeMData
  if unresolved.isMVar then discard <| inferCallSignature unresolved type
  let exposed ← exposeCallType type
  let explicit := match exposed.consumeMData with
    | .forallE name domain body information => information.isExplicit
    | other => true
  if explicit then checkFunctionGroups type target
  let saved ← Term.saveState
  -- Definitional equality ignores binder visibility. A dictionary cannot serve as a callback input.
  let needsImplicit := !explicit && unresolved.isForall && unresolved.binderInfo.isExplicit
  if !needsImplicit && (← isDefEq type target) then
    checkFunctionGroups type target
    for instanceValue in instances do
      let dictionary ← synthInstance (← instantiateMVars (← inferType instanceValue))
      instanceValue.mvarId!.assign dictionary
    let value ← ensureHasType (some target) value
    return some (← retargetCallValue value target)
  saved.restore (restoreInfo := true)
  match ← whnf type with
  | .forallE name domain body information =>
      if information.isExplicit then return none
      let argument ← mkFreshExprMVar domain
      let instances := if information.isInstImplicit then instances.push argument else instances
      let remaining := body.instantiate1 argument
      let remaining ← if let some signature ← resolveCallSignature? type then
        pure (markCallType remaining (signature.arity - 1) false signature.named signature.zeroArguments)
      else pure remaining
      preserveFunctionReference (mkApp value argument) remaining target instances
  | other => return none

@[term_elab ident]
def elaborateCallableIdentifier : TermElab := fun source expected => do
  if (← read).inPattern then throwUnsupportedSyntax
  let candidate ← try
    let value ← resolveId? source (withInfo := true)
    match value with
    | some value =>
        let type ← inferType value
        if (← resolveCallSignature? type).isSome then pure (some (value, type)) else pure none
    | none => pure none
  catch error =>
    if error.isInterrupt then throw error
    pure none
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
      if error.isInterrupt then throw error
      pure none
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
    forallTelescopeReducing (← inferType function) fun parameters result => do
      discard <| pure result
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
    let source ← `(Parser.Term.namedArgument| ($name:ident := $value:term))
    return ⟨source.raw⟩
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
  let positional := arguments.filter (fun argument => argument.name.isNone)
  let mut position := 0
  let mut dictionaries : Array Expr := #[]
  for input in inputs do
    if input.hidden then continue
    let named := arguments.find? (fun argument => argument.name.any (fun name => name.getId.eraseMacroScopes == input.name))
    let argument ← if input.information.isExplicit && position < positional.size then do
      if named.isSome then throwErrorAt source "duplicate function argument {input.name}"
      let argument := positional[position]!
      position := position + 1
      pure (some argument)
    else pure named
    if let some argument := argument then
      let guarded ← functionArgumentSource argument.value
      let value ← elabTermEnsuringType guarded (some input.domain)
      let supplied ← instantiateMVars input.value
      if supplied.isMVar then
        supplied.mvarId!.assign value
      else unless ← isDefEq supplied value do
        throwErrorAt argument.value "Type mismatch in function argument"
    else if input.information.isInstImplicit then
      dictionaries := dictionaries.push input.value
    else if input.information.isExplicit then
      if input.domain.isAppOfArity ``optParam 2 then
        input.value.mvarId!.assign input.domain.getAppArgs[1]!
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

set_option linter.unusedVariables false in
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
          | .const name levels => pure (← getProjectionFnInfo? name).isNone
          | .fvar identifier => pure (← identifier.getDecl).isAuxDecl
          | other => pure false
        if !eligible then pure none else do
          let boundary ← nativeCallBoundary? type
          pure (boundary.map fun arity => ({arity := arity, type := type} : CallSignature))
      pure (some (value, signature))
    catch error =>
      if error.isInterrupt then throw error
      pure none
    if let some (value, some signature) := candidate then
      if arguments.any (fun argument => argument.name.isSome) then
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
    let value ← if arguments.isEmpty || arguments.any (fun argument => argument.name.isSome) then
      try pure (some (← withoutErrToSorry (probeFunction function (!arguments.isEmpty)))) catch error =>
        if error.isInterrupt then throw error
        saved.restore (restoreInfo := true)
        pure none
    else pure none
    let typeContext ← expectedType.mapM (fun type => return (← whnf type).isSort)
    let record ← if typeContext == some true then pure (some false) else value.mapM isRecordConstructor
    let contextual ← if record == some false && typeContext != some true then
        if let some functionValue := value then
          if let some expected := expectedType then expectedRecordConstructor? functionValue expected
          else pure none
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
  let call := #[`proofCall, `namedProofCall, `mixedProofCall].contains expansion.before.getKind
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
