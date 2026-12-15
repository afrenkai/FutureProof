module

public import FutureProof.Frontend.Diagnostics.Classification
public meta import FutureProof.Frontend.Diagnostics.Classification

@[expose] public meta section

open Lean Elab Term Meta

register_option futureproof.diagnosticsJson : Bool := {
  defValue := false
  descr := "Report DSL failures as structured JSON"
}

register_option futureproof.backendErrors : Bool := {
  defValue := false
  descr := "Include backend details when debugging DSL failures"
}

register_option futureproof.pretty : Bool := {
  defValue := false
  descr := "Print types using the proof DSL vocabulary"
}

namespace FutureProof

def declarationOptions (options : Options) : Options :=
  ((options.setBool `autoImplicit false).setBool `linter.unusedVariables false).setBool `futureproof.pretty true

def diagnosticException (operation : String) (source : Syntax) (expected? : Option Expr)
    (error : Exception) : MetaM Exception :=
  Core.withCurrHeartbeats <| MonadRecDepth.withRecDepth 0 do
  if error matches .internal .. then return error
  if error.isInterrupt || error.toMessageData.hasTag (· == `FutureProof.diagnostic) then return error
  let raw ← error.toMessageData.toString
  let contains := diagnosticContains raw
  let runtimeLimit := diagnosticRuntimeLimit error
  let requirement ← if (contains "failed to synthesize" || contains "typeclass instance problem is stuck") && !runtimeLimit then
    diagnosticRequiredInterface? error.toMessageData else pure none
  let requiredInterface := diagnosticInterfaceType? requirement
  let (code, message, hint) := classifyDiagnostic operation error raw requirement
  let (messageExpected?, actual?) ← if operation == "compute" || operation == "reflexive" || operation == "assumption" then
    pure (none, none) else diagnosticTypes error.toMessageData
  let expected ← if code == "dsl.proposition_required" then pure (some "prop")
    else if let some rendered := messageExpected? then pure (some rendered)
    else expected?.filter (fun goal => !goal.isMVar) |>.mapM (fun goal => liftM (diagnosticExpression goal))
  let nativeReference := error.getRef
  let contained := source.getPos?.any fun start => source.getTailPos?.any fun stop =>
    nativeReference.getPos?.any fun nativeStart => nativeReference.getTailPos?.any fun nativeStop =>
      start <= nativeStart && nativeStop <= stop
  let ref := if contained then nativeReference
    else if source.getPos?.isSome then source else nativeReference
  let fileMap ← getFileMap
  let position := fileMap.toPosition (ref.getPos?.getD 0)
  let endPosition := fileMap.toPosition (ref.getTailPos?.getD (ref.getPos?.getD 0))
  let options ← getOptions
  let diagnostic : Diagnostic := {
    code, operation, message, expectedType := expected, actualType := actual?
    requiredInterface := if code == "dsl.chain_not_composable" then none else requiredInterface
    context := ← diagnosticContext
    line := position.line, column := position.column
    endLine := endPosition.line, endColumn := endPosition.column
    hint, backend := if futureproof.backendErrors.get options then some raw else none
  }
  let text := if futureproof.diagnosticsJson.get options then (toJson diagnostic).compress else diagnostic.render
  return .error ref (.tagged `FutureProof.diagnostic text)

def diagnosticMessageException (source : Syntax) (message : Message) : CoreM Exception := do
  if message.fileName != (← getFileName) then return .error source message.data
  let fileMap ← getFileMap
  let start := fileMap.ofPosition message.pos
  let stop := fileMap.ofPosition (message.endPos.getD message.pos)
  let reference := source.find? (fun candidate => candidate.getPos? == some start && candidate.getTailPos? == some stop)
  let reference := reference.getD (.node (.synthetic start stop true) `FutureProof.diagnosticReference #[])
  return .error reference message.data

def protectDeferredDiagnostics (operation : String) (source : Syntax)
    (existed : MVarId → Bool) : TermElabM Unit := do
  for identifier in (← getThe Term.State).pendingMVars do
    if existed identifier then continue
    let some declaration ← getSyntheticMVarDecl? identifier | continue
    let .coe header expected value function original := declaration.kind | continue
    let translated := fun goal target supplied => do
      let cause ← try
        if let some render := original then
          pure (Exception.error declaration.stx (← render goal target supplied))
        else
          withRef declaration.stx <| throwTypeMismatchError header target
            (← inferType supplied) supplied function m!""
      catch error => pure error
      throw (← diagnosticException operation source (some target) cause)
    let kind := SyntheticMVarKind.coe header expected value function (some translated)
    modifyThe Term.State fun state =>
      {state with syntheticMVars := state.syntheticMVars.insert identifier {declaration with kind}}

def withDiagnostic (operation : String) (source : Syntax) (expected? : Option Expr)
    (action : TermElabM result) : TermElabM result := do
  let messages ← Core.getMessageLog
  let previous := (← getThe Term.State).syntheticMVars
  let initial ← Term.saveState
  tryCatchRuntimeEx (do
    let result ← action
    protectDeferredDiagnostics operation source (fun identifier => (previous.get? identifier).isSome)
    let newMessages := (← Core.getMessageLog).toArray.extract messages.toArray.size (← Core.getMessageLog).toArray.size
    if let some failure := newMessages.find? (fun message => message.severity == .error) then
      throw (← diagnosticMessageException source failure)
    return result) fun error => do
    if error matches .internal .. then throw error
    let emitted := (← Core.getMessageLog).toArray
    let cause := (emitted.extract messages.toArray.size emitted.size).find? (fun message => message.severity == .error)
    let error ← if let some message := cause then diagnosticMessageException source message else pure error
    let error ← diagnosticException operation source expected? error
    initial.restore (restoreInfo := true)
    throw error

def withCommandDiagnostic (operation : String) (source : Syntax)
    (action : Elab.Command.CommandElabM Unit) : Elab.Command.CommandElabM Unit := do
  let initial ← get
  try
    action
    let messages := (← get).messages.toArray
    if let some failure := (messages.extract initial.messages.toArray.size messages.size).find? (fun message => message.severity == .error) then
      throw (← Elab.Command.liftCoreM (diagnosticMessageException source failure))
  catch error =>
    if error matches .internal .. then throw error
    let error ← Elab.Command.liftTermElabM (liftM (diagnosticException operation source none error))
    modify fun state => { state with env := initial.env, messages := initial.messages, snapshotTasks := initial.snapshotTasks }
    throw error

end FutureProof
