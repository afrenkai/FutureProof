module

public import FutureProof.Backend.Repair.Nested
public import FutureProof.Backend.Functions

@[expose] public meta section

open Lean Elab Term Meta

namespace FutureProof.Planning

structure NativeInput where
  tag : Name
  source : Syntax

structure CapturedRecursion where
  base : Environment
  environment : Environment
  evidence : Array NativeEvidence := #[]
  inputs : Array NativeInput := #[]
  failure? : Option Exception := none

def orderNativeEvidence (evidence : Array NativeEvidence) : TermElabM (Array NativeEvidence) := do
  let mut pending ← evidence.mapM fun entry => withMCtx entry.metacontext do
    let goal ← instantiateMVars entry.goal
    if ← hasUnresolvedPlaceholders goal then throwError "unresolved recursion-evidence dependencies"
    return {entry with goal, placeholder := ← instantiateMVars entry.placeholder}
  let mut ordered := #[]
  while !pending.isEmpty do
    let tags := pending.filterMap fun entry => draftHoleName? entry.placeholder
    let mut ready? := none
    for index in [:pending.size] do
      let entry := pending[index]!
      let dependencies ← withMCtx entry.metacontext <|
        withLCtx entry.context entry.localInstances <| collectInputHoles entry.goal tags
      if dependencies.isEmpty then
        ready? := some index
        break
    let some index := ready? | throwError "cyclic recursion-evidence dependencies"
    ordered := ordered.push pending[index]!
    pending := pending.eraseIdx! index
  return ordered

def captureNativeEvidence (declaration : Syntax) : Command.CommandElabM CapturedRecursion := do
  let session ← Command.liftTermElabM (freshProofName `nativeEvidenceCapture)
  let initial ← get
  let base ← getEnv
  try
    modifyEnv (fun environment => draftRoots.modifyState environment (·.push session))
    modifyEnv (fun environment => nativeDraftRoots.modifyState environment (·.push session))
    let options := (← Command.getScope).opts
    let options := futureproof.draftSession.set
      (futureproof.inspectDraft.set (futureproof.diagnosticsJson.set (Elab.async.set options false) true) true) session
    withEnableInfoTree true <| Command.withScope (fun scope => {scope with opts := options}) do
      withCommandDiagnostic "recursion evidence" declaration <| Command.elabCommand declaration
    discard <| IO.wait (← getEnv).checked
    let information ← getInfoState
    let information ← IO.wait information.substituteLazy
    let trees := information.trees.map (·.substitute information.assignment)
    let evidence := (trees.foldl (fun captured tree => captured ++ nativeEvidenceScopes tree) #[]).filter
      (fun captured => captured.session == session)
    let evidence ← Command.liftTermElabM (orderNativeEvidence evidence)
    let scopes := (trees.foldl (fun captured tree => captured ++ draftScopes tree) #[]).filter
      (fun captured => captured.session == session)
    let mut inputs : Array NativeInput := #[]
    for scope in scopes do
      for node in scope.nodes do
        if node.isHole || node.failure?.isSome then
          if let some tag := node.value?.bind draftHoleName? then
            unless inputs.any (fun input => input.tag == tag) do
              inputs := inputs.push {tag, source := if node.step.isResult then node.step.value.raw else node.step.source}
    return {base, environment := ← getEnv, evidence, inputs}
  catch error =>
    if error matches .internal .. then throw error
    return {base, environment := base, failure? := some error}
  finally
    set initial

def withCapturedEvidence (captured : CapturedRecursion) (evidence : NativeEvidence)
    (action : Expr → TermElabM result) : TermElabM result := do
  let replayPrefix ← freshProofName `nativeEvidenceReplay
  let initial ← Term.saveState
  try
    setNGen {namePrefix := replayPrefix}
    withMCtx evidence.metacontext <| withLCtx evidence.context evidence.localInstances do
      setEnv captured.environment
      modifyThe Meta.State fun state => {state with cache := {}}
      let goal ← expandDraftConstants captured.base (← instantiateMVars evidence.goal)
      let mut context := evidence.context
      for declaration in evidence.context do
        let type ← expandDraftConstants captured.base (← instantiateMVars declaration.type)
        let value ← (declaration.value? (allowNondep := true)).mapM fun value => do
          expandDraftConstants captured.base (← instantiateMVars value)
        context := context.modifyLocalDecl declaration.fvarId fun declaration =>
          let declaration := declaration.setType type
          if let some value := value then declaration.setValue value else declaration
      setEnv captured.base
      modifyThe Meta.State fun state => {state with cache := {}}
      withTheReader Core.Context (fun reader => {reader with currNamespace := .anonymous, openDecls := evidence.openDecls}) <|
        withDeclarationNamespace evidence.namespacePrefix <|
          withLCtx context evidence.localInstances <| action goal
  finally
    initial.restore (restoreInfo := false)

end FutureProof.Planning
