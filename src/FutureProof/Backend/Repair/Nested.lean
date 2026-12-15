module

public import FutureProof.Backend.Repair.Model
public import FutureProof.Backend.Recipes

@[expose] public meta section

open Lean Elab Term Meta

namespace FutureProof.Planning

def checkNestedStep (step : Step) (expected? : Option Expr) : TermElabM Checked :=
  withOptions (fun options => futureproof.draftOwner.set options step.draftId) <|
   withDeclName step.draftId do
    if isProofHole step.value then return ← recordDraftFailure step expected? none
    try
      withDiagnostic step.operation step.value expected? do
        let before := (← getThe Core.State).snapshotTasks.size
        let checked ← checkStep step expected?
        Plan.validateSnapshots before
        return checked
    catch error =>
      if error.isInterrupt then throw error
      recordDraftFailure step expected? (some error)

def elaborateDraftBlock (steps : Array (TSyntax `proofStmt)) (result : Term)
    (expected? : Option Expr) (scopeId? : Option Name := none) : TermElabM Expr := do
  let source ← getRef
  let owner := futureproof.draftOwner.get (← getOptions)
  let session := futureproof.draftSession.get (← getOptions)
  let id ← match scopeId? with
    | some id => pure id
    | none => freshProofName `draftScope
  withDeclName id do
    let parsed ← liftMacroM <| steps.mapM parseStep
    let parsed ← parsed.mapM fun step => do
      return {step with draftId := ← freshProofName `draftStep}
    lowerProof parsed result expected? (fun nodes result => do
      let nodes ← executeJobs nodes
      pushInfoLeaf <| .ofCustomInfo {stx := source, value := Dynamic.mk ({id, session, owner, source, context := ← getLCtx, metacontext := ← getMCtx, nodes} : DraftScope)}
      assemble nodes result) checkNestedStep

def expandDraftConstants (base : Environment) (value : Expr) : TermElabM Expr := do
  let checkedBase ← IO.wait base.checked
  let checkedCurrent ← IO.wait (← getEnv).checked
  Core.transform value (pre := fun expression => do
    if let .const name levels := expression then
      if (checkedBase.find? name).isNone then
        if let some information := checkedCurrent.find? name then
          if let some body := information.value? (allowOpaque := true) then
            return .visit (body.instantiateLevelParams information.levelParams levels)
    return .continue)

partial def closeDraftHoles (value : Expr) : TermElabM Expr := do
  let ready := value.find? fun expression =>
    if let some function := draftHoleFunction? expression then
      !(function.getArg! 0).bindingBody!.hasSorry
    else false
  let some occurrence := ready
    | if value.hasSorry then throwError "cyclic or untracked draft hole types" else return value
  let some candidate := draftHoleFunction? occurrence | throwError "invalid draft hole"
  withLocalDeclD `missing (← inferType candidate) fun evidence => do
    let replaced := value.replace fun expression => if expression == candidate then some evidence else none
    let body ← closeDraftHoles replaced
    mkLambdaFVars #[evidence] body

partial def closeNativeDraftHoles (value : Expr) : TermElabM Expr := do
  let some placeholderConstant := value.find? (·.isConstOf ``sorryAx) | return value
  withLocalDeclD `draftInput (← inferType placeholderConstant) fun input => do
    let replaced := value.replace fun expression => if expression == placeholderConstant then some input else none
    let closed ← closeNativeDraftHoles replaced
    mkLambdaFVars #[input] closed

set_option linter.unusedVariables false in
partial def collectInputHoles (value : Expr) (inputs : Array Name)
    (visited : Std.HashSet FVarId := {}) : MetaM (Array Name) := do
  if let some tag := draftHoleName? value then
    return if inputs.contains tag then #[tag] else #[]
  let expressions ← match value with
    | .fvar identifier =>
        if visited.contains identifier then return #[]
        let some declaration := (← getLCtx).find? identifier | return #[]
        let values := (declaration.value? (allowNondep := true)).toArray
        pure (#[declaration.type] ++ values)
    | .app function argument => pure #[function, argument]
    | .lam name type body information | .forallE name type body information => pure #[type, body]
    | .letE name type definition body nondependent => pure #[type, definition, body]
    | .mdata information body | .proj structureName index body => pure #[body]
    | other => pure #[]
  let visited := if value.isFVar then visited.insert value.fvarId! else visited
  let mut found := #[]
  for expression in expressions do
    for tag in ← collectInputHoles expression inputs visited do
      unless found.contains tag do found := found.push tag
  return found

def scopePosition (scope : DraftScope) : Nat :=
  scope.nodes[0]?.bind (fun node => node.step.value.raw.getPos?) |>.getD (scope.source.getPos?.getD 0) |>.byteIdx

def orderedScopes (root : Name) (scopes : Array DraftScope) : TermElabM (Array (DraftScope × Array Nat)) := do
  let some first := scopes.find? (fun scope => scope.id == root) | throwError "missing root draft scope"
  let mut ordered : Array (DraftScope × Array Nat) := #[(first, #[])]
  let mut position := 0
  while position < ordered.size do
    let (scope, path) := ordered[position]!
    for index in [:scope.nodes.size] do
      let owner := scope.nodes[index]!.step.draftId
      let children := scopes.filter (fun child => child.id != root && child.owner == owner)
      let children := children.qsort (fun left right => scopePosition left < scopePosition right)
      for childIndex in [:children.size] do
        ordered := ordered.push (children[childIndex]!, path ++ #[index, childIndex])
    position := position + 1
  unless ordered.size == scopes.size do
    throwError "nested draft context could not be attached to its proof step"
  return ordered

structure LocatedNode where
  node : Node
  context : LocalContext
  metacontext : MetavarContext
  path : Array Nat
  children : Array Nat := #[]
  deriving Inhabited

partial def waitingFor (nodes : Array LocatedNode) (parents : Array (Array Nat))
    (index : Nat) (visiting : Array Nat := #[]) : StateT (Std.HashMap Nat (Array Nat × Nat)) TermElabM (Array Nat × Nat) := do
  if let some checked := (← get).get? index then return checked
  if visiting.contains index then throwError "cyclic draft dependencies"
  let node := nodes[index]!.node
  let mut waiting := if node.isHole || node.failure?.isSome then #[index] else #[]
  let mut wave := 0
  for parent in parents[index]! do
    let (required, depth) ← waitingFor nodes parents parent (visiting.push index)
    for dependency in required do
      unless waiting.contains dependency do waiting := waiting.push dependency
    wave := max wave (depth + 1)
  let checked := (waiting.qsort (· < ·), wave)
  modify (·.insert index checked)
  return checked

def describeNestedInputs (name : String) (goal : Expr) (root : Name) (base : Environment)
    (external : Array Expr) (body : Expr) (recursiveSelf? : Option FVarId := none) (recursivePeers : Array FVarId := #[])
    (inputHoles : Array Name := #[]) (compactContext : Bool := false) : TermElabM DraftInspection := do
  let scopes := (← getInfoTrees).foldl (fun scopes tree => scopes ++ draftScopes tree) #[]
  let scopes := scopes.filter (fun scope => scope.session == root)
  let ordered ← orderedScopes root scopes
  let mut located : Array LocatedNode := #[]
  let mut offsets := #[]
  for (scope, path) in ordered do
    offsets := offsets.push located.size
    for index in [:scope.nodes.size] do
      located := located.push {node := scope.nodes[index]!, context := scope.context, metacontext := scope.metacontext, path := path.push index}
  let mut bindings : Std.HashMap FVarId Nat := {}
  let mut owners : Std.HashMap Name Nat := {}
  for index in [:located.size] do
    bindings := bindings.insert located[index]!.node.binding.fvarId! index
    owners := owners.insert located[index]!.node.step.draftId index
  for scopeIndex in [1:ordered.size] do
    let scope := ordered[scopeIndex]!.1
    let some owner := owners.get? scope.owner | throwError "missing nested draft owner"
    let result := offsets[scopeIndex]! + scope.nodes.size - 1
    located := located.modify owner fun entry => {entry with children := entry.children.push result}
  let parents := located.map fun entry => Id.run do
    let value := if entry.node.isHole || entry.node.failure?.isSome then entry.node.binding else entry.node.value?.getD entry.node.binding
    let value := value.replace fun expression =>
      if (draftHoleFunction? expression).isSome then some (mkConst ``Unit.unit) else none
    let references := collectFVars (collectFVars {} entry.node.type) value
    let mut parents := references.fvarSet.toArray.filterMap (bindings.get? ·)
    for child in entry.children do
      unless parents.contains child do parents := parents.push child
    return parents.filter (· != (bindings.getD entry.node.binding.fvarId! 0)) |>.qsort (· < ·)
  let goal ← instantiateMVars goal
  let body ← instantiateMVars body
  let guarded := mkApp2 (mkConst `id [← getLevel goal]) goal body
  let closed ← mkLambdaFVars external guarded (usedOnly := compactContext) (usedLetOnly := compactContext)
  let closed ← expandDraftConstants base closed
  let closed ← instantiateMVars closed
  let owned := located.filterMap fun entry =>
    if entry.node.isHole || entry.node.failure?.isSome then entry.node.value?.bind draftHoleName? else none
  let authorized := owned ++ inputHoles
  unless onlyDraftHoles closed do
    throwError "draft contains an untracked unfinished claim (unmarked placeholder; {located.size} nodes)"
  if (closed.find? (fun value => (draftHoleName? value).any (fun tag => !authorized.contains tag))).isSome then
    throwError "draft contains an untracked unfinished claim (unowned placeholder; owned: {authorized})"
  let closed ← if (closed.find? isNativeDraftHole).isSome then closeNativeDraftHoles closed else closeDraftHoles closed
  let closed ← if (← getOptions).getBool `FutureProof.inferUniverses false then levelMVarToParam closed else pure closed
  if closed.hasSorry || closed.hasMVar then
    throwError "draft contains an untracked unfinished claim (unresolved value; sorry={closed.hasSorry}, metavariable={closed.hasMVar}, first={closed.find? Expr.isMVar})"
  match Kernel.check base {} closed with
  | .ok checkedType => discard <| pure checkedType
  | .error error => throwError "draft failed kernel checking: {error.toMessageData (← getOptions)}"
  let (waiting, cache) ← ((Array.range located.size).mapM (waitingFor located parents ·)).run {}
  discard <| pure cache
  let fileMap ← getFileMap
  let mut described : Array DraftNode := #[]
  let mut inputs : Array (Array Name) := #[]
  for index in [:located.size] do
    let entry := located[index]!
    let node := entry.node
    let dependencies ← withMCtx entry.metacontext <| withLCtx entry.context #[] do
      let typeInputs ← collectInputHoles node.type inputHoles
      let valueInputs ← if node.isHole || node.failure?.isSome then pure #[]
        else collectInputHoles (node.value?.getD node.binding) inputHoles
      return (typeInputs ++ valueInputs).foldl (fun unique tag => if unique.contains tag then unique else unique.push tag) #[]
    inputs := inputs.push dependencies
    let (required, wave) := waiting[index]!
    let waitingOn := required.filter (· != index)
    let status := if node.isHole then Status.open else if node.failure?.isSome then .failed
      else if waitingOn.isEmpty then .checked else .waiting
    let (goal, facts) ← withMCtx entry.metacontext <| withLCtx entry.context #[] do
      let cutoff := (← node.binding.fvarId!.getDecl).index
      let mut facts : Array Fact := #[]
      for declaration in (← getLCtx) do
        let recursive := recursiveSelf? == some declaration.fvarId || recursivePeers.contains declaration.fvarId
        if declaration.index < cutoff &&
            ((!declaration.isImplementationDetail && !isInterfaceScopeType declaration.type) || recursive) then
          let typeText ← diagnosticExpression (← instantiateMVars declaration.type)
          facts := facts.push {
            name := declaration.userName.eraseMacroScopes.toString
            type := typeText
            node := bindings.get? declaration.fvarId
            isRecursive := recursive
          }
      return (← diagnosticExpression node.type, facts)
    let source := node.step.value.raw
    let repair := if node.step.isResult then source else node.step.source
    let position := fileMap.toPosition (source.getPos?.getD 0)
    let endPosition := fileMap.toPosition (source.getTailPos?.getD (source.getPos?.getD 0))
    let diagnostic ← node.failure?.mapM fun error => do
      match Json.parse (← error.toMessageData.toString) with
      | .ok diagnostic => pure diagnostic
      | .error message => throwError "invalid draft diagnostic: {message}"
    described := described.push {
      index
      name := if node.step.isResult then "return" else node.step.id.getId.eraseMacroScopes.toString
      goal, status
      parents := parents[index]!
      dependenciesComplete := !node.isHole && node.failure?.isNone && !node.value?.any Expr.hasSorry
      waitingOn, wave
      context := facts
      diagnostic
      line := position.line
      column := position.column
      endLine := endPosition.line
      endColumn := endPosition.column
      path := entry.path
      children := entry.children
      repairStart := (repair.getPos?.getD 0).byteIdx
      repairEnd := (repair.getTailPos?.getD (repair.getPos?.getD 0)).byteIdx
      repairKind := repair.getKind.toString
    }
  let draft : Draft := {
    name
    goal := ← diagnosticExpression goal
    complete := described.all (fun node => node.status == .checked) && inputs.all Array.isEmpty
    nodes := described
    result := ordered[0]!.1.nodes.size - 1
  }
  return {draft, inputs}

def inspectNestedBodyInputs (name : String) (external : Array Expr) (goal : Expr)
    (steps : Array (TSyntax `proofStmt)) (result : Term) (recursiveSelf? : Option FVarId := none) (recursivePeers : Array FVarId := #[])
    (inputHoles : Array Name := #[]) (compactContext : Bool := false) : TermElabM DraftInspection := do
  let base ← getEnv
  let root ← freshProofName `draftRoot
  let initial ← Term.saveState
  setEnv (draftRoots.modifyState base (·.push root))
  try
    withEnableInfoTree true <| withOptions (fun options => futureproof.draftSession.set (futureproof.inspectDraft.set (futureproof.diagnosticsJson.set options true) true) root) do
      let body ← elaborateDraftBlock steps result (some goal) (some root)
      describeNestedInputs name goal root base external body recursiveSelf? recursivePeers inputHoles compactContext
  finally
    initial.restore (restoreInfo := false)

def inspectNestedBody (name : String) (external : Array Expr) (goal : Expr)
    (steps : Array (TSyntax `proofStmt)) (result : Term) (recursiveSelf? : Option FVarId := none) (recursivePeers : Array FVarId := #[]) : TermElabM Draft := do
  return (← inspectNestedBodyInputs name external goal steps result recursiveSelf? recursivePeers).draft

end FutureProof.Planning
