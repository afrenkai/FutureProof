module

public import FutureProof.Backend.Repair.Evidence
public import FutureProof.Backend.Recipes
public import FutureProof.Backend.Interfaces

@[expose] public meta section

open Lean Elab Term Meta

namespace FutureProof.Planning

def Draft.factLines (draft : Draft) (facts : Array Fact) (indent : String) : Array String :=
  facts.map fun fact =>
    let unfinished := fact.node.any (fun index => draft.nodes[index]!.status != .checked)
    let detail := if fact.isRecursive then " (recursive call; termination pending)"
      else if unfinished then " (unfinished)" else ""
    s!"{indent}Available: {fact.name}: {fact.type}{detail}"

def diagnosticLines (failure : Json) (indent : String) : Array String := Id.run do
  let .ok diagnostic := (fromJson? failure : Except String Diagnostic) | return #[]
  let mut lines := #[s!"{indent}Problem ({diagnostic.code}): {diagnostic.message}"]
  if let some requirement := diagnostic.requiredInterface then
    lines := lines.push s!"{indent}Required implementation: {requirement}"
  return lines.push s!"{indent}Hint: {diagnostic.hint}"

def Draft.render (draft : Draft) : String := Id.run do
  let pending := draft.nodes.filter fun node => node.status == .open || node.status == .failed
  let heading := if draft.complete then s!"All steps check for {draft.name}."
    else if pending.size == 1 then s!"Draft {draft.name}: 1 step needs work."
      else s!"Draft {draft.name}: {pending.size} steps need work."
  let mut lines := #[heading, s!"Goal: {draft.goal}"]
  let names := fun indices : Array Nat => indices.map fun index =>
    let required := draft.nodes[index]!
    required.name ++ if required.path.size <= 1 then ""
      else " at [" ++ String.intercalate ", " (required.path.toList.map toString) ++ "]"
  for node in draft.nodes do
    let location := if node.path.size <= 1 then toString node.index
      else "[" ++ String.intercalate ", " (node.path.toList.map toString) ++ "]"
    lines := lines.push s!"{location}. {node.name}: {node.goal} — {node.status.label}"
    unless node.parents.isEmpty do
      lines := lines.push s!"   Uses: {String.intercalate ", " (names node.parents).toList}"
    if node.repairKind == "FutureProof.missingEvidence" && node.status != .checked then
      lines := lines.push "   A replacement here supplies using(...) for the recursion header."
    if !node.checks.isEmpty then
      if node.checks.size > 1 then
        lines := lines.push s!"   One replacement must satisfy all {node.checks.size} checks."
      for check in node.checks do
        lines := lines.push s!"   Recursive check {check.caseIndex + 1}: {check.goal} — {check.status.label}"
        unless check.waitingOn.isEmpty do
          lines := lines.push s!"      Waiting for: {String.intercalate ", " (names check.waitingOn).toList}"
        unless check.prerequisites.isEmpty do
          let earlier := check.prerequisites.map (fun index => toString (index + 1))
          lines := lines.push s!"      Needs recursive checks: {String.intercalate ", " earlier.toList}"
        if check.status != .checked then lines := lines ++ draft.factLines check.context "      "
        if let some failure := check.diagnostic then lines := lines ++ diagnosticLines failure "      "
    else
      if node.status == .open || node.status == .failed then
        lines := lines ++ draft.factLines node.context "   "
      if let some failure := node.diagnostic then lines := lines ++ diagnosticLines failure "   "
  return String.intercalate "\n" lines.toList

def Source.operation (source : Source) : String :=
  if source.kind == .theorem then "proof draft"
  else s!"{source.kind.label} {source.name.getId.eraseMacroScopes}"

def Source.toDeclaration (draft : Source) : MacroM (TSyntax `command) := withRef draft.name do
  let name := draft.name
  let parameters := draft.parameters
  let goal := draft.goal
  let steps := draft.steps
  let result := draft.result
  let termination := draft.termination
  match draft.kind with
  | .theorem =>
      `(command| proof_theorem $name:ident ($parameters:proofParam,*) returns ($goal:term) {
        $steps:proofStmt* return $result:term;
      })
  | .function =>
      `(command| fn $name:ident ($parameters:proofParam,*) returns ($goal:term) $[$termination:terminationClause]? {
        $steps:proofStmt* return $result:term;
      })
  | .implementation =>
      if draft.isLocal then
        `(command| local impl $name:ident ($parameters:proofParam,*) returns ($goal:term) {
          $steps:proofStmt* return $result:term;
        })
      else
        `(command| impl $name:ident ($parameters:proofParam,*) returns ($goal:term) {
          $steps:proofStmt* return $result:term;
        })

def elaborateSignature (source : Source) (typeSyntax : Term) : TermElabM Expr := withoutErrToSorry do
  let signature ← elabType typeSyntax
  synthesizeSyntheticMVarsNoPostponing
  let signature ← if source.kind == .theorem || (← isProp signature) then
    levelMVarToParam signature
  else pure signature
  if source.kind != .theorem && signature.hasLevelMVar then
    withUniverseInference <| ensureComplete typeSyntax signature
  else ensureComplete typeSyntax signature

def inspectBody (source : Source) (recursivePeers : Array Expr := #[]) : TermElabM Draft := do
  let originalName := source.name
  let namespacePrefix := if recursivePeers.isEmpty then declarationNamespace source.name.getId else Name.anonymous
  let source := {source with name := mkIdentFrom source.name (withoutDeclarationNamespace namespacePrefix source.name.getId)}
  withDeclarationNamespace namespacePrefix <| withOptions declarationOptions <| withSaveInfoContext do
    withDiagnostic source.operation (← getRef) none do
      let type ← liftMacroM <| bindParameters source.parameters source.goal false
      let declared ← liftMacroM <| parseParameters source.parameters
      let signature ← elaborateSignature source type
      let inspectParameters (recursiveSelf? : Option Expr) :=
        forallBoundedTelescope signature (some source.parameters.size) fun inputs target => do
          if source.kind == .theorem then
            unless ← isProp target do throwErrorAt source.goal "proof draft expects a proposition"
          if source.kind == .implementation then
            unless (← isClass? target).isSome do
              throwErrorAt source.goal "implementation target is not an interface"
          for index in [:inputs.size] do
            addLocalVarInfo declared[index]!.name inputs[index]!
          let external := (← getLCtx).getFVars
          inspectNestedBody source.name.getId.eraseMacroScopes.toString external target source.steps source.result
            (recursiveSelf?.map Expr.fvarId!) (recursivePeers.map Expr.fvarId!)
      let inspect := do
        if source.kind == .function && recursivePeers.isEmpty then
          let callable ← if source.parameters.isEmpty then mkArrow (mkConst ``Unit) signature else pure signature
          let fullName := declarationFullName (← getCurrNamespace) source.name.getId
          withAuxDecl (declarationShortName source.name.getId) (markCallType callable source.parameters.size true) fullName fun recursiveSelf => inspectParameters (some recursiveSelf)
        else inspectParameters none
      let draft ← if signature.hasLevelMVar then withUniverseInference inspect else inspect
      return {draft with name := originalName.getId.eraseMacroScopes.toString, declarationKind := source.kind.label, isLocal := source.isLocal}

def Source.measureExpression? (source : Source) : Option Term := do
  let termination ← source.termination
  if let `(terminationClause| decreases($measure:term) $[using($evidence:term)]?) := termination then
    discard <| pure evidence
    return measure
  if let `(terminationClause| decreases structurally($measure:term)) := termination then return measure
  none

partial def measureView (expression : Term) : Term × Option Term :=
  match expression with
  | `(($value:term : $type:term)) => (value, some type)
  | `(($value:term)) => measureView value
  | other => (other, none)

def inspectMeasure (source : Source) (mutualGroup : Bool := false) : TermElabM (Option Draft) := do
  let some measure := source.measureExpression? | return none
  let namespacePrefix := if mutualGroup then Name.anonymous else declarationNamespace source.name.getId
  withDeclarationNamespace namespacePrefix <| withOptions declarationOptions <| withSaveInfoContext do
    withDiagnostic "measure" measure none do
      let signatureSource ← liftMacroM <| bindParameters source.parameters source.goal false
      let signature ← elaborateSignature source signatureSource
      let inspect := do
        let callable ← if source.parameters.isEmpty then mkArrow (mkConst ``Unit) signature else pure signature
        let callable := markCallType callable source.parameters.size true
        let names ← terminationParameterNames callable
        let hidden ← declaredCallHiddenParameters callable
        elabFunBinders (names.map (fun name => (mkIdent name).raw)) (some callable) fun inputs target => do
          discard <| pure target
          unless inputs.size == hidden.size do throwError "invalid DSL termination parameter count"
          let mut context ← getLCtx
          for index in [:inputs.size] do
            if hidden[index]! then context := context.setKind inputs[index]!.fvarId! .implDetail
          withLCtx context (← getLocalInstances) do
            let (value, annotation) := measureView measure
            let goal ← if let some annotation := annotation then
              withDiagnostic "type of measure" annotation none do
                withoutErrToSorry <| ensureComplete annotation (← elabType annotation)
            else mkFreshTypeMVar
            return some (← inspectNestedBody "measure" context.getFVars goal #[] value)
      if signature.hasLevelMVar then withUniverseInference inspect else inspect

def mergeMeasure (source : Source) (draft measure : Draft) : Command.CommandElabM Draft := do
  let offset := draft.nodes.size
  let headerPath := source.steps.size + 2
  let headerNodes := measure.nodes.map fun node =>
    let diagnostic := node.diagnostic.map fun diagnostic =>
      if (diagnostic.getObjValAs? String "operation").toOption == some "return" then
        diagnostic.setObjVal! "operation" (toJson "measure")
      else diagnostic
    {node with
      index := node.index + offset
      name := if node.name == "return" then "measure" else s!"measure.{node.name}"
      path := #[headerPath] ++ node.path.extract 1 node.path.size
      parents := node.parents.map (· + offset)
      children := node.children.map (· + offset)
      waitingOn := node.waitingOn.map (· + offset)
      context := node.context.map (fun fact => {fact with node := fact.node.map (· + offset)})
      checks := node.checks.map fun check => {check with
        waitingOn := check.waitingOn.map (· + offset)
        context := check.context.map (fun fact => {fact with node := fact.node.map (· + offset)})}
      diagnostic}
  let nodes := draft.nodes ++ headerNodes
  let result := nodes.size
  let bodyResult := draft.nodes[draft.result]!
  let measureResult := measure.nodes[measure.result]!
  let pending := nodes.filter (fun node => node.status == .open || node.status == .failed) |>.map (·.index)
  let fileMap ← Command.liftTermElabM getFileMap
  let position := fileMap.toPosition (source.name.raw.getPos?.getD 0)
  let ending := fileMap.toPosition (source.result.raw.getTailPos?.getD 0)
  let root : DraftNode := {
    index := result, name := "declaration", goal := "Check the function and its recursive calls"
    status := .waiting, parents := #[draft.result, offset + measure.result]
    children := #[draft.result, offset + measure.result]
    dependenciesComplete := false, waitingOn := pending
    wave := max bodyResult.wave measureResult.wave + 1
    context := #[], diagnostic := none
    line := position.line, column := position.column, endLine := ending.line, endColumn := ending.column}
  return {draft with complete := false, declarationChecked := false, nodes := nodes.push root, result}

def isMeasureDiagnostic (source : Source) (diagnostic : Json) : Command.CommandElabM Bool := do
  let some measure := source.measureExpression? | return false
  let .ok line := diagnostic.getObjValAs? Nat "line" | return false
  let .ok column := diagnostic.getObjValAs? Nat "column" | return false
  let fileMap ← Command.liftTermElabM getFileMap
  let position := fileMap.ofPosition {line, column}
  return measure.raw.getPos?.any fun start => measure.raw.getTailPos?.any fun stop =>
    start <= position && position <= stop

def inspect (name : Ident) (parameters : Array (TSyntax `proofParam)) (goal : Term)
    (steps : Array (TSyntax `proofStmt)) (result : Term) : TermElabM Draft :=
  inspectBody {name, parameters, goal, steps, result}

def parseSource (source : Syntax) : MacroM Source := do
  match source with
  | `(command| proof_theorem $name:ident ($parameters:proofParam,*) returns ($goal:term) { $steps:proofStmt* return $result:term; }) =>
      return {name, parameters := parameters.getElems, goal, steps, result}
  | `(command| proof_theorem $name:ident ($parameters:proofParam,*) : $goal:term := $body:term) =>
      let (steps, result) := FutureProof.proofParts body
      return {name, parameters := parameters.getElems, goal, steps, result}
  | `(command| proof_theorem $name:ident ($parameters:proofParam,*) returns ($goal:term) { $recipe:proofRecipe }) =>
      return {name, parameters := parameters.getElems, goal, steps := #[], result := ← `(derive { $recipe:proofRecipe })}
  | `(command| fn $name:ident ($parameters:proofParam,*) returns ($goal:term) $[$termination:terminationClause]? { $steps:proofStmt* return $result:term; }) =>
      return {kind := .function, name, parameters := parameters.getElems, goal, steps, result, termination}
  | `(command| fn $name:ident ($parameters:proofParam,*) : $goal:term $[$termination:terminationClause]? := $body:term) =>
      let (steps, result) := FutureProof.proofParts body
      return {kind := .function, name, parameters := parameters.getElems, goal, steps, result, termination}
  | `(command| $[local%$locality?]? impl $name:ident ($parameters:proofParam,*) returns ($goal:term) { $steps:proofStmt* return $result:term; }) =>
      return {kind := .implementation, isLocal := locality?.isSome, name, parameters := parameters.getElems, goal, steps, result}
  | other => Macro.throwErrorAt other "proof planning expects a proof_theorem, fn, or impl declaration"

structure DeclarationFailure where
  diagnostic : Json
  reference : Syntax
  owner : Option String := none

def validateCommand (declaration : Syntax) (sources : Array Source) (operation : String)
    : Command.CommandElabM (Option DeclarationFailure) := do
  let initial ← get
  try
    Command.withScope (fun scope => {scope with opts := futureproof.diagnosticsJson.set (Elab.async.set scope.opts false) true}) <|
      withCommandDiagnostic operation declaration do
        Command.elabCommand declaration
    discard <| IO.wait (← getEnv).checked
    return none
  catch error =>
    if error matches .internal .. then throw error
    let owner := (sources.find? fun source =>
      error.toMessageData.hasTag (· == mutualMemberTag source.name.getId.eraseMacroScopes.toString)).map
        (fun source => source.name.getId.eraseMacroScopes.toString)
    let diagnostic ← Command.liftTermElabM <| diagnosticException operation declaration none error
    match Json.parse (← diagnostic.toMessageData.toString) with
    | .ok value => return some {diagnostic := value, reference := error.getRef, owner}
    | .error message => throwError "invalid draft diagnostic: {message}"
  finally
    set initial

def validateDeclaration (source : Source) : Command.CommandElabM (Option Json) := do
  let declaration ← liftMacroM source.toDeclaration
  return (← validateCommand declaration #[source] source.operation).map (·.diagnostic)

def terminationFailureNode (source : Source) (draft : Draft) (diagnostic : Json) : Command.CommandElabM (Option DraftNode) := do
  let some termination := source.termination | return none
  let `(terminationClause| decreases($measure:term) $[using($evidence:term)]?) := termination | return none
  let .ok goal := diagnostic.getObjValAs? String "expectedType" | return none
  let .ok bindings := diagnostic.getObjValAs? (Array Json) "context"
    | throwError "invalid recursion proof context"
  let context ← bindings.mapM fun binding => do
    let .ok name := binding.getObjValAs? String "name" | throwError "invalid recursion proof name"
    let .ok type := binding.getObjValAs? String "type" | throwError "invalid recursion proof type"
    return ({name, type, node := none} : Fact)
  let fileMap ← Command.liftTermElabM getFileMap
  let .ok line := diagnostic.getObjValAs? Nat "line" | return none
  let .ok column := diagnostic.getObjValAs? Nat "column" | return none
  let .ok endLine := diagnostic.getObjValAs? Nat "endLine" | return none
  let .ok endColumn := diagnostic.getObjValAs? Nat "endColumn" | return none
  let matchesDiagnostic := fun candidate : Syntax =>
    let position := fileMap.toPosition (candidate.getPos?.getD 0)
    let ending := fileMap.toPosition (candidate.getTailPos?.getD 0)
    position.line == line && position.column == column && ending.line == endLine && ending.column == endColumn
  let .ok code := diagnostic.getObjValAs? String "code" | throwError "invalid recursion proof diagnostic"
  let errorStart := fileMap.ofPosition {line, column}
  let errorStop := fileMap.ofPosition {line := endLine, column := endColumn}
  let containsDiagnostic := fun candidate : Syntax =>
    candidate.getPos?.any fun start => candidate.getTailPos?.any fun stop =>
      start <= errorStart && errorStop <= stop
  let target : Option (String × Term × Nat) :=
    if containsDiagnostic measure.raw then some ("measure", measure, source.steps.size + 2)
    else evidence.map (fun value => ("decrease", value, source.steps.size + 1))
  let some (name, expression, path) := target | return none
  let repair? := if isProofHole expression || expression.raw.isIdent || matchesDiagnostic expression.raw then some expression.raw else
    expression.raw.find? (fun candidate => candidate.getPos?.isSome && !candidate.isAtom && matchesDiagnostic candidate)
  let repair? := if repair?.isSome || code != "dsl.unresolved_hole" then repair? else
    let first := expression.raw.find? (fun candidate => isProofHole ⟨candidate⟩)
    first.filter (fun candidateHole => (expression.raw.find? (fun candidate => isProofHole ⟨candidate⟩ && candidate != candidateHole)).isNone)
  let some repair := repair? | return none
  let start := repair.getPos?.getD 0
  let stop := repair.getTailPos?.getD start
  let position := fileMap.toPosition start
  let ending := fileMap.toPosition stop
  return some {
    index := draft.nodes.size, name, goal
    status := if code == "dsl.unresolved_hole" then .open else .failed
    parents := #[], dependenciesComplete := true, waitingOn := #[], wave := 0
    context, diagnostic := some diagnostic
    line := position.line, column := position.column, endLine := ending.line, endColumn := ending.column
    path := #[path]
    repairStart := start.byteIdx, repairEnd := stop.byteIdx, repairKind := repair.getKind.toString
  }

def attachDeclarationFailure (source : Source) (draft : Draft) (diagnostic : Json) : Command.CommandElabM Draft := do
  if let some decrease ← terminationFailureNode source draft diagnostic then
    let nodes := (draft.nodes.push decrease).modify draft.result fun node =>
      {node with
        status := .waiting, diagnostic := none, dependenciesComplete := false
        parents := node.parents.push decrease.index, waitingOn := (node.waitingOn.push decrease.index).qsort (· < ·), wave := max node.wave 1}
    return {draft with complete := false, nodes}
  let nodes := draft.nodes.modify draft.result fun node =>
    {node with status := .failed, diagnostic := some diagnostic, dependenciesComplete := false}
  return {draft with complete := false, nodes}

def inspectSource (source : Source) : Command.CommandElabM Draft :=
  Command.withScope (fun scope => {scope with opts := declarationOptions scope.opts}) do
    let body ← Command.runTermElabM fun sectionVariables => do
      discard <| pure sectionVariables
      inspectBody source
    let failure ← if body.complete then validateDeclaration source else pure none
    if body.complete && failure.isNone then return {body with declarationChecked := true}
    let measure ← if source.measureExpression?.isSome then
      Command.runTermElabM fun sectionVariables => do
        discard <| pure sectionVariables
        inspectMeasure source
    else pure none
    let pending := measure.filter (fun draft => !draft.complete)
    let prepared ← if let some measure := pending then mergeMeasure source body measure else pure body
    let draft ← if source.recursionHeader?.isSome then do
      let declaration ← liftMacroM source.toDeclaration
      let captured ← captureNativeEvidence declaration
      attachRecursionEvidence #[source] prepared captured declaration
    else pure prepared
    if let some diagnostic := failure then
      if pending.isSome && (← isMeasureDiagnostic source diagnostic) then return draft
      if ← evidenceRepresentsFailure source draft diagnostic then return draft
      if ← isEvidenceDiagnostic source diagnostic then
        let nodes := draft.nodes.modify draft.result fun node =>
          {node with
            name := "declaration"
            status := .failed
            dependenciesComplete := false
            diagnostic := some diagnostic
            repairKind := ""}
        return {draft with complete := false, nodes}
      attachDeclarationFailure source draft diagnostic
    else return draft

end FutureProof.Planning
