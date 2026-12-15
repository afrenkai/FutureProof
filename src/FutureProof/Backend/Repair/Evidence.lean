module

public import FutureProof.Backend.Repair.EvidenceCapture

@[expose] public meta section

open Lean Elab Term Meta

namespace FutureProof.Planning

def Source.evidenceExpression? (source : Source) : Option Term := do
  let termination ← source.termination
  let `(terminationClause| decreases($measure:term) using($evidence:term)) := termination | none
  discard <| pure measure
  return evidence

def Source.recursionHeader? (source : Source) : Option (TSyntax `terminationClause) := do
  let termination ← source.termination
  let `(terminationClause| decreases($measure:term) $[using($evidence:term)]?) := termination | none
  discard <| pure (measure, evidence)
  return termination

def Source.evidenceInsertion? (source : Source) : Option Nat := do
  guard source.evidenceExpression?.isNone
  let header ← source.recursionHeader?
  return (← header.raw.getTailPos?).byteIdx

def automaticEvidenceInspection (source : Source) (inspection : DraftInspection) (fileMap : FileMap)
    : DraftInspection := Id.run do
  let some position := source.evidenceInsertion? | return inspection
  let root := inspection.draft.nodes[inspection.draft.result]!
  let pending := inspection.draft.nodes.any (fun node => node.status == .open || node.status == .failed)
  let diagnostic := (inspection.draft.nodes.find? (fun node => node.diagnostic.isSome)).bind (·.diagnostic)
  let diagnostic := diagnostic.map fun diagnostic =>
    let code := (diagnostic.getObjValAs? String "code").toOption.getD ""
    if ["dsl.proof_failed", "dsl.not_reflexive", "dsl.incomplete_proof", "dsl.termination"].contains code then
      diagnostic.setObjVal! "code" (toJson "dsl.missing_recursion_proof")
        |>.setObjVal! "message" (toJson "Automatic reasoning could not verify that this recursive call gets smaller.")
        |>.setObjVal! "hint" (toJson "Supply a proof for this target; the replacement adds a using(...) clause to the recursion header.")
        |>.setObjVal! "expectedType" (toJson root.goal)
    else diagnostic
  let location := fileMap.toPosition ⟨position⟩
  let diagnostic := diagnostic.map fun diagnostic =>
    diagnostic.setObjVal! "line" (toJson location.line)
      |>.setObjVal! "column" (toJson location.column)
      |>.setObjVal! "endLine" (toJson location.line)
      |>.setObjVal! "endColumn" (toJson location.column)
  let node := {root with
    index := 0
    path := #[0]
    status := if pending then Status.open else .checked
    parents := #[]
    children := #[]
    waitingOn := #[]
    wave := 0
    context := root.context.map (fun fact => {fact with node := none})
    dependenciesComplete := !pending
    diagnostic
    repairStart := position
    repairEnd := position
    repairKind := "FutureProof.missingEvidence"
    line := location.line
    column := location.column
    endLine := location.line
    endColumn := location.column}
  let inputs := inspection.inputs.foldl (fun found inputs =>
    inputs.foldl (fun found tag => if found.contains tag then found else found.push tag) found) #[]
  return {
    draft := {inspection.draft with nodes := #[node], result := 0, complete := !pending && inputs.isEmpty}
    inputs := #[inputs]}

structure EvidenceCase where
  caseIndex : Nat
  ownerIndex : Nat
  editable : Bool
  inspection : DraftInspection

def evidenceRepairSite (expression : Syntax) (fileMap : FileMap) (node : DraftNode) : DraftNode := Id.run do
  if node.status != .open then return node
  let containsHole := fun candidate : Syntax => candidate.isOfKind `proofHole &&
    candidate.getPos?.any (fun start => candidate.getTailPos?.any
      (fun stop => node.repairStart <= start.byteIdx && stop.byteIdx <= node.repairEnd))
  let some repairHole := expression.find? containsHole | return node
  if (expression.find? (fun candidate => containsHole candidate && candidate != repairHole)).isSome then return node
  let start := repairHole.getPos?.getD 0
  let stop := repairHole.getTailPos?.getD start
  let position := fileMap.toPosition start
  let ending := fileMap.toPosition stop
  return {node with
    repairStart := start.byteIdx
    repairEnd := stop.byteIdx
    repairKind := repairHole.getKind.toString
    line := position.line
    column := position.column
    endLine := ending.line
    endColumn := ending.column}

def inspectEvidenceCases (sources : Array Source) (captured : CapturedRecursion)
    : TermElabM (Array EvidenceCase) := do
  let inputs := captured.inputs.map (·.tag) ++ captured.evidence.filterMap
    (fun evidence => draftHoleName? evidence.placeholder)
  let jobs ← captured.evidence.mapIdxM fun caseIndex evidence => do
    let some ownerIndex := sources.findIdx? (fun source => source.name.getId.eraseMacroScopes.toString == evidence.owner)
      | throwError "recursion evidence has no source owner"
    let source := sources[ownerIndex]!
    let expression := source.evidenceExpression?.getD ⟨evidence.expression⟩
    let job := withCapturedEvidence captured evidence fun goal => do
      let inspection ← inspectNestedBodyInputs "decrease" (← getLCtx).getFVars goal #[] expression
        none #[] inputs true
      let fileMap ← getFileMap
      let inspection := if source.evidenceExpression?.isSome then
        {inspection with draft := {inspection.draft with nodes := inspection.draft.nodes.map (evidenceRepairSite expression.raw fileMap)}}
      else automaticEvidenceInspection source inspection fileMap
      return {caseIndex, ownerIndex, editable := source.recursionHeader?.isSome, inspection : EvidenceCase}
    return (caseIndex, job)
  let results ← runJobs jobs
  return results.qsort (fun left right => left.1 < right.1) |>.map (·.2)

def sameRepairSource (node : DraftNode) (source : Syntax) : Bool :=
  node.repairStart == (source.getPos?.getD 0).byteIdx &&
    node.repairEnd == (source.getTailPos?.getD (source.getPos?.getD 0)).byteIdx &&
    node.repairKind == source.getKind.toString

def nativeInputNode (draft : Draft) (input : NativeInput) : Except String Nat := do
  let some node := draft.nodes.find? (fun node => sameRepairSource node input.source)
    | throw "an unfinished recursive input has no typed repair site"
  return node.index

def nativeProofCase? (captured : CapturedRecursion) (tag : Name) : Option Nat :=
  captured.evidence.findIdx? (fun evidence => draftHoleName? evidence.placeholder == some tag)

def inputDependencies (draft : Draft) (captured : CapturedRecursion) (tags : Array Name)
    : Except String (Array Nat × Array Nat) := do
  let mut nodes : Array Nat := #[]
  let mut prerequisites : Array Nat := #[]
  for tag in tags do
    if let some input := captured.inputs.find? (fun input => input.tag == tag) then
      let index ← nativeInputNode draft input
      if draft.nodes[index]!.status != .checked && !nodes.contains index then nodes := nodes.push index
    else if let some index := nativeProofCase? captured tag then
      unless prerequisites.contains index do prerequisites := prerequisites.push index
    else throw "recursion evidence contains an untracked input"
  return (nodes, prerequisites)

partial def evidenceCaseReady (draft : Draft) (captured : CapturedRecursion)
    (cases : Std.HashMap Nat EvidenceCase) (index : Nat) (visiting : Array Nat := #[])
    : StateT (Std.HashMap Nat Bool) (Except String) Bool := do
  if let some ready := (← get).get? index then return ready
  if visiting.contains index then throw "cyclic recursive proof prerequisites"
  let some entry := cases.get? index | throw "missing recursive proof prerequisite"
  let mut ready := entry.inspection.draft.nodes.all (fun node => node.status == .checked)
  for inputs in entry.inspection.inputs do
    let (nodes, prerequisites) ← inputDependencies draft captured inputs
    if !nodes.isEmpty then ready := false
    for prerequisite in prerequisites do
      if !(← evidenceCaseReady draft captured cases prerequisite (visiting.push index)) then ready := false
  modify (·.insert index ready)
  return ready

partial def evidenceNodeDependencies (draft : Draft) (captured : CapturedRecursion)
    (inspection : DraftInspection) (mapping : Array Nat) (index : Nat) (visiting : Array Nat := #[])
    : StateT (Std.HashMap Nat (Array Nat × Array Nat)) (Except String) (Array Nat × Array Nat) := do
  if let some dependencies := (← get).get? index then return dependencies
  if visiting.contains index then throw "cyclic recursive evidence steps"
  let node := inspection.draft.nodes[index]!
  let (direct, proofs) ← inputDependencies draft captured inspection.inputs[index]!
  let mut waiting := direct
  let mut prerequisites := proofs
  if node.status == .open || node.status == .failed then waiting := waiting.push mapping[index]!
  for parent in node.parents do
    let (required, earlier) ← evidenceNodeDependencies draft captured inspection mapping parent (visiting.push index)
    for dependency in required do
      unless waiting.contains dependency do waiting := waiting.push dependency
    for prerequisite in earlier do
      unless prerequisites.contains prerequisite do prerequisites := prerequisites.push prerequisite
  let dependencies := (waiting.qsort (· < ·), prerequisites.qsort (· < ·))
  modify (·.insert index dependencies)
  return dependencies

structure EvidenceSite where
  index : Nat
  ownerIndex : Nat
  editable : Bool
  localPath : Array Nat
  deriving Inhabited

def unionIndices (first second : Array Nat) : Array Nat :=
  second.foldl (fun indices index => if indices.contains index then indices else indices.push index) first

partial def mergedDependencies (nodes : Array DraftNode) (index : Nat) (visiting : Array Nat := #[])
    : StateT (Std.HashMap Nat (Array Nat × Nat)) (Except String) (Array Nat × Nat) := do
  if let some result := (← get).get? index then return result
  if visiting.contains index then throw "cyclic recursive repair dependencies"
  let node := nodes[index]!
  let mut waiting := if node.status == .open || node.status == .failed then #[index] else #[]
  let mut wave := 0
  for parent in node.parents do
    let (required, depth) ← mergedDependencies nodes parent (visiting.push index)
    waiting := unionIndices waiting required
    wave := max wave (depth + 1)
  let result := (waiting.qsort (· < ·), wave)
  modify (·.insert index result)
  return result

def mergeEvidenceCases (sources : Array Source) (draft : Draft) (captured : CapturedRecursion)
    (cases : Array EvidenceCase) (mutualGroup : Bool := false) : Command.CommandElabM Draft := do
  if cases.isEmpty then return draft
  let mut nodes := draft.nodes
  let mut sites : Array EvidenceSite := #[]
  let mut mappings : Std.HashMap Nat (Array Nat) := {}
  let mut roots : Array Nat := #[]
  for entry in cases do
    let mut mapping : Array Nat := #[]
    for node in entry.inspection.draft.nodes do
      let existing := sites.find? fun site =>
        site.ownerIndex == entry.ownerIndex && site.editable == entry.editable &&
          (if entry.editable then
            let earlier := nodes[site.index]!
            earlier.repairStart == node.repairStart && earlier.repairEnd == node.repairEnd &&
              earlier.repairKind == node.repairKind
          else site.localPath == node.path)
      let index ← if let some existing := existing then pure existing.index else do
        let index := nodes.size
        sites := sites.push {index, ownerIndex := entry.ownerIndex, editable := entry.editable, localPath := node.path}
        nodes := nodes.push {node with
          index
          parents := #[]
          children := #[]
          waitingOn := #[]
          checks := #[]
          repairKind := if entry.editable then node.repairKind else ""}
        pure index
      mapping := mapping.push index
    mappings := mappings.insert entry.caseIndex mapping
    roots := unionIndices roots #[mapping[entry.inspection.draft.result]!]
  let byIndex := cases.foldl (fun entries entry => entries.insert entry.caseIndex entry) ({} : Std.HashMap Nat EvidenceCase)
  let computation : StateT (Std.HashMap Nat Bool) (Except String) (Array (Nat × Bool)) :=
    cases.mapM fun entry => do
      return (entry.caseIndex, ← evidenceCaseReady draft captured byIndex entry.caseIndex)
  let readiness ← match computation.run {} with
    | .ok (readiness, cache) =>
        discard <| pure cache
        pure readiness
    | .error message => throwError "{message}"
  let ready := readiness.foldl (fun entries (index, checked) => entries.insert index checked) ({} : Std.HashMap Nat Bool)
  for entry in cases do
    let some mapping := mappings.get? entry.caseIndex | throwError "missing recursive evidence source mapping"
    let dependencies ← match ((Array.range entry.inspection.draft.nodes.size).mapM
        (evidenceNodeDependencies draft captured entry.inspection mapping ·)).run {} with
      | .ok (dependencies, cache) =>
          discard <| pure cache
          pure dependencies
      | .error message => throwError "{message}"
    for localIndex in [:entry.inspection.draft.nodes.size] do
      let step := entry.inspection.draft.nodes[localIndex]!
      let index := mapping[localIndex]!
      let (required, prerequisites) := dependencies[localIndex]!
      let waitingOn := required.filter (· != index)
      let pendingInputs := !waitingOn.isEmpty || prerequisites.any (fun index => !ready.getD index false)
      let retry := step.status == .checked || step.status == .open || (step.diagnostic.any fun diagnostic =>
        ["dsl.proof_failed", "dsl.not_reflexive", "dsl.computation_failed", "dsl.resource_limit", "dsl.missing_evidence"].contains
          ((diagnostic.getObjValAs? String "code").toOption.getD ""))
      let status := if pendingInputs && retry then Status.waiting else step.status
      let context := step.context.map fun fact => {fact with node := fact.node.map (fun index => mapping[index]!)}
      let check : GoalCheck := {
        caseIndex := entry.caseIndex
        prerequisites
        goal := step.goal
        status
        waitingOn
        context
        diagnostic := step.diagnostic}
      let external ← match inputDependencies draft captured entry.inspection.inputs[localIndex]! with
        | .ok (inputs, proofs) =>
            discard <| pure proofs
            pure inputs
        | .error message => throwError "{message}"
      let parents := unionIndices (step.parents.map (fun index => mapping[index]!)) external |>.filter (· != index)
      nodes := nodes.modify index fun node => {node with
        parents := unionIndices node.parents parents
        children := unionIndices node.children (step.children.map (fun index => mapping[index]!))
        checks := node.checks.push check}
  for site in sites do
    nodes := nodes.modify site.index fun node =>
      let status := if node.checks.any (fun check => check.status == .failed) then Status.failed
        else if node.checks.any (fun check => check.status == .open) then .open
        else if node.checks.any (fun check => check.status == .waiting) then .waiting else .checked
      let primary := (node.checks.find? (fun check => check.status == status)).getD node.checks[0]!
      {node with
        status
        goal := primary.goal
        context := primary.context
        diagnostic := primary.diagnostic
        dependenciesComplete := node.checks.all (fun check => check.status == .checked)}
  for ownerIndex in [:sources.size] do
    let source := sources[ownerIndex]!
    let owned := sites.filter (fun site => site.ownerIndex == ownerIndex)
    let preferred := owned.find? (fun site => nodes[site.index]!.status == .open || nodes[site.index]!.status == .failed)
    let primary := if preferred.isSome then preferred else owned[0]?
    let stem := if mutualGroup then #[ownerIndex, source.steps.size + 1] else #[source.steps.size + 1]
    let name := if mutualGroup then s!"{source.name.getId.eraseMacroScopes}.decrease" else "decrease"
    for ordinal in [:owned.size] do
      let site := owned[ordinal]!
      let main := primary.any (fun primary => primary.index == site.index)
      nodes := nodes.modify site.index fun node => {node with
        name := if main then name else s!"{name}.{node.name}"
        path := if main then stem else stem.push ordinal}
  nodes := nodes.modify draft.result fun node => {node with
    status := .waiting, dependenciesComplete := false, parents := unionIndices node.parents roots}
  let dependencies ← match ((Array.range nodes.size).mapM (mergedDependencies nodes ·)).run {} with
    | .ok (dependencies, cache) =>
        discard <| pure cache
        pure dependencies
    | .error message => throwError "{message}"
  nodes := nodes.mapIdx fun index node =>
    let (required, wave) := dependencies[index]!
    let waitingOn := required.filter (· != index)
    let status := if node.status == .checked && !waitingOn.isEmpty then Status.waiting else node.status
    {node with status, waitingOn, wave, dependenciesComplete := node.dependenciesComplete && waitingOn.isEmpty}
  return {draft with complete := false, declarationChecked := false, nodes}

def diagnosticInside (source : Syntax) (diagnostic : Json) : Command.CommandElabM Bool := do
  let .ok line := diagnostic.getObjValAs? Nat "line" | return false
  let .ok column := diagnostic.getObjValAs? Nat "column" | return false
  let fileMap ← Command.liftTermElabM getFileMap
  let position := fileMap.ofPosition {line, column}
  return source.getPos?.any fun start => source.getTailPos?.any fun stop => start <= position && position <= stop

def isEvidenceDiagnostic (source : Source) (diagnostic : Json) : Command.CommandElabM Bool := do
  if let some expression := source.evidenceExpression? then return ← diagnosticInside expression.raw diagnostic
  return source.evidenceInsertion?.isSome &&
    (diagnostic.getObjValAs? String "operation").toOption == some "automatic decrease"

def evidenceRepresentsFailure (source : Source) (draft : Draft) (diagnostic : Json) : Command.CommandElabM Bool := do
  unless ← isEvidenceDiagnostic source diagnostic do return false
  if let some position := source.evidenceInsertion? then
    return draft.nodes.any fun node => node.repairKind == "FutureProof.missingEvidence" &&
      node.repairStart == position && node.checks.any (fun check => check.status != .checked)
  let some expression := source.evidenceExpression? | return false
  return draft.nodes.any fun node => node.checks.any (fun check => check.status != .checked) &&
    expression.raw.getPos?.any (fun start => expression.raw.getTailPos?.any
      (fun stop => start.byteIdx <= node.repairStart && node.repairEnd <= stop.byteIdx))

def attachRecursionEvidence (sources : Array Source) (draft : Draft) (captured : CapturedRecursion)
    (declaration : Syntax) (mutualGroup : Bool := false) : Command.CommandElabM Draft := do
  if let some failure := captured.failure? then
    let error ← Command.liftTermElabM <| diagnosticException "recursion evidence" declaration none failure
    let .ok diagnostic := Json.parse (← error.toMessageData.toString)
      | throwError "invalid recursion capture diagnostic"
    let nodes := draft.nodes.modify draft.result fun node =>
      {node with
        status := if node.status == .checked then .waiting else node.status
        dependenciesComplete := false
        diagnostic := if node.diagnostic.isSome then node.diagnostic else some diagnostic}
    return {draft with complete := false, declarationChecked := false, nodes}
  let cases ← Command.runTermElabM fun sectionVariables => do
    discard <| pure sectionVariables
    inspectEvidenceCases sources captured
  mergeEvidenceCases sources draft captured cases mutualGroup

end FutureProof.Planning
