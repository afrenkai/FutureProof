module

public import FutureProof.Backend.Repair.Filling

@[expose] public meta section

open Lean Elab Term Meta

namespace FutureProof.Planning

inductive DeclarationSource where
  | single (source : Source)
  | mutualFunctions (members : Array Source)

def DeclarationSource.members : DeclarationSource → Array Source
  | .single source => #[source]
  | .mutualFunctions members => members

def DeclarationSource.toDeclaration : DeclarationSource → MacroM (TSyntax `command)
  | .single source => source.toDeclaration
  | .mutualFunctions members => do
      let declarations ← members.mapM Source.toDeclaration
      `(command| mutual { $declarations:command* })

def parseDeclarationSource (source : Syntax) : MacroM DeclarationSource := do
  if source.isOfKind `mutualFunctions then
    let `(command| mutual { $declarations:command* }) := source
      | Macro.throwErrorAt source "proof planning expects a proof_theorem, fn, or impl declaration"
    unless declarations.all (fun declaration =>
        declaration.raw.isOfKind ``functionDeclaration || declaration.raw.isOfKind ``functionExpression) do
      Macro.throwErrorAt source "proof planning expects a proof_theorem, fn, or impl declaration"
    let members ← mutualCommands source
    return .mutualFunctions (← members.mapM fun member => parseSource member)
  return .single (← parseSource source)

partial def withPeerSignatures (members : Array Source) (index : Nat) (functions : Array Expr)
    (finish : Array Expr → TermElabM result) : TermElabM result := do
  if index >= members.size then return ← finish functions
  let source := members[index]!
  withDiagnostic source.operation source.name none do
    let signatureSource ← liftMacroM <| bindParameters source.parameters source.goal false
    let signature ← elaborateSignature source signatureSource
    let callable ← if source.parameters.isEmpty then mkArrow (mkConst ``Unit) signature else pure signature
    let fullName := declarationFullName (← getCurrNamespace) source.name.getId
    let inspect :=
      withAuxDecl (declarationShortName source.name.getId) (markCallType callable source.parameters.size true) fullName fun function => do
        addLocalVarInfo source.name function
        withPeerSignatures members (index + 1) (functions.push function) finish
    if signature.hasLevelMVar then withUniverseInference inspect else inspect

def failureMember (members : Array Source) (failure : DeclarationFailure) (fileMap : FileMap) : Option Nat := do
  if let some owner := failure.owner then
    if let some index := members.findIdx? (fun source => source.name.getId.eraseMacroScopes.toString == owner) then
      return index
  let position ← match failure.diagnostic.getObjValAs? Nat "line", failure.diagnostic.getObjValAs? Nat "column" with
    | .ok line, .ok column => some (fileMap.ofPosition {line, column})
    | lineResult, columnResult =>
        discard <| pure (lineResult, columnResult)
        failure.reference.getPos?
  if let some index := members.findIdx? (fun source => source.name.raw.getPos? == some position) then return index
  let candidates := (Array.range members.size).filter fun index =>
    let source := members[index]!
    let start := source.name.raw.getPos?.getD 0
    let stop := source.steps.foldl (fun ending step => max ending (step.raw.getTailPos?.getD start))
      (source.result.raw.getTailPos?.getD start)
    let stop := max stop (source.termination.bind (fun hint => hint.raw.getTailPos?) |>.getD start)
    start <= position && position <= stop
  candidates.back?

def relocateNode (member : Source) (memberIndex offset : Nat) (node : DraftNode) : DraftNode :=
  {node with
    index := node.index + offset
    name := s!"{member.name.getId.eraseMacroScopes}.{node.name}"
    path := #[memberIndex] ++ node.path
    parents := node.parents.map (· + offset)
    children := node.children.map (· + offset)
    waitingOn := node.waitingOn.map (· + offset)
    context := node.context.map (fun fact => {fact with node := fact.node.map (· + offset)})
    checks := node.checks.map fun check => {check with
      waitingOn := check.waitingOn.map (· + offset)
      context := check.context.map (fun fact => {fact with node := fact.node.map (· + offset)})}}

def mergeMutualDrafts (members : Array Source) (drafts : Array Draft) (checked : Bool) : Command.CommandElabM Draft := do
  let mut nodes : Array DraftNode := #[]
  let mut results : Array Nat := #[]
  let mut wave := 0
  for memberIndex in [:members.size] do
    let draft := drafts[memberIndex]!
    let offset := nodes.size
    nodes := nodes ++ draft.nodes.map (relocateNode members[memberIndex]! memberIndex offset)
    results := results.push (draft.result + offset)
    wave := max wave (draft.nodes[draft.result]!.wave + 1)
  let names := members.map (fun member => member.name.getId.eraseMacroScopes.toString)
  let fileMap ← Command.liftTermElabM getFileMap
  let start := fileMap.toPosition (members[0]!.name.raw.getPos?.getD 0)
  let ending := fileMap.toPosition (members.back!.result.raw.getTailPos?.getD 0)
  let result := nodes.size
  let pending := nodes.filter (fun node => node.status == .open || node.status == .failed) |>.map (·.index)
  nodes := nodes.push {
    index := result, name := "mutual functions", goal := "Check every function and its recursive calls"
    status := if checked then .checked else .waiting
    parents := results, dependenciesComplete := checked, waitingOn := pending, wave
    context := #[], diagnostic := none, children := results
    line := start.line, column := start.column, endLine := ending.line, endColumn := ending.column}
  return {
    name := String.intercalate ", " names.toList, goal := "Check every function and its recursive calls"
    complete := checked, declarationChecked := checked, declarationKind := "function_group"
    nodes, result}

def inspectMutualSources (members : Array Source) : Command.CommandElabM Draft :=
  Command.withScope (fun scope => {scope with opts := declarationOptions scope.opts}) do
    if members.isEmpty then throwError "mutual function group is empty"
    let namespacePrefix := Command.findCommonPrefix (members.map (fun source => declarationNamespace source.name.getId)).toList
    let scopedMembers := members.map fun source => {source with name := mkIdentFrom source.name (withoutDeclarationNamespace namespacePrefix source.name.getId)}
    let mut drafts ← Command.runTermElabM fun sectionVariables => do
      discard <| pure sectionVariables
      withDeclarationNamespace namespacePrefix <| withOptions declarationOptions <| withPeerSignatures scopedMembers 0 #[] fun functions => do
        let jobs := scopedMembers.mapIdx (fun index source => (index, inspectBody source functions))
        let results ← runJobs jobs
        return results.qsort (fun left right => left.1 < right.1) |>.map (·.2)
    let failure ← if drafts.all (·.complete) then do
      let declaration ← liftMacroM (DeclarationSource.mutualFunctions members).toDeclaration
      validateCommand declaration members "mutual functions"
    else pure none
    if drafts.all (·.complete) && failure.isNone then return ← mergeMutualDrafts members drafts true
    let measures ← if scopedMembers.any (fun source => source.measureExpression?.isSome) then
      Command.runTermElabM fun sectionVariables => do
        discard <| pure sectionVariables
        withDeclarationNamespace namespacePrefix <| withOptions declarationOptions do
          let jobs := scopedMembers.mapIdx (fun index source => (index, inspectMeasure source true))
          let results ← runJobs jobs
          return results.qsort (fun left right => left.1 < right.1) |>.map (fun result => result.2.filter (fun measure => !measure.complete))
    else pure (Array.replicate members.size none)
    for index in [:members.size] do
      if let some measure := measures[index]! then
        drafts := drafts.set! index (← mergeMeasure members[index]! drafts[index]! measure)
    if let some failure := failure then
      let fileMap ← Command.liftTermElabM getFileMap
      if let some index := failureMember members failure fileMap then
        let evidenceDiagnostic ← isEvidenceDiagnostic members[index]! failure.diagnostic
        unless evidenceDiagnostic || (measures[index]!.isSome && (← isMeasureDiagnostic members[index]! failure.diagnostic)) do
          let failedMember ← attachDeclarationFailure members[index]! drafts[index]! failure.diagnostic
          drafts := drafts.set! index failedMember
      else
        drafts := drafts.map fun draft =>
          {draft with complete := false, nodes := draft.nodes.modify draft.result fun node =>
            {node with status := .failed, dependenciesComplete := false, diagnostic := some failure.diagnostic}}
    let prepared ← mergeMutualDrafts members drafts false
    let draft ← if members.any (fun source => source.recursionHeader?.isSome) then do
      let declaration ← liftMacroM (DeclarationSource.mutualFunctions members).toDeclaration
      let captured ← captureNativeEvidence declaration
      attachRecursionEvidence members prepared captured declaration true
    else pure prepared
    if let some failure := failure then
      let fileMap ← Command.liftTermElabM getFileMap
      if let some index := failureMember members failure fileMap then
        if (← isEvidenceDiagnostic members[index]! failure.diagnostic) &&
            !(← evidenceRepresentsFailure members[index]! draft failure.diagnostic) then
          return {draft with nodes := draft.nodes.modify draft.result fun node =>
            {node with status := .failed, dependenciesComplete := false, diagnostic := some failure.diagnostic}}
    return draft

def inspectDeclarationSource : DeclarationSource → Command.CommandElabM Draft
  | .single source => inspectSource source
  | .mutualFunctions members => inspectMutualSources members

def fillMutualSources (members : Array Source) (sources : Array (TSyntax `proofReplacement))
    : Command.CommandElabM Syntax := do
  let replacements ← liftMacroM <| sources.mapM parseReplacement
  let declaration ← liftMacroM (DeclarationSource.mutualFunctions members).toDeclaration
  let planned ← inspectMutualSources members
  let mut located : Array LocatedRepair := #[]
  for replacement in replacements do
    let location ← match replacement.target with
      | .path path =>
          let some node := planned.nodes.find? (fun node => node.path == path && !node.repairKind.isEmpty)
            | throwErrorAt replacement.source "unknown proof replacement path in mutual group"
          pure ({start := node.repairStart, stop := node.repairEnd, kind := node.repairKind} : RepairLocation)
      | .index index =>
          let some node := planned.nodes[index]? | throwErrorAt replacement.source "unknown proof replacement index in mutual group"
          if node.repairKind.isEmpty then throwErrorAt replacement.source "proof replacement needs a function expression"
          pure ({start := node.repairStart, stop := node.repairEnd, kind := node.repairKind} : RepairLocation)
      | .result =>
          unless members.size == 1 do throwErrorAt replacement.source "mutual proof replacement needs a member path"
          pure (repairLocation members[0]!.result)
      | .name name =>
          let mut matched : Array RepairLocation := #[]
          for member in members do
            let command ← liftMacroM member.toDeclaration
            let statements ← liftMacroM <| repairSites command.raw
            for statement in statements do
              if name == statement.name || name == member.name.getId.eraseMacroScopes ++ statement.name then
                matched := matched.push statement.location
            if name == member.name.getId.eraseMacroScopes ++ Name.mkSimple "return" then
              matched := matched.push (repairLocation member.result)
          unless matched.size == 1 do throwErrorAt replacement.source "ambiguous or unknown proof replacement name in mutual group"
          pure matched[0]!
    located := located.push {location, value := replacement.value, source := replacement.source}
  applyRepairs declaration.raw located

def fillDeclarationSource (source : DeclarationSource) (replacements : Array (TSyntax `proofReplacement))
    : Command.CommandElabM Syntax :=
  match source with
  | .single member => fillDeclaration member replacements
  | .mutualFunctions members => fillMutualSources members replacements

end FutureProof.Planning
