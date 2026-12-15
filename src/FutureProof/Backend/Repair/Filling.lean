module

public import FutureProof.Backend.Repair

@[expose] public meta section

open Lean Elab Term Meta

namespace FutureProof.Planning

declare_syntax_cat proofReplacement
syntax dslSyntax(ident " from " term ";") : proofReplacement
def replacementValue : Lean.Parser.Parser :=
  Lean.Parser.withForbidden ";" (Lean.Parser.categoryParser `term 0)

syntax dslSyntax(ident " := " replacementValue ";") : proofReplacement
syntax dslSyntax("at " num " from " term ";") : proofReplacement
syntax dslSyntax("at " "[" num,* "]" " from " term ";") : proofReplacement
syntax dslSyntax("return" " from " term ";") : proofReplacement

declare_syntax_cat proofReplacementBlock
syntax "{" proofReplacement* "}" : proofReplacementBlock

inductive Target where
  | name (value : Name)
  | index (value : Nat)
  | path (value : Array Nat)
  | result

structure Replacement where
  target : Target
  value : Term
  source : Syntax

def parseReplacement (source : TSyntax `proofReplacement) : MacroM Replacement := do
  match source with
  | `(proofReplacement| $name:ident from $value:term;)
  | `(proofReplacement| $name:ident := $value:term;) => return {target := .name name.getId.eraseMacroScopes, value, source}
  | `(proofReplacement| at [$parts:num,*] from $value:term;) => return {target := .path (parts.getElems.map (·.getNat)), value, source}
  | `(proofReplacement| at $index:num from $value:term;) => return {target := .index index.getNat, value, source}
  | `(proofReplacement| return from $value:term;) => return {target := .result, value, source}
  | other => Macro.throwErrorAt other "invalid proof replacement"

def replaceStep (source : TSyntax `proofStmt) (step : Step) (value : Term) : MacroM (TSyntax `proofStmt) := do
  match source with
  | `(proofStmt| $id:ident : $type:term $[:= $previous:term]?;) => `(proofStmt| $id:ident : $type:term := $value;)
  | `(proofStmt| assert $type:term;) => `(proofStmt| assert $type from $value;)
  | other =>
      let arguments := other.raw.getArgs
      let some index := arguments.findIdx? (· == step.value.raw)
        | Macro.throwErrorAt source "proof replacement could not locate the step value"
      match other.raw with
      | .node information kind arguments => return ⟨.node information kind (arguments.set! index value.raw)⟩
      | invalid => Macro.throwErrorAt invalid "invalid proof statement"

def isRepairStatement (source : Syntax) : Bool :=
  #[`proofFact, `proofConst, `proofTypedConst, `proofSolve, `proofAssert, `proofAutoAssert].contains source.getKind

structure RepairLocation where
  start : Nat
  stop : Nat
  kind : String
  deriving BEq, Hashable, Inhabited

def repairLocation (source : Syntax) : RepairLocation := {
  start := (source.getPos?.getD 0).byteIdx
  stop := (source.getTailPos?.getD (source.getPos?.getD 0)).byteIdx
  kind := source.getKind.toString
}

structure RepairSite where
  location : RepairLocation
  name : Name
  deriving Inhabited

partial def repairSites (source : Syntax) : MacroM (Array RepairSite) := do
  let current ← if isRepairStatement source then do
    let step ← parseStep ⟨source⟩
    pure #[{location := repairLocation source, name := step.id.getId.eraseMacroScopes}]
  else pure #[]
  source.getArgs.foldlM (fun sites child => return sites ++ (← repairSites child)) current

structure LocatedRepair where
  location : RepairLocation
  value : Term
  source : Syntax
  deriving Inhabited

abbrev RepairIndex := Std.HashMap RepairLocation (Nat × Term)

partial def rewriteRepairs (source : Syntax) (repairs : RepairIndex) : StateT (Array Nat) MacroM Syntax := do
  if let some (index, value) := repairs[repairLocation source]? then
    modify (fun counts => counts.modify index (· + 1))
    if isRepairStatement source then
      let step ← liftM (parseStep ⟨source⟩)
      return (← liftM (replaceStep ⟨source⟩ step value)).raw
    return value.raw
  let rewritten ← match source with
    | .node information kind children => do
        let rewrittenChildren ← children.mapM (rewriteRepairs · repairs)
        pure (.node information kind rewrittenChildren)
    | other => pure other
  if let `(terminationClause| decreases($measure:term) $[using($existing:term)]?) := rewritten then
    if existing.isNone then
      if let some position := source.getTailPos? then
        let missing : RepairLocation := ⟨position.byteIdx, position.byteIdx, "FutureProof.missingEvidence"⟩
        if let some (index, value) := repairs[missing]? then
          modify (fun counts => counts.modify index (· + 1))
          let header ← liftM ((`(terminationClause| decreases($measure:term) using($value:term))) : MacroM (TSyntax `terminationClause))
          return header.raw
  return rewritten

def applyRepairs (declaration : Syntax) (located : Array LocatedRepair) : Command.CommandElabM Syntax := do
  let ordered := located.qsort fun first second =>
    if first.location.start == second.location.start then first.location.stop < second.location.stop
    else first.location.start < second.location.start
  let mut repairs : RepairIndex := {}
  for index in [:ordered.size] do
    let repair := ordered[index]!
    let location := repair.location
    if repairs.contains location || (index > 0 && ordered[index - 1]!.location.stop > location.start) then
      throwErrorAt repair.source "duplicate or overlapping proof replacement"
    repairs := repairs.insert location (index, repair.value)
  let (filled, counts) ← liftMacroM <| (rewriteRepairs declaration repairs).run (Array.replicate ordered.size 0)
  for index in [:counts.size] do
    unless counts[index]! == 1 do
      throwErrorAt ordered[index]!.source "proof replacement does not identify one source expression"
  return filled

def fillDeclaration (draft : Source) (sources : Array (TSyntax `proofReplacement)) : Command.CommandElabM Syntax := do
  let replacements ← liftMacroM <| sources.mapM parseReplacement
  let declaration ← liftMacroM draft.toDeclaration
  let statements ← if replacements.any (fun repair => repair.target matches .name ..) then
    liftMacroM <| repairSites declaration.raw
  else pure #[]
  let steps := draft.steps
  let inspectRequired := replacements.any fun replacement =>
    match replacement.target with
    | .path path => path.size != 1 || path[0]! > steps.size
    | .index index => index > steps.size
    | .name .. | .result => false
  let planned ← if inspectRequired then do
    let inspected ← inspectSource draft
    pure (some inspected)
  else pure none
  let mut located : Array LocatedRepair := #[]
  for replacement in replacements do
    let location ← match replacement.target with
      | .result => pure (repairLocation draft.result)
      | .name name =>
          let matched := statements.filter (fun site => site.name == name)
          unless matched.size == 1 do throwErrorAt replacement.source "ambiguous or unknown proof replacement name: {name}"
          pure matched[0]!.location
      | .index index =>
          if index <= steps.size then
            pure (if index == steps.size then repairLocation draft.result else repairLocation draft.steps[index]!.raw)
          else
            let some planned := planned | throwErrorAt replacement.source "missing proof replacement plan"
            let some node := planned.nodes[index]? | throwErrorAt replacement.source "unknown proof replacement index: {index}"
            if node.repairKind.isEmpty then throwErrorAt replacement.source "proof replacement needs an expression"
            pure {start := node.repairStart, stop := node.repairEnd, kind := node.repairKind}
      | .path path =>
          if path.size == 1 && path[0]! <= steps.size then
            pure (if path[0]! == steps.size then repairLocation draft.result else repairLocation draft.steps[path[0]!]!.raw)
          else
            let some planned := planned | throwErrorAt replacement.source "missing proof replacement plan"
            let some node := planned.nodes.find? (fun node => node.path == path)
              | throwErrorAt replacement.source "unknown proof replacement path"
            if node.repairKind.isEmpty then throwErrorAt replacement.source "proof replacement needs an expression"
            pure {start := node.repairStart, stop := node.repairEnd, kind := node.repairKind}
    located := located.push {location, value := replacement.value, source := replacement.source}
  applyRepairs declaration.raw located

end FutureProof.Planning
