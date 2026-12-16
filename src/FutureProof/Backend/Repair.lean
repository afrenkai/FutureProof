module

public import FutureProof.Backend.Declarations
public import FutureProof.Backend.Functions
public import FutureProof.Backend.Proof
public import FutureProof.Backend.Recipes
public meta import FutureProof.Backend.Declarations
public meta import FutureProof.Backend.Functions
public meta import FutureProof.Backend.Proof
public meta import FutureProof.Backend.Recipes

@[expose] public meta section

open Lean Elab Term Meta

namespace FutureProof.Planning

inductive Status where
  | open | failed | checked
  deriving BEq, Inhabited

def Status.label : Status → String
  | .open => "needs a solution"
  | .failed => "needs a repair"
  | .checked => "checked"

structure DraftNode where
  index : Nat
  name : String
  goal : String
  status : Status
  context : Array DiagnosticBinding := #[]
  diagnostic : Option Diagnostic := none
  deriving Inhabited

structure Draft where
  name : String
  goal : String
  complete : Bool
  nodes : Array DraftNode
  deriving Inhabited

inductive DeclarationKind where
  | theorem | function | implementation
  deriving BEq, Inhabited

structure Source where
  kind : DeclarationKind := .theorem
  isLocal : Bool := false
  name : Ident
  parameters : Array (TSyntax `proofParam)
  goal : Term
  steps : Array (TSyntax `proofStmt)
  result : Term
  termination : Option (TSyntax `terminationClause) := none
  deriving Inhabited

def checkNestedStep (step : Step) (expected? : Option Expr) : TermElabM Checked := do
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
    (expected? : Option Expr) : TermElabM Expr := do
  let source ← getRef
  let session := futureproof.draftSession.get (← getOptions)
  let parsed ← liftMacroM <| steps.mapM parseStep
  lowerProof parsed result expected? (fun nodes result => do
    let nodes ← executeJobs nodes
    pushInfoLeaf <| .ofCustomInfo {
      stx := source
      value := Dynamic.mk ({ session, context := ← getLCtx, metacontext := ← getMCtx, nodes } : DraftScope)
    }
    assemble nodes result) checkNestedStep

def describeDraft (name : String) (goal : Expr) (root : Name) : TermElabM Draft := do
  let scopes := (← getInfoTrees).foldl (fun acc tree => acc ++ draftScopes tree) #[]
  let some scope := scopes.find? (·.session == root) | throwError "missing root draft scope"
  let goal ← instantiateMVars goal
  let mut described : Array DraftNode := #[]
  for index in [:scope.nodes.size] do
    let node := scope.nodes[index]!
    let status := if node.isHole then .open else if node.failure?.isSome then .failed else .checked
    let (goalText, context) ← withMCtx scope.metacontext <| withLCtx scope.context #[] do
      let cutoff := (← node.binding.fvarId!.getDecl).index
      let mut facts : Array DiagnosticBinding := #[]
      for decl in (← getLCtx) do
        if decl.index < cutoff && !decl.isImplementationDetail && !isInterfaceScopeType decl.type then
          facts := facts.push {
            name := decl.userName.eraseMacroScopes.toString
            type := ← diagnosticExpression (← instantiateMVars decl.type)
          }
      return (← diagnosticExpression node.type, facts)
    let diagnostic ← node.failure?.mapM fun error =>
      diagnosticFromException node.step.operation node.step.value (some node.type) error
    described := described.push {
      index
      name := if node.step.isResult then "return" else node.step.id.getId.eraseMacroScopes.toString
      goal := goalText, status, context, diagnostic
    }
  return {
    name, goal := ← diagnosticExpression goal
    complete := described.all (·.status == .checked)
    nodes := described
  }

def Draft.render (draft : Draft) : String := Id.run do
  let pending := draft.nodes.filter (·.status != .checked)
  let heading := if draft.complete then s!"All steps check for {draft.name}."
    else s!"Draft {draft.name}: {pending.size} step(s) need work."
  let mut lines := #[heading, s!"Goal: {draft.goal}"]
  for node in draft.nodes do
    lines := lines.push s!"{node.index}. {node.name}: {node.goal} — {node.status.label}"
    if node.status != .checked then
      for fact in node.context do
        lines := lines.push s!"   Available: {fact.name}: {fact.type}"
    if let some d := node.diagnostic then
      lines := lines.push s!"   Problem ({d.code}): {d.message}"
      if let some expected := d.expectedType then lines := lines.push s!"   Expected: {expected}"
      lines := lines.push s!"   Hint: {d.hint}"
  return String.intercalate "\n" lines.toList

def Source.toDeclaration (draft : Source) : MacroM (TSyntax `command) := withRef draft.name do
  let name := draft.name
  let parameters := draft.parameters
  let goal := draft.goal
  let steps := draft.steps
  let result := draft.result
  let termination := draft.termination
  match draft.kind with
  | .theorem => `(command| theorem $name:ident ($parameters:proofParam,*) -> $goal:term { $steps:proofStmt* return $result:term; })
  | .function => `(command| fn $name:ident ($parameters:proofParam,*) -> $goal:term $[$termination:terminationClause]? { $steps:proofStmt* return $result:term; })
  | .implementation =>
      if draft.isLocal then `(command| local impl $name:ident ($parameters:proofParam,*) -> $goal:term { $steps:proofStmt* return $result:term; })
      else `(command| impl $name:ident ($parameters:proofParam,*) -> $goal:term { $steps:proofStmt* return $result:term; })

def parseDeclarationSource (source : Syntax) : MacroM Source := do
  match source with
  | `(command| theorem $name:ident $[($parameters:proofParam,*)]? -> $goal:term { $steps:proofStmt* return $result:term; }) =>
      return {name, parameters := parameters.map (·.getElems) |>.getD #[], goal, steps, result}
  | `(command| theorem $name:ident $[($parameters:proofParam,*)]? -> $goal:term { $steps:proofStmt* $result:term }) =>
      return {name, parameters := parameters.map (·.getElems) |>.getD #[], goal, steps, result}
  | `(command| theorem $name:ident $[($parameters:proofParam,*)]? -> $goal:term { $recipe:proofRecipe }) =>
      return {name, parameters := parameters.map (·.getElems) |>.getD #[], goal, steps := #[], result := ← `(derive { $recipe:proofRecipe })}
  | `(command| fn $name:ident $[($parameters:proofParam,*)]? -> $goal:term $[$termination:terminationClause]? { $steps:proofStmt* return $result:term; }) =>
      return {kind := .function, name, parameters := parameters.map (·.getElems) |>.getD #[], goal, steps, result, termination}
  | `(command| $[local%$locality?]? impl $name:ident $[($parameters:proofParam,*)]? -> $goal:term { $steps:proofStmt* return $result:term; }) =>
      return {kind := .implementation, isLocal := locality?.isSome, name, parameters := parameters.map (·.getElems) |>.getD #[], goal, steps, result}
  | other => Macro.throwErrorAt other "plan expects a theorem, fn, or impl declaration"

def inspectDeclarationSource (source : Source) : Command.CommandElabM Draft :=
  Command.withScope (fun scope => {scope with opts := declarationOptions scope.opts}) <|
    Command.runTermElabM fun _ => do
      let prefixNs := declarationNamespace source.name.getId
      let short := {source with name := mkIdentFrom source.name (withoutDeclarationNamespace prefixNs source.name.getId)}
      withDeclarationNamespace prefixNs <| withOptions declarationOptions <| withSaveInfoContext do
        let type ← liftMacroM <| bindParameters short.parameters short.goal false
        let declared ← liftMacroM <| parseParameters short.parameters
        let signature ← withoutErrToSorry do
          let s ← elabType type
          synthesizeSyntheticMVarsNoPostponing
          let s ← if short.kind == .theorem || (← isProp s) then levelMVarToParam s else pure s
          if short.kind != .theorem && s.hasLevelMVar then withUniverseInference <| ensureComplete type s
          else ensureComplete type s
        let inspect := forallBoundedTelescope signature (some short.parameters.size) fun inputs target => do
          for index in [:inputs.size] do addLocalVarInfo declared[index]!.name inputs[index]!
          let base ← getEnv
          let root ← freshProofName `draftRoot
          let initial ← Term.saveState
          setEnv (draftRoots.modifyState base (·.push root))
          try
            withEnableInfoTree true <| withOptions (fun options =>
                (futureproof.draftSession.set options root).setBool `futureproof.inspectDraft true) do
              discard <| elaborateDraftBlock short.steps short.result (some target)
              describeDraft (source.name.getId.eraseMacroScopes.toString) target root
          finally
            initial.restore (restoreInfo := false)
        if signature.hasLevelMVar then withUniverseInference inspect else inspect

declare_syntax_cat proofReplacement
def replacementValue : Lean.Parser.Parser := Lean.Parser.withForbidden ";" (Lean.Parser.categoryParser `term 0)
syntax dslSyntax(ident " = " replacementValue ";") : proofReplacement
syntax dslSyntax("at " num " = " replacementValue ";") : proofReplacement
syntax dslSyntax("return" " = " replacementValue ";") : proofReplacement

def replaceStep (source : TSyntax `proofStmt) (step : Step) (value : Term) : MacroM (TSyntax `proofStmt) := do
  match source with
  | `(proofStmt| $id:ident : $type:term $[= $previous:term]?;) => `(proofStmt| $id:ident : $type:term = $value;)
  | `(proofStmt| assert $type:term;) => `(proofStmt| assert $type = $value;)
  | other =>
      let arguments := other.raw.getArgs
      let some index := arguments.findIdx? (· == step.value.raw)
        | Macro.throwErrorAt source "fill could not locate the step value"
      match other.raw with
      | .node info kind args => return ⟨.node info kind (args.set! index value.raw)⟩
      | invalid => Macro.throwErrorAt invalid "invalid proof statement"

def fillDeclarationSource (draft : Source) (sources : Array (TSyntax `proofReplacement)) :
    Command.CommandElabM Syntax := liftMacroM do
  let mut steps := draft.steps
  let mut result := draft.result
  let parsedSteps ← steps.mapM parseStep
  for replacement in sources do
    match replacement with
    | `(proofReplacement| $name:ident = $value:term;) =>
        let target := name.getId.eraseMacroScopes
        let matchesIdx := (Array.range parsedSteps.size).filter (parsedSteps[·]!.id.getId.eraseMacroScopes == target)
        unless matchesIdx.size == 1 do Macro.throwErrorAt replacement "ambiguous or unknown replacement name: {target}"
        let i := matchesIdx[0]!
        steps := steps.set! i (← replaceStep steps[i]! parsedSteps[i]! value)
    | `(proofReplacement| at $idx:num = $value:term;) =>
        let i := idx.getNat
        if i == steps.size then result := value
        else if i < steps.size then steps := steps.set! i (← replaceStep steps[i]! parsedSteps[i]! value)
        else Macro.throwErrorAt replacement "unknown replacement index: {i}"
    | `(proofReplacement| return = $value:term;) => result := value
    | other => Macro.throwErrorAt other "invalid replacement"
  return (← ({ draft with steps, result } : Source).toDeclaration).raw

end FutureProof.Planning

def FutureProof.auditProof [Monad m] [MonadEnv m] [MonadError m] (ref : Syntax) (name : Name) : m Unit := do
  let allowed := #[`propext, `Quot.sound, `Classical.choice]
  let axioms ← Lean.collectAxioms name
  unless axioms.all allowed.contains do throwErrorAt ref "unexpected proof axiom: {axioms}"

end
