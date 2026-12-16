module

public import FutureProof.Backend.Proof
public import FutureProof.Frontend.Language
public import Lean.Meta.CollectFVars
public meta import FutureProof.Backend.Proof
public meta import FutureProof.Frontend.Language
public meta import Lean.Meta.CollectFVars

@[expose] public meta section

open Lean Elab Term Meta Tactic

register_option futureproof.searchHeartbeats : Nat := {
  defValue := 2000
  descr := "Heartbeats per solver leaf, in Lean units of 1000 heartbeats"
}

namespace FutureProof.Plan

def explicitGoal? (goal : MVarId) (arguments : Array Term) : TermElabM (Option MVarId) := goal.withContext do
  let type ← instantiateMVars (← goal.getType)
  if type.hasMVar then return none
  let mut used := collectFVars {} type
  for argument in arguments do
    unless argument.raw.isIdent do return none
    if let some reference ← resolveLocalName argument.raw.getId then used := collectFVars used reference.1
  for localInstance in (← getLocalInstances) do used := collectFVars used localInstance.fvar
  let dependencies ← used.addDependencies
  let mut context ← getLCtx
  for declaration in context do
    unless dependencies.fvarSet.contains declaration.fvarId do context := context.erase declaration.fvarId
  let adapted ← mkFreshExprMVarAt context (← getLocalInstances) type .syntheticOpaque (← goal.getTag)
  goal.assign adapted
  return some adapted.mvarId!

def validateSnapshots (start : Nat) : TermElabM Unit := do
  let snapshots := (← getThe Core.State).snapshotTasks
  if snapshots.size <= start then return
  discard <| IO.wait (← getEnv).checked
  for snapshot in snapshots.extract start snapshots.size do
    let tree ← IO.wait snapshot.task
    discard <| IO.wait (← tree.waitAll)
    if tree.getAll.any (·.diagnostics.msgLog.hasErrors) then throwError "proof solver failed kernel checking"

def recipeOperation : Kind → String
  | .assumption => "assumption"
  | .reflexive => "reflexive"
  | .compute => "compute"
  | .simplify => "simplify"
  | .simplifyGoal | .simplifyGoalOnly => "simplify goal"
  | .rewrite => "rewrite"
  | .arithmetic => "arithmetic"
  | .exactTerm => "using"

def canonicalArithmeticTypes (value : Expr) : MetaM Expr := do
  Meta.transform (← instantiateMVars value) (pre := fun e => do
    if e.isAppOfArity ``optParam 2 || e.isAppOfArity ``autoParam 2 then return .continue
    if e.isConst || e.isApp || e.isFVar then
      if ← isType e then
        let exposed ← withReducible (whnf e)
        if exposed.isConstOf ``Nat || exposed.isConstOf ``Int then return .done exposed
    return .continue)

def adaptGoalContext (goal : MVarId) (transform : Expr → MetaM Expr)
    (skipProofValues : Bool := false) : MetaM MVarId := goal.withContext do
  let mut updated ← getLCtx
  let mut changed := false
  for decl in updated do
    let nextType ← transform decl.type
    if nextType != decl.type then
      updated := updated.setType decl.fvarId nextType
      changed := true
    if let some value := decl.value? then
      let skip ← if skipProofValues then isProof value else pure false
      unless skip do
        let nextValue ← transform value
        if nextValue != value then
          updated := updated.modifyLocalDecl decl.fvarId (·.setValue nextValue)
          changed := true
  let oldTarget ← goal.getType
  let target ← transform oldTarget
  if !changed && target == oldTarget then return goal
  let adapted ← withLCtx updated (← getLocalInstances) (mkFreshExprSyntheticOpaqueMVar target)
  adapted.mvarId!.setTag (← goal.getTag)
  goal.assign adapted
  return adapted.mvarId!

def prepareArithmeticGoal (goal : MVarId) : MetaM MVarId :=
  adaptGoalContext goal canonicalArithmeticTypes (skipProofValues := true)

def prepareRewriteGoal (goal : MVarId) : MetaM MVarId :=
  adaptGoalContext goal fun e => do Core.betaReduce (← lowerFunctionBody e)

def resolveCallableRule (source : Term) : TermElabM Term := do
  let .ident information spelling identifier [] := source.raw | return source
  for decl in (← getLCtx) do if decl.userName == identifier then return source
  let candidate := (← getCurrNamespace) ++ identifier
  let some decl := (← getEnv).find? candidate | return source
  let .mdata metadata body := decl.type | return source
  if metadata.getBool `FutureProof.callDeclaration && body.isForall then
    return ⟨.ident information spelling (Name.mkSimple "_root_" ++ candidate) []⟩
  return source

def callableDefinition? (source : Term) : TermElabM (Option Name) := do
  unless source.raw.isIdent do return none
  if (← Term.isLocalIdent? source).isSome then return none
  let name ← try realizeGlobalConstNoOverload source catch error =>
    if error.isInterrupt then throw error else return none
  let .defnInfo information ← getConstInfo name | return none
  return if (callSignature? information.type).isSome then some name else none

def normalizeRewriteRule (source : Term) : TermElabM Term := do
  if source.raw.isIdent then return source
  exprToSyntax (← Core.betaReduce (← lowerFunctionBody (← elabTerm source none true)))

def sealProof (goal value : Expr) : TermElabM Expr := withOptions (Elab.async.set · false) do
  if (← getEnv).header.isModule then
    return ← mkAuxTheorem goal value (zetaDelta := true) (cache := false)
  let closure ← Closure.mkValueTypeClosure goal value (zetaDelta := true)
  let name ← mkAuxDeclName `verifiedProof
  let declaration := Declaration.thmDecl {
    name, levelParams := closure.levelParams.toList, type := closure.type, value := closure.value
  }
  let options ← getOptions
  let depth := maxRecDepth.get options
  let depth := if depth < USize.size then depth.toUSize else 0
  let environment ← ofExceptKernelException <| (← getEnv).addDeclCore
    (Core.getMaxHeartbeats options).toUSize depth declaration (← readThe Core.Context).cancelTk?
  setEnv environment
  return mkAppN (mkConst name closure.levelArgs.toList) closure.exprArgs

def runLeafTactic (goal : MVarId) (script : TacticM Unit) : TermElabM Expr := do
  let goals ← Tactic.run goal <| withoutRecover script
  unless goals.isEmpty do throwError "solver left unfinished goals"
  instantiateMVars (mkMVar goal)

def evaluateLeaf (source : Syntax) (recipe : Leaf) (goal : MVarId) : TermElabM Expr := goal.withContext do
  withDiagnostic (recipeOperation recipe.kind) source (some (← goal.getType)) <|
  withoutErrToSorry <| Core.withCurrHeartbeats <|
  withOptions (fun options =>
    let options := maxHeartbeats.set options (futureproof.searchHeartbeats.get options)
    if recipe.kind == .compute then maxRecDepth.set options 100000 else options) do
  let before := (← getThe Core.State).snapshotTasks.size
  let goalType ← instantiateMVars (← goal.getType)
  let value ← withOptions (Elab.async.set · false) do
    match recipe.kind with
    | .exactTerm => elabTermEnsuringType recipe.terms[0]! (some goalType)
    | .assumption =>
        goal.assumption
        instantiateMVars (mkMVar goal)
    | .reflexive =>
        let (_, body) ← goal.intros
        body.applyRfl
        instantiateMVars (mkMVar goal)
    | .compute => mkDecideProof (← zetaReduce goalType)
    | .rewrite =>
        let arguments ← recipe.terms.mapM resolveCallableRule
        let finishing ← if let some evidence := recipe.evidence? then `(tactic| exact $evidence:term) else `(tactic| rfl)
        runLeafTactic goal do
          for argument in arguments do
            liftMetaTactic fun g => return [← prepareRewriteGoal g]
            if let some definition ← withMainContext <| callableDefinition? argument then
              Tactic.unfoldTarget definition
            else Term.withSynthesize do
              let normalized ← withMainContext <| normalizeRewriteRule argument
              let rule ← `(Parser.Tactic.rwRule| $normalized:term)
              evalTactic (← `(tactic| rewrite [$rule:rwRule]))
          evalTactic finishing
    | .simplify | .simplifyGoal | .simplifyGoalOnly | .arithmetic =>
        let arguments ← recipe.terms.mapM resolveCallableRule
        let tactic ← match recipe.kind with
          | .simplify =>
              let args ← arguments.mapM fun argument => `(Parser.Tactic.simpLemma| $argument:term)
              pure <| Tactic.setSimpParams (← `(tactic| simp_all)) (args.map (·.raw))
          | .simplifyGoal =>
              let args ← arguments.mapM fun argument => `(Parser.Tactic.simpLemma| $argument:term)
              let localEvidence ← `(Parser.Tactic.simpStar| *)
              pure <| Tactic.setSimpParams (← `(tactic| simp)) ((args.map (·.raw)).push localEvidence.raw)
          | .simplifyGoalOnly =>
              let args ← arguments.mapM fun argument => `(Parser.Tactic.simpLemma| $argument:term)
              pure <| Tactic.setSimpParams (← `(tactic| simp only)) (args.map (·.raw))
          | .arithmetic =>
              let arithmeticArguments := arguments ++ #[← `(Nat.add_mul), ← `(Nat.mul_add), ← `(Nat.mul_one), ← `(Nat.one_mul)]
              let args ← arithmeticArguments.mapM fun argument => `(Parser.Tactic.simpLemma| $argument:term)
              let normalization := Tactic.setSimpParams (← `(tactic| simp_all (config := { failIfUnchanged := false }))) (args.map (·.raw))
              `(tactic| $normalization:tactic <;> omega)
          | _ => unreachable!
        let adapted ← match recipe.kind with
          | .arithmetic => prepareArithmeticGoal goal
          | .simplifyGoalOnly => prepareRewriteGoal ((← explicitGoal? goal arguments).getD goal)
          | _ => prepareRewriteGoal goal
        runLeafTactic adapted (evalTactic tactic)
  let value ← ensureComplete source value
  validateSnapshots before
  return value

def splitAll (source : Syntax) (goal : MVarId) (count : Nat) : TermElabM (Array MVarId) := goal.withContext do
  if count < 2 then throwErrorAt source "all expects at least two subgoals"
  let type ← whnf (← goal.getType)
  if count == 2 && type.isAppOfArity `Iff 2 then
    let left := type.getAppArgs[0]!
    let right := type.getAppArgs[1]!
    let leftProof ← mkFreshExprSyntheticOpaqueMVar (.forallE .anonymous left right .default)
    let rightProof ← mkFreshExprSyntheticOpaqueMVar (.forallE .anonymous right left .default)
    goal.assign (mkAppN (mkConst `Iff.intro) #[left, right, leftProof, rightProof])
    return #[leftProof.mvarId!, rightProof.mvarId!]
  let mut goals := #[]
  let mut current := goal
  for _ in [:count - 1] do
    let t ← whnf (← current.getType)
    unless t.isAppOfArity `And 2 do
      throwErrorAt source "all expects a conjunction or equivalence"
    let left := t.getAppArgs[0]!
    let right := t.getAppArgs[1]!
    let leftProof ← mkFreshExprSyntheticOpaqueMVar left
    let rightProof ← mkFreshExprSyntheticOpaqueMVar right
    current.assign (mkAppN (mkConst `And.intro) #[left, right, leftProof, rightProof])
    goals := goals.push leftProof.mvarId!
    current := rightProof.mvarId!
  return goals.push current

partial def obligations (source : TSyntax `proofRecipe) (goal : MVarId) :
    TermElabM (Array (MVarId × TSyntax `proofRecipe)) := goal.withContext do
  match source with
  | `(proofRecipe| all { $[$children:proofRecipe;]* }) =>
    withDiagnostic "decompose" source (some (← goal.getType)) do
      let goals ← splitAll source goal children.size
      return (← goals.mapIdxM fun index child => obligations children[index]! child).flatten
  | `(proofRecipe| induction { $child:proofRecipe }) =>
    withDiagnostic "decompose" source (some (← goal.getType)) do
      let (input, body) ← goal.intro1P
      let cases ← body.withContext do
        let inputType ← whnf (← input.getType)
        unless inputType.getAppFn.isConst do throwErrorAt source "induction expects an inductive input type"
        let typeName := inputType.getAppFn.constName!
        discard <| getConstInfoInduct typeName
        body.induction input (typeName ++ `rec)
      return (← cases.mapM fun branch => obligations child branch.mvarId).flatten
  | other => return #[(goal, other)]

def solveJobs (branches : Array input) (check : input → TermElabM output)
    (stop : output → Bool := Function.const output false) : TermElabM (Array (Nat × output)) := do
  let split := branches.size > 1 && proofWorkerLimit (← getOptions) > 1
  runJobs (branches.mapIdx fun index branch => (index,
    if split then withOptions (futureproof.maxWorkers.set · 1) (check branch) else check branch)) stop

def attempt (job : TermElabM output) : TermElabM (Except Exception output) := do
  let saved ← Term.saveState
  try return .ok (← job)
  catch error => saved.restore (restoreInfo := true); if error.isInterrupt then throw error else return .error error

set_option linter.unusedVariables false in
partial def proveRecipe (source : TSyntax `proofRecipe) (goal : MVarId) : TermElabM Expr := goal.withContext do
  match source with
  | `(proofRecipe| any { $[$children:proofRecipe;]* }) =>
    let results : Array (Nat × Except Exception Expr) ←
      solveJobs children (fun child => attempt (proveRecipe child goal)) Except.isOk
    if let some (.ok value) := results.back?.map Prod.snd then return value
    if let some (.error error) := (results.find? (·.1 == 0)).map Prod.snd then throw error
    throwErrorAt source "no derivation succeeded with the supplied proof recipes"
  | `(proofRecipe| all { $[$children:proofRecipe;]* })
  | `(proofRecipe| induction { $child:proofRecipe }) =>
    let branches ← obligations source goal
    let results ← solveJobs branches (fun (childGoal, child) => proveRecipe child childGoal)
    for (index, value) in results do
      let child := branches[index]!.1
      unless ← child.isAssigned do child.assign value
    ensureComplete source (mkMVar goal)
  | other => evaluateLeaf other (← parseLeaf other) goal

def elaborate (recipe : TSyntax `proofRecipe) (expected? : Option Expr) : TermElabM Expr :=
  withOptions (futureproof.inspectDraft.set · false) <| withDiagnostic "derive" recipe expected? do
    let started? ← if futureproof.timing.get (← getOptions) then some <$> IO.monoMsNow else pure none
    let some goal := expected? | throwError "derive expects an explicit proposition type"
    let goal ← ensureComplete recipe goal
    unless ← isProp goal do throwError "derive expects a proposition"
    let value ← proveRecipe recipe (← mkFreshExprSyntheticOpaqueMVar goal).mvarId!
    let value ← sealProof goal value
    if let some started := started? then logInfo m!"futureproof derive: {(← IO.monoMsNow) - started} ms"
    ensureComplete recipe value

elab_rules : term <= expected?
  | `(derive { $recipe:proofRecipe }) => elaborate recipe expected?

end FutureProof.Plan

end
