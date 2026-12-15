module

public import FutureProof.Backend.Recipes.Context

@[expose] public meta section

open Lean Elab Term Meta Tactic

register_option futureproof.searchHeartbeats : Nat := {
  defValue := 2000
  descr := "Heartbeats per solver leaf, in Lean units of 1000 heartbeats"
}

namespace FutureProof.Plan

def validateSnapshots (start : Nat) : TermElabM Unit := do
  discard <| IO.wait (← getEnv).checked
  let snapshots := (← getThe Core.State).snapshotTasks
  for snapshot in snapshots.extract start snapshots.size do
    let tree ← IO.wait snapshot.task
    discard <| IO.wait (← tree.waitAll)
    if tree.getAll.any (fun entry => entry.diagnostics.msgLog.hasErrors) then
      throwError "proof solver failed kernel checking"

def recipeOperation (kind : Kind) : String :=
  match kind with
  | .assumption => "assumption"
  | .reflexive => "reflexive"
  | .compute => "compute"
  | .simplify => "simplify"
  | .simplifyGoal | .simplifyGoalOnly => "simplify goal"
  | .rewrite => "rewrite"
  | .arithmetic => "arithmetic"
  | .exactTerm => "using"

def canonicalArithmeticTypes (value : Expr) : MetaM Expr := do
  Meta.transform (← instantiateMVars value) (pre := fun expression => do
    if expression.isAppOfArity ``optParam 2 || expression.isAppOfArity ``autoParam 2 then
      return .continue
    if expression.isConst || expression.isApp || expression.isFVar then
      if ← isType expression then
        let exposed ← withReducible (whnf expression)
        if exposed.isConstOf ``Nat || exposed.isConstOf ``Int then return .done exposed
    return .continue)

def prepareArithmeticGoal (goal : MVarId) : MetaM MVarId := goal.withContext do
  let context ← getLCtx
  let mut canonical := context
  for declaration in context do
    let type ← canonicalArithmeticTypes declaration.type
    canonical := canonical.setType declaration.fvarId type
    if let some value := declaration.value? then
      unless ← isProof value do
        let value ← canonicalArithmeticTypes value
        canonical := canonical.modifyLocalDecl declaration.fvarId (fun current => current.setValue value)
  let target ← canonicalArithmeticTypes (← goal.getType)
  let adapted ← withLCtx canonical (← getLocalInstances) do
    mkFreshExprSyntheticOpaqueMVar target
  adapted.mvarId!.setTag (← goal.getTag)
  goal.assign adapted
  return adapted.mvarId!

def prepareRewriteGoal (goal : MVarId) : MetaM MVarId := goal.withContext do
  let context ← getLCtx
  let mut normalized := context
  for declaration in context do
    normalized := normalized.setType declaration.fvarId (← Core.betaReduce (← lowerFunctionBody declaration.type))
    if let some value := declaration.value? then
      let value ← Core.betaReduce (← lowerFunctionBody value)
      normalized := normalized.modifyLocalDecl declaration.fvarId (fun current => current.setValue value)
  let target ← Core.betaReduce (← lowerFunctionBody (← goal.getType))
  let adapted ← withLCtx normalized (← getLocalInstances) do
    mkFreshExprSyntheticOpaqueMVar target
  adapted.mvarId!.setTag (← goal.getTag)
  goal.assign adapted
  return adapted.mvarId!

def resolveCallableRule (source : Term) : TermElabM Term := do
  let .ident information spelling identifier [] := source.raw | return source
  for declaration in (← getLCtx) do
    if declaration.userName == identifier then return source
  let candidate := (← getCurrNamespace) ++ identifier
  let some declaration := (← getEnv).find? candidate | return source
  let .mdata metadata body := declaration.type | return source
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
  let evidence ← elabTerm source none true
  exprToSyntax (← Core.betaReduce (← lowerFunctionBody evidence))

def sealProof (goal value : Expr) : TermElabM Expr := withOptions (fun options => Elab.async.set options false) do
  check value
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

def evaluateLeaf (source : Syntax) (recipe : Leaf) (goal : MVarId) : TermElabM Expr := goal.withContext do
    withDiagnostic (recipeOperation recipe.kind) source (some (← goal.getType)) <|
    withoutErrToSorry <| Core.withCurrHeartbeats <|
      withOptions (fun options =>
        let options := maxHeartbeats.set options (futureproof.searchHeartbeats.get options)
        if recipe.kind == .compute then maxRecDepth.set options 100000 else options) do
    let before := (← getThe Core.State).snapshotTasks.size
    let goalType ← instantiateMVars (← goal.getType)
    let value ← withOptions (fun options => Elab.async.set options false) do
      if recipe.kind == .exactTerm then
        elabTermEnsuringType recipe.terms[0]! (some goalType)
      else if recipe.kind == .assumption then
        goal.assumption
        instantiateMVars (mkMVar goal)
      else if recipe.kind == .reflexive then
        goal.applyRfl
        instantiateMVars (mkMVar goal)
      else if recipe.kind == .compute then
        mkDecideProof (← zetaReduce goalType)
      else if recipe.kind == .rewrite then
        let arguments ← recipe.terms.mapM resolveCallableRule
        let finishing ← if let some evidence := recipe.evidence? then
          `(tactic| exact $evidence:term)
        else `(tactic| rfl)
        let goals ← Tactic.run goal <| withoutRecover do
          for argument in arguments do
            liftMetaTactic fun goal => return [← prepareRewriteGoal goal]
            if let some definition ← withMainContext <| callableDefinition? argument then
              Tactic.unfoldTarget definition
            else
              Term.withSynthesize do
                let normalized ← withMainContext <| normalizeRewriteRule argument
                let rule ← `(Parser.Tactic.rwRule| $normalized:term)
                evalTactic (← `(tactic| rewrite [$rule:rwRule]))
          evalTactic finishing
        unless goals.isEmpty do throwError "solver left unfinished goals"
        instantiateMVars (mkMVar goal)
      else
        let arguments ← recipe.terms.mapM resolveCallableRule
        let simpArguments ← arguments.mapM fun argument => `(Parser.Tactic.simpLemma| $argument:term)
        let tactic : TSyntax `tactic ← match recipe.kind with
          | .simplify => pure <| Tactic.setSimpParams (← `(tactic| simp_all)) (simpArguments.map (·.raw))
          | .simplifyGoal => do
            let localEvidence ← `(Parser.Tactic.simpStar| *)
            pure <| Tactic.setSimpParams (← `(tactic| simp)) ((simpArguments.map (·.raw)).push localEvidence.raw)
          | .simplifyGoalOnly =>
            pure <| Tactic.setSimpParams (← `(tactic| simp only)) (simpArguments.map (·.raw))
          | .arithmetic => do
            let arithmeticArguments := arguments ++ #[← `(Nat.add_mul), ← `(Nat.mul_add), ← `(Nat.mul_one), ← `(Nat.one_mul)]
            let arithmeticRules ← arithmeticArguments.mapM fun argument => `(Parser.Tactic.simpLemma| $argument:term)
            let normalization := Tactic.setSimpParams (← `(tactic| simp_all (config := { failIfUnchanged := false }))) (arithmeticRules.map (·.raw))
            `(tactic| $normalization:tactic <;> omega)
          | other => throwError "invalid proof solver: {repr other}"
        let adapted ← if recipe.kind == .arithmetic then prepareArithmeticGoal goal
          else if recipe.kind == .simplifyGoalOnly then
            prepareRewriteGoal ((← explicitGoal? goal arguments).getD goal)
          else prepareRewriteGoal goal
        let goals ← Tactic.run adapted <| withoutRecover <| evalTactic tactic
        unless goals.isEmpty do throwError "solver left unfinished goals"
        instantiateMVars (mkMVar goal)
    let value ← ensureComplete source value
    validateSnapshots before
    sealProof goalType value

end FutureProof.Plan
