module

public import FutureProof.Math.Real
public meta import FutureProof.Math.Backend

@[expose] public meta section

open Lean Elab Term Meta Tactic

namespace FutureProof

syntax (name := algebraProof) dslSyntax("algebra " "[" term,* "]") : term

@[term_elab algebraProof]
def elaborateAlgebra : TermElab := fun source expected? =>
  withDiagnostic "algebra" source expected? <| withoutErrToSorry <| Core.withCurrHeartbeats <|
      withOptions (fun options => maxHeartbeats.set options (futureproof.searchHeartbeats.get options)) do
    let `(algebra [$arguments:term,*]) := source | throwUnsupportedSyntax
    let some expected := expected? | throwErrorAt source "algebra expects an explicit proposition"
    let expected ← ensureComplete source expected
    unless ← isProp expected do throwErrorAt source "algebra expects a proposition"
    let before := (← getThe Core.State).snapshotTasks.size
    let mut definitions : Array Term := #[]
    let mut facts : Array Term := #[]
    for argument in arguments.getElems do
      let resolved ← Plan.resolveCallableRule argument
      let globalDefinition ← if resolved.raw.isIdent && (← Term.isLocalIdent? resolved).isNone then
        try
          let name ← realizeGlobalConstNoOverload resolved
          let information ← getConstInfo name
          if information.isDefinition then pure (!(← isProp information.type)) else pure false
        catch error =>
          if error.isInterrupt then throw error else pure false
      else pure false
      if globalDefinition then
        definitions := definitions.push resolved
        continue
      let value ← ensureComplete argument (← elabTermEnsuringType resolved none)
      let localDefinition ← if let .fvar identifier := exposeCallValue value then
        pure (← identifier.getValue?).isSome
      else pure false
      if ← isProp (← inferType value) then
        facts := facts.push resolved
      else if resolved.raw.isIdent && ((exposeCallValue value).getAppFn.isConst || localDefinition) then
        definitions := definitions.push resolved
      else
        throwErrorAt argument "algebra arguments must be proof facts or definition names"
    let root ← mkFreshExprSyntheticOpaqueMVar expected
    let normalized ← Plan.prepareRewriteGoal root.mvarId!
    let goals ← Tactic.run normalized <| withoutRecover do
      for fact in facts do
        let name := mkIdent (← mkFreshUserName `algebraFact)
        evalTactic (← `(tactic| have $name:ident := $fact:term))
      unless definitions.isEmpty do
        let rules ← definitions.mapM fun definition => `(Parser.Tactic.simpLemma| $definition:term)
        evalTactic (← `(tactic| dsimp only [$rules:simpLemma,*] at *))
        liftMetaTactic fun goal => return [← Plan.prepareRewriteGoal goal]
      evalTactic (← `(tactic| first | (field_simp (disch := positivity) at *; grind) | grind))
    unless goals.isEmpty do throwErrorAt source "algebra left unfinished goals"
    let value ← ensureComplete source root
    Plan.validateSnapshots before
    withOptions (fun options => Elab.async.set options false) do
      check value
      mkAuxTheorem expected value (zetaDelta := true) (cache := false)

end FutureProof
