module

public import FutureProof.Frontend.Recipes
public import FutureProof.Backend.Proof
public import Lean.Meta.CollectFVars

@[expose] public meta section

open Lean Elab Term Meta

namespace FutureProof.Plan

def explicitGoal? (goal : MVarId) (arguments : Array Term) : TermElabM (Option MVarId) := goal.withContext do
  let type ← instantiateMVars (← goal.getType)
  if type.hasMVar then return none
  let mut used := collectFVars {} type
  for argument in arguments do
    unless argument.raw.isIdent do return none
    if let some reference ← resolveLocalName argument.raw.getId then
      used := collectFVars used reference.1
  for localInstance in (← getLocalInstances) do
    used := collectFVars used localInstance.fvar
  let dependencies ← used.addDependencies
  let mut context ← getLCtx
  for declaration in context do
    unless dependencies.fvarSet.contains declaration.fvarId do
      context := context.erase declaration.fvarId
  let adapted ← mkFreshExprMVarAt context (← getLocalInstances) type .syntheticOpaque (← goal.getTag)
  goal.assign adapted
  return some adapted.mvarId!

end FutureProof.Plan
