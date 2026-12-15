module

public import FutureProof.Backend.Calls
public import FutureProof.Backend.Repair.Draft
public import FutureProof.Frontend.Proof

@[expose] public meta section

open Lean Elab Term Meta

namespace FutureProof

-- Native declarations infer universe levels from data-producing bodies. Keep those
-- constraints in the parent elaborator until Lean closes and checks the declaration.
def withUniverseInference (action : TermElabM value) : TermElabM value :=
  withOptions (fun options => options.setBool `FutureProof.inferUniverses true) action

def ensureComplete (ref : Syntax) (value : Expr) : TermElabM Expr := do
  synthesizeSyntheticMVarsNoPostponing
  let value ← instantiateMVars value
  let type ← instantiateMVars (← inferType value)
  if (← hasUnresolvedPlaceholders value) || (← hasUnresolvedPlaceholders type) then
    throwErrorAt ref "unresolved placeholders in proof program"
  if value.hasSorry || type.hasSorry then
    unless (← draftInspectionEnabled) && onlyDraftHoles value && onlyDraftHoles type do
      throwErrorAt ref "sorry/admit is not allowed in this proof DSL"
  return value

def Step.operation (step : Step) : String :=
  if step.isResult then "return" else if step.assertion then "assert" else s!"binding {step.id.getId.eraseMacroScopes}"

def elaborateValue (source : Term) (expected? : Option Expr) : TermElabM Expr := do
  let callable ← expected?.mapM (fun type => return ← resolveCallSignature? type)
  if (expected?.isNone && (source.raw.isIdent || source.raw.isOfKind ``Parser.Term.proj)) ||
      callable.any Option.isSome then
    elabTermEnsuringType (← functionArgumentSource source) expected?
  else elabTermEnsuringType source expected?

def checkStep (step : Step) (expected? : Option Expr) : TermElabM Checked := do
  withDiagnostic step.operation step.value expected? do
   profileitM Exception "futureproof.elaborate" (← getOptions) (decl := step.id.getId) <| withoutErrToSorry do
    let value ← elaborateValue step.value expected?
    let value ← ensureComplete step.value value
    return { type := (← instantiateMVars (← inferType value)), value }

def isProofHole (source : Term) : Bool :=
  source.raw.getKind == `proofHole ||
    source.raw.getKind == `Lean.Parser.Term.syntheticHole ||
    source.raw.getKind == `Lean.Parser.Term.hole

def prepareJob (step : Step) (expected? : Option Expr)
    (checkBinding : Step → Option Expr → TermElabM Checked := checkStep) : TermElabM (TermElabM Checked) := do
  let context ← readThe Term.Context
  let localContext ← getLCtx
  let instances ← getLocalInstances
  return withLCtx localContext instances <|
    withReader (fun current : Term.Context => {
      context with errToSorry := current.errToSorry, declName? := current.declName?
    }) <| checkBinding step expected?

end FutureProof
