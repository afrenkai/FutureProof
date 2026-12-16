module

public import FutureProof.Backend.Calls
public import FutureProof.Backend.Core
public import FutureProof.Frontend.Diagnostics
public import FutureProof.Frontend.Language
public meta import FutureProof.Backend.Calls
public meta import FutureProof.Backend.Core
public meta import FutureProof.Frontend.Diagnostics
public meta import FutureProof.Frontend.Language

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

partial def lowerProof (steps : Array Step) (result : Term) (expectedType? : Option Expr)
    (finish : Array Node → Expr → TermElabM output)
    (checkBinding : Step → Option Expr → TermElabM Checked := checkStep) : TermElabM output := do
  let withCheckedBinding (step : Step) (expected? : Option Expr)
      (continueWith : Node → TermElabM output) : TermElabM output := do
    let checked ← checkBinding step expected?
    withLetDecl step.id.getId checked.type checked.value fun binding => do
      unless step.isResult do addLocalVarInfo step.id binding
      continueWith {
        step, binding, type := checked.type, value? := some checked.value
        isHole := checked.isHole, failure? := checked.failure?
      }

  let rec prepareSteps (pending : List Step) (names : NameSet) (nodes : Array Node) : TermElabM output := do
    match pending with
    | [] =>
        if (← draftInspectionEnabled) then
          let fresh ← withFreshMacroScope <| `(ident| result)
          let id := mkIdentFrom result fresh.getId
          let step : Step := { id, type? := none, value := result, isResult := true, draftId := ← freshProofName `draftReturn }
          withCheckedBinding step expectedType? fun node => finish (nodes.push node) node.binding
        else
          if isProofHole result then
            withDiagnostic "hole" result expectedType? do
              throwErrorAt result "unfilled proof hole in return"
          let result ← withDiagnostic "return" result expectedType? <| withoutErrToSorry do
            ensureComplete result (← elaborateValue result expectedType?)
          finish nodes result
    | step :: remaining =>
        let name := step.id.getId
        if names.contains name then throwErrorAt step.id "duplicate proof variable: {name}"
        let names := names.insert name
        let expected? ← step.type?.mapM fun source =>
          withDiagnostic s!"type of {name.eraseMacroScopes}" source none <| withoutErrToSorry do
            ensureComplete source (← elabType source)
        let isProposition ← match expected? with
          | some type => isProp type
          | none => pure false
        if step.assertion && !isProposition then
          throwErrorAt step.id "assert expects a proposition"
        if isProofHole step.value && !(futureproof.inspectDraft.get (← getOptions)) then
          withDiagnostic "hole" step.value expected? do
            throwErrorAt step.value "unfilled proof hole: {step.id.getId}"
        if isProposition then
          let type := expected?.get!
          let job ← prepareJob step expected? checkBinding
          withLocalDeclD name type fun binding => do
            addLocalVarInfo step.id binding
            prepareSteps remaining names (nodes.push { step, binding, type, value? := none, job? := some job })
        else
          withCheckedBinding step expected? fun node =>
            prepareSteps remaining names (nodes.push node)
  prepareSteps steps.toList {} #[]

end FutureProof

open Lean Elab Term Meta

namespace FutureProof

def assemble (nodes : Array Node) (result : Expr) : TermElabM Expr := do
  let bindings := nodes.map (·.binding)
  let mut body := result.abstract bindings
  for offset in [:nodes.size] do
    let position := nodes.size - 1 - offset
    let node := nodes[position]!
    let type := node.type.abstractRange position bindings
    let some value := node.value? | throwErrorAt node.step.id "proof obligation was not completed"
    body := .letE node.step.id.getId type (value.abstractRange position bindings) body false
  return body

end FutureProof

open Lean Elab Term Meta

register_option futureproof.timing : Bool := {
  defValue := false
  descr := "Report wall-clock time spent elaborating each proof block"
}

namespace FutureProof

def elaborateProof (steps : Array (TSyntax `proofStmt))
    (result : Term) (expected? : Option Expr) : TermElabM Expr := do
  withDiagnostic "proof" (← getRef) expected? do
    let started? ← if futureproof.timing.get (← getOptions) then
      pure (some (← IO.monoNanosNow)) else pure none
    let bindings ← liftMacroM <| steps.mapM parseStep
    let value ← lowerProof bindings result expected? fun nodes result => do
      let some started := started? | assemble (← executeJobs nodes) result
      let prepared ← IO.monoNanosNow
      let queue ← prepareJobs nodes
      let queued ← IO.monoNanosNow
      let completed ← completeJobs nodes queue
      let joined ← IO.monoNanosNow
      let body ← assemble completed result
      let assembled ← IO.monoNanosNow
      logInfo m!"futureproof phases (ns): prepare={prepared - started} jobs={joined - prepared} assemble={assembled - joined}"
      logInfo m!"futureproof queue (ns): {queued - prepared}"
      return body
    -- Proof terms are erased. Only executable results need the collection runtime.
    let proofResult ← if let some expected := expected? then isProp expected else pure false
    let value ← if proofResult then pure value else parallelizeCollections value
    if let some started := started? then
      let elapsed := ((← IO.monoNanosNow) - started) / 1000000
      logInfo m!"futureproof: {elapsed} ms for {steps.size} statements"
    return value

end FutureProof

end
