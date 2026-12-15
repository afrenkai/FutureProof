module

public import FutureProof.Backend.Proof.Steps

@[expose] public meta section

open Lean Elab Term Meta

namespace FutureProof

partial def lowerProof (steps : Array Step) (result : Term) (expectedType? : Option Expr)
    (finish : Array Node → Expr → TermElabM output)
    (checkBinding : Step → Option Expr → TermElabM Checked := checkStep) : TermElabM output := do
  let rec prepareSteps (pending : List Step) (names : NameSet) (nodes : Array Node) : TermElabM output := do
    match pending with
    | [] =>
        if (← draftInspectionEnabled) then
          let fresh ← withFreshMacroScope <| `(ident| result)
          let id := mkIdentFrom result fresh.getId
          let step : Step := { id, type? := none, value := result, isResult := true, draftId := ← freshProofName `draftReturn }
          let checked ← checkBinding step expectedType?
          withLetDecl id.getId checked.type checked.value fun binding => do
            let node : Node := { step, binding, type := checked.type, value? := some checked.value, isHole := checked.isHole, failure? := checked.failure? }
            finish (nodes.push node) binding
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
        let proofType := (← expected?.mapM (fun type => liftM (isProp type))).getD false
        if step.assertion && !proofType then
          throwErrorAt step.id "assert expects a proposition"
        if isProofHole step.value && !(futureproof.inspectDraft.get (← getOptions)) then
          withDiagnostic "hole" step.value expected? do
            throwErrorAt step.value "unfilled proof hole: {step.id.getId}"
        if proofType then
          let type := expected?.get!
          let job ← prepareJob step expected? checkBinding
          withLocalDeclD name type fun binding => do
            addLocalVarInfo step.id binding
            prepareSteps remaining names (nodes.push { step, binding, type, value? := none, job? := some job })
        else
          let checked ← checkBinding step expected?
          withLetDecl name checked.type checked.value fun binding => do
            addLocalVarInfo step.id binding
            let node : Node := { step, binding, type := checked.type, value? := some checked.value, isHole := checked.isHole, failure? := checked.failure? }
            prepareSteps remaining names (nodes.push node)
  prepareSteps steps.toList {} #[]

end FutureProof
