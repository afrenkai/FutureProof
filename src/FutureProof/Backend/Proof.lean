module

public import FutureProof.Backend.Proof.Preparation
public import FutureProof.Backend.Proof.Assembly

@[expose] public meta section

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
      pure (some (← IO.monoMsNow)) else pure none
    let bindings ← liftMacroM <| steps.mapM parseStep
    let value ← lowerProof bindings result expected? fun nodes result => do
      assemble (← executeJobs nodes) result
    -- Proof terms are erased. Only executable results need the collection runtime.
    let proofResult ← if let some expected := expected? then isProp expected else pure false
    let value ← if proofResult then pure value else parallelizeCollections value
    if let some started := started? then
      let elapsed := (← IO.monoMsNow) - started
      logInfo m!"futureproof: {elapsed} ms for {steps.size} statements"
    return value

end FutureProof
