import Backend.Plan
import Repair.DeclarationPlanning

open Lean Elab Term Meta FutureProof
set_option Elab.async false

namespace DiagnosticTests

def checkPriorError (source : Term) (goal : Expr) (parallel : Bool)
    : Command.CommandElabM Unit := do
  let messages := (← get).messages
  let (outcome, retained) ← Command.liftTermElabM <|
      withOptions (fun options => futureproof.maxWorkers.set (futureproof.parallel.set options parallel) 2) do
    logError "earlier independent diagnostic"
    let earlier ← Core.getMessageLog
    let outcome ← tryCatchRuntimeEx (do
      let value ← withoutErrToSorry <| elabTermEnsuringType source (some goal)
      discard <| ensureComplete source value
      discard <| IO.wait (← getEnv).checked
      pure (none : Option String)) fun error => do
        pure (some (← error.toMessageData.toString))
    let current ← Core.getMessageLog
    return (outcome, current.toArray.size == earlier.toArray.size && current.hasErrors)
  modify fun state => {state with messages}
  unless retained do throwError "a proof attempt removed the earlier diagnostic"
  if let some failedAttempt := outcome then throwError "an independent proof was rejected: {failedAttempt}"

run_cmd do
  let reflexiveSource ← `(derive { reflexive })
  let equality ← Command.liftTermElabM <| mkEq (mkNatLit 1) (mkNatLit 1)
  checkPriorError reflexiveSource equality false
  let parallel ← `(derive { all { using True.intro; using truth; } })
  checkPriorError parallel (mkApp2 (mkConst ``And) (mkConst ``True) (mkConst ``True)) true
  let alternatives ← `(derive { any { using truth; using True.intro; } })
  checkPriorError alternatives (mkConst ``True) true

elab "loggedFailureWitness" : term => do
  logError "this attempt reported an error"
  return mkConst ``True.intro

elab "heartbeatFailureWitness" : term => do
  Core.throwMaxHeartbeat `diagnosticTest `maxHeartbeats 1000
  return mkConst ``True.intro

elab "depthFailureWitness" : term => do
  throwMaxRecDepthAt (← getRef)

run_cmd do
  DeclarationPlanningTests.rejectsText
    "proof_theorem rejectedLogged() returns(True) { return derive { using loggedFailureWitness }; }"
    `rejectedLogged "dsl.proof_failed"
  DeclarationPlanningTests.rejectsText
    "proof_theorem rejectedHeartbeat() returns(True) { return derive { using heartbeatFailureWitness }; }"
    `rejectedHeartbeat "dsl.resource_limit"
  DeclarationPlanningTests.rejectsText
    "proof_theorem rejectedDepth() returns(True) { return derive { using depthFailureWitness }; }"
    `rejectedDepth "dsl.resource_limit"

proof_theorem recoveredLogged() returns(True) {
  return derive { any { using loggedFailureWitness; using truth; } };
}
#check_proof_axioms recoveredLogged

proof_theorem recoveredHeartbeat() returns(True) {
  return derive { any { using heartbeatFailureWitness; using truth; } };
}
#check_proof_axioms recoveredHeartbeat

proof_theorem recoveredDepth() returns(True) {
  return derive { any { using depthFailureWitness; using truth; } };
}
#check_proof_axioms recoveredDepth

def expectResource (operation : String) (action : TermElabM Unit) : TermElabM Unit := do
  let source ← `(hole)
  let caught ← tryCatchRuntimeEx (do
    withDiagnostic operation source (some (mkConst ``True)) action
    pure (none : Option Exception)) fun error => pure (some error)
  let some error := caught | throwError "a resource failure was ignored"
  let text ← error.toMessageData.toString
  unless error.toMessageData.hasTag (· == `FutureProof.diagnostic) && !error.isRuntime do
    throwError "a native resource exception escaped the DSL: {text}"
  if futureproof.diagnosticsJson.get (← getOptions) then
    let .ok diagnostic := Json.parse text | throwError "a resource diagnostic is not JSON"
    unless (diagnostic.getObjValAs? String "code").toOption == some "dsl.resource_limit" &&
        (diagnostic.getObjValAs? String "operation").toOption == some operation &&
        (diagnostic.getObjValAs? String "expectedType").toOption == some "True" do
      throwError "a resource diagnostic lost its code, operation, or expected goal"
  else
    unless diagnosticContains text "dsl.resource_limit" && diagnosticContains text "Expected: True" &&
        !(diagnosticContains text "set_option") do
      throwError "a resource failure exposed the backend: {text}"

run_cmd Command.liftTermElabM do
  for operation in #["compute", "reflexive", "assumption", "using"] do
    expectResource operation (Core.throwMaxHeartbeat `diagnosticTest `maxHeartbeats 1000)
    expectResource operation (throwMaxRecDepthAt (← getRef))
    expectResource operation (throwKernelException .deterministicTimeout)
    expectResource operation (throwKernelException .deepRecursion)
    expectResource operation (throwKernelException .excessiveMemory)
  withOptions (fun options => options.setBool `futureproof.diagnosticsJson true) do
    expectResource "compute" (Core.throwMaxHeartbeat `diagnosticTest `maxHeartbeats 1000)
    expectResource "reflexive" (throwMaxRecDepthAt (← getRef))
  let source ← `(hole)
  let caught ← tryCatchRuntimeEx (do
    withDiagnostic "control" source none (throwUnsupportedSyntax : TermElabM Unit)
    pure (none : Option Exception)) fun error => pure (some error)
  unless caught.any (fun error => match error with
      | .internal identifier .. => identifier == unsupportedSyntaxExceptionId
      | .error .. => false) do
    throwError "a native elaboration control exception was translated into a user error"

set_option futureproof.searchHeartbeats 1 in
run_cmd do
  DeclarationPlanningTests.rejectsText
    "proof_theorem limitedCompute() returns((List.range(10000)).length equals 10000) { return derive { compute }; }"
    `limitedCompute "dsl.resource_limit"

end DiagnosticTests
