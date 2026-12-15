import FutureProof

open Lean Elab Term FutureProof

namespace WorkerProgress

set_option futureproof.parallel true
set_option futureproof.maxWorkers 1

proof_theorem oneWorker() returns(True and True) {
  solve left : True from True.intro;
  solve right : True from True.intro;
  return both(left, right);
}

set_option futureproof.maxWorkers 4

proof_theorem severalWorkers(value : nat) returns(value equals value and True) {
  solve identity : value equals value from same(value);
  solve truth : True from True.intro;
  solve joined : value equals value and True from both(identity, truth);
  return joined;
}

#check_proof_axioms oneWorker
#check_proof_axioms severalWorkers

proof_theorem alternativeProof() returns(True) {
  return derive { any { using True.intro; using True.intro; } };
}

proof_theorem failedAlternative() returns(True) {
  return derive { any { using 0; using True.intro; } };
}

#check_proof_axioms alternativeProof
#check_proof_axioms failedAlternative

end WorkerProgress

run_cmd do
  let completed ← Command.runTermElabM fun sectionVariables => do
    discard <| pure sectionVariables
    withOptions (fun options => futureproof.maxWorkers.set options 2) do
      let localGoal ← Lean.Meta.mkFreshExprMVar (Lean.mkConst ``Nat)
      runJobs ((Array.range 25).map fun index => (index, do
        if ← localGoal.mvarId!.isAssigned then throwError "proof workers shared metavariable assignments"
        localGoal.mvarId!.assign (Lean.mkNatLit index)
        return index))
  unless (completed.qsort fun left right => left.1 < right.1) ==
      (Array.range 25).map (fun index => (index, index)) do
    throwError "burst worker completions were lost or duplicated"

run_cmd do
  let completed ← Command.runTermElabM fun sectionVariables => do
    discard <| pure sectionVariables
    withOptions (fun options => futureproof.maxWorkers.set options 2) do
      let first ← IO.Promise.new
      let second ← IO.Promise.new
      let rendezvous := fun (arrived sibling : IO.Promise Unit) (index : Nat) => do
        arrived.resolve ()
        discard <| IO.wait sibling.result!
        pure index
      let name ← freshProofName `workerLemma
      let publish : TermElabM Nat := do
        addDecl (.thmDecl { name, levelParams := [], type := mkConst ``True, value := mkConst ``True.intro })
        return 1
      let later : TermElabM Nat := do
        let index ← rendezvous second first 2
        if (← getEnv).contains name then throwError "a later worker saw a sibling's private declarations"
        return index
      let results ← runJobs #[(0, rendezvous first second 0), (1, publish), (2, later)]
      unless (← getEnv).contains name do throwError "completed worker declaration was lost"
      return results
  unless (completed.qsort fun left right => left.1 < right.1) ==
      #[(0, 0), (1, 1), (2, 2)] do
    throwError "ready-job reuse starved a later runnable producer"

