import Backend.WorkerSupport

open Lean Elab Term
open FutureProof FutureProof.Planning FutureProof.WorkerTests

namespace WorkerTests

set_option futureproof.maxWorkers 2

theorem concurrentExpressions : True and True := proof {
  left : True := firstWorker;
  right : True := secondWorker;
  both(left, right)
}

run_cmd resetWorkers

theorem concurrentInterfaces : True and True := proof {
  solve left : True from firstWorker;
  solve right : True from second(both(left, secondWorker));
  return both(left, right);
}

run_cmd resetWorkers

theorem concurrentRecipes : True and True := proof {
  solve left : True from derive { using firstWorker };
  solve right : True from derive { using secondWorker };
  return both(left, right);
}

run_cmd do
  for name in #[`WorkerTests.concurrentExpressions, `WorkerTests.concurrentInterfaces, `WorkerTests.concurrentRecipes] do
    unless (← Lean.collectAxioms name).isEmpty do
      throwError "a concurrent proof introduced an axiom"

run_cmd resetWorkers

run_cmd do
  let draft ← Command.runTermElabM fun sectionVariables => do
    discard <| pure sectionVariables
    let source ← liftMacroM <| parseSource (← `(command|
      proof_theorem concurrentDraft() returns (True and True) {
        solve left : True from derive { using firstWorker };
        solve right : True from derive { using secondWorker };
        return both(left, right);
      }))
    inspect source.name source.parameters source.goal source.steps source.result
  unless draft.complete do
    throwError "independent draft proof recipes did not run together"

run_cmd resetWorkers

proof_fill
proof_theorem concurrentRepair() : True and (True and True) := proof {
  left : True;
  const number = 7;
  right : True and True := both(left, secondWorker);
  both(left, right)
} with { left from firstWorker; }
#check_proof_axioms concurrentRepair

end WorkerTests
