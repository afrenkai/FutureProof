import FutureProof

open Lean Elab Term Tactic

namespace FutureProof.PlanTests

initialize strategyStarted : IO.Ref Bool ← IO.mkRef false
initialize strategyStopped : IO.Ref Bool ← IO.mkRef false

elab "untilCancelled" : tactic => do
  unless futureproof.parallel.get (← getOptions) do throwError "parallel cancellation test is disabled"
  strategyStarted.set true
  try
    repeat
      Core.checkInterrupted
      IO.sleep 1
  finally
    strategyStopped.set true

elab "afterOtherStarted" : tactic => do
  if futureproof.parallel.get (← getOptions) then
    let deadline := (← IO.monoMsNow) + 5000
    while !(← strategyStarted.get) do
      if (← IO.monoMsNow) >= deadline then throwError "the other solver did not start"
      IO.sleep 1
  evalTactic (← `(tactic| exact True.intro))

elab "invalidKernelWitness" : term => do
  let name ← mkAuxDeclName `invalidWitness
  addDecl <| .thmDecl {
    name, levelParams := [], type := mkConst `True, value := mkNatLit 0
  }
  return mkConst name

end FutureProof.PlanTests
