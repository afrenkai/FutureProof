import FutureProof

open Lean Elab Term

namespace FutureProof.WorkerTests

initialize firstArrived : IO.Ref Bool ← IO.mkRef false
initialize secondArrived : IO.Ref Bool ← IO.mkRef false

def meetWorker (arrived sibling : IO.Ref Bool) : TermElabM Expr := do
  if futureproof.parallel.get (← getOptions) then
    arrived.set true
    let started ← IO.monoMsNow
    while !(← sibling.get) do
      Core.checkInterrupted
      if (← IO.monoMsNow) - started > 5000 then
        throwError "independent proof worker did not start"
      IO.sleep 1
  return mkConst `True.intro

elab "firstWorker" : term => meetWorker firstArrived secondArrived
elab "secondWorker" : term => meetWorker secondArrived firstArrived

def resetWorkers : IO Unit := do
  firstArrived.set false
  secondArrived.set false

end FutureProof.WorkerTests
