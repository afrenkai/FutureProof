module

public import FutureProof.Backend.Scheduling.Tasks
public import FutureProof.Backend.Scheduling.Graph
public meta import FutureProof.Backend.Scheduling.Graph

@[expose] public meta section

open Lean Elab Term Meta

register_option futureproof.parallel : Bool := {
  defValue := true
  descr := "Elaborate typed proof obligations concurrently"
}

register_option futureproof.maxWorkers : Nat := {
  defValue := 6
  descr := "Maximum concurrent proof elaboration tasks per proof block"
}

register_option futureproof.repairOrder : String := {
  defValue := "radix"
  descr := "Dispatch typed proof_fill jobs in radix, longFirst, serialScan, comparison or fifo order"
}

namespace FutureProof

def proofWorkerLimit (options : Options) : Nat :=
  if futureproof.parallel.get options && !options.getBool `FutureProof.inferUniverses false
  then max 1 (futureproof.maxWorkers.get options) else 1

def completedWorker (completions : Std.Channel Nat)
    (pending : Array (ProofTask result)) : TermElabM (ProofTask result) := do
  let index ← IO.wait (← completions.recv)
  let some worker := pending.find? (fun worker => worker.index == index)
    | throwError "proof worker completion was dropped"
  return worker

def runJobs (jobs : Array (Nat × TermElabM result))
    (stop : result → Bool := Function.const result false) : TermElabM (Array (Nat × result)) := do
  let limit := proofWorkerLimit (← getOptions)
  if jobs.size < 2 || limit == 1 then
    let mut completed := #[]
    for (index, job) in jobs do
      let checked ← job
      completed := completed.push (index, checked)
      if stop checked then break
    return completed
  let base ← getEnv
  -- Queue Lean's checks as workers finish, keeping the shared input environment fixed.
  let mut merged := base
  let completions ← Std.Channel.new
  let active ← IO.mkRef (#[] : Array (ProofTask result))
  let mut completed : Array (Nat × result × Core.State) := #[]
  let mut pending : Array (ProofTask result) := #[]
  let mut next := 0
  try
    while next < jobs.size || !pending.isEmpty do
      while next < jobs.size && pending.size < limit do
        pending := pending.push (← startWorker completions next base jobs[next]!.2)
        active.set pending
        next := next + 1
      let worker ← completedWorker completions pending
      let (checked, child) ← awaitWorker worker
      merged ← merged.replayConsts base child.env (skipExisting := true)
      completed := completed.push (jobs[worker.index]!.1, checked, child)
      pending := pending.filter (fun active => active.index != worker.index)
      active.set pending
      if stop checked then break
  finally
    for worker in ← active.get do worker.cancel
  setEnv merged
  completed.mapM fun (index, checked, child) => do
    mergeWorkerInfo child
    return (index, checked)

def goalDepth (env : Environment) (goal : Expr) : Nat := Id.run do
  if let .const name .. := goal then
    if let some (.defnInfo info) := env.find? name then return info.value.approxDepth.toNat
  return goal.approxDepth.toNat

def repairQueue (nodes : Array Node) : TermElabM (Array Nat) := do
  let options ← getOptions
  let workers := proofWorkerLimit options
  let mode := futureproof.repairOrder.get options
  if !options.getBool `FutureProof.filling false || workers == 1 || mode == "fifo" then
    return (Array.range nodes.size).filter fun index => nodes[index]!.job?.isSome
  let scanWorkers := if mode == "serialScan" then 1 else workers
  let indices := packReady (nodes.map fun node => node.job?.isSome) scanWorkers
  if indices.size < 2 then return indices
  let env ← getEnv
  -- Job bodies are still opaque. Only types and already evaluated data contribute edges.
  let graph := dependencies nodes
  let costs := indices.map fun index => goalDepth env nodes[index]!.type
  let maximum := costs.foldl max 0
  let keys := indices.mapIdx fun slot index =>
    -- Short jobs can start replay while expensive jobs are still elaborating.
    let depth := costs[slot]!
    graph[index]!.wave * (maximum + 1) + (if mode == "longFirst" then maximum - depth else depth)
  let order ← match mode with
    | "radix" | "longFirst" | "serialScan" => pure (radixOrder keys 0 workers scanWorkers)
    | "comparison" => pure (comparisonOrder keys)
    | other => throwError "unknown futureproof.repairOrder: {other}"
  return order.map fun slot => indices[slot]!

def executeJobs (nodes : Array Node) : TermElabM (Array Node) := do
  let jobs := (← repairQueue nodes).filterMap fun index =>
    nodes[index]!.job?.map (index, ·)
  let results ← runJobs jobs
  return results.foldl (fun completed (index, checked) =>
    completed.modify index fun node => { node with value? := some checked.value, isHole := checked.isHole, failure? := checked.failure? }) nodes

end FutureProof
