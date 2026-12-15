module

public import FutureProof.Backend.Proof.Model
public meta import FutureProof.Backend.Proof.Model
public import Std.Sync.Channel
public meta import Std.Sync.Channel

@[expose] public meta section

open Lean Elab Term Meta

namespace FutureProof

def freshProofName (kind : Name) : TermElabM Name := do
  mkFreshUserName (← mkAuxDeclName kind)

def startWorker (completions : Std.Channel Nat) (index : Nat) (base : Environment)
    (job : TermElabM result) : TermElabM (ProofTask result) := do
  let name ← freshProofName `proofWorker
  let token ← IO.CancelToken.new
  if let some parent := (← readThe Core.Context).cancelTk? then
    parent.onSet token.set
  let termContext ← readThe Term.Context
  let termState ← getThe Term.State
  let metaContext ← readThe Meta.Context
  let metaState ← getThe Meta.State
  let action : TermElabM result := do
    setEnv base
    setInfoState { enabled := (← getInfoState).enabled }
    modifyThe Core.State fun state => { state with messages := {}, traceState := {}, snapshotTasks := #[] }
    withDeclName name <| withSaveInfoContext job
  let run ← Core.wrapAsync (fun () => do
    let checked ← (action.run termContext termState).run' metaContext metaState
    return (checked.1, ← getThe Core.State)) (some token)
  let task ← BaseIO.asTask do
    let outcome ← (run ()).toBaseIO
    -- Publish before returning to the task manager's completion path.
    discard <| completions.trySend index
    return outcome
  return { index, cancel := token.set, task }

def awaitWorker (worker : ProofTask result) : TermElabM (result × Core.State) := do
  match ← IO.wait worker.task with
  | .ok output => pure output
  | .error error => throw error

def mergeWorkerInfo (child : Core.State) : TermElabM Unit := do
  modifyInfoState fun info => {
    info with
    trees := info.trees ++ child.infoState.trees
    assignment := child.infoState.assignment.foldl (fun entries key tree => entries.insert key tree) info.assignment
    lazyAssignment := child.infoState.lazyAssignment.foldl (fun entries key tree => entries.insert key tree) info.lazyAssignment
  }
  modifyThe Core.State fun state => {
    state with
    messages := state.messages ++ child.messages
    snapshotTasks := state.snapshotTasks ++ child.snapshotTasks
  }

end FutureProof
