module

public import FutureProof.Frontend.Diagnostics
public import FutureProof.Frontend.Language
public import Std.Sync.Channel
public meta import FutureProof.Frontend.Diagnostics
public meta import FutureProof.Frontend.Language
public meta import Std.Sync.Channel

@[expose] public meta section

open Lean Elab Term Meta

register_option futureproof.inspectDraft : Bool := { defValue := false, descr := "Inspect an unfinished proof without exporting a declaration" }
register_option futureproof.draftSession : Name := { defValue := .anonymous, descr := "Internal draft inspection session" }
register_option futureproof.parallel : Bool := { defValue := true, descr := "Elaborate typed proof obligations concurrently" }
register_option futureproof.asyncLemmas : Bool := {
  defValue := false
  descr := "Use Lean asynchronous theorem branches for typed proof steps"
}
register_option futureproof.maxWorkers : Nat := { defValue := 6, descr := "Maximum concurrent proof elaboration tasks per proof block" }

namespace FutureProof

structure Checked where
  type : Expr
  value : Expr
  isHole : Bool := false
  failure? : Option Exception := none
  deriving Inhabited

structure Node where
  step : Step
  binding : Expr
  type : Expr
  value? : Option Expr
  job? : Option (TermElabM Checked) := none
  isHole : Bool := false
  failure? : Option Exception := none
  deriving Inhabited

structure ProofTask (result : Type) where
  index : Nat
  cancel : BaseIO Unit
  task : Task (Except Exception (result × Core.State))

initialize draftRoots : EnvExtension (Array Name) ← registerEnvExtension (pure #[])

def draftInspectionEnabled : TermElabM Bool := do
  return futureproof.inspectDraft.get (← getOptions) &&
    (draftRoots.getState (← getEnv)).contains (futureproof.draftSession.get (← getOptions))

def draftHoleFunction? (value : Expr) : Option Expr := do
  guard <| value.isAppOf ``sorryAx && value.getAppNumArgs >= 3
  let tag ← value.getArg! 2 |>.name?
  guard <| tag.eraseMacroScopes == `FutureProof.draftHole
  return value.getBoundedAppFn (value.getAppNumArgs - 3)

partial def onlyDraftHoles (value : Expr) : Bool :=
  if (draftHoleFunction? value).isSome then
    onlyDraftHoles (value.getArg! 0) && (value.getAppArgs.extract 3 value.getAppNumArgs).all onlyDraftHoles
  else if value.isConstOf ``sorryAx then false
  else match value with
    | .app f a => onlyDraftHoles f && onlyDraftHoles a
    | .lam _ t b _ | .forallE _ t b _ => onlyDraftHoles t && onlyDraftHoles b
    | .letE _ t d b _ => onlyDraftHoles t && onlyDraftHoles d && onlyDraftHoles b
    | .mdata _ b | .proj _ _ b => onlyDraftHoles b
    | _ => true

def hasUnresolvedPlaceholders (expression : Expr) : CoreM Bool := do
  return expression.hasExprMVar ||
    (!(← getOptions).getBool `FutureProof.inferUniverses false && expression.hasLevelMVar)

def draftPlaceholder (type : Expr) : TermElabM Expr := do
  let type ← instantiateMVars type
  if ← hasUnresolvedPlaceholders type then throwError "proof hole requires an explicit type"
  let locals := (← getLCtx).getFVars
  let mut closedType := type
  for binding in locals.reverse do
    let decl ← binding.fvarId!.getDecl
    let domain ← instantiateMVars decl.type
    if ← hasUnresolvedPlaceholders domain then throwError "proof hole requires an explicit type"
    closedType := .forallE decl.userName domain (closedType.abstract #[binding]) .default
  let tag ← mkFreshUserName `FutureProof.draftHole
  return mkAppN (mkApp (← mkSorry (mkForall `tag .default (mkConst ``Lean.Name) closedType) true) (toExpr tag)) locals

def recordDraftFailure (step : Step) (expected? : Option Expr) (error? : Option Exception) : TermElabM Checked := do
  let some type := expected? | throwErrorAt step.value "proof hole requires an explicit type"
  return {type, value := ← draftPlaceholder type, isHole := error?.isNone, failure? := error?}

structure DraftScope where
  session : Name
  context : LocalContext
  metacontext : MetavarContext
  nodes : Array Node
  deriving TypeName, Inhabited

partial def draftScopes (tree : InfoTree) : Array DraftScope :=
  match tree with
  | .context _ subtree => draftScopes subtree
  | .node information children =>
      let current := match information with
        | .ofCustomInfo custom => custom.value.get? DraftScope |>.toArray
        | _ => #[]
      children.foldl (fun scopes child => scopes ++ draftScopes child) current
  | .hole _ => #[]

def prefixOffsets (counts : Array Nat) (workers : Nat := 1) : Array Nat :=
  Collections.scanArrayRuntime { workers, minChunkSize := 1 } counts reducers.nat_sum

theorem prefixOffsets_eq (counts : Array Nat) (workers : Nat) :
    prefixOffsets counts workers = (counts.toList.scanl Nat.add 0).toArray := by
  unfold prefixOffsets; rw [Collections.scanArrayRuntime_eq]; rfl

def packReady (ready : Array Bool) (workers : Nat) : Array Nat := Id.run do
  let offsets := prefixOffsets (ready.map Bool.toNat) workers
  let mut packed := Array.replicate offsets.back! 0
  for index in [:ready.size] do
    if ready[index]! then packed := packed.set! offsets[index]! index
  return packed

def scatterDigit (keys order : Array Nat) (shift chunks scanWorkers : Nat) : Array Nat := Id.run do
  let digit := fun position => (keys[order[position]!]! >>> shift) &&& 255
  let start := fun chunk => order.size * chunk / chunks
  let histogram := fun chunk => Id.run do
    let mut counts := Array.replicate 256 0
    for position in [start chunk : start (chunk + 1)] do
      counts := counts.modify (digit position) (· + 1)
    return counts
  let tables := Collections.mapArrayRuntime { workers := chunks, minChunkSize := 1 } histogram (Array.range chunks)
  let counts := (Array.range (256 * chunks)).map fun slot => tables[slot % chunks]![slot / chunks]!
  let mut cursors := prefixOffsets counts scanWorkers
  let mut output := Array.replicate order.size 0
  for chunk in [:chunks] do
    for position in [start chunk : start (chunk + 1)] do
      let slot := digit position * chunks + chunk
      output := output.set! cursors[slot]! order[position]!
      cursors := cursors.modify slot (· + 1)
  return output

def comparisonOrder (keys : Array Nat) : Array Nat :=
  (Array.range keys.size).qsort fun left right =>
    keys[left]! < keys[right]! || (keys[left]! == keys[right]! && left < right)

def radixOrder (keys : Array Nat) (smallCutoff : Nat := 64) (workers scanWorkers : Nat := 1) : Array Nat := Id.run do
  let mut order := Array.range keys.size
  if keys.size < 2 then return order
  let mut ordered := true
  for index in [1:keys.size] do
    if keys[index - 1]! > keys[index]! then
      ordered := false
      break
  if ordered then return order
  if keys.size < smallCutoff then return comparisonOrder keys
  let mut remaining := keys.foldl max 0
  let mut shift := 0
  while remaining > 0 do
    order := scatterDigit keys order shift (max 1 (min workers keys.size)) scanWorkers
    shift := shift + 8
    remaining := remaining >>> 8
  return order

def freshProofName (kind : Name) : TermElabM Name := do
  mkFreshUserName (← mkAuxDeclName kind)

def startWorker (completions : Std.Channel Nat) (index : Nat) (base : Environment)
    (job : TermElabM output) : TermElabM (ProofTask output) := do
  let name ← freshProofName `proofWorker
  let token ← IO.CancelToken.new
  if let some parent := (← readThe Core.Context).cancelTk? then parent.onSet token.set
  let termContext ← readThe Term.Context
  let termState ← getThe Term.State
  let metaContext ← readThe Meta.Context
  let metaState ← getThe Meta.State
  let action : TermElabM output := do
    setEnv base
    setInfoState { enabled := (← getInfoState).enabled }
    modifyThe Core.State fun state => { state with messages := {}, traceState := {}, snapshotTasks := #[] }
    withDeclName name <| withSaveInfoContext job
  let run ← Core.wrapAsync (fun () => do
    let checked ← (action.run termContext termState).run' metaContext metaState
    return (checked.1, ← getThe Core.State)) (some token)
  let task ← BaseIO.asTask do
    let outcome ← (run ()).toBaseIO
    discard <| completions.trySend index
    return outcome
  return { index, cancel := token.set, task }

def mergeWorkerInfo (child : Core.State) : TermElabM Unit := do
  unless child.infoState.trees.isEmpty && child.infoState.assignment.isEmpty && child.infoState.lazyAssignment.isEmpty do
    modifyInfoState fun info => {
      info with
      trees := info.trees ++ child.infoState.trees
      assignment := child.infoState.assignment.foldl (fun entries key tree => entries.insert key tree) info.assignment
      lazyAssignment := child.infoState.lazyAssignment.foldl (fun entries key tree => entries.insert key tree) info.lazyAssignment
    }
  unless child.messages.toArray.isEmpty && child.snapshotTasks.isEmpty do
    modifyThe Core.State fun state =>
      { state with messages := state.messages ++ child.messages, snapshotTasks := state.snapshotTasks ++ child.snapshotTasks }

def proofWorkerLimit (options : Options) : Nat :=
  if futureproof.parallel.get options && !options.getBool `FutureProof.inferUniverses false
  then max 1 (futureproof.maxWorkers.get options) else 1

def runJobs (jobs : Array (Nat × TermElabM output))
    (stop : output → Bool := Function.const output false)
    (publish? : Option (Name → output → TermElabM output) := none) : TermElabM (Array (Nat × output)) := do
  let limit := proofWorkerLimit (← getOptions)
  if jobs.size < 2 || limit == 1 then
    let mut completed := #[]
    for (index, job) in jobs do
      let checked ← job
      completed := completed.push (index, checked)
      if stop checked then break
    return completed
  let base ← getEnv
  let mut merged := base
  let completions ← Std.Channel.new
  let active ← IO.mkRef (#[] : Array (ProofTask output))
  let mut completed : Array (Nat × output × Core.State) := #[]
  let mut pending : Array (ProofTask output) := #[]
  let mut next := 0
  try
    while next < jobs.size || !pending.isEmpty do
      while next < jobs.size && pending.size < limit do
        let job := jobs[next]!.2
        if let some publish := publish? then
          let name ← mkAuxDeclName `proofStep
          let exported := if isPrivateName name && !(← ResolveName.backward.privateInPublic.getM)
            then none else some (if merged.header.isModule then .axiom else .thm)
          let branch ← merged.addConstAsync name .thm (exportedKind? := exported)
          merged := branch.mainEnv
          let action := withDeclName name <| withOptions (Elab.async.set · false) do
            let result ← publish name (← job)
            branch.commitCheckEnv (← getEnv)
            return result
          pending := pending.push (← startWorker completions next branch.asyncEnv action)
        else
          pending := pending.push (← startWorker completions next base job)
        active.set pending
        next := next + 1
      let index ← IO.wait (← completions.recv)
      let some worker := pending.find? (·.index == index) | throwError "proof worker completion was dropped"
      let (checked, child) ← match ← IO.wait worker.task with | .ok output => pure output | .error error => throw error
      if publish?.isNone then
        let added := child.env.constants.map₂.foldlNewEntries
          (Function.const Bool (Function.const Name (Function.const ConstantInfo true))) base.constants.map₂ false
        if added then
          merged ← merged.replayConsts base child.env (skipExisting := true)
      completed := completed.push (jobs[worker.index]!.1, checked, child)
      pending := pending.filter (·.index != worker.index)
      active.set pending
      if stop checked then break
  finally
    for worker in ← active.get do worker.cancel
  setEnv merged
  completed.mapM fun (index, checked, child) => do
    mergeWorkerInfo child
    return (index, checked)

partial def proofPriority (source : Syntax) : Nat := Id.run do
  let token := source.getAtomVal
  if token == "grind" || token == "simp_all" then return 0
  if token == "omega" || token == "arithmetic" || token == "decide" || token == "compute" then return 1
  if token == "simp" || token == "simplify" then return 2
  let mut priority := 3
  for child in source.getArgs do
    priority := min priority (proofPriority child)
    if priority == 0 then break
  return priority

def repairQueue (nodes : Array Node) : TermElabM (Array Nat) := do
  let options ← getOptions
  let workers := proofWorkerLimit options
  if !options.getBool `FutureProof.filling false || workers == 1 then
    return (Array.range nodes.size).filter fun index => nodes[index]!.job?.isSome
  let indices := packReady (nodes.map (·.job?.isSome)) workers
  if indices.size < 2 then return indices
  let keys := indices.map fun index => proofPriority nodes[index]!.step.value.raw
  let order := radixOrder keys 0 workers workers
  return order.map fun slot => indices[slot]!

def publishLemma (name : Name) (checked : Checked) : TermElabM Checked := do
  let closed ← Closure.mkValueTypeClosure checked.type checked.value false
  addDecl <| .thmDecl {
    name, levelParams := closed.levelParams.toList, type := closed.type, value := closed.value
  }
  let value := mkAppN (mkConst name closed.levelArgs.toList) closed.exprArgs
  return { checked with value }

def prepareJobs (nodes : Array Node) : TermElabM (Array (Nat × TermElabM Checked)) := do
  return (← repairQueue nodes).filterMap fun index => nodes[index]!.job?.map (index, ·)

def completeJobs (nodes : Array Node) (jobs : Array (Nat × TermElabM Checked)) : TermElabM (Array Node) := do
  let native := futureproof.asyncLemmas.get (← getOptions) && !(← draftInspectionEnabled)
  let results ← runJobs jobs (publish? := if native then some publishLemma else none)
  return results.foldl (fun completed (index, checked) =>
    completed.modify index fun node => { node with value? := some checked.value, isHole := checked.isHole, failure? := checked.failure? }) nodes

def executeJobs (nodes : Array Node) : TermElabM (Array Node) := do
  completeJobs nodes (← prepareJobs nodes)

end FutureProof

end
