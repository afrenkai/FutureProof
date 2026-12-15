module

public import FutureProof.Backend.Repair.Groups

@[expose] public meta section

open Lean Elab Term Meta

def FutureProof.auditProof [Monad m] [MonadEnv m] [MonadError m] (ref : Syntax) (name : Name) : m Unit := do
  let allowed := #[`propext, `Quot.sound, `Classical.choice]
  let axioms ← Lean.collectAxioms name
  unless axioms.all allowed.contains do throwErrorAt ref "unexpected proof axiom: {axioms}"

namespace FutureProof.Planning

structure StageInput where
  id : Ident
  binder : Ident
  context : Array (TSyntax `proofParam)
  type : Term
  deriving Inhabited

structure Stage where
  draft : Source
  inputs : Array StageInput
  accepted : NameMap Term := {}

initialize stages : EnvExtension (NameMap Stage) ← registerEnvExtension (pure {})

syntax dslSyntax("proof_stage " command) : command
syntax dslSyntax("proof_try " ident " with " "{" proofReplacement* "}") : command
syntax dslSyntax("proof_finish " ident " with " "{" proofReplacement* "}") : command
syntax "proof_stage " ident (" (" ident " : " term ")")+ " : " term " := " term : command
syntax "proof_finish " ident " := " term : command

macro_rules
  | `(command| proof_stage $name:ident $[($input:ident : $domain:term)]* : $goal:term := $body:term) =>
    `(command| proof_stage proof_theorem $name:ident () : $goal := proof {
      $[$input:ident : $domain:term;]* return $body; })

-- A hole becomes a function of the earlier facts, applied at its original
-- position. Later facts cannot enter its scope, even through tactic search.
def prepareStage (draft : Source) (targets : Array Nat) : MacroM (Syntax × Stage) := do
  let mut params := draft.parameters
  let mut args := (← parseParameters params).map fun parameter => parameter.name
  let mut context := #[]
  let mut locals := #[]
  let mut inputs := #[]
  let mut stable := draft.steps
  for index in [:targets.back! + 1] do
    let statement := draft.steps[index]!
    let step ← parseStep statement
    let id := step.id
    let some type := step.type?
      | Macro.throwErrorAt statement "give facts before staged inputs explicit types"
    if targets.contains index then
      if step.assertion then Macro.throwErrorAt statement "give staged inputs names"
      let binder := mkIdentFrom id ((← mkFreshIdent id).getId.appendAfter s!"Input{index}")
      let domain ← bindParameters context type false
      inputs := inputs.push ({id, binder, context, type := domain} : StageInput)
      params := params.push (← `(proofParam| $binder:ident : ($domain:term)))
      args := args.push binder
      let application ← `(@$binder:ident $locals:ident*)
      stable := stable.set! index (← replaceStep statement step application)
    context := context.push (← `(proofParam| $id:ident : ($type:term)))
    locals := locals.push id
  let template ← mkFreshIdent draft.name
  let binders ← parameterBinders params
  let goal := draft.goal
  let result := draft.result
  let prepared ← `(command| private theorem $template:ident $binders:bracketedBinder* : $goal:term :=
    proof { $stable:proofStmt* return $result:term; })
  let application ← `(@$template:ident $args:ident*)
  return (prepared, {inputs, draft := {draft with steps := #[], result := application}})

def stageTargets (draft : Source) : Command.CommandElabM (Array Nat) := do
  let steps ← liftMacroM <| draft.steps.mapM parseStep
  let holes := (Array.range steps.size).filter fun index => isProofHole steps[index]!.value
  if !holes.isEmpty then return holes
  let plan ← inspectSource draft
  let failed := plan.nodes.filterMap fun node =>
    if node.path.size == 1 && node.path[0]! < steps.size && node.status == .failed then
      some node.path[0]!
    else none
  if failed.isEmpty then throwErrorAt draft.name "no open or failed typed facts to stage"
  return failed.qsort (· < ·)

def stageKey (name : Ident) : Command.CommandElabM Name := do
  return declarationFullName (← getCurrNamespace) name.getId

def lookupStage (name : Ident) : Command.CommandElabM Stage := do
  let some stage := (stages.getState (← getEnv)).find? (← stageKey name)
    | throwErrorAt name "unknown staged theorem"
  return stage

def readCandidates (stage : Stage) (sources : Array (TSyntax `proofReplacement)) :
    MacroM (NameMap Term) := do
  let mut result := stage.accepted
  for source in sources do
    let replacement ← parseReplacement source
    let .name name := replacement.target
      | Macro.throwErrorAt source "expected a named staged input"
    let some input := stage.inputs.find? (fun input => input.id.getId.eraseMacroScopes == name)
      | Macro.throwErrorAt source s!"unknown staged input: {name}"
    if result.contains name then Macro.throwErrorAt source s!"duplicate or already checked input: {name}"
    result := result.insert name (← bindParameters input.context replacement.value true)
  return result

def checkCandidate (params : Array (TSyntax `proofParam)) (input : StageInput) (body : Term) :
    TermElabM Term := withoutErrToSorry do
  let before := (← getThe Core.State).snapshotTasks.size
  let goal ← ensureComplete input.id (← elabType (← liftMacroM <| bindParameters params input.type false))
  unless ← isProp goal do throwErrorAt input.id "only proofs can be retained"
  let source ← liftMacroM <| bindParameters params body true
  let value ← ensureComplete body (← elabTermEnsuringType source (some goal))
  let certificate ← Plan.sealProof goal value
  Plan.validateSnapshots before
  unless certificate.isConst do throwErrorAt body "staged candidates must close over explicit parameters"
  auditProof body certificate.constName!
  let lemmaId := mkCIdentFrom input.id certificate.constName!
  let args := (← liftMacroM <| parseParameters params).map fun parameter => parameter.name
  `(@$lemmaId:ident $args:ident*)

def stageOptions (scope : Command.Scope) : Command.Scope :=
  {scope with opts := (Elab.async.set (declarationOptions scope.opts) false).setBool `FutureProof.filling true}

elab_rules : command
  | `(command| proof_finish $name:ident := $body:term) => do
    let stage ← lookupStage name
    let pending := stage.inputs.filter fun input => !stage.accepted.contains input.id.getId.eraseMacroScopes
    let #[input] := pending | throwErrorAt name "short proof_finish requires exactly one open input"
    let id := input.id
    Command.elabCommand (← `(command| proof_finish $name:ident with { $id:ident from $body; }))
  | `(proof_stage $declaration:command) => do
    let draft ← liftMacroM <| parseSource declaration
    unless draft.kind == .theorem do throwErrorAt declaration "expected a proof theorem"
    let key ← stageKey draft.name
    if (stages.getState (← getEnv)).contains key then throwErrorAt draft.name "duplicate staged theorem"
    let targets ← stageTargets draft
    let (prepared, stage) ← liftMacroM <| prepareStage draft targets
    Command.withScope stageOptions <| Command.elabCommand prepared
    if (← get).messages.hasErrors then return
    modifyEnv fun env => stages.modifyState env (·.insert key stage)
  | `(proof_try $name:ident with { $replacements:proofReplacement* }) => do
    let stage ← lookupStage name
    let candidates ← liftMacroM <| readCandidates stage replacements
    let pending := stage.inputs.filter fun input =>
      let key := input.id.getId.eraseMacroScopes
      candidates.contains key && !stage.accepted.contains key
    let results ← Command.withScope stageOptions <| Command.liftTermElabM do
      Plan.solveJobs pending fun input => Plan.attempt do
        let some body := candidates.find? input.id.getId.eraseMacroScopes
          | throwError "missing candidate"
        checkCandidate stage.draft.parameters input body
    let mut accepted := stage.accepted
    for (index, result) in results do
      let id := pending[index]!.id.getId.eraseMacroScopes
      match result with
      | .ok term => accepted := accepted.insert id term
      | .error error => logInfoAt name m!"retry {id}: {error.toMessageData}"
    let key ← stageKey name
    modifyEnv fun env => stages.modifyState env (·.insert key {stage with accepted})
  | `(proof_finish $name:ident with { $replacements:proofReplacement* }) => do
    let stage ← lookupStage name
    let candidates ← liftMacroM <| readCandidates stage replacements
    let steps ← stage.inputs.mapM fun input => do
      let id := input.id.getId.eraseMacroScopes
      let some body := candidates.find? id | throwErrorAt name "missing staged input: {id}"
      let binder := input.binder
      let type := input.type
      `(proofStmt| $binder:ident : $type:term := $body:term;)
    let draft := {stage.draft with steps}
    Command.withScope stageOptions <| Command.elabCommand (← liftMacroM draft.toDeclaration)

end FutureProof.Planning
