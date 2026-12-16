module

public import FutureProof.Backend.Calls
public import FutureProof.Backend.Printing
public import FutureProof.Backend.Repair
public import FutureProof.Frontend.Language
public meta import FutureProof.Backend.Calls
public meta import FutureProof.Backend.Printing
public meta import FutureProof.Backend.Repair
public meta import FutureProof.Frontend.Language

@[expose] public meta section

open Lean Elab Term Meta FutureProof

syntax (name := FutureProof.proofBody) "proof_body%" " {" ppLine (proofStmt ppLine)*
  ppGroup("return " term ";") ppDedent(ppLine) "}" : term

macro_rules
  | `(proof { $steps:proofStmt* return $result:term; }) =>
      `(no_implicit_lambda% (proof_body% { $steps:proofStmt* return $result:term; }))
  | `(proof { $steps:proofStmt* $result:term }) =>
      `(no_implicit_lambda% (proof_body% { $steps:proofStmt* return $result:term; }))

elab_rules : term <= expectedType?
  | `(proof_body% { $steps:proofStmt* return $result:term; }) => do
      if ← draftInspectionEnabled then
        Planning.elaborateDraftBlock steps result expectedType?
      else elaborateProof steps result expectedType?

@[term_elab proofHole]
def FutureProof.elaborateHole : TermElab := fun source expected? => do
  if ← draftInspectionEnabled then
    let expected? ← expected?.mapM instantiateMVars
    if expected?.isNone || expected?.any Expr.hasMVar then tryPostpone
    for declaration in (← getLCtx) do
      if (← instantiateMVars declaration.type).hasMVar then tryPostpone
    withDiagnostic "hole" source expected? do
      Planning.elaborateDraftBlock #[] ⟨source⟩ expected?
  else
    withDiagnostic "hole" source expected? do
      throwErrorAt source "unfilled proof hole"

elab_rules : command
  | `(command| theorem $name:ident $[($params:proofParam,*)]?
      -> $goal:term { $steps:proofStmt* return $value:term; }) => do
      Command.withScope (fun scope => {scope with opts := declarationOptions scope.opts}) <|
        withCommandDiagnostic s!"theorem {name.getId}" (← getRef) do
          let params := params.map (·.getElems) |>.getD #[]
          let type ← liftMacroM <| bindParameters params goal false
          let type ← `(display_type% $type:term)
          let body ← `(proof { $steps:proofStmt* return $value:term; })
          let implementation ← liftMacroM <| bindParameters params body true
          Command.elabCommand (← `(command| theorem $name:ident : $type:term := $implementation:term))
          discard <| Command.liftCoreM <| realizeGlobalConstWithInfos name

syntax dslSyntax("plan " command) : command
syntax dslSyntax("fill " command " with " "{" proofReplacement* "}") : command
syntax dslSyntax("check " ident) : command
syntax dslSyntax("reject " term) : command

elab_rules : command
  | `(plan $declaration:command) =>
      withCommandDiagnostic "proof draft" declaration do
        let source ← liftMacroM (Planning.parseDeclarationSource declaration)
        let draft ← Planning.inspectDeclarationSource source
        logInfo draft.render
  | `(fill $declaration:command with { $replacements:proofReplacement* }) =>
      withCommandDiagnostic "proof filling" declaration do
        let source ← liftMacroM (Planning.parseDeclarationSource declaration)
        let declaration ← Planning.fillDeclarationSource source replacements
        Command.withScope (fun scope => {scope with
            opts := (Elab.async.set scope.opts false).setBool `FutureProof.filling true}) do
          Command.elabCommand declaration
  | `(check $name:ident) =>
      withCommandDiagnostic "kernel verification" name do
        let preferred ← Command.liftTermElabM <| Plan.resolveCallableRule ⟨name.raw⟩
        let names ← Command.liftCoreM <| realizeGlobalConstWithInfos preferred.raw
        unless names.length == 1 do throwErrorAt name "kernel verification requires one declaration"
        auditProof name names[0]!
  | `(reject $candidate:term) => do
      let saved ← get
      let failed ← Command.liftTermElabM do
        let state ← Term.saveState
        try
          let expr ← Term.withoutErrToSorry <| Term.elabTerm candidate none
          discard <| ensureComplete candidate expr
          return false
        catch _ =>
          state.restore (restoreInfo := true)
          return true
      set saved
      if !failed then throwErrorAt candidate "rejected candidate unexpectedly succeeded"

end
