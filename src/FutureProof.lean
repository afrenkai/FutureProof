module

public import FutureProof.Frontend.Modules
public import FutureProof.Backend.Universes
public import FutureProof.Backend.Printing.Bodies
public import FutureProof.Backend.Repair.Staging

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
  | `(command| proof_theorem $name:ident ($params:proofParam,*)
      returns ($goal:term) { $steps:proofStmt* return $value:term; }) => do
      Command.withScope (fun scope => {scope with opts := declarationOptions scope.opts}) <|
        withCommandDiagnostic s!"proof theorem {name.getId}" (← getRef) do
          let type ← liftMacroM <| bindParameters params.getElems goal false
          let type ← `(display_type% $type:term)
          let body ← `(proof { $steps:proofStmt* return $value:term; })
          let implementation ← liftMacroM <| bindParameters params.getElems body true
          let declaration ← `(command| theorem $name:ident : $type:term := $implementation:term)
          Command.elabCommand declaration
          discard <| Command.liftCoreM <| realizeGlobalConstWithInfos name

partial def FutureProof.containsProofBlock (source : Syntax) : Bool :=
  source.getKind == ``proofBlock || source.getKind == ``proofExpression ||
    source.getArgs.any containsProofBlock

syntax dslSyntax("#proof_graph" term) : command
syntax dslSyntax("#proof_graph_json" term) : command

def FutureProof.inspectGraph (body : Term) (json : Bool) : Command.CommandElabM Unit :=
  withCommandDiagnostic "proof graph" body do
    unless containsProofBlock body do
      throwError "#proof_graph expects a proof block"
    Command.runTermElabM fun locals => do
      let option := if json then futureproof.graphJson else futureproof.graph
      withOptions (fun options => option.set options true) do
        let value ← elabTerm body none
        discard <| mkLambdaFVars locals (← ensureComplete body value)

elab_rules : command
  | `(#proof_graph $body:term) => inspectGraph body false
  | `(#proof_graph_json $body:term) => inspectGraph body true

@[command_elab FutureProof.structDeclaration]
def FutureProof.elaborateStruct : Command.CommandElab := fun source => do
  let keyword := mkNode `Lean.Parser.Command.structureTk #[mkAtomFrom source[1][0] "structure"]
  let recordSyntax := Syntax.node source[1].getHeadInfo `Lean.Parser.Command.structure (source[1].getArgs.set! 0 keyword)
  let declaration := Syntax.node source.getHeadInfo `Lean.Parser.Command.declaration #[source[0], recordSyntax]
  Command.withScope (fun scope => {scope with opts := declarationOptions scope.opts}) <|
    withCommandDiagnostic "struct" source do
      Command.elabCommand declaration

syntax dslSyntax("#check_proof_recipe " str) : command

elab_rules : command
  | `(#check_proof_recipe $recipe:str) => Command.liftTermElabM do
      withDiagnostic "repair recipe" recipe none do
        match Parser.runParserCategory (← getEnv) `proofRecipe recipe.getString with
        | .ok parsed =>
            if parsed.isMissing then throwErrorAt recipe "invalid DSL recipe: empty input"
        | .error message => throwErrorAt recipe "invalid DSL recipe: {message}"

syntax dslSyntax("#proof_plan " command) : command
syntax dslSyntax("#proof_plan_json " command) : command
syntax dslSyntax("proof_fill " command " with " "{" proofReplacement* "}") : command

def FutureProof.inspectDeclaration (declaration : Syntax) (json : Bool) : Command.CommandElabM Unit :=
  withCommandDiagnostic "proof draft" declaration do
    let source ← liftMacroM (Planning.parseDeclarationSource declaration)
    let draft ← Planning.inspectDeclarationSource source
    if json then logInfo (toJson draft).compress else logInfo draft.render

elab_rules : command
  | `(#proof_plan $declaration:command) => inspectDeclaration declaration false
  | `(#proof_plan_json $declaration:command) => inspectDeclaration declaration true
  | `(proof_fill $declaration:command with { $replacements:proofReplacement* }) =>
      withCommandDiagnostic "proof filling" declaration do
        let source ← liftMacroM (Planning.parseDeclarationSource declaration)
        let declaration ← Planning.fillDeclarationSource source replacements
        Command.withScope (fun scope => {scope with
            opts := (Elab.async.set scope.opts false).setBool `FutureProof.filling true}) do
          Command.elabCommand declaration

syntax dslSyntax("#check_proof_replacements " str) : command
syntax dslSyntax("#check_proof_axioms " ident) : command
syntax dslSyntax("#proof_task_json " command) : command

partial def FutureProof.checkRepairSyntax (source reportRef : Syntax) : TermElabM Unit := do
  if source.isAtom && #["by", "sorry", "admit", "axiom", "unsafe", "any"].contains source.getAtomVal then
    throwErrorAt reportRef "excluded DSL repair syntax"
  for child in source.getArgs do checkRepairSyntax child reportRef

elab_rules : command
  | `(#check_proof_replacements $text:str) => Command.liftTermElabM do
      withDiagnostic "repair block" text none do
        match Parser.runParserCategory (← getEnv) `proofReplacementBlock ("{" ++ text.getString ++ "}") with
        | .ok parsed =>
            let `(proofReplacementBlock| { $repairs:proofReplacement* }) := parsed
              | throwErrorAt text "invalid DSL repair block"
            if repairs.isEmpty then throwErrorAt text "invalid DSL repair block: empty input"
            checkRepairSyntax parsed text
        | .error message => throwErrorAt text "invalid DSL repair block: {message}"
  | `(#check_proof_axioms $name:ident) =>
      withCommandDiagnostic "kernel verification" name do
        let preferred ← Command.liftTermElabM <| Plan.resolveCallableRule ⟨name.raw⟩
        let names ← Command.liftCoreM <| realizeGlobalConstWithInfos preferred.raw
        unless names.length == 1 do throwErrorAt name "kernel verification requires one declaration"
        auditProof name names[0]!
  | `(#proof_task_json $declaration:command) => do
      let command ← getRef
      Command.withScope (fun scope => {scope with opts := futureproof.diagnosticsJson.set scope.opts true}) <|
        withCommandDiagnostic "repair task" declaration do
          let source ← liftMacroM <| Planning.parseDeclarationSource declaration
          let draft ← Planning.inspectDeclarationSource source
          let audits ← source.members.mapM fun member => do
            let fullName := declarationFullName (← getCurrNamespace) member.name.getId
            let auditName := mkIdent (Name.mkSimple "_root_" ++ fullName)
            let audit ← `(command| #check_proof_axioms $auditName:ident)
            return (← Command.liftCoreM <| PrettyPrinter.ppCommand audit).pretty
          let audit := String.intercalate "\n" audits.toList
          logInfo <| Json.compress <| Json.mkObj [
            ("kind", toJson "futureproof_repair_task"),
            ("schemaVersion", toJson (1 : Nat)),
            ("draft", toJson draft),
            ("commandStart", toJson (command.getPos?.getD 0).byteIdx),
            ("commandEnd", toJson (command.getTailPos?.getD 0).byteIdx),
            ("declarationStart", toJson (declaration.raw.getPos?.getD 0).byteIdx),
            ("declarationEnd", toJson (declaration.raw.getTailPos?.getD 0).byteIdx),
            ("audit", toJson audit)
          ]

