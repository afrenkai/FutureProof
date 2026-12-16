module

public import FutureProof.Backend.Functions
public meta import FutureProof.Backend.Functions

@[expose] public meta section

open Lean Elab Term Meta

def FutureProof.typeAliasKeyword : Lean.Parser.Parser :=
  Lean.Parser.nonReservedSymbol "type " (includeIdent := true)

syntax:max (name := aliasTypeValue) "alias_type% " term : term
syntax (name := typeAliasDeclaration) dslSyntax(FutureProof.typeAliasKeyword ident
  ("(" withoutForbidden(sepBy(proofParam, ",")) ")")? " = " term ";") : command

@[term_elab aliasTypeValue]
def FutureProof.elaborateAliasType : TermElab := fun source expected => do
  ensureHasType expected (← elabType source[1])

@[command_elab typeAliasDeclaration]
def FutureProof.elaborateTypeAlias : Command.CommandElab := fun source =>
  Command.withScope (fun scope => {scope with opts := FutureProof.declarationOptions scope.opts}) <|
    FutureProof.withCommandDiagnostic "type alias" source do
      let `(command| type $name:ident $[($parameters:proofParam,*)]? = $value:term;) := source | throwUnsupportedSyntax
      let binders ← liftMacroM <| FutureProof.parameterBinders (parameters.map (·.getElems) |>.getD #[])
      Command.elabCommand (← `(command| abbrev $name:ident $binders:bracketedBinder* := alias_type% $value:term))

declare_syntax_cat dataCase
syntax dslSyntax("case " ident ("(" withoutForbidden(sepBy(proofParam, ",")) ")")? (" -> " term)? ";") : dataCase
syntax (name := enumDeclaration) dslSyntax("enum " ident ("(" withoutForbidden(sepBy(proofParam, ",")) ")")?
  (" -> " FutureProof.returnType)? "{" dataCase* "}" ("deriving" ident,+)?) : command

def FutureProof.recordFieldType : Lean.Parser.Parser :=
  Lean.Parser.withForbidden "=" (Lean.Parser.categoryParser `term 0)

declare_syntax_cat recordField
syntax dslSyntax(ident ":" FutureProof.recordFieldType ("=" term)? ";") : recordField
syntax (name := recordDeclaration) dslSyntax((docComment)? "struct " ident ("(" withoutForbidden(sepBy(proofParam, ",")) ")")?
  (" -> " FutureProof.returnType)? ("extends" "(" term,+ ")")? "{" recordField* "}" ("deriving" ident,+)?) : command

def FutureProof.namedArgumentValue : Lean.Parser.Parser :=
  Lean.Parser.withForbidden "=" (Lean.Parser.categoryParser `term 0)

declare_syntax_cat namedArgument
syntax dslSyntax(ident " = " FutureProof.namedArgumentValue) : namedArgument

partial def FutureProof.rootPeerReferences (source : Syntax) (peers : Array Name) : Syntax :=
  if #[``Parser.Term.quotedName, ``Parser.Term.doubleQuotedName, ``Parser.Term.dynamicQuot,
      `Lean.Parser.Term.quot, `Lean.Parser.Tactic.quot, `Lean.Parser.Tactic.quotSeq].contains source.getKind then source
  else if source.isIdent then
    let view := extractMacroScopes source.getId
    if (`_root_).isPrefixOf view.name then
      let name := view.name.replacePrefix `_root_ Name.anonymous
      if peers.contains name then mkIdentFrom source {view with name}.review else source
    else source
  else match source with
    | .node info kind children => .node info kind (children.map (rootPeerReferences · peers))
    | other => other

def FutureProof.lowerEnumDeclaration (source : Syntax) (peers : Array Name := #[]) : MacroM (TSyntax `command) := withRef source do
  let `(command| enum $name:ident $[($parameters:proofParam,*)]? $[ -> $output:term]?
      { $cases:dataCase* } $[deriving $derivations:ident,*]?) := source
    | Macro.throwErrorAt source "invalid enum declaration"
  let parameters := (parameters.map (·.getElems) |>.getD #[]).map fun p => (⟨rootPeerReferences p.raw peers⟩ : TSyntax `proofParam)
  let output := output.map fun o => (⟨rootPeerReferences o.raw peers⟩ : Term)
  let binders ← parameterBinders parameters
  let constructors ← cases.mapM fun alternative => do
    let `(dataCase| case $constructor:ident $[($fields:proofParam,*)]? $[ -> $result:term]?;) := alternative
      | Macro.throwErrorAt alternative "invalid enum case"
    let fields := (fields.map (·.getElems) |>.getD #[]).map fun f => (⟨rootPeerReferences f.raw peers⟩ : TSyntax `proofParam)
    let result := result.map fun r => (⟨rootPeerReferences r.raw peers⟩ : Term)
    `(Parser.Command.ctor| | $constructor:ident $(← parameterBinders fields):bracketedBinder* $[: $result:term]?)
  if let some classes := derivations then
    let nativeClasses ← classes.getElems.mapM fun r => `(Parser.Command.derivingClass| $r:ident)
    `(command| inductive $name:ident $binders:bracketedBinder* $[: $output:term]? where $constructors:ctor* deriving $nativeClasses:derivingClass,*)
  else `(command| inductive $name:ident $binders:bracketedBinder* $[: $output:term]? where $constructors:ctor*)

@[command_elab enumDeclaration]
def FutureProof.elaborateEnum : Command.CommandElab := fun source =>
  Command.withScope (fun scope => {scope with opts := FutureProof.declarationOptions scope.opts}) <|
    FutureProof.withCommandDiagnostic s!"enum {source[1].getId.eraseMacroScopes}" source do
      let name := FutureProof.declarationFullName (← getCurrNamespace) source[1].getId |>.eraseMacroScopes
      Command.elabCommand (← liftMacroM (FutureProof.lowerEnumDeclaration source #[name]))

@[command_elab mutualFunctions]
def FutureProof.elaborateMutualEnums : Command.CommandElab := fun source => do
  let `(command| mutual { $members:command* }) := source | throwUnsupportedSyntax
  unless members.any (·.raw.isOfKind ``enumDeclaration) do throwUnsupportedSyntax
  Command.withScope (fun scope => {scope with opts := Elab.async.set (FutureProof.declarationOptions scope.opts) false}) <|
    FutureProof.withCommandDiagnostic "mutual data" source do
      let currentNamespace ← getCurrNamespace
      let mut names : Array Name := #[]
      for member in members do
        unless member.raw.isOfKind ``enumDeclaration do throwErrorAt member "mutual data group accepts only enum declarations"
        let name := FutureProof.declarationFullName currentNamespace member.raw[1].getId |>.eraseMacroScopes
        if names.contains name then throwErrorAt member "duplicate mutual data declaration: {name}"
        names := names.push name
      let declarations ← members.mapM fun member => liftMacroM (FutureProof.lowerEnumDeclaration member names)
      Command.elabCommand (← `(command| mutual $declarations:command* end))

def FutureProof.elaborateRecord (name : Ident) (parameters : Array (TSyntax `proofParam))
    (output : Option Term) (parents : Array Term) (fields : Array (TSyntax `recordField))
    (derivations : Array Ident) (asInterface : Bool)
    (documentation : Option (TSyntax ``Parser.Command.docComment) := none) : Command.CommandElabM Unit := do
  Command.withScope (fun scope => {scope with opts := FutureProof.declarationOptions scope.opts}) <|
    FutureProof.withCommandDiagnostic (if asInterface then s!"interface {name.getId.eraseMacroScopes}" else "struct") (← getRef) do
      let binders ← liftMacroM <| FutureProof.parameterBinders parameters
      let fields ← fields.mapM fun field => do
        let `(recordField| $fieldName:ident : $type:term $[= $value:term]?;) := field | throwErrorAt field "invalid record field"
        let value ← value.mapM FutureProof.functionArgumentSource
        `(Parser.Command.structSimpleBinder| $fieldName:ident : $type:term $[:= $value:term]?)
      let ext ← if parents.isEmpty then pure none
        else some <$> parents.mapM fun parent => `(Parser.Command.structParent| $parent:term)
      let declaration ← if asInterface then
        `(command| $[$documentation:docComment]? class $name:ident $binders:bracketedBinder* $[: $output:term]? $[extends $ext,*]? where
          $fields:structSimpleBinder*)
      else
        `(command| $[$documentation:docComment]? structure $name:ident $binders:bracketedBinder* $[: $output:term]? $[extends $ext,*]? where
          $fields:structSimpleBinder*)
      Command.elabCommand declaration
      for requested in derivations do
        Command.elabCommand (← `(command| deriving instance $requested:ident for $name:ident))

elab_rules : command
  | `(command| $[$documentation:docComment]? struct $name:ident $[($parameters:proofParam,*)]? $[ -> $output:term]? $[extends ($parents:term,*)]?
      { $fields:recordField* } $[deriving $derivations:ident,*]?) =>
    FutureProof.elaborateRecord name (parameters.map (·.getElems) |>.getD #[]) output
      (parents.map (·.getElems) |>.getD #[]) fields (derivations.map (·.getElems) |>.getD #[]) false documentation

declare_syntax_cat callArgument
syntax namedArgument : callArgument
syntax FutureProof.positionalValue : callArgument
syntax:max (name := mixedProofCall) (priority := low) term:max
  dslSyntax(noWs "(" withoutForbidden(callArgument,+) ")") : term

def FutureProof.parseCallArgument (source : TSyntax `callArgument) : TermElabM FutureProof.CallArgument := do
  match source with
  | `(callArgument| $argument:namedArgument) =>
      let `(namedArgument| $name:ident = $value:term) := argument | throwErrorAt argument "invalid named argument"
      return { value, name := some name }
  | `(callArgument| $value:term) => return { value }
  | other => throwErrorAt other "invalid call argument"

@[term_elab mixedProofCall]
def FutureProof.elaborateMixedCall : TermElab := fun source expectedType =>
  withDiagnostic "call" source expectedType do
    let `($function:term($arguments:callArgument,*)) := source | throwErrorAt source "invalid mixed call"
    elaborateCall source function (← arguments.getElems.mapM parseCallArgument) expectedType

syntax (name := interfaceDeclaration) dslSyntax((docComment)? "interface " ident ("(" withoutForbidden(sepBy(proofParam, ",")) ")")?
  (" -> " FutureProof.returnType)? ("extends" "(" term,+ ")")? "{" recordField* "}" ("deriving" ident,+)?) : command
syntax (name := implementationDeclaration) dslSyntax(("local ")? "impl " ident ("(" withoutForbidden(sepBy(proofParam, ",")) ")")?
  " -> " FutureProof.returnType " {" ppLine (proofStmt ppLine)* ppGroup("return " term ";") ppDedent(ppLine) "}") : command
syntax:max (name := FutureProof.implementationBody) "implementation_body% " term : term

@[term_elab FutureProof.implementationBody]
def FutureProof.elaborateImplementationBody : TermElab := fun source expected => do
  let expected ← expected.mapM instantiateMVars
  let elaborate := elabTermEnsuringType source[1] expected (implicitLambda := false)
  if expected.any Expr.hasLevelMVar then FutureProof.withUniverseInference elaborate else elaborate

elab_rules : command
  | `(command| $[$documentation:docComment]? interface $name:ident $[($parameters:proofParam,*)]? $[ -> $output:term]? $[extends ($parents:term,*)]?
      { $fields:recordField* } $[deriving $derivations:ident,*]?) =>
    FutureProof.elaborateRecord name (parameters.map (·.getElems) |>.getD #[]) output
      (parents.map (·.getElems) |>.getD #[]) fields (derivations.map (·.getElems) |>.getD #[]) true documentation
  | `(command| $[local%$locality?]? impl $name:ident $[($parameters:proofParam,*)]? -> $output:term
      { $steps:proofStmt* return $value:term; }) => do
    Command.withScope (fun scope => {scope with opts := Elab.async.set (FutureProof.declarationOptions scope.opts) false}) <|
      FutureProof.withCommandDiagnostic s!"implementation {name.getId.eraseMacroScopes}" (← getRef) do
        let params := parameters.map (·.getElems) |>.getD #[]
        let type ← liftMacroM <| FutureProof.bindParameters params output false
        let body ← liftMacroM <| FutureProof.bindParameters params (← `(proof { $steps:proofStmt* return $value:term; })) true
        let body ← `(no_implicit_lambda% (implementation_body% $body:term))
        let declaration ← if locality?.isSome then `(command| local instance $name:ident : $type:term := $body:term)
          else `(command| instance $name:ident : $type:term := $body:term)
        Command.elabCommand declaration

syntax:lead (name := interfaceScope) dslSyntax("using" "(" withoutForbidden(term,+) ")" ppSpace term) : term

partial def FutureProof.elaborateInterfaceChoices (implementations : List Term) (body : Term)
    (expected : Option Expr) : TermElabM Expr := do
  match implementations with
  | [] => elabTermEnsuringType body expected
  | implementation :: remaining =>
    let value ← ensureComplete implementation (← elabTermEnsuringType implementation none)
    let type ← inferType value
    unless (← isClass? type).isSome do throwErrorAt implementation "interface scope requires an interface implementation"
    let name ← mkFreshUserName `selectedInterface
    let type := mkMData (KVMap.empty.setBool `FutureProof.interfaceScope true) type
    withLetDecl name type value fun binding => do
      withLocalInstances [← binding.fvarId!.getDecl] do
        let result ← ensureComplete body (← elaborateInterfaceChoices remaining body expected)
        return .letE name (← instantiateMVars type) (← instantiateMVars value) (result.abstract #[binding]) false

@[term_elab interfaceScope]
def FutureProof.elaborateInterfaceScope : TermElab := fun source expected =>
  withDiagnostic "interface scope" source expected do
    let `(using($implementations:term,*) $body:term) := source | throwUnsupportedSyntax
    elaborateInterfaceChoices implementations.getElems.toList body expected

end
