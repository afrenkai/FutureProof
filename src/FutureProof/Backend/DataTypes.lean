module

public import FutureProof.Backend.Functions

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
      let `(command| type $name:ident $[($parameters:proofParam,*)]? = $value:term;) := source
        | throwUnsupportedSyntax
      let binders ← liftMacroM <| FutureProof.parameterBinders (parameters.map (·.getElems) |>.getD #[])
      let declaration ← `(command| abbrev $name:ident $binders:bracketedBinder* := alias_type% $value:term)
      Command.elabCommand declaration

declare_syntax_cat dataCase
syntax dslSyntax("case " ident ("(" withoutForbidden(sepBy(proofParam, ",")) ")")? ("returns" "(" term ")")? ";") : dataCase
syntax (name := enumDeclaration) dslSyntax("enum " ident ("(" withoutForbidden(sepBy(proofParam, ",")) ")")?
  ("returns" "(" term ")")? "{" dataCase* "}" ("deriving" ident,+)?) : command

def FutureProof.recordFieldType : Lean.Parser.Parser :=
  Lean.Parser.withForbidden "=" (Lean.Parser.categoryParser `term 0)

declare_syntax_cat recordField
syntax dslSyntax(ident ":" FutureProof.recordFieldType ("=" term)? ";") : recordField
syntax (name := recordDeclaration) dslSyntax((docComment)? "struct " ident ("(" withoutForbidden(sepBy(proofParam, ",")) ")")?
  ("returns" "(" withoutForbidden(term) ")")?
  ("extends" "(" term,+ ")")? "{" recordField* "}" ("deriving" ident,+)?) : command

def FutureProof.namedArgumentValue : Lean.Parser.Parser :=
  Lean.Parser.withForbidden "=" (Lean.Parser.categoryParser `term 0)

declare_syntax_cat namedArgument
syntax dslSyntax(ident " = " FutureProof.namedArgumentValue) : namedArgument
syntax:max (name := namedProofCall) (priority := high) term:max dslSyntax(noWs "(" withoutForbidden(namedArgument,+) ")") : term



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
    | .node information kind children =>
        .node information kind (children.map (fun child => rootPeerReferences child peers))
    | other => other

def FutureProof.lowerEnumDeclaration (source : Syntax) (peers : Array Name := #[]) : MacroM (TSyntax `command) := withRef source do
  let `(command| enum $name:ident $[($parameters:proofParam,*)]? $[returns ($output:term)]?
      { $cases:dataCase* } $[deriving $derivations:ident,*]?) := source
    | Macro.throwErrorAt source "invalid enum declaration"
  let parameters := (parameters.map (·.getElems) |>.getD #[]).map fun parameter =>
    (⟨FutureProof.rootPeerReferences parameter.raw peers⟩ : TSyntax `proofParam)
  let output := output.map (fun output => (⟨FutureProof.rootPeerReferences output.raw peers⟩ : Term))
  let binders ← FutureProof.parameterBinders parameters
  let constructors ← cases.mapM fun alternative => do
    let `(dataCase| case $constructor:ident $[($fields:proofParam,*)]? $[returns ($result:term)]?;) := alternative
      | Macro.throwErrorAt alternative "invalid enum case"
    let fields := (fields.map (·.getElems) |>.getD #[]).map fun field =>
      (⟨FutureProof.rootPeerReferences field.raw peers⟩ : TSyntax `proofParam)
    let result := result.map (fun result => (⟨FutureProof.rootPeerReferences result.raw peers⟩ : Term))
    let fields ← FutureProof.parameterBinders fields
    `(Parser.Command.ctor| | $constructor:ident $fields:bracketedBinder* $[: $result:term]?)
  if let some classes := derivations then
    let nativeClasses ← classes.getElems.mapM fun requested => `(Parser.Command.derivingClass| $requested:ident)
    `(command| inductive $name:ident $binders:bracketedBinder* $[: $output:term]? where
      $constructors:ctor*
      deriving $nativeClasses:derivingClass,*)
  else
    `(command| inductive $name:ident $binders:bracketedBinder* $[: $output:term]? where
      $constructors:ctor*)

@[command_elab enumDeclaration]
def FutureProof.elaborateEnum : Command.CommandElab := fun source =>
  Command.withScope (fun scope => {scope with opts := FutureProof.declarationOptions scope.opts}) <|
    FutureProof.withCommandDiagnostic s!"enum {source[1].getId.eraseMacroScopes}" source do
      let name := FutureProof.declarationFullName (← getCurrNamespace) source[1].getId |>.eraseMacroScopes
      Command.elabCommand (← liftMacroM (FutureProof.lowerEnumDeclaration source #[name]))

@[command_elab mutualFunctions]
def FutureProof.elaborateMutualEnums : Command.CommandElab := fun source => do
  let `(command| mutual { $members:command* }) := source | throwUnsupportedSyntax
  unless members.any (fun member => member.raw.isOfKind ``enumDeclaration) do throwUnsupportedSyntax
  Command.withScope (fun scope => {scope with opts := Elab.async.set (FutureProof.declarationOptions scope.opts) false}) <|
    FutureProof.withCommandDiagnostic "mutual data" source do
      let currentNamespace ← getCurrNamespace
      let mut names : Array Name := #[]
      for member in members do
        unless member.raw.isOfKind ``enumDeclaration do
          throwErrorAt member "mutual data group accepts only enum declarations"
        let name := FutureProof.declarationFullName currentNamespace member.raw[1].getId |>.eraseMacroScopes
        if names.contains name then throwErrorAt member "duplicate mutual data declaration: {name}"
        names := names.push name
      let declarations ← members.mapM fun member => liftMacroM (FutureProof.lowerEnumDeclaration member names)
      let native ← `(command| mutual $declarations:command* end)
      Command.elabCommand native

def FutureProof.elaborateRecord (name : Ident) (parameters : Array (TSyntax `proofParam))
    (output : Option Term) (parents : Array Term) (fields : Array (TSyntax `recordField))
    (derivations : Array Ident) (asInterface : Bool)
    (documentation : Option (TSyntax ``Parser.Command.docComment) := none) : Command.CommandElabM Unit := do
  Command.withScope (fun scope => {scope with opts := FutureProof.declarationOptions scope.opts}) <|
    FutureProof.withCommandDiagnostic (if asInterface then s!"interface {name.getId.eraseMacroScopes}" else "struct") (← getRef) do
      let binders ← liftMacroM <| FutureProof.parameterBinders parameters
      let fields ← fields.mapM fun field => do
        let `(recordField| $fieldName:ident : $type:term $[= $value:term]?;) := field
          | throwErrorAt field "invalid record field"
        let value ← value.mapM FutureProof.functionArgumentSource
        `(Parser.Command.structSimpleBinder| $fieldName:ident : $type:term $[:= $value:term]?)
      let declaration ← if asInterface then
        `(command| $[$documentation:docComment]? class $name:ident $binders:bracketedBinder* $[: $output:term]? where)
      else `(command| $[$documentation:docComment]? structure $name:ident $binders:bracketedBinder* $[: $output:term]? where)
      let native := declaration.raw[1]
      let fieldBlock := mkNode ``Parser.Command.structFields #[mkNullNode (fields.map (·.raw))]
      let native := native.setArg 4 (native[4].setArg 2 fieldBlock)
      let native ← if parents.isEmpty then pure native else do
        let parents ← parents.mapM fun parent => `(Parser.Command.structParent| $parent:term)
        let inheritance ← `(Parser.Command.extends| extends $parents:structParent,*)
        pure (native.setArg 3 (mkNullNode #[inheritance.raw]))
      Command.elabCommand (declaration.raw.setArg 1 native)
      for requested in derivations do
        let declaration ← `(command| deriving instance $requested:ident for $name:ident)
        Command.elabCommand declaration

elab_rules : command
  | `(command| $[$documentation:docComment]? struct $name:ident $[($parameters:proofParam,*)]? $[returns ($output:term)]? $[extends ($parents:term,*)]?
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
      let `(namedArgument| $name:ident = $value:term) := argument
        | throwErrorAt argument "invalid named argument"
      return { value, name := some name }
  | `(callArgument| $value:term) => return { value }
  | other => throwErrorAt other "invalid call argument"

@[term_elab namedProofCall]
def FutureProof.elaborateNamedCall : TermElab := fun source expectedType =>
  withDiagnostic "call" source expectedType do
    let `($function:term($arguments:namedArgument,*)) := source
      | throwErrorAt source "invalid named call"
    let arguments ← arguments.getElems.mapM fun argument => do
      let `(namedArgument| $name:ident = $value:term) := argument
        | throwErrorAt argument "invalid named argument"
      pure ({ value, name := some name } : FutureProof.CallArgument)
    elaborateCall source function arguments expectedType

@[term_elab mixedProofCall]
def FutureProof.elaborateMixedCall : TermElab := fun source expectedType =>
  withDiagnostic "call" source expectedType do
    let `($function:term($arguments:callArgument,*)) := source
      | throwErrorAt source "invalid mixed call"
    elaborateCall source function (← arguments.getElems.mapM parseCallArgument) expectedType

def FutureProof.isRecordPatternType (source : Term) : TermElabM Bool := do
  let initial ← Term.saveState
  let record ← try
    isRecordConstructor (← withoutErrToSorry (probeFunction source))
  catch error =>
    if error.isInterrupt then throw error
    pure false
  initial.restore (restoreInfo := true)
  return record

partial def FutureProof.lowerNamedPattern (source : Syntax) : TermElabM Syntax := withRef source do
  if source.isOfKind ``collectionArray then
    let entries ← source[1].getSepArgs.mapM fun entry => return (⟨← lowerNamedPattern entry⟩ : Term)
    return (← `(#[$entries:term,*])).raw
  if source.isOfKind ``collectionTuple then
    let entries ← source[1].getSepArgs.mapM fun entry => return (⟨← lowerNamedPattern entry⟩ : Term)
    return (← tupleSyntax entries false).raw
  if let `($function:term()) := source then
    let initial ← Term.saveState
    let equality ← try
      let value ← withoutErrToSorry (probeFunction function)
      pure (value.isConstOf ``FutureProof.same)
    catch error =>
      if error.isInterrupt then throw error
      pure false
    initial.restore (restoreInfo := true)
    if equality then return (← `(rfl)).raw
    if ← isRecordPatternType function then return (← `({ : $function:term })).raw
    else return function.raw
  if let `($function:term($arguments:namedArgument,*)) := source then
    if ← isRecordPatternType function then
      let fields ← arguments.getElems.mapM fun argument => do
        let `(namedArgument| $name:ident = $value:term) := argument
          | throwErrorAt argument "invalid named pattern"
        let value : Term := ⟨← lowerNamedPattern value⟩
        `(Parser.Term.structInstField| $name:ident := $value:term)
      return (← `({ $fields:structInstField,* : $function:term })).raw
    else
      let arguments ← arguments.getElems.mapM fun argument => do
        let `(namedArgument| $name:ident = $value:term) := argument
          | throwErrorAt argument "invalid named pattern"
        let value : Term := ⟨← lowerNamedPattern value⟩
        let argument ← `(Parser.Term.namedArgument| ($name:ident := $value:term))
        return (⟨argument.raw⟩ : Term)
      return (nativeApplication function arguments).raw
  match source with
  | .node information kind arguments => return .node information kind (← arguments.mapM lowerNamedPattern)
  | other => return other

@[term_elab functionalMatch]
def FutureProof.elaborateNamedPatterns : TermElab := fun source expected => do
  let `(match ($inputs:matchDiscr,*) { $branches:proofCase* }) := source
    | throwUnsupportedSyntax
  unless branches.any (fun branch => branch.raw[1].find? (fun nested => nested.isOfKind ``namedProofCall || nested.isOfKind ``emptyProofCall || nested.isOfKind ``collectionTuple || nested.isOfKind ``collectionArray) |>.isSome) do
    throwUnsupportedSyntax
  withDiagnostic "match" source expected do
    let branches ← branches.mapM fun branch => do
      let `(proofCase| case $patterns:term,* { $steps:proofStmt* return $result:term; }) := branch
        | throwErrorAt branch "invalid case branch"
      let patterns ← patterns.getElems.mapM fun pattern => return (⟨← lowerNamedPattern pattern⟩ : Term)
      `(proofCase| case $patterns:term,* { $steps:proofStmt* return $result:term; })
    let lowered ← `(match ($inputs:matchDiscr,*) { $branches:proofCase* })
    Term.withMacroExpansion source lowered (elaborateMatch lowered expected)
