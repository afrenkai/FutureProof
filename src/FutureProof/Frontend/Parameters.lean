module

public import FutureProof.Frontend.Language

@[expose] public meta section

open Lean Elab Term Meta

namespace FutureProof

def declarationFullName (currentNamespace identifier : Name) : Name :=
  let view := extractMacroScopes identifier
  if (`_root_).isPrefixOf view.name then
    {view with name := view.name.replacePrefix `_root_ Name.anonymous}.review
  else currentNamespace ++ identifier

def declarationShortName (identifier : Name) : Name :=
  let name := identifier.eraseMacroScopes
  if (`_root_).isPrefixOf name then Name.mkSimple name.getString! else identifier


def declarationNamespace (identifier : Name) : Name :=
  let name := identifier.eraseMacroScopes
  if (`_root_).isPrefixOf name then Name.anonymous else name.getPrefix

def withoutDeclarationNamespace (namespacePrefix identifier : Name) : Name :=
  let view := extractMacroScopes identifier
  {view with name := view.name.replacePrefix namespacePrefix Name.anonymous}.review

def withDeclarationNamespace (namespacePrefix : Name) (action : TermElabM result) : TermElabM result := do
  if namespacePrefix.isAnonymous then return ← action
  let currentNamespace ← getCurrNamespace
  pushScope
  try
    let mut prefixes : List Name := []
    let mut remaining := namespacePrefix
    while !remaining.isAnonymous do
      prefixes := remaining :: prefixes
      remaining := remaining.getPrefix
    for namespacePart in prefixes do
      activateScoped (currentNamespace ++ namespacePart)
    withTheReader Core.Context (fun context => {context with currNamespace := currentNamespace ++ namespacePrefix}) action
  finally
    popScope

def functionArgumentSource [Monad m] [MonadQuotation m] (value : Term) : m Term := do
  let guarded ← `(function_argument% $value:term)
  `(no_implicit_lambda% ($guarded:term))

structure Parameter where
  name : Ident
  type : Term
  information : BinderInfo := .default
  defaultValue : Option Term := none
  deriving Inhabited

def parseParameter (source : TSyntax `proofParam) : MacroM Parameter := do
  match source with
  | `(proofParam| $name:ident : $type:term $[= $value:term]?) =>
      return { name, type, defaultValue := value }
  | `(proofParam| implicit $name:ident : $type:term) =>
      return { name, type, information := .implicit }
  | `(proofParam| requires $name:ident : $type:term) =>
      return { name, type, information := .instImplicit }
  | other => Macro.throwErrorAt other "invalid function parameter"

def parseParameters (sources : Array (TSyntax `proofParam)) : MacroM (Array Parameter) := do
  let parameters ← sources.mapM parseParameter
  let mut names : Array Name := #[]
  for parameter in parameters do
    let name := parameter.name.getId.eraseMacroScopes
    if names.contains name then Macro.throwErrorAt parameter.name "duplicate proof variable {name}"
    names := names.push name
  return parameters

def Parameter.domain (parameter : Parameter) : MacroM Term := do
  let type := parameter.type
  if let some value := parameter.defaultValue then
    let value ← functionArgumentSource value
    `(optParam $type $value)
  else pure type

def Parameter.binder (parameter : Parameter) : MacroM (TSyntax ``Parser.Term.bracketedBinder) := do
  let name := parameter.name
  let type ← parameter.domain
  match parameter.information with
  | .implicit => `(Parser.Term.bracketedBinderF| {$name:ident : $type:term})
  | .instImplicit => `(Parser.Term.bracketedBinderF| [$name:ident : $type:term])
  | .default | .strictImplicit => `(Parser.Term.bracketedBinderF| ($name:ident : $type:term))

def parameterBinders (sources : Array (TSyntax `proofParam)) : MacroM (Array (TSyntax ``Parser.Term.bracketedBinder)) := do
  (← parseParameters sources).mapM Parameter.binder

def bindParameters (sources : Array (TSyntax `proofParam)) (body : Term) (asLambda : Bool) : MacroM Term := do
  let parameters ← parseParameters sources
  let mut bound := body
  for parameter in parameters.toList.reverse do
    let name := parameter.name
    let type ← parameter.domain
    bound ← match parameter.information, asLambda with
      | .implicit, true => `(fun {$name:ident : $type:term} => $bound:term)
      | .instImplicit, true => `(fun [$name:ident : $type:term] => $bound:term)
      | .default, true | .strictImplicit, true => `(fun ($name:ident : $type:term) => $bound:term)
      | .implicit, false => `(forall {$name:ident : $type:term}, $bound:term)
      | .instImplicit, false => `(forall [$name:ident : $type:term], $bound:term)
      | .default, false | .strictImplicit, false => `(forall ($name:ident : $type:term), $bound:term)
  return bound

end FutureProof
