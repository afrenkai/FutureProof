module

public import FutureProof.Frontend.Syntax
public import Lean
public import Lean.Elab.Parallel
public meta import FutureProof.Frontend.Syntax
public meta import Lean
public meta import Lean.Elab.Parallel

@[expose] public meta section

open Lean Elab Term Meta Parser
set_option linter.unusedVariables false

namespace FutureProof

structure BracketFamily where
  declaration : Name
  arity : Nat
  arityError : String

def bracketFamily? (name : Name) : Option BracketFamily :=
  let key := name.eraseMacroScopes.toString
  let families : List (String × BracketFamily) := [
    ("list", ⟨`FutureProof.list, 1, "list type expects one element type"⟩),
    ("array", ⟨`FutureProof.array, 1, "array type expects one element type"⟩),
    ("optional", ⟨`FutureProof.optional, 1, "optional type expects one element type"⟩),
    ("io", ⟨`FutureProof.io, 1, "io type expects one result type"⟩),
    ("state", ⟨`FutureProof.state, 2, "state type expects a store type and a value type"⟩),
    ("reader", ⟨`FutureProof.reader, 2, "reader type expects an environment type and a value type"⟩),
    ("result", ⟨`FutureProof.result, 2, "result type expects a value type and an error type"⟩),
    ("tuple", ⟨`FutureProof.tuple, 2, "tuple type expects two element types"⟩)
  ]
  families.findSome? fun (short, family) =>
    if key == short || key == s!"FutureProof.{short}" || key == s!"_root_.FutureProof.{short}" then some family else none

def elaborateBrackets (source : Syntax) (receiver : Term)
    (arguments : Array Term) (expected : Option Expr) : TermElabM Expr := do
  let family? := if receiver.raw.isIdent then bracketFamily? receiver.raw.getId else none
  let shadowed := receiver.raw.isIdent && ((← getLCtx).findFromUserName? receiver.raw.getId).isSome
  if let (some family, false) := (family?, shadowed) then
    unless arguments.size == family.arity do throwErrorAt source family.arityError
    let value ← mkConstWithFreshMVarLevels family.declaration
    discard <| addTermInfo receiver.raw value
    let fn ← exprToSyntax value
    let app : Term := ⟨mkNode ``Parser.Term.app #[fn.raw, mkNullNode (arguments.map (·.raw))]⟩
    let elaborated ← instantiateMVars (← elabTermEnsuringType app expected)
    if #[`FutureProof.io, `FutureProof.state, `FutureProof.reader].contains family.declaration then pure elaborated else whnf elaborated
  else
    unless arguments.size == 1 do throwErrorAt source "collection indexing expects one index"
    let index := arguments[0]!
    elabTermEnsuringType (← `(getElem $receiver:term $index:term (by get_elem_tactic))) expected

end FutureProof

syntax:max (name := FutureProof.singleBrackets) (priority := high)
  term:max dslSyntax(noWs "[" withoutPosition(term) "]") : term
syntax:max (name := FutureProof.multipleBrackets)
  term:max dslSyntax(noWs "[" withoutPosition(term) "," withoutPosition(term,*,?) "]") : term
syntax:max (name := FutureProof.emptyBrackets) term:max dslSyntax(noWs "[" "]") : term

@[term_elab FutureProof.singleBrackets]
def FutureProof.elaborateSingleBrackets : TermElab := fun source expected =>
  elaborateBrackets source ⟨source.getArg 0⟩ #[⟨source.getArg 2⟩] expected

@[term_elab FutureProof.multipleBrackets]
def FutureProof.elaborateMultipleBrackets : TermElab := fun source expected =>
  elaborateBrackets source ⟨source.getArg 0⟩
    (#[⟨source.getArg 2⟩] ++ (source.getArg 4).getSepArgs.map (fun a => (⟨a⟩ : Term))) expected

@[term_elab FutureProof.emptyBrackets]
def FutureProof.elaborateEmptyBrackets : TermElab := fun source expected =>
  elaborateBrackets source ⟨source.getArg 0⟩ #[] expected

end

@[expose] public section

namespace FutureProof

abbrev list (element : Type u) := List element
abbrev array (element : Type u) := Array element
abbrev optional (element : Type u) := Option element
abbrev tuple (first : Type u) (second : Type v) := Prod first second
abbrev vec (element : Type u) (length : Nat) := Vector element length
abbrev str := String
abbrev bool := Bool
abbrev io := IO
abbrev state (store : Type u) (value : Type u) := StateM store value
abbrev reader (environment : Type u) (value : Type u) := ReaderM environment value
abbrev result (value : Type u) (error : Type v) := Except error value

@[match_pattern] abbrev success {value : Type u} {error : Type v} (item : value) : Except error value := Except.ok item
@[match_pattern] abbrev failure {value : Type u} {error : Type v} (reason : error) : Except error value := Except.error reason

class Length (collection : Type u) where
  length : collection → Nat

instance {element : Type u} : Length (List element) := ⟨List.length⟩
instance {element : Type u} : Length (Array element) := ⟨Array.size⟩
instance : Length String := ⟨String.length⟩
instance {element : Type u} {length : Nat} : Length (Vector element length) := ⟨(·.toArray.size)⟩

def len {collection : Type u} [Length collection] (value : collection) : Nat := Length.length value
def range (stop : Nat) : List Nat := List.range stop

end FutureProof

open Lean Elab Term Meta

abbrev prop := Prop
abbrev nat := Nat
abbrev int := Int

namespace FutureProof

set_option linter.defProp false in
@[match_pattern] abbrev both {p q : Prop} (hp : p) (hq : q) : p ∧ q := And.intro hp hq
set_option linter.defProp false in
@[match_pattern] abbrev truth : True := True.intro
set_option linter.defProp false in
@[match_pattern] abbrev same {α : Sort u} (x : α) : x = x := Eq.refl x
set_option linter.defProp false in
@[match_pattern] abbrev witness {α : Sort u} {predicate : α → Prop}
    (x : α) (proof : predicate x) : Exists predicate := Exists.intro x proof
set_option linter.defProp false in
@[match_pattern] abbrev either_left {p q : Prop} (proof : p) : p ∨ q := Or.inl proof
set_option linter.defProp false in
@[match_pattern] abbrev either_right {p q : Prop} (proof : q) : p ∨ q := Or.inr proof
set_option linter.defProp false in
@[match_pattern] abbrev equivalence {first second : Prop}
    (forward : first → second) (backward : second → first) : first ↔ second :=
  Iff.intro forward backward

structure Step where
  id : Ident
  type? : Option Term
  value : Term
  assertion : Bool := false
  isResult : Bool := false
  draftId : Name := .anonymous
  source : Syntax := .missing
  deriving Inhabited

end FutureProof

infixr:35 " and " => And
infixr:30 " or " => Or
infixr:25 " implies " => fun p q : Prop => p → q
infix:20 " iff " => Iff
infix:50 " equals " => Eq
prefix:40 "not " => Not

end

@[expose] public meta section

open Lean Elab Term Meta Parser

namespace FutureProof

def comprehensionBody : Parser := withForbidden "for" (categoryParser `term 0)
def comprehensionValues : Parser := withForbidden "if" (categoryParser `term 0)

def tupleSyntax (entries : Array Term) (typeMode : Bool) : TermElabM Term := do
  if entries.isEmpty then return ← (if typeMode then `(Unit) else `(Unit.unit))
  if entries.size == 1 then throwError "tuple expects zero or at least two entries"
  let mut result := entries.back!
  for index in (List.range (entries.size - 1)).reverse do
    let entry := entries[index]!
    result ← if typeMode then `(Prod $entry $result) else `(Prod.mk $entry $result)
  return result

def vectorArgument : Parser := withForbidden ">" <| withForbidden ">>" <| categoryParser `term 0
def vectorEnd : Parser := setExpected ["'>'"] (rawCh '>' (trailingWs := true))

end FutureProof

syntax:max (name := pythonListComprehension) dslSyntax("[" FutureProof.comprehensionBody " for " ident " in " FutureProof.comprehensionValues "]") : term
syntax:max (name := pythonFilteredComprehension) dslSyntax("[" FutureProof.comprehensionBody " for " ident " in " FutureProof.comprehensionValues " if " term "]") : term

macro_rules
  | `([$body:term for $element:ident in $values:term]) => `(List.map (fun $element => $body) $values)
  | `([$body:term for $element:ident in $values:term if $condition:term]) =>
      `(List.filterMap (fun $element => if $condition then some $body else none) $values)

syntax:lead (name := pythonZeroLambda) dslSyntax("lambda" ": " term) : term
syntax:lead (name := pythonLambda) dslSyntax("lambda " ident,+ ":" term) : term

macro_rules
  | `(lambda : $body:term) => `(no_implicit_lambda% (call_value% 0 (zero_call% $body:term)))
  | `(lambda $parameters:ident,* : $body:term) => do
      let value ← `(fun $parameters:ident* => $body)
      let count := Syntax.mkNumLit (toString parameters.getElems.size)
      `(no_implicit_lambda% (call_value% $count:num $value:term))

syntax:max (name := collectionArray) dslSyntax("array(" withoutPosition(term,*,?) ")") : term
syntax:max (name := collectionTuple) dslSyntax("tuple(" withoutPosition(term,*,?) ")") : term
syntax:max (name := collectionVector) dslSyntax("vec<" withoutPosition(FutureProof.vectorArgument,*,?) FutureProof.vectorEnd) : term

@[term_elab collectionArray]
def FutureProof.elaborateArray : TermElab := fun source expectedType? => do
  let entries := (source.getArg 1).getSepArgs.map fun entry => (⟨entry⟩ : Term)
  elabTerm (← `(#[$entries:term,*])) expectedType?

@[term_elab collectionTuple]
def FutureProof.elaborateTuple : TermElab := fun source expectedType? => do
  let entries : Array Term := (source.getArg 1).getSepArgs.map fun entry => (⟨entry⟩ : Term)
  let typeMode ← match expectedType? with
    | some t => pure (← whnf t).isSort
    | none => entries.allM fun e => do isType (← elabTerm e none)
  elabTerm (← tupleSyntax entries typeMode) expectedType?

@[term_elab collectionVector]
def FutureProof.elaborateVector : TermElab := fun source expectedType? => do
  let entries : Array Term := (source.getArg 1).getSepArgs.map fun entry => (⟨entry⟩ : Term)
  let typeMode ← match expectedType? with
    | some t => pure (← whnf t).isSort
    | none => if entries.size != 2 then pure false else isType (← elabTerm entries[0]! none)
  let stx ← if typeMode then do
    unless entries.size == 2 do throwError "vec type expects an element type and a length"
    let element := entries[0]!
    let length := entries[1]!
    `(Vector $element $length)
  else `(#v[$entries:term,*])
  elabTerm stx expectedType?

macro_rules
  | `(tactic| get_elem_tactic_extensible) =>
      `(tactic| ((try simp +zetaDelta only [List.length_cons, List.length_nil, List.length_map]) <;> omega))

syntax:max (name := resultSuccess) dslSyntax("success(" term ")") : term
syntax:max (name := resultFailure) dslSyntax("failure(" term ")") : term

macro_rules
  | `(success($value:term)) => `(FutureProof.success $value)
  | `(failure($reason:term)) => `(FutureProof.failure $reason)

syntax:max (name := FutureProof.functionArgument) "function_argument% " term : term
syntax:max (name := proofCall) term:max dslSyntax(noWs "(" withoutForbidden(sepBy1(FutureProof.positionalValue, ", ")) ")") : term
macro_rules
  | `($fn:term($arguments:term,*)) => do let args := arguments.getElems; `($fn:term $args:term*)

syntax (name := proofHole) dslSyntax("hole") : term

def FutureProof.parameterType : Parser := withForbidden "=" (categoryParser `term 0)
def FutureProof.returnType : Parser := withForbidden "{" (categoryParser `term 0)

declare_syntax_cat proofStmt
syntax (name := proofFact) dslSyntax(atomic(ident " : ") FutureProof.parameterType (" = " term)? ";") : proofStmt
syntax (name := proofLet) dslSyntax("let " ident " = " term ";") : proofStmt
syntax (name := proofTypedLet) dslSyntax("let " ident " : " FutureProof.parameterType " = " term ";") : proofStmt
syntax (name := proofAssert) dslSyntax("assert " FutureProof.parameterType " = " term ";") : proofStmt
syntax (name := proofAutoAssert) dslSyntax("assert " term ";") : proofStmt
syntax (name := proofBlock) dslSyntax("proof " "{" ppLine (proofStmt ppLine)* ppGroup("return " term ";") ppDedent(ppLine) "}") : term
syntax (name := proofExpression) (priority := low)
  dslSyntax("proof " "{" ppLine (proofStmt ppLine)* term ppDedent(ppLine) "}") : term

def FutureProof.proofParts (body : Term) : Array (TSyntax `proofStmt) × Term :=
  match body with
  | `(proof { $steps:proofStmt* return $result:term; })
  | `(proof { $steps:proofStmt* $result:term }) => (steps, result)
  | other => (#[], other)

syntax (name := proofIf) dslSyntax("if " "(" term ")" " {" ppLine (proofStmt ppLine)* ppGroup("return " term ";") ppDedent(ppLine) "}"
  " else " "{" ppLine (proofStmt ppLine)* ppGroup("return " term ";") ppDedent(ppLine) "}") : term
syntax (name := proofIfEvidence) dslSyntax("if " "(" ident " : " term ")" " {" ppLine (proofStmt ppLine)* ppGroup("return " term ";") ppDedent(ppLine) "}"
  " else " "{" ppLine (proofStmt ppLine)* ppGroup("return " term ";") ppDedent(ppLine) "}") : term

macro_rules (kind := proofIf)
  | `(if ($condition:term) { $yes:proofStmt* return $yesResult:term; }
      else { $no:proofStmt* return $noResult:term; }) =>
      `(if $condition then (proof { $yes:proofStmt* return $yesResult; })
        else (proof { $no:proofStmt* return $noResult; }))

macro_rules (kind := proofIfEvidence)
  | `(if ($evidence:ident : $condition:term) { $yes:proofStmt* return $yesResult:term; }
      else { $no:proofStmt* return $noResult:term; }) =>
      `(if $evidence:ident : $condition then (proof { $yes:proofStmt* return $yesResult; })
        else (proof { $no:proofStmt* return $noResult; }))

declare_syntax_cat proofParam
syntax dslSyntax(ident " : " FutureProof.parameterType (" = " term)?) : proofParam
syntax dslSyntax("implicit " ident " : " term) : proofParam
syntax dslSyntax("requires " ident " : " term) : proofParam

syntax (name := dslTheorem) dslSyntax("theorem " ident ("(" withoutForbidden(sepBy(proofParam, ",")) ")")?
  " -> " FutureProof.returnType " {" ppLine (proofStmt ppLine)* ppGroup("return " term ";") ppDedent(ppLine) "}") : command
syntax (name := dslTheoremExpr) (priority := low) dslSyntax("theorem " ident ("(" withoutForbidden(sepBy(proofParam, ",")) ")")?
  " -> " FutureProof.returnType " {" ppLine (proofStmt ppLine)* term ppDedent(ppLine) "}") : command

macro_rules (kind := dslTheoremExpr)
  | `(command| theorem $name:ident $[($parameters:proofParam,*)]? -> $goal:term { $steps:proofStmt* $result:term }) => do
      let params := parameters.map (·.getElems) |>.getD #[]
      `(command| theorem $name:ident ($params:proofParam,*) -> $goal:term {
        $steps:proofStmt* return $result:term;
      })

def FutureProof.structKeyword : Parser := leading_parser "struct "

partial def FutureProof.containsImplicitBinder (source : Syntax) : Bool :=
  source.isOfKind ``Parser.Term.implicitBinder || source.getArgs.any FutureProof.containsImplicitBinder

def FutureProof.structBodySyntax (parser : Parser) : Parser := {
  parser with
  fn := fun context initial =>
    let parsed := parser.fn context initial
    let source := parsed.stxStack.back
    if !parsed.hasError && (source.getArg 4).getNumArgs == 0 && FutureProof.containsImplicitBinder (source.getArg 2) then
      { parsed with pos := initial.pos, errorMsg := some { expected := ["'where'"] } }
    else parsed
}

@[combinator_formatter FutureProof.structBodySyntax]
def FutureProof.structBodySyntax.formatter (parser : PrettyPrinter.Formatter) : PrettyPrinter.Formatter := parser

@[combinator_parenthesizer FutureProof.structBodySyntax]
def FutureProof.structBodySyntax.parenthesizer (parser : PrettyPrinter.Parenthesizer) : PrettyPrinter.Parenthesizer := parser

@[command_parser] def FutureProof.structDeclaration : Parser := leading_parser
  Parser.Command.declModifiers false >>
  dslSyntax (FutureProof.structBodySyntax (node `Lean.Parser.Command.structure (
    FutureProof.structKeyword >>
    Parser.Command.declId >>
    ppIndent (Parser.Command.optDeclSig >> Parser.optional Parser.Command.«extends») >>
    Parser.optional (" where " >> Parser.optional Parser.Command.structCtor >> Parser.Command.structFields) >>
    Parser.Command.optDeriving >>
    Parser.notFollowedBy (Parser.symbol "->" <|> Parser.symbol "{") "a brace record suffix")))

declare_syntax_cat quantifiedParam
syntax dslSyntax(ident " : " term) : quantifiedParam
declare_syntax_cat universalParam
syntax dslSyntax(ident " : " term) : universalParam
syntax dslSyntax("implicit " ident " : " term) : universalParam
syntax dslSyntax("requires " ident " : " term) : universalParam

syntax:lead (name := englishForall) (priority := high)
  dslSyntax("forall " "(" universalParam,+ ")" ", " term) : term
syntax:lead (name := englishExists) (priority := high)
  dslSyntax("exists " "(" quantifiedParam,+ ")" ", " term) : term

macro_rules (kind := englishForall)
  | `(forall ($parameters:universalParam,*), $body:term) => do
      let mut result := body
      for parameter in parameters.getElems.toList.reverse do
        result ← match parameter with
          | `(universalParam| $name:ident : $domain:term) => `(∀ ($name:ident : $domain:term), $result:term)
          | `(universalParam| implicit $name:ident : $domain:term) => `(∀ {$name:ident : $domain:term}, $result:term)
          | `(universalParam| requires $name:ident : $domain:term) => `(∀ [$name:ident : $domain:term], $result:term)
          | other => Macro.throwErrorAt other "expected a named, typed universal parameter"
      return result

macro_rules (kind := englishExists)
  | `(exists ($parameters:quantifiedParam,*), $body:term) => do
      let mut result := body
      for parameter in parameters.getElems.toList.reverse do
        let `(quantifiedParam| $name:ident : $domain:term) := parameter
          | Macro.throwErrorAt parameter "expected a named, typed existential parameter"
        result ← `(∃ ($name:ident : $domain:term), $result:term)
      return result

namespace FutureProof

def declarationFullName (currentNamespace identifier : Name) : Name :=
  let view := extractMacroScopes identifier
  if (`_root_).isPrefixOf view.name then
    {view with name := view.name.replacePrefix `_root_ Name.anonymous}.review
  else currentNamespace ++ identifier

def declarationNamespace (identifier : Name) : Name :=
  let name := identifier.eraseMacroScopes
  if (`_root_).isPrefixOf name then Name.anonymous else name.getPrefix

def withoutDeclarationNamespace (namespacePrefix identifier : Name) : Name :=
  let view := extractMacroScopes identifier
  {view with name := view.name.replacePrefix namespacePrefix Name.anonymous}.review

def withDeclarationNamespace (namespacePrefix : Name) (action : TermElabM output) : TermElabM output := do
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

def parseParameters (sources : Array (TSyntax `proofParam)) : MacroM (Array Parameter) := do
  let parameters ← sources.mapM fun source => match source with
    | `(proofParam| $name:ident : $type:term $[= $value:term]?) => pure { name, type, defaultValue := value }
    | `(proofParam| implicit $name:ident : $type:term) => pure { name, type, information := .implicit }
    | `(proofParam| requires $name:ident : $type:term) => pure { name, type, information := .instImplicit }
    | other => Macro.throwErrorAt other "invalid function parameter"
  let mut names : Array Name := #[]
  for parameter in parameters do
    let name := parameter.name.getId.eraseMacroScopes
    if names.contains name then Macro.throwErrorAt parameter.name "duplicate proof variable {name}"
    names := names.push name
  return parameters

def Parameter.domain (parameter : Parameter) : MacroM Term := do
  if let some value := parameter.defaultValue then
    `(optParam $(parameter.type) $(← functionArgumentSource value))
  else pure parameter.type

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
  let mut bound := body
  for parameter in (← parseParameters sources).toList.reverse do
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

def parseStepBody (source : TSyntax `proofStmt) : MacroM Step := do
  match source with
  | `(proofStmt| $id:ident : $type:term $[= $evidence:term]?;) =>
      let value ← match evidence with | some provided => pure provided | none => withRef id `(hole)
      return { id, type? := some type, value }
  | `(proofStmt| let $id:ident : $type:term = $value:term;) => return { id, type? := some type, value }
  | `(proofStmt| let $id:ident = $value:term;) => return { id, type? := none, value }
  | `(proofStmt| assert $type:term = $value:term;) =>
      let fresh ← withFreshMacroScope <| `(ident| assertion)
      return { id := mkIdentFrom type.raw fresh.raw.getId, type? := some type, value, assertion := true }
  | `(proofStmt| assert $type:term;) =>
      let fresh ← withFreshMacroScope <| `(ident| assertion)
      return { id := mkIdentFrom type.raw fresh.raw.getId, type? := some type, value := ← `(by first | assumption | rfl | decide), assertion := true }
  | other => Macro.throwErrorAt other "unsupported proof statement"

def parseStep (source : TSyntax `proofStmt) : MacroM Step := do
  return { (← parseStepBody source) with source := source.raw }

end FutureProof

namespace FutureProof.Plan

declare_syntax_cat proofRecipe
syntax dslSyntax("assumption") : proofRecipe
syntax dslSyntax("reflexive") : proofRecipe
syntax dslSyntax("compute") : proofRecipe
syntax dslSyntax("simplify " "[" term,* "]") : proofRecipe
syntax dslSyntax("simplify " &"goal " "[" term,* "]") : proofRecipe
syntax dslSyntax("simplify " &"goal " &"only " "[" term,* "]") : proofRecipe
syntax dslSyntax("rewrite " "[" term,* "]" (" using " term)?) : proofRecipe
syntax dslSyntax("arithmetic " "[" term,* "]") : proofRecipe
syntax dslSyntax("using " term) : proofRecipe
syntax dslSyntax("all " "{" ppSpace (proofRecipe ";" ppSpace)+ "}") : proofRecipe
syntax dslSyntax("any " "{" ppSpace (proofRecipe ";" ppSpace)+ "}") : proofRecipe
syntax dslSyntax("induction " "{" ppSpace proofRecipe ppSpace "}") : proofRecipe
syntax (name := derivation) dslSyntax("derive " "{" ppSpace proofRecipe ppSpace "}") : term
syntax (name := declarativeTheorem) dslSyntax("theorem " ident ("(" sepBy(proofParam, ",") ")")?
  " -> " FutureProof.returnType " {" ppSpace proofRecipe ppSpace "}") : command

macro_rules
  | `(command| theorem $name:ident $[($params:proofParam,*)]? -> $goal:term { $recipe:proofRecipe }) => do
      let params := params.map (·.getElems) |>.getD #[]
      `(command| theorem $name:ident ($params:proofParam,*) -> $goal:term {
        return derive { $recipe:proofRecipe };
      })

inductive Kind where
  | assumption | reflexive | compute | simplify | simplifyGoal | simplifyGoalOnly | rewrite | arithmetic | exactTerm
  deriving BEq, Repr

structure Leaf where
  kind : Kind
  terms : Array Term := #[]
  evidence? : Option Term := none

def parseLeaf (source : TSyntax `proofRecipe) : TermElabM Leaf :=
  match source with
  | `(proofRecipe| assumption) => pure { kind := .assumption }
  | `(proofRecipe| reflexive) => pure { kind := .reflexive }
  | `(proofRecipe| compute) => pure { kind := .compute }
  | `(proofRecipe| simplify [$terms:term,*]) => pure { kind := .simplify, terms := terms.getElems }
  | `(proofRecipe| simplify goal [$terms:term,*]) => pure { kind := .simplifyGoal, terms := terms.getElems }
  | `(proofRecipe| simplify goal only [$terms:term,*]) => pure { kind := .simplifyGoalOnly, terms := terms.getElems }
  | `(proofRecipe| rewrite [$terms:term,*] $[using $evidence:term]?) =>
      pure { kind := .rewrite, terms := terms.getElems, evidence? := evidence }
  | `(proofRecipe| arithmetic [$terms:term,*]) => pure { kind := .arithmetic, terms := terms.getElems }
  | `(proofRecipe| using $term:term) => pure { kind := .exactTerm, terms := #[term] }
  | other => throwErrorAt other "unsupported derivation"

end FutureProof.Plan

end
