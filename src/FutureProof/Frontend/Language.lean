module

public import Lean
public import Lean.Elab.Parallel
public import FutureProof.Frontend.Collections

@[expose] public section

/-!
An experimental embedded proof DSL for Lean 4.37.0-rc2.

Data bindings preserve their definitions. Typed proof interfaces allow concurrent
proof elaboration in lexical contexts. The kernel checks the result as ordinary
Lean let-bindings.
-/

open Lean Elab Term Meta

meta initialize registerTraceClass `FutureProof.graph

abbrev prop := Prop
abbrev nat := Nat
abbrev int := Int
abbrev boolean := Bool

namespace FutureProof

set_option linter.defProp false in
@[match_pattern] abbrev both {p q : Prop} (hp : p) (hq : q) : p ∧ q := And.intro hp hq
set_option linter.defProp false in
@[match_pattern] abbrev truth : True := True.intro
theorem first {p q : Prop} (h : p ∧ q) : p := h.left
theorem second {p q : Prop} (h : p ∧ q) : q := h.right
theorem leftChoice {p q : Prop} (hp : p) : p ∨ q := Or.inl hp
theorem rightChoice {p q : Prop} (hq : q) : p ∨ q := Or.inr hq
set_option linter.defProp false in
@[match_pattern] abbrev same {α : Sort u} (x : α) : x = x := Eq.refl x
set_option linter.defProp false in
@[match_pattern] abbrev witness {α : Sort u} {predicate : α → Prop}
    (x : α) (proof : predicate x) : Exists predicate := Exists.intro x proof

set_option linter.defProp false in
@[match_pattern] abbrev either_left {p q : Prop} (proof : p) : p ∨ q := Or.inl proof
set_option linter.defProp false in
@[match_pattern] abbrev either_right {p q : Prop} (proof : q) : p ∨ q := Or.inr proof

end FutureProof

-- Readable propositional notation. Ordinary Lean notation is also supported.
infixr:35 " and " => And
infixr:30 " or " => Or
infixr:25 " implies " => fun p q : Prop => p → q
infix:20 " iff " => Iff
infix:50 " equals " => Eq
prefix:40 "not " => Not

syntax:max (name := FutureProof.functionArgument) "function_argument% " term : term

-- Convert Python-style calls into ordinary Lean function application.
syntax:max (name := proofCall) term:max dslSyntax(noWs "(" withoutForbidden(sepBy1(FutureProof.positionalValue, ", ")) ")") : term
macro_rules
  | `($fn:term($arguments:term,*)) => do
      let arguments := arguments.getElems
      `($fn:term $arguments:term*)

syntax (name := proofHole) dslSyntax("hole") : term

declare_syntax_cat proofStmt
syntax (name := proofFact) dslSyntax(atomic(ident " : ") term (" := " term)? ";") : proofStmt
syntax (name := proofConst) dslSyntax("const " ident " = " term ";") : proofStmt
syntax (name := proofTypedConst) dslSyntax("const " ident " : " term " from " term ";") : proofStmt
syntax (name := proofSolve) dslSyntax("solve " ident " : " term " from " term ";") : proofStmt
syntax (name := proofAssert) dslSyntax("assert " term " from " term ";") : proofStmt
syntax (name := proofAutoAssert) dslSyntax("assert " term ";") : proofStmt
syntax (name := proofBlock) dslSyntax("proof " "{" ppLine (proofStmt ppLine)* ppGroup("return " term ";") ppDedent(ppLine) "}") : term
syntax (name := proofExpression) (priority := low)
  dslSyntax("proof " "{" ppLine (proofStmt ppLine)* term ppDedent(ppLine) "}") : term

meta def FutureProof.proofParts (body : Term) : Array (TSyntax `proofStmt) × Term :=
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

meta section

def FutureProof.parameterType : Lean.Parser.Parser :=
  Lean.Parser.withForbidden "=" (Lean.Parser.categoryParser `term 0)

declare_syntax_cat proofParam
syntax dslSyntax(ident " : " FutureProof.parameterType (" = " term)?) : proofParam
syntax dslSyntax("implicit " ident " : " term) : proofParam
syntax dslSyntax("requires " ident " : " term) : proofParam
syntax (name := proofTheorem) dslSyntax("proof_theorem" ident "(" withoutForbidden(sepBy(proofParam, ",")) ")"
  "returns" "(" term ")" " {" ppLine (proofStmt ppLine)* ppGroup("return " term ";") ppDedent(ppLine) "}") : command
syntax (name := proofTheoremExpression) dslSyntax("proof_theorem" ident "(" withoutForbidden(sepBy(proofParam, ",")) ")"
  " : " term " := " term) : command

macro_rules (kind := proofTheoremExpression)
  | `(command| proof_theorem $name:ident ($parameters:proofParam,*) : $goal:term := $body:term) => do
      let (steps, result) := FutureProof.proofParts body
      `(command| proof_theorem $name:ident ($parameters:proofParam,*) returns ($goal:term) {
        $steps:proofStmt* return $result:term;
      })


open Lean Parser

def FutureProof.structKeyword : Parser := leading_parser "struct "

partial def FutureProof.containsImplicitBinder (source : Syntax) : Bool :=
  source.isOfKind ``Lean.Parser.Term.implicitBinder ||
    source.getArgs.any FutureProof.containsImplicitBinder

def FutureProof.structBodySyntax (parser : Parser) : Parser := {
  parser with
  fn := fun context initial =>
    let parsed := parser.fn context initial
    let source := parsed.stxStack.back
    if !parsed.hasError && source[4].getNumArgs == 0 &&
        FutureProof.containsImplicitBinder source[2] then
      { parsed with pos := initial.pos, errorMsg := some { expected := ["'where'"] } }
    else parsed
}

@[combinator_formatter FutureProof.structBodySyntax]
def FutureProof.structBodySyntax.formatter (parser : Lean.PrettyPrinter.Formatter) : Lean.PrettyPrinter.Formatter := parser

@[combinator_parenthesizer FutureProof.structBodySyntax]
def FutureProof.structBodySyntax.parenthesizer (parser : Lean.PrettyPrinter.Parenthesizer) : Lean.PrettyPrinter.Parenthesizer := parser

@[command_parser] def FutureProof.structDeclaration : Parser := leading_parser
  Lean.Parser.Command.declModifiers false >>
  dslSyntax (FutureProof.structBodySyntax (node `Lean.Parser.Command.structure (
    FutureProof.structKeyword >>
    Lean.Parser.Command.declId >>
    ppIndent (Lean.Parser.Command.optDeclSig >> Lean.Parser.optional Lean.Parser.Command.«extends») >>
    Lean.Parser.optional (" where " >> Lean.Parser.optional Lean.Parser.Command.structCtor >> Lean.Parser.Command.structFields) >>
    Lean.Parser.Command.optDeriving >>
    Lean.Parser.notFollowedBy (Lean.Parser.symbol "returns" <|> Lean.Parser.symbol "{") "a brace record suffix")))

syntax:lead (name := englishForall) (priority := high) dslSyntax("forall " "(" ident " : " term ")" ", " term) : term
syntax:lead (name := englishImplicitForall) (priority := high) dslSyntax("forall " "(" "implicit " ident " : " term ")" ", " term) : term
syntax:lead (name := englishInstanceForall) (priority := high) dslSyntax("forall " "(" "requires " ident " : " term ")" ", " term) : term
syntax:lead (name := englishExists) (priority := high) dslSyntax("exists " "(" ident " : " term ")" ", " term) : term

macro_rules (kind := englishForall)
  | `(forall ($name:ident : $type:term), $body:term) => `(∀ ($name:ident : $type:term), $body:term)
macro_rules (kind := englishImplicitForall)
  | `(forall (implicit $name:ident : $type:term), $body:term) => `(∀ {$name:ident : $type:term}, $body:term)
macro_rules (kind := englishInstanceForall)
  | `(forall (requires $name:ident : $type:term), $body:term) => `(∀ [$name:ident : $type:term], $body:term)
macro_rules (kind := englishExists)
  | `(exists ($name:ident : $type:term), $body:term) => `(∃ ($name:ident : $type:term), $body:term)

declare_syntax_cat quantifiedParam
syntax dslSyntax(ident " : " term) : quantifiedParam
declare_syntax_cat universalParam
syntax dslSyntax(ident " : " term) : universalParam
syntax dslSyntax("implicit " ident " : " term) : universalParam
syntax dslSyntax("requires " ident " : " term) : universalParam
syntax:lead (name := groupedForall) (priority := high)
  dslSyntax("forall " "(" universalParam ", " universalParam,+ ")" ", " term) : term
syntax:lead (name := groupedExists) (priority := high)
  dslSyntax("exists " "(" quantifiedParam ", " quantifiedParam,+ ")" ", " term) : term

macro_rules (kind := groupedForall)
  | `(forall ($first:universalParam, $remaining:universalParam,*), $body:term) => do
      let mut result := body
      for parameter in (#[first] ++ remaining.getElems).toList.reverse do
        result ← match parameter with
          | `(universalParam| $name:ident : $domain:term) =>
              `(forall ($name:ident : $domain:term), $result:term)
          | `(universalParam| implicit $name:ident : $domain:term) =>
              `(forall (implicit $name:ident : $domain:term), $result:term)
          | `(universalParam| requires $name:ident : $domain:term) =>
              `(forall (requires $name:ident : $domain:term), $result:term)
          | other => Macro.throwErrorAt other "expected a named, typed universal parameter"
      return result

macro_rules (kind := groupedExists)
  | `(exists ($first:quantifiedParam, $remaining:quantifiedParam,*), $body:term) => do
      let mut result := body
      for parameter in (#[first] ++ remaining.getElems).toList.reverse do
        let `(quantifiedParam| $name:ident : $domain:term) := parameter
          | Macro.throwErrorAt parameter "expected a named, typed existential parameter"
        result ← `(exists ($name:ident : $domain:term), $result:term)
      return result
