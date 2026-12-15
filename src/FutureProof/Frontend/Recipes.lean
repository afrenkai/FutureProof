module

public import FutureProof.Frontend.Language

@[expose] public meta section

open Lean Elab Term Meta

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

syntax (name := declarativeTheorem) dslSyntax("proof_theorem" ident "(" sepBy(proofParam, ",") ")"
  "returns" "(" term ")" "{" proofRecipe "}") : command

macro_rules
  | `(command| proof_theorem $name:ident ($params:proofParam,*) returns ($goal:term) { $recipe:proofRecipe }) =>
    `(command| proof_theorem $name:ident ($params:proofParam,*) returns ($goal:term) {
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
