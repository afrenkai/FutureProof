module

public import FutureProof.Frontend.Brackets

@[expose] public section

namespace FutureProof

abbrev list (element : Type u) := List element
abbrev array (element : Type u) := Array element
abbrev optional (element : Type u) := Option element
abbrev tuple (first : Type u) (second : Type v) := Prod first second
abbrev str := String
abbrev bool := Bool

class Length (collection : Type u) where
  length : collection → Nat

instance {element : Type u} : Length (List element) := ⟨List.length⟩
instance {element : Type u} : Length (Array element) := ⟨Array.size⟩
instance : Length String := ⟨String.length⟩
instance {element : Type u} {length : Nat} : Length (Vector element length) :=
  ⟨fun values => values.toArray.size⟩

def len {collection : Type u} [Length collection] (value : collection) : Nat :=
  Length.length value

def range (stop : Nat) : List Nat := List.range stop

end FutureProof

meta section

open Lean Parser

def FutureProof.comprehensionBody : Parser := withForbidden "for" (categoryParser `term 0)
def FutureProof.comprehensionValues : Parser := withForbidden "if" (categoryParser `term 0)

syntax:max (name := pythonListComprehension) dslSyntax("[" FutureProof.comprehensionBody " for " ident " in " FutureProof.comprehensionValues "]") : term
syntax:max (name := pythonFilteredComprehension) dslSyntax("[" FutureProof.comprehensionBody " for " ident " in " FutureProof.comprehensionValues " if " term "]") : term

macro_rules
  | `([$body:term for $element:ident in $values:term]) =>
      `(List.map (fun $element => $body) $values)
  | `([$body:term for $element:ident in $values:term if $condition:term]) =>
      `(List.filterMap (fun $element => if $condition then some $body else none) $values)

syntax:lead (name := pythonZeroLambda) dslSyntax("lambda" ": " term) : term

syntax:lead (name := pythonLambda) dslSyntax("lambda " ident,+ ":" term) : term

macro_rules
  | `(lambda : $body:term) => `(no_implicit_lambda% (call_value% 0 (zero_call% $body:term)))
  | `(lambda $parameters:ident,* : $body:term) =>
      do
        let value ← `(fun $parameters:ident* => $body)
        let count := Syntax.mkNumLit (toString parameters.getElems.size)
        `(no_implicit_lambda% (call_value% $count:num $value:term))
