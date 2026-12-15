module

public import FutureProof.Frontend.Comprehensions

@[expose] public section

open Lean Elab Term Meta Parser

namespace FutureProof

abbrev vec (element : Type u) (length : Nat) := Vector element length

end FutureProof

meta section

namespace FutureProof

def collectionTypeContext (expectedType? : Option Expr) : TermElabM (Option Bool) := do
  let some expectedType := expectedType? | return none
  let expectedType ← whnf expectedType
  if expectedType.isMVar then return none
  return some expectedType.isSort

def inspectCollectionArgument (source : Term) : TermElabM (Bool × Term) := do
  let expression ← elabTerm source none
  let typeArgument ← isType expression
  return (typeArgument, ← exprToSyntax expression)

def tupleSyntax (entries : Array Term) (typeMode : Bool) : TermElabM Term := do
  if entries.isEmpty then
    if typeMode then return ← `(Unit) else return ← `(Unit.unit)
  if entries.size == 1 then
    throwError "tuple expects zero or at least two entries"
  let mut result := entries.back!
  for index in (List.range (entries.size - 1)).reverse do
    let entry := entries[index]!
    result ← if typeMode then `(Prod $entry $result) else `(Prod.mk $entry $result)
  return result

def vectorArgument : Parser :=
  withForbidden ">" <| withForbidden ">>" <| categoryParser `term 0

def vectorEnd : Parser := setExpected ["'>'"] (rawCh '>' (trailingWs := true))

end FutureProof

syntax:max (name := collectionArray) dslSyntax("array(" withoutPosition(term,*,?) ")") : term
syntax:max (name := collectionTuple) dslSyntax("tuple(" withoutPosition(term,*,?) ")") : term
syntax:max (name := collectionVector) dslSyntax("vec<" withoutPosition(FutureProof.vectorArgument,*,?) FutureProof.vectorEnd) : term

@[term_elab collectionArray]
def FutureProof.elaborateArray : TermElab := fun source expectedType? =>
  withDiagnostic "array" source expectedType? do
    if (← collectionTypeContext expectedType?) == some true then
      throwError "array value used as a type; use array[T] for array types"
    let entries := source[1].getSepArgs.map fun entry => (⟨entry⟩ : Term)
    elabTerm (← `(#[$entries:term,*])) expectedType?

@[term_elab collectionTuple]
def FutureProof.elaborateTuple : TermElab := fun source expectedType? =>
  withDiagnostic "tuple" source expectedType? do
    let mut entries := source[1].getSepArgs.map fun entry => (⟨entry⟩ : Term)
    let context ← collectionTypeContext expectedType?
    let typeMode ← match context with
      | some mode => pure mode
      | none => do
          let mut allTypes := true
          for index in [:entries.size] do
            let (typeArgument, argumentSource) ← inspectCollectionArgument entries[index]!
            allTypes := allTypes && typeArgument
            entries := entries.set! index argumentSource
          pure allTypes
    elabTerm (← tupleSyntax entries typeMode) expectedType?

@[term_elab collectionVector]
def FutureProof.elaborateVector : TermElab := fun source expectedType? =>
  withDiagnostic "vector" source expectedType? do
    let mut entries := source[1].getSepArgs.map fun entry => (⟨entry⟩ : Term)
    let context ← FutureProof.collectionTypeContext expectedType?
    let typeMode ← match context with
      | some mode => pure mode
      | none =>
          if entries.size != 2 then pure false else do
            let (isType, source) ← FutureProof.inspectCollectionArgument entries[0]!
            entries := entries.set! 0 source
            pure isType
    let source ← if typeMode then do
      unless entries.size == 2 do
        throwError "vec type expects an element type and a length"
      let element := entries[0]!
      let length := entries[1]!
      `(Vector $element $length)
    else `(#v[$entries:term,*])
    elabTerm source expectedType?

macro_rules
  | `(tactic| get_elem_tactic_extensible) =>
      `(tactic| ((try simp +zetaDelta only [List.length_cons, List.length_nil, List.length_map]) <;> omega))
