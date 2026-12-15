module

public import FutureProof.Frontend.Language

@[expose] public section

open Lean

namespace FutureProof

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
