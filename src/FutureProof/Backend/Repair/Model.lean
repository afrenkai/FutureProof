module

public import FutureProof.Backend.Proof

@[expose] public meta section

open Lean

namespace FutureProof.Planning

inductive Status where
  | open | failed | waiting | checked
  deriving BEq, ToJson, Inhabited

def Status.label : Status → String
  | .open => "needs a solution"
  | .failed => "needs a repair"
  | .waiting => "checks with unfinished dependencies"
  | .checked => "checked"

structure Fact where
  name : String
  type : String
  node : Option Nat
  isRecursive : Bool := false
  deriving ToJson, Inhabited

structure GoalCheck where
  caseIndex : Nat
  prerequisites : Array Nat := #[]
  goal : String
  status : Status
  waitingOn : Array Nat := #[]
  context : Array Fact
  diagnostic : Option Lean.Json := none
  deriving ToJson, Inhabited

structure DraftNode where
  index : Nat
  name : String
  goal : String
  status : Status
  parents : Array Nat
  dependenciesComplete : Bool
  waitingOn : Array Nat
  wave : Nat
  context : Array Fact
  diagnostic : Option Lean.Json
  line : Nat
  column : Nat
  endLine : Nat
  endColumn : Nat
  path : Array Nat := #[]
  children : Array Nat := #[]
  repairStart : Nat := 0
  repairEnd : Nat := 0
  repairKind : String := ""
  checks : Array GoalCheck := #[]
  deriving ToJson, Inhabited

structure Draft where
  schemaVersion : Nat := 3
  name : String
  goal : String
  complete : Bool
  declarationKind : String := "theorem"
  isLocal : Bool := false
  declarationChecked : Bool := false
  nodes : Array DraftNode
  result : Nat
  deriving ToJson, Inhabited

structure DraftInspection where
  draft : Draft
  inputs : Array (Array Name)

inductive DeclarationKind where
  | theorem | function | implementation
  deriving BEq, Inhabited

def DeclarationKind.label : DeclarationKind → String
  | .theorem => "theorem"
  | .function => "function"
  | .implementation => "implementation"

structure Source where
  kind : DeclarationKind := .theorem
  isLocal : Bool := false
  name : Ident
  parameters : Array (TSyntax `proofParam)
  goal : Term
  steps : Array (TSyntax `proofStmt)
  result : Term
  termination : Option (TSyntax `terminationClause) := none
  deriving Inhabited

end FutureProof.Planning
