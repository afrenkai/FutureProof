module

public import FutureProof.Frontend.Source

@[expose] public section

open Lean Elab Term Meta

namespace FutureProof

structure Checked where
  type : Expr
  value : Expr
  isHole : Bool := false
  failure? : Option Exception := none
  deriving Inhabited

structure Node where
  step : Step
  binding : Expr
  type : Expr
  value? : Option Expr
  job? : Option (TermElabM Checked) := none
  isHole : Bool := false
  failure? : Option Exception := none
  deriving Inhabited

structure Dependency where
  index : Nat
  parents : Array Nat
  wave : Nat
  deriving Inhabited

structure GraphNode where
  index : Nat
  name : String
  parents : Array Nat
  wave : Nat
  search : Bool
  goal : String
  line : Nat
  column : Nat
  deriving ToJson, Inhabited

structure ProofTask (result : Type) where
  index : Nat
  cancel : BaseIO Unit
  task : Task (Except Exception (result × Core.State))

end FutureProof
