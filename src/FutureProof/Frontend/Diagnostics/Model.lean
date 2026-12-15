module

public import Lean
public meta import Lean

@[expose] public meta section

open Lean

namespace FutureProof

structure DiagnosticBinding where
  name : String
  type : String
  deriving ToJson, FromJson

structure Diagnostic where
  code : String
  operation : String
  message : String
  expectedType : Option String := none
  actualType : Option String := none
  requiredInterface : Option String := none
  context : Array DiagnosticBinding := #[]
  line : Nat
  column : Nat
  endLine : Nat
  endColumn : Nat
  hint : String
  backend : Option String := none
  deriving ToJson, FromJson

inductive DiagnosticPart where
  | text (value : String)
  | expression (value : Expr) (context : LocalContext)
  | expectedType (value : String)
  | actualType (value : String)

structure BuiltinRequirement where
  code : String
  message : String
  hint : String

structure InterfaceRequirement where
  type : String
  unresolvedInputs : Bool
  numeralInType : Bool := false
  builtin : Option BuiltinRequirement := none

end FutureProof
