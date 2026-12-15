module

public import FutureProof
public import FutureProof.Math.Backend

@[expose] public section

noncomputable section

namespace FutureProof

abbrev real := ℝ

fn derivative(field : fn(real) returns(real), point : real) returns(real) {
  return deriv(field, point);
}

fn log(value : real) returns(real) {
  return Real.log(value);
}

fn differentiableAt(field : fn(real) returns(real), point : real) returns(prop) {
  return DifferentiableAt(real, field, point);
}

fn differentiable(field : fn(real) returns(real)) returns(prop) {
  return Differentiable(real, field);
}

fn continuous(field : fn(real) returns(real)) returns(prop) {
  return Continuous(field);
}

meta section

namespace Math.Printing

open Lean PrettyPrinter Delaborator SubExpr

@[delab app.Real]
def realType : Delab := whenPPOption futureproof.pretty.get do
  unless (← getExpr).isConstOf ``Real do Delaborator.failure
  return ⟨mkIdent `real⟩

end Math.Printing

end

end FutureProof

attribute [delab forallE] FutureProof.Printing.quantifiedType
attribute [delab app.Exists] FutureProof.Printing.existentialType

attribute [delab app.congrArg₂] FutureProof.Printing.Bodies.combinedEquality
