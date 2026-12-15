module

public import FutureProof.Math.Real
public import Mathlib.MeasureTheory.Measure.Filter

@[expose] public section

namespace FutureProof

abbrev nonnegativeReal := NNReal

abbrev almostEverywhere {sample : Type u} [MeasurableSpace sample]
    (measure : MeasureTheory.Measure sample) (property : sample → Prop) : Prop :=
  Filter.Eventually property (MeasureTheory.ae measure)

/-- Exact agreement outside a set of measure zero; this does not mean approximate equality. -/
abbrev equalAlmostEverywhere {sample : Type u} {value : Type v} [MeasurableSpace sample]
    (measure : MeasureTheory.Measure sample) (first second : sample → value) : Prop :=
  Filter.EventuallyEq (MeasureTheory.ae measure) first second

meta section

namespace Math.Printing

open Lean Meta PrettyPrinter Delaborator SubExpr

@[delab app.NNReal]
def nonnegativeRealType : Delab := whenPPOption futureproof.pretty.get do
  unless (← getExpr).isConstOf ``NNReal do Delaborator.failure
  FutureProof.Printing.Values.constructorReference ``FutureProof.nonnegativeReal []

@[delab app.Filter.EventuallyEq, delab app.FutureProof.equalAlmostEverywhere]
def almostEverywhereEquality : Delab := whenPPOption futureproof.pretty.get do
  let expression ← getExpr
  let direct := expression.isAppOfArity ``FutureProof.equalAlmostEverywhere 6
  unless direct || expression.isAppOfArity ``Filter.EventuallyEq 5 do Delaborator.failure
  let measure ← if direct then withNaryArg 3 delab else withNaryArg 2 do
    unless (← getExpr).isAppOfArity ``MeasureTheory.ae 5 do Delaborator.failure
    withNaryArg 4 delab
  let offset := if direct then 1 else 0
  let firstType ← inferType expression.getAppArgs[3 + offset]!
  let secondType ← inferType expression.getAppArgs[4 + offset]!
  let first ← withNaryArg (3 + offset) (FutureProof.Printing.Values.valueWithType (markCallType firstType 1))
  let second ← withNaryArg (4 + offset) (FutureProof.Printing.Values.valueWithType (markCallType secondType 1))
  let operation ← FutureProof.Printing.Values.constructorReference ``FutureProof.equalAlmostEverywhere
    expression.getAppFn.constLevels!
  `($operation:term($measure:term, $first:term, $second:term))

@[delab app.Filter.Eventually, delab app.FutureProof.almostEverywhere]
def almostEverywhereProperty : Delab := whenPPOption futureproof.pretty.get do
  let expression ← getExpr
  let direct := expression.isAppOfArity ``FutureProof.almostEverywhere 4
  unless direct || expression.isAppOfArity ``Filter.Eventually 3 do Delaborator.failure
  let measure ← if direct then withNaryArg 2 delab else withNaryArg 2 do
    unless (← getExpr).isAppOfArity ``MeasureTheory.ae 5 do Delaborator.failure
    withNaryArg 4 delab
  let index := if direct then 3 else 1
  let propertyType ← inferType expression.getAppArgs[index]!
  let property ← withNaryArg index (FutureProof.Printing.Values.valueWithType (markCallType propertyType 1))
  let operation ← FutureProof.Printing.Values.constructorReference ``FutureProof.almostEverywhere expression.getAppFn.constLevels!
  `($operation:term($measure:term, $property:term))

end Math.Printing

end

end FutureProof
