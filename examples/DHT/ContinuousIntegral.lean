module

public import FutureProof.Math
public import FutureProof.Math.Measure
public import DHT.TransformedBrownian
public import DHT.IntegralLimits

@[expose] public section

open FutureProof

namespace DHT.Stochastic

open MeasureTheory ProbabilityTheory Filter Topology
open scoped NNReal ENNReal
open MathFin.ItoIntegralL2 MathFin.ItoIntegralRiemannBridge

variable {Ω : Type*} [sampleSpace : MeasurableSpace Ω]

/-- Continuous predictable rates, with adapted continuous integral paths and
convergence in probability of uniform left-endpoint sums. -/
struct ContinuousItoIntegralOn(measure : Measure(Ω),
    filtration : Filtration(nonnegativeReal, sampleSpace),
    driver : fn(nonnegativeReal, Ω) returns(real),
    rate : fn(nonnegativeReal, Ω) returns(real),
    integral : fn(nonnegativeReal, Ω) returns(real), horizon : nonnegativeReal) returns(prop) {
  brownian : FilteredBrownianOn(measure, filtration, driver, horizon);
  predictableRate : IsStronglyPredictable(filtration, rate);
  continuousRate : almostEverywhere(measure, lambda (sample : Ω):
    ContinuousOn(lambda (time : nonnegativeReal): rate(time, sample), Set.Icc(0, horizon)));
  adaptedIntegral : StronglyAdapted(filtration, integral);
  continuousIntegral : almostEverywhere(measure, lambda (sample : Ω):
    ContinuousOn(lambda (time : nonnegativeReal): integral(time, sample), Set.Icc(0, horizon)));
  approximation : forall time : nonnegativeReal, time <= horizon implies
    TendstoInMeasure(measure, riemannσ(rate, time, B = driver), atTop, lambda (sample : Ω): integral(time, sample));
}

proof_theorem ContinuousItoIntegralOn.unique(implicit measure : Measure(Ω),
    implicit filtration : Filtration(nonnegativeReal, sampleSpace),
    implicit driver : fn(nonnegativeReal, Ω) returns(real),
    implicit rate : fn(nonnegativeReal, Ω) returns(real),
    implicit first : fn(nonnegativeReal, Ω) returns(real),
    implicit second : fn(nonnegativeReal, Ω) returns(real), implicit horizon : nonnegativeReal,
    firstIntegral : ContinuousItoIntegralOn(measure, filtration, driver, rate, first, horizon),
    secondIntegral : ContinuousItoIntegralOn(measure, filtration, driver, rate, second, horizon))
    returns(almostEverywhere(measure, lambda (sample : Ω):
      forall (time : nonnegativeReal, withinHorizon : time ∈ Set.Icc(0, horizon)),
        first(time, sample) equals second(time, sample))) {
  return MathFin.LocalisationInMeasure.ae_forall_eq_of_tendstoInMeasure(
    firstIntegral.continuousIntegral, secondIntegral.continuousIntegral,
    lambda time, withinHorizon: firstIntegral.approximation(time, withinHorizon.right),
    lambda time, withinHorizon: secondIntegral.approximation(time, withinHorizon.right));
}

proof_theorem ContinuousItoIntegralOn.congr_rate(implicit measure : Measure(Ω),
    implicit filtration : Filtration(nonnegativeReal, sampleSpace),
    implicit driver : fn(nonnegativeReal, Ω) returns(real),
    implicit firstRate : fn(nonnegativeReal, Ω) returns(real),
    implicit secondRate : fn(nonnegativeReal, Ω) returns(real),
    implicit integral : fn(nonnegativeReal, Ω) returns(real), implicit horizon : nonnegativeReal,
    constructed : ContinuousItoIntegralOn(measure, filtration, driver, firstRate, integral, horizon),
    predictableRate : IsStronglyPredictable(filtration, secondRate),
    continuousRate : almostEverywhere(measure, lambda (sample : Ω):
      ContinuousOn(lambda (time : nonnegativeReal): secondRate(time, sample), Set.Icc(0, horizon))),
    sameRate : almostEverywhere(measure, lambda (sample : Ω):
      forall (time : nonnegativeReal, withinHorizon : time ∈ Set.Icc(0, horizon)),
        firstRate(time, sample) equals secondRate(time, sample)))
    returns(ContinuousItoIntegralOn(measure, filtration, driver, secondRate, integral, horizon)) {
  solve sameSums : forall (time : nonnegativeReal, withinHorizon : time <= horizon, index : nat),
    equalAlmostEverywhere(measure, riemannσ(firstRate, time, index, B = driver),
      riemannσ(secondRate, time, index, B = driver))
    from lambda (time : nonnegativeReal, withinHorizon : time <= horizon, index : nat):
      sameRate.mono(lambda sample, rateIdentity: proof {
        solve sameCells : forall (cell : nat, withinRange : cell ∈ Finset.range(index)),
          firstRate(MathFin.unifPart(time, index, cell), sample) *
            (driver(MathFin.unifPart(time, index, cell + 1), sample) -
              driver(MathFin.unifPart(time, index, cell), sample)) equals
          secondRate(MathFin.unifPart(time, index, cell), sample) *
            (driver(MathFin.unifPart(time, index, cell + 1), sample) -
              driver(MathFin.unifPart(time, index, cell), sample))
          from lambda (cell : nat, withinRange : cell ∈ Finset.range(index)): proof {
            solve gridBound : MathFin.unifPart(time, index, cell) <= horizon
              from MathFin.unifPart_le_T(Finset.mem_range.forward(withinRange).le, T = time).trans(withinHorizon);
            return mapEquality(lambda (value : real): value *
              (driver(MathFin.unifPart(time, index, cell + 1), sample) -
                driver(MathFin.unifPart(time, index, cell), sample)),
              rateIdentity(MathFin.unifPart(time, index, cell), both(zero_le, gridBound)));
          };
        return Finset.sum_congr(same(Finset.range(index)), sameCells);
      });
  solve approximation : forall (time : nonnegativeReal, withinHorizon : time <= horizon),
    TendstoInMeasure(measure, riemannσ(secondRate, time, B = driver), atTop, lambda (sample : Ω): integral(time, sample))
    from lambda time, withinHorizon: constructed.approximation(time, withinHorizon).congr_left(
      lambda index: sameSums(time, withinHorizon, index));
  return ContinuousItoIntegralOn(brownian = constructed.brownian,
    predictableRate = predictableRate, continuousRate = continuousRate,
    adaptedIntegral = constructed.adaptedIntegral, continuousIntegral = constructed.continuousIntegral,
    approximation = approximation);
}

proof_theorem riemann_sum_stronglyMeasurable(
    implicit driver : fn(nonnegativeReal, Ω) returns(real),
    implicit rate : fn(nonnegativeReal, Ω) returns(real),
    measurableDriver : (forall time : nonnegativeReal, StronglyMeasurable(lambda (sample : Ω): driver(time, sample))),
    measurableRate : (forall time : nonnegativeReal, StronglyMeasurable(lambda (sample : Ω): rate(time, sample))),
    time : nonnegativeReal, index : nat)
    returns(StronglyMeasurable(riemannσ(rate, time, index, B = driver))) {
  return Finset.stronglyMeasurable_fun_sum(Finset.range(index), lambda cell, withinRange:
    measurableRate(MathFin.unifPart(time, index, cell)).mul(
      measurableDriver(MathFin.unifPart(time, index, cell + 1)).sub(
        measurableDriver(MathFin.unifPart(time, index, cell)))));
}

omit sampleSpace in
proof_theorem riemann_sum_sub_driver(first : fn(nonnegativeReal, Ω) returns(real),
    second : fn(nonnegativeReal, Ω) returns(real), rate : fn(nonnegativeReal, Ω) returns(real),
    time : nonnegativeReal, index : nat, sample : Ω)
    returns(riemannσ(rate, time, index, sample,
      B = lambda (moment : nonnegativeReal, point : Ω): first(moment, point) - second(moment, point)) equals
      riemannσ(rate, time, index, sample, B = first) - riemannσ(rate, time, index, sample, B = second)) {
  const firstCells = lambda (cell : nat): rate(MathFin.unifPart(time, index, cell), sample) *
    (first(MathFin.unifPart(time, index, cell + 1), sample) - first(MathFin.unifPart(time, index, cell), sample));
  const secondCells = lambda (cell : nat): rate(MathFin.unifPart(time, index, cell), sample) *
    (second(MathFin.unifPart(time, index, cell + 1), sample) - second(MathFin.unifPart(time, index, cell), sample));
  solve sameCells : forall (cell : nat, withinRange : cell ∈ Finset.range(index)),
    rate(MathFin.unifPart(time, index, cell), sample) *
      ((first(MathFin.unifPart(time, index, cell + 1), sample) - second(MathFin.unifPart(time, index, cell + 1), sample)) -
        (first(MathFin.unifPart(time, index, cell), sample) - second(MathFin.unifPart(time, index, cell), sample)))
      equals firstCells(cell) - secondCells(cell)
    from lambda cell, withinRange: algebra [];
  solve sameSum : riemannσ(rate, time, index, sample,
      B = lambda (moment : nonnegativeReal, point : Ω): first(moment, point) - second(moment, point))
    equals Finset.sum(Finset.range(index), lambda (cell : nat): firstCells(cell) - secondCells(cell))
    from Finset.sum_congr(same(Finset.range(index)), sameCells);
  solve distribute : Finset.sum(Finset.range(index), lambda (cell : nat): firstCells(cell) - secondCells(cell))
    equals Finset.sum(Finset.range(index), firstCells) - Finset.sum(Finset.range(index), secondCells)
    from Finset.sum_sub_distrib(firstCells, secondCells);
  return chain { sameSum; distribute; };
}

variable {originalMeasure : Measure Ω} [IsProbabilityMeasure originalMeasure]

proof_theorem ItoModel.integral_agrees_with_native(model : ItoModel(originalMeasure),
    implicit horizon : nonnegativeReal, implicit integral : fn(nonnegativeReal, Ω) returns(real),
    constructed : ContinuousItoIntegralOn(originalMeasure, natFiltration(model.measurableBrownian),
      model.brownian, model.volatility, integral, horizon))
    returns(almostEverywhere(originalMeasure, lambda (sample : Ω):
      forall (time : nonnegativeReal, withinHorizon : time ∈ Set.Icc(0, horizon)),
        integral(time, sample) equals MathFin.ItoIntegralLocalised.localItoIntegral(
          horizon, model.measurableBrownian, model.adaptedVolatility, model.continuousVolatility,
          time, sample, μ = originalMeasure))) {
  return MathFin.LocalisationInMeasure.ae_forall_eq_of_tendstoInMeasure(
    constructed.continuousIntegral,
    MathFin.ItoIntegralLocalised.ae_continuousOn_localItoIntegral(model.isBrownian, horizon,
      model.measurableBrownian, model.continuousBrownian, model.adaptedVolatility, model.continuousVolatility),
    lambda time, withinHorizon: constructed.approximation(time, withinHorizon.right),
    lambda time, withinHorizon: MathFin.ItoIntegralLocalised.tendstoInMeasure_riemannσ_localItoIntegral(
      model.isBrownian, horizon, model.measurableBrownian, model.continuousBrownian,
      model.adaptedVolatility, model.continuousVolatility, withinHorizon.right, t = time));
}

#check_proof_axioms ContinuousItoIntegralOn.unique
#check_proof_axioms ContinuousItoIntegralOn.congr_rate
#check_proof_axioms riemann_sum_stronglyMeasurable
#check_proof_axioms riemann_sum_sub_driver
#check_proof_axioms ItoModel.integral_agrees_with_native

end DHT.Stochastic
