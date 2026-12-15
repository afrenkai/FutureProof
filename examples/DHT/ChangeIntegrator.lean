module

public import DHT.ContinuousIntegral

@[expose] public section

open FutureProof

noncomputable section

namespace DHT.Stochastic

open MeasureTheory ProbabilityTheory Filter Topology
open scoped NNReal ENNReal
open MathFin.ItoIntegralL2 MathFin.ItoIntegralRiemannBridge

variable {Ω : Type*} [sampleSpace : MeasurableSpace Ω]
  {originalMeasure : Measure Ω} [IsProbabilityMeasure originalMeasure]

fn ItoModel.originalIntegral(model : ItoModel(originalMeasure), horizon : nonnegativeReal,
    time : nonnegativeReal, sample : Ω) returns(real) {
  return MathFin.ItoIntegralLocalised.localItoIntegral(horizon,
    model.measurableBrownian, model.adaptedVolatility, model.continuousVolatility, time, sample, μ = originalMeasure);
}

fn ItoModel.driftCorrection(model : ItoModel(originalMeasure), h : Surface, spacePartial : Surface,
    horizon : nonnegativeReal, time : nonnegativeReal, sample : Ω) returns(real) {
  return model.volatility(time, sample) * model.logIntegrand(h, spacePartial, horizon, time, sample);
}

fn ItoModel.transformedIntegral(model : ItoModel(originalMeasure), h : Surface, spacePartial : Surface,
    horizon : nonnegativeReal, time : nonnegativeReal, sample : Ω) returns(real) {
  return model.originalIntegral(horizon, time, sample) - integral(timeMeasure.restrict(Set.Ioc(0, time)),
    lambda (moment : nonnegativeReal): model.driftCorrection(h, spacePartial, horizon, moment, sample));
}

proof_theorem ItoModel.volatility_predictable(model : ItoModel(originalMeasure))
    returns(IsStronglyPredictable(natFiltration(model.measurableBrownian), model.volatility)) {
  return StronglyAdapted.isStronglyPredictable_of_leftContinuous(model.adaptedVolatility,
    lambda sample, time: (model.continuousVolatility(sample).continuousWithinAt :
      ContinuousWithinAt(lambda (moment : nonnegativeReal): model.volatility(moment, sample), Set.Iio(time), time)));
}

proof_theorem ItoModel.driftCorrection_predictable(model : ItoModel(originalMeasure),
    implicit h : Surface, implicit timePartial : Surface, implicit spacePartial : Surface, implicit spaceSecond : Surface,
    regular : SurfaceRegularity(h, timePartial, spacePartial, spaceSecond),
    positive : (forall (time : real, position : real), 0 < h(time, position)), horizon : nonnegativeReal)
    returns(IsStronglyPredictable(natFiltration(model.measurableBrownian),
      lambda (time : nonnegativeReal, sample : Ω): model.driftCorrection(h, spacePartial, horizon, time, sample))) {
  return model.volatility_predictable.mul(model.logIntegrand_predictable(regular, positive, horizon));
}

proof_theorem ItoModel.transformedIntegral_adapted(model : ItoModel(originalMeasure),
    implicit h : Surface, implicit timePartial : Surface, implicit spacePartial : Surface, implicit spaceSecond : Surface,
    regular : SurfaceRegularity(h, timePartial, spacePartial, spaceSecond),
    positive : (forall (time : real, position : real), 0 < h(time, position)), horizon : nonnegativeReal)
    returns(StronglyAdapted(natFiltration(model.measurableBrownian),
      lambda (time : nonnegativeReal, sample : Ω): model.transformedIntegral(h, spacePartial, horizon, time, sample))) {
  return MathFin.ItoIntegralLocalised.isStronglyPredictable_localItoIntegral(model.isBrownian, horizon,
    model.measurableBrownian, model.continuousBrownian, model.adaptedVolatility,
    model.continuousVolatility).stronglyAdapted.sub(
      predictable_integral_adapted(model.driftCorrection_predictable(regular, positive, horizon)));
}

proof_theorem ItoModel.transformedIntegral_continuous(model : ItoModel(originalMeasure),
    implicit h : Surface, implicit timePartial : Surface, implicit spacePartial : Surface, implicit spaceSecond : Surface,
    regular : SurfaceRegularity(h, timePartial, spacePartial, spaceSecond),
    positive : (forall (time : real, position : real), 0 < h(time, position)), horizon : nonnegativeReal)
    returns(almostEverywhere(model.transformedMeasure(h, horizon), lambda (sample : Ω):
      ContinuousOn(lambda (time : nonnegativeReal): model.transformedIntegral(h, spacePartial, horizon, time, sample),
        Set.Icc(0, horizon)))) {
  return MeasureChange.tilt_absolutelyContinuous(originalMeasure, model.hDensity(h, horizon)).ae_le(
    MathFin.ItoIntegralLocalised.ae_continuousOn_localItoIntegral(model.isBrownian, horizon,
      model.measurableBrownian, model.continuousBrownian, model.adaptedVolatility,
      model.continuousVolatility).and(model.logIntegrand_continuous(regular, positive, horizon)).mono(
        lambda sample, paths: paths.left.sub(MathFin.ItoFormulaAdapted.continuousOn_driftPath(
          model.continuousVolatility(sample).continuousOn.mul(paths.right)))));
}

proof_theorem ItoModel.transformedIntegral_approximation(model : ItoModel(originalMeasure),
    implicit h : Surface, implicit timePartial : Surface, implicit spacePartial : Surface, implicit spaceSecond : Surface,
    regular : SurfaceRegularity(h, timePartial, spacePartial, spaceSecond),
    positive : (forall (time : real, position : real), 0 < h(time, position)), horizon : nonnegativeReal,
    harmonic : model.HarmonicAlong(timePartial, spacePartial, spaceSecond, horizon),
    implicit bound : real,
    bounded : (forall (time : nonnegativeReal, sample : Ω), |model.logIntegrand(h, spacePartial, horizon, time, sample)| <= bound),
    implicit time : nonnegativeReal, withinHorizon : time <= horizon)
    returns(TendstoInMeasure(model.transformedMeasure(h, horizon),
      riemannσ(model.volatility, time, B = model.transformedBrownian(h, spacePartial, horizon)),
      atTop, lambda (sample : Ω): model.transformedIntegral(h, spacePartial, horizon, time, sample))) {
  const changed = model.transformedMeasure(h, horizon);
  const theta = model.logIntegrand(h, spacePartial, horizon);
  const primitive = lambda (stop : nonnegativeReal, sample : Ω): integral(timeMeasure.restrict(Set.Ioc(0, stop)),
    lambda (moment : nonnegativeReal): theta(moment, sample));
  solve changedProbability : IsProbabilityMeasure(changed)
    from model.transformedMeasure_probability(regular, positive, horizon, harmonic, bounded);
  return using(changedProbability) proof {
    solve dominated : Measure.AbsolutelyContinuous(changed, originalMeasure)
      from MeasureChange.tilt_absolutelyContinuous(originalMeasure, model.hDensity(h, horizon));
    solve measurableRate : forall moment : nonnegativeReal, StronglyMeasurable(lambda (sample : Ω): model.volatility(moment, sample))
      from lambda moment: model.adaptedVolatility(moment).mono(natFiltration(model.measurableBrownian).le(moment));
    solve measurableBrownian : forall moment : nonnegativeReal, StronglyMeasurable(lambda (sample : Ω): model.brownian(moment, sample))
      from lambda moment: model.measurableBrownian(moment).stronglyMeasurable;
    const adaptedPrimitive = predictable_integral_adapted(model.logIntegrand_predictable(regular, positive, horizon));
    solve measurablePrimitive : forall moment : nonnegativeReal, StronglyMeasurable(lambda (sample : Ω): primitive(moment, sample))
      from lambda moment: adaptedPrimitive(moment).mono(natFiltration(model.measurableBrownian).le(moment));
    solve measurableOriginal : forall index : nat, AEStronglyMeasurable(riemannσ(model.volatility, time, index, B = model.brownian), changed)
      from lambda index: riemann_sum_stronglyMeasurable(measurableBrownian, measurableRate, time, index).aestronglyMeasurable(μ = changed);
    solve measurableDrift : forall index : nat, AEStronglyMeasurable(riemannσ(model.volatility, time, index, B = primitive), changed)
      from lambda index: riemann_sum_stronglyMeasurable(measurablePrimitive, measurableRate, time, index).aestronglyMeasurable(μ = changed);
    const originalConverges = convergence_in_measure_transfer(dominated, measurableOriginal,
      MathFin.ItoIntegralLocalised.tendstoInMeasure_riemannσ_localItoIntegral(model.isBrownian, horizon,
        model.measurableBrownian, model.continuousBrownian, model.adaptedVolatility, model.continuousVolatility, withinHorizon));
    solve driftPointwise : almostEverywhere(changed, lambda (sample : Ω):
      Tendsto(lambda (index : nat): riemannσ(model.volatility, time, index, sample, B = primitive),
        atTop, nhds(integral(timeMeasure.restrict(Set.Ioc(0, time)), lambda (moment : nonnegativeReal):
          model.driftCorrection(h, spacePartial, horizon, moment, sample)))))
      from dominated.ae_le(model.logIntegrand_continuous(regular, positive, horizon).mono(lambda sample, continuousLog:
        weighted_drift_riemann_limit(continuousLog.mono(Set.Icc_subset_Icc_right(withinHorizon)),
          model.continuousVolatility(sample).continuousOn)));
    const driftConverges = tendstoInMeasure_of_tendsto_ae(measurableDrift, driftPointwise);
    const difference = convergence_in_measure_sub(measurableOriginal, measurableDrift, originalConverges, driftConverges);
    solve sameSums : riemannσ(model.volatility, time, B = model.transformedBrownian(h, spacePartial, horizon)) equals
      (lambda (index : nat, sample : Ω): riemannσ(model.volatility, time, index, sample, B = model.brownian) -
        riemannσ(model.volatility, time, index, sample, B = primitive))
      from functionEquality(lambda index: functionEquality(lambda sample:
        riemann_sum_sub_driver(model.brownian, primitive, model.volatility, time, index, sample)));
    return substitute(lambda (sums : fn(nat, Ω) returns(real)):
      TendstoInMeasure(changed, sums, atTop,
        lambda (sample : Ω): model.transformedIntegral(h, spacePartial, horizon, time, sample)),
      reverseEquality(sameSums), difference);
  };
}

proof_theorem ItoModel.transformedIntegral_isItoIntegral(model : ItoModel(originalMeasure),
    implicit h : Surface, implicit timePartial : Surface, implicit spacePartial : Surface, implicit spaceSecond : Surface,
    regular : SurfaceRegularity(h, timePartial, spacePartial, spaceSecond),
    positive : (forall (time : real, position : real), 0 < h(time, position)), horizon : nonnegativeReal,
    harmonic : model.HarmonicAlong(timePartial, spacePartial, spaceSecond, horizon),
    implicit bound : real,
    bounded : (forall (time : nonnegativeReal, sample : Ω), |model.logIntegrand(h, spacePartial, horizon, time, sample)| <= bound))
    returns(ContinuousItoIntegralOn(model.transformedMeasure(h, horizon), natFiltration(model.measurableBrownian),
      model.transformedBrownian(h, spacePartial, horizon), model.volatility,
      lambda (time : nonnegativeReal, sample : Ω): model.transformedIntegral(h, spacePartial, horizon, time, sample), horizon)) {
  return ContinuousItoIntegralOn(
    brownian = model.transformedBrownian_isBrownian(regular, positive, horizon, harmonic, bounded),
    predictableRate = model.volatility_predictable,
    continuousRate = ae_of_all(model.transformedMeasure(h, horizon),
      lambda sample: model.continuousVolatility(sample).continuousOn),
    adaptedIntegral = model.transformedIntegral_adapted(regular, positive, horizon),
    continuousIntegral = model.transformedIntegral_continuous(regular, positive, horizon),
    approximation = lambda time, withinHorizon:
      model.transformedIntegral_approximation(regular, positive, horizon, harmonic, bounded, withinHorizon, time = time));
}

proof_theorem ItoModel.transformed_process_equation(model : ItoModel(originalMeasure),
    implicit h : Surface, implicit timePartial : Surface, implicit spacePartial : Surface, implicit spaceSecond : Surface,
    regular : SurfaceRegularity(h, timePartial, spacePartial, spaceSecond),
    positive : (forall (time : real, position : real), 0 < h(time, position)), horizon : nonnegativeReal)
    returns(almostEverywhere(model.transformedMeasure(h, horizon), lambda (sample : Ω):
      forall (time : nonnegativeReal, withinHorizon : time ∈ Set.Icc(0, horizon)),
        model.process(horizon, time, sample) equals model.initial +
          integral(timeMeasure.restrict(Set.Ioc(0, time)), lambda (moment : nonnegativeReal):
            model.drift(moment, sample) + model.driftCorrection(h, spacePartial, horizon, moment, sample)) +
          model.transformedIntegral(h, spacePartial, horizon, time, sample))) {
  return MeasureChange.tilt_absolutelyContinuous(originalMeasure, model.hDensity(h, horizon)).ae_le(
    model.logIntegrand_continuous(regular, positive, horizon).mono(lambda sample, continuousLog, time, withinHorizon: proof {
      const continuousCorrection = model.continuousVolatility(sample).continuousOn.mul(continuousLog);
      const integrableDrift = integrable_time_of_continuousOn(model.continuousDrift(sample).continuousOn(s = Set.Icc(0, time)));
      solve integrableCorrection : Integrable(lambda (moment : nonnegativeReal):
        model.driftCorrection(h, spacePartial, horizon, moment, sample), timeMeasure.restrict(Set.Ioc(0, time)))
        from integrable_time_of_continuousOn(continuousCorrection.mono(Set.Icc_subset_Icc_right(withinHorizon.right)));
      const splitIntegral = integral_add(integrableDrift, integrableCorrection);
      return algebra [ItoModel.process, MathFin.ItoFormulaAdapted.localItoProcess, MathFin.AdaptedDrift.driftPath,
        ItoModel.originalIntegral, ItoModel.transformedIntegral, splitIntegral];
    }));
}

#check_proof_axioms ItoModel.originalIntegral
#check_proof_axioms ItoModel.driftCorrection
#check_proof_axioms ItoModel.transformedIntegral
#check_proof_axioms ItoModel.volatility_predictable
#check_proof_axioms ItoModel.driftCorrection_predictable
#check_proof_axioms ItoModel.transformedIntegral_adapted
#check_proof_axioms ItoModel.transformedIntegral_continuous
#check_proof_axioms ItoModel.transformedIntegral_approximation
#check_proof_axioms ItoModel.transformedIntegral_isItoIntegral
#check_proof_axioms ItoModel.transformed_process_equation

end DHT.Stochastic
