module

public import DHT.ChangeIntegrator

@[expose] public section

open FutureProof

noncomputable section

namespace DHT.Stochastic

open MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal
open MathFin.ItoIntegralL2

variable {Ω : Type*} [sampleSpace : MeasurableSpace Ω]
  {originalMeasure : Measure Ω} [IsProbabilityMeasure originalMeasure]

fn ItoModel.DiffusionAlong(model : ItoModel(originalMeasure), mu : fn(real) returns(real),
    sigma : fn(real) returns(real), horizon : nonnegativeReal) returns(prop) {
  return almostEverywhere(originalMeasure, lambda (sample : Ω):
    forall (time : nonnegativeReal, withinHorizon : time ∈ Set.Icc(0, horizon)),
      model.drift(time, sample) equals mu(model.process(horizon, time, sample)) and
        model.volatility(time, sample) equals sigma(model.process(horizon, time, sample)));
}

fn ItoModel.EquivalentMeasure(model : ItoModel(originalMeasure), h : Surface,
    horizon : nonnegativeReal) returns(prop) {
  return Measure.AbsolutelyContinuous(model.transformedMeasure(h, horizon), originalMeasure) and
    Measure.AbsolutelyContinuous(originalMeasure, model.transformedMeasure(h, horizon));
}

fn ItoModel.DrivenIntegral(model : ItoModel(originalMeasure), sigma : fn(real) returns(real),
    h : Surface, spacePartial : Surface, horizon : nonnegativeReal) returns(prop) {
  return ContinuousItoIntegralOn(model.transformedMeasure(h, horizon), natFiltration(model.measurableBrownian),
    model.transformedBrownian(h, spacePartial, horizon),
    lambda (time : nonnegativeReal, sample : Ω): sigma(model.process(horizon, time, sample)),
    model.transformedIntegral(h, spacePartial, horizon), horizon);
}

fn ItoModel.TransformedEquation(model : ItoModel(originalMeasure), mu : fn(real) returns(real),
    sigma : fn(real) returns(real), h : Surface, spacePartial : Surface,
    horizon : nonnegativeReal) returns(prop) {
  return almostEverywhere(model.transformedMeasure(h, horizon), lambda (sample : Ω):
    forall (time : nonnegativeReal, withinHorizon : time ∈ Set.Icc(0, horizon)),
      model.process(horizon, time, sample) equals model.initial +
        integral(timeMeasure.restrict(Set.Ioc(0, time)), lambda (moment : nonnegativeReal):
          mu(model.process(horizon, moment, sample)) +
            sigma(model.process(horizon, moment, sample)) ^ 2 *
              spacePartial(moment, model.process(horizon, moment, sample)) /
                h(moment, model.process(horizon, moment, sample))) +
        model.transformedIntegral(h, spacePartial, horizon, time, sample));
}

/-- The finite-horizon Doob transform: equivalent measures, a continuous Itô integral
and the transformed path equation. SurfaceRegularity certifies the derivative. -/
struct DoobHTransformOn(model : ItoModel(originalMeasure), mu : fn(real) returns(real),
    sigma : fn(real) returns(real), h : Surface, spacePartial : Surface,
    horizon : nonnegativeReal) returns(prop) {
  equivalent : model.EquivalentMeasure(h, horizon);
  integral : model.DrivenIntegral(sigma, h, spacePartial, horizon);
  equation : model.TransformedEquation(mu, sigma, h, spacePartial, horizon);
}

proof_theorem ItoModel.harmonic_of_backward_equation(model : ItoModel(originalMeasure),
    implicit mu : fn(real) returns(real), implicit sigma : fn(real) returns(real),
    implicit timePartial : Surface, implicit spacePartial : Surface, implicit spaceSecond : Surface,
    implicit horizon : nonnegativeReal, coefficients : model.DiffusionAlong(mu, sigma, horizon),
    backwardEquation : forall (time : real, position : real),
      timePartial(time, position) + mu(position) * spacePartial(time, position) +
        sigma(position) ^ 2 / 2 * spaceSecond(time, position) equals 0)
    returns(model.HarmonicAlong(timePartial, spacePartial, spaceSecond, horizon)) {
  return coefficients.mono(lambda sample, pathCoefficients, time, withinHorizon: proof {
    const identities = pathCoefficients(time, withinHorizon);
    return derive { rewrite [identities.left, identities.right]
      using backwardEquation(time, model.process(horizon, time, sample)) };
  });
}

proof_theorem ItoModel.transformed_diffusion_integral(model : ItoModel(originalMeasure),
    implicit mu : fn(real) returns(real), implicit sigma : fn(real) returns(real),
    implicit h : Surface, implicit timePartial : Surface, implicit spacePartial : Surface, implicit spaceSecond : Surface,
    regular : SurfaceRegularity(h, timePartial, spacePartial, spaceSecond),
    positive : (forall (time : real, position : real), 0 < h(time, position)), horizon : nonnegativeReal,
    harmonic : model.HarmonicAlong(timePartial, spacePartial, spaceSecond, horizon),
    coefficients : model.DiffusionAlong(mu, sigma, horizon), continuousSigma : Continuous(sigma),
    implicit bound : real,
    bounded : forall (time : nonnegativeReal, sample : Ω), |model.logIntegrand(h, spacePartial, horizon, time, sample)| <= bound)
    returns(model.DrivenIntegral(sigma, h, spacePartial, horizon)) {
  const dominated = MeasureChange.tilt_absolutelyContinuous(originalMeasure, model.hDensity(h, horizon));
  solve predictableSigma : IsStronglyPredictable(natFiltration(model.measurableBrownian),
    lambda (time : nonnegativeReal, sample : Ω): sigma(model.process(horizon, time, sample)))
    from MathFin.ItoFormulaAdapted.comp_time_localItoProcess_isStronglyPredictable(
      model.isBrownian, horizon, model.measurableBrownian, model.continuousBrownian,
      model.adaptedVolatility, model.continuousVolatility, model.adaptedDrift,
      model.continuousDrift, model.initial, continuousSigma.comp(continuous_snd),
      g = lambda (time : real, position : real): sigma(position));
  solve continuousSigmaPaths : almostEverywhere(model.transformedMeasure(h, horizon), lambda (sample : Ω):
    ContinuousOn(lambda (time : nonnegativeReal): sigma(model.process(horizon, time, sample)), Set.Icc(0, horizon)))
    from dominated.ae_le(model.process_continuous(horizon).mono(
      lambda sample, continuousProcess: continuousSigma.comp_continuousOn(continuousProcess)));
  solve sameRate : almostEverywhere(model.transformedMeasure(h, horizon), lambda (sample : Ω):
    forall (time : nonnegativeReal, withinHorizon : time ∈ Set.Icc(0, horizon)),
      model.volatility(time, sample) equals sigma(model.process(horizon, time, sample)))
    from dominated.ae_le(coefficients.mono(lambda sample, pathCoefficients, time, withinHorizon:
      pathCoefficients(time, withinHorizon).right));
  return model.transformedIntegral_isItoIntegral(regular, positive, horizon, harmonic, bounded).congr_rate(
    predictableSigma, continuousSigmaPaths, sameRate);
}

proof_theorem ItoModel.transformed_diffusion_equation(model : ItoModel(originalMeasure),
    implicit mu : fn(real) returns(real), implicit sigma : fn(real) returns(real),
    implicit h : Surface, implicit timePartial : Surface, implicit spacePartial : Surface, implicit spaceSecond : Surface,
    regular : SurfaceRegularity(h, timePartial, spacePartial, spaceSecond),
    positive : (forall (time : real, position : real), 0 < h(time, position)), horizon : nonnegativeReal,
    coefficients : model.DiffusionAlong(mu, sigma, horizon))
    returns(model.TransformedEquation(mu, sigma, h, spacePartial, horizon)) {
  const dominated = MeasureChange.tilt_absolutelyContinuous(originalMeasure, model.hDensity(h, horizon));
  return model.transformed_process_equation(regular, positive, horizon).and(dominated.ae_le(coefficients)).mono(
    lambda sample, paths, time, withinHorizon: proof {
      solve sameDrift : integral(timeMeasure.restrict(Set.Ioc(0, time)), lambda (moment : nonnegativeReal):
        model.drift(moment, sample) + model.driftCorrection(h, spacePartial, horizon, moment, sample)) equals
          integral(timeMeasure.restrict(Set.Ioc(0, time)), lambda (moment : nonnegativeReal):
            mu(model.process(horizon, moment, sample)) + sigma(model.process(horizon, moment, sample)) ^ 2 *
              spacePartial(moment, model.process(horizon, moment, sample)) / h(moment, model.process(horizon, moment, sample)))
        from setIntegral_congr_fun(measurableSet_Ioc, lambda moment, withinTime: proof {
          const identities = paths.right(moment, both(zero_le, withinTime.right.trans(withinHorizon.right)));
          return algebra [ItoModel.driftCorrection, ItoModel.logIntegrand, identities.left, identities.right];
        });
      return chain { paths.left(time, withinHorizon);
        mapEquality(lambda (drift : real): model.initial + drift +
          model.transformedIntegral(h, spacePartial, horizon, time, sample), sameDrift); };
    });
}

proof_theorem ItoModel.doob_h_transform(model : ItoModel(originalMeasure),
    implicit mu : fn(real) returns(real), implicit sigma : fn(real) returns(real),
    implicit h : Surface, implicit timePartial : Surface, implicit spacePartial : Surface, implicit spaceSecond : Surface,
    regular : SurfaceRegularity(h, timePartial, spacePartial, spaceSecond),
    positive : (forall (time : real, position : real), 0 < h(time, position)), horizon : nonnegativeReal,
    coefficients : model.DiffusionAlong(mu, sigma, horizon), continuousSigma : Continuous(sigma),
    backwardEquation : (forall (time : real, position : real),
      timePartial(time, position) + mu(position) * spacePartial(time, position) +
        sigma(position) ^ 2 / 2 * spaceSecond(time, position) equals 0),
    implicit bound : real,
    bounded : forall (time : nonnegativeReal, sample : Ω), |model.logIntegrand(h, spacePartial, horizon, time, sample)| <= bound)
    returns(DoobHTransformOn(model, mu, sigma, h, spacePartial, horizon)) {
  solve harmonic : model.HarmonicAlong(timePartial, spacePartial, spaceSecond, horizon)
    from model.harmonic_of_backward_equation(coefficients, backwardEquation);
  solve equivalent : model.EquivalentMeasure(h, horizon)
    from model.transformedMeasure_equivalent(regular, positive, horizon, harmonic, bounded);
  solve integral : model.DrivenIntegral(sigma, h, spacePartial, horizon)
    from model.transformed_diffusion_integral(regular, positive, horizon, harmonic, coefficients, continuousSigma, bounded);
  solve equation : model.TransformedEquation(mu, sigma, h, spacePartial, horizon)
    from model.transformed_diffusion_equation(regular, positive, horizon, coefficients);
  return DoobHTransformOn(equivalent = equivalent, integral = integral, equation = equation);
}

#check_proof_axioms ItoModel.DiffusionAlong
#check_proof_axioms ItoModel.EquivalentMeasure
#check_proof_axioms ItoModel.DrivenIntegral
#check_proof_axioms ItoModel.TransformedEquation
#check_proof_axioms ItoModel.harmonic_of_backward_equation
#check_proof_axioms ItoModel.transformed_diffusion_integral
#check_proof_axioms ItoModel.transformed_diffusion_equation
#check_proof_axioms ItoModel.doob_h_transform

end DHT.Stochastic
