module

public import DHT.ItoModel
public import DHT.MeasureChange

@[expose] public section

open FutureProof

noncomputable section

namespace DHT.Stochastic

open MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal
open MathFin.ItoIntegralL2 MathFin.ItoIntegralLocalised

variable {Ω : Type*} [sampleSpace : MeasurableSpace Ω]
  {originalMeasure : Measure Ω} [IsProbabilityMeasure originalMeasure]

fn ItoModel.HarmonicAlong(model : ItoModel(originalMeasure), timePartial : Surface,
    spacePartial : Surface, spaceSecond : Surface, horizon : nonnegativeReal) returns(prop) {
  return almostEverywhere(originalMeasure, lambda (sample : Ω):
    forall (time : nonnegativeReal, withinHorizon : time ∈ Set.Icc(0, horizon)),
      timePartial(time, model.process(horizon, time, sample)) +
        model.drift(time, sample) * spacePartial(time, model.process(horizon, time, sample)) +
        model.volatility(time, sample) ^ 2 / 2 * spaceSecond(time, model.process(horizon, time, sample)) equals 0);
}

fn ItoModel.hDensity(model : ItoModel(originalMeasure), h : Surface,
    horizon : nonnegativeReal, sample : Ω) returns(real) {
  return h(horizon, model.process(horizon, horizon, sample)) / h(0, model.initial);
}

fn ItoModel.transformedMeasure(model : ItoModel(originalMeasure), h : Surface,
    horizon : nonnegativeReal) returns(Measure(Ω)) {
  return MeasureChange.tilt(originalMeasure, lambda (sample : Ω): model.hDensity(h, horizon, sample));
}

fn ItoModel.logarithmicDrift(model : ItoModel(originalMeasure), h : Surface,
    timePartial : Surface, spacePartial : Surface, spaceSecond : Surface,
    horizon : nonnegativeReal, time : nonnegativeReal, sample : Ω) returns(real) {
  const position = model.process(horizon, time, sample);
  return timePartial(time, position) / h(time, position) +
    spacePartial(time, position) / h(time, position) * model.drift(time, sample) +
    (1 / 2) * ((spaceSecond(time, position) / h(time, position) -
      (spacePartial(time, position) / h(time, position)) ^ 2) * model.volatility(time, sample) ^ 2);
}

proof_theorem ItoModel.log_density_process(model : ItoModel(originalMeasure),
    implicit h : Surface, implicit timePartial : Surface, implicit spacePartial : Surface, implicit spaceSecond : Surface,
    regular : SurfaceRegularity(h, timePartial, spacePartial, spaceSecond),
    positive : (forall (time : real, position : real), 0 < h(time, position)), horizon : nonnegativeReal,
    harmonic : model.HarmonicAlong(timePartial, spacePartial, spaceSecond, horizon))
    returns(almostEverywhere(originalMeasure, lambda (sample : Ω):
      forall (time : nonnegativeReal, withinHorizon : time ∈ Set.Icc(0, horizon)),
        Real.log(h(time, model.process(horizon, time, sample))) - Real.log(h(0, model.initial)) equals
          predItoIntegral(horizon, model.measurableBrownian,
            model.logIntegrand_predictable(regular, positive, horizon), time, sample, μ = originalMeasure) -
          (1 / 2) * integral(timeMeasure.restrict(Set.Ioc(0, time)), lambda (moment : nonnegativeReal):
            model.logIntegrand(h, spacePartial, horizon, moment, sample) ^ 2))) {
  const logRegular = regular.logarithm(positive);
  solve formula : almostEverywhere(originalMeasure, lambda (sample : Ω):
    forall (time : nonnegativeReal, withinHorizon : time ∈ Set.Icc(0, horizon)),
      Real.log(h(time, model.process(horizon, time, sample))) equals Real.log(h(0, model.initial)) +
        integral(timeMeasure.restrict(Set.Ioc(0, time)), lambda (moment : nonnegativeReal):
          model.logarithmicDrift(h, timePartial, spacePartial, spaceSecond, horizon, moment, sample)) +
        predItoIntegral(horizon, model.measurableBrownian,
          model.logIntegrand_predictable(regular, positive, horizon), time, sample, μ = originalMeasure))
    from MathFin.ItoFormulaAdapted.ito_formula_adapted_unbounded_process(model.isBrownian,
      horizon, model.measurableBrownian, model.continuousBrownian, model.adaptedVolatility,
      model.continuousVolatility, model.adaptedDrift, model.continuousDrift, model.initial,
      logRegular.timeRule, logRegular.spaceRule, logRegular.curvatureRule,
      logRegular.continuousTimePartial, logRegular.continuousSpacePartial, logRegular.continuousSpaceSecond);
  return formula.and(harmonic).mono(lambda sample, paths, time, withinHorizon: proof {
    solve driftIntegral : integral(timeMeasure.restrict(Set.Ioc(0, time)), lambda (moment : nonnegativeReal):
      model.logarithmicDrift(h, timePartial, spacePartial, spaceSecond, horizon, moment, sample)) equals
        -(1 / 2) * integral(timeMeasure.restrict(Set.Ioc(0, time)), lambda (moment : nonnegativeReal):
          model.logIntegrand(h, spacePartial, horizon, moment, sample) ^ 2)
      from proof {
        solve sameIntegrands : forall (moment : nonnegativeReal, withinTime : moment ∈ Set.Ioc(0, time)),
          model.logarithmicDrift(h, timePartial, spacePartial, spaceSecond, horizon, moment, sample) equals
            -(1 / 2) * model.logIntegrand(h, spacePartial, horizon, moment, sample) ^ 2
          from lambda moment, withinTime: proof {
          const position = model.process(horizon, moment, sample);
          const driftIdentity = logarithmic_ito_drift(h(moment, position), timePartial(moment, position),
            spacePartial(moment, position), spaceSecond(moment, position), model.drift(moment, sample),
            model.volatility(moment, sample), positive(moment, position),
            paths.right(moment, both(zero_le, withinTime.right.trans(withinHorizon.right))));
          return algebra [ItoModel.logarithmicDrift, ItoModel.logIntegrand, driftIdentity];
        };
        return chain {
          setIntegral_congr_fun(measurableSet_Ioc, sameIntegrands);
          integral_const_mul(-(1 / 2), lambda (moment : nonnegativeReal):
            model.logIntegrand(h, spacePartial, horizon, moment, sample) ^ 2);
        };
      };
    return algebra [paths.left(time, withinHorizon), driftIntegral];
  });
}

proof_theorem ItoModel.log_density_terminal(model : ItoModel(originalMeasure),
    implicit h : Surface, implicit timePartial : Surface, implicit spacePartial : Surface, implicit spaceSecond : Surface,
    regular : SurfaceRegularity(h, timePartial, spacePartial, spaceSecond),
    positive : (forall (time : real, position : real), 0 < h(time, position)), horizon : nonnegativeReal,
    harmonic : model.HarmonicAlong(timePartial, spacePartial, spaceSecond, horizon),
    implicit bound : real,
    bounded : forall (time : nonnegativeReal, sample : Ω), |model.logIntegrand(h, spacePartial, horizon, time, sample)| <= bound)
    returns(equalAlmostEverywhere(originalMeasure,
      lambda (sample : Ω): Real.log(h(horizon, model.process(horizon, horizon, sample))) - Real.log(h(0, model.initial)),
      lambda (sample : Ω): MathFin.itoIntPred(model.isBrownian, horizon, model.measurableBrownian,
        model.logIntegrand_predictable(regular, positive, horizon), bounded, sample) -
        (1 / 2) * integral(timeMeasure.restrict(Set.Ioc(0, horizon)), lambda (time : nonnegativeReal):
          model.logIntegrand(h, spacePartial, horizon, time, sample) ^ 2))) {
  return model.log_density_process(regular, positive, horizon, harmonic).and(
    bounded_integral_terminal(model.isBrownian, horizon, model.measurableBrownian, model.continuousBrownian,
      model.logIntegrand_predictable(regular, positive, horizon), model.logIntegrand_continuous(regular, positive, horizon),
      bounded)).mono(lambda sample, identities: chain {
        identities.left(horizon, both(zero_le, le_refl(horizon)));
        mapEquality(lambda (value : real): value - (1 / 2) * integral(timeMeasure.restrict(Set.Ioc(0, horizon)),
          lambda (time : nonnegativeReal): model.logIntegrand(h, spacePartial, horizon, time, sample) ^ 2), identities.right);
      });
}

proof_theorem ItoModel.hDensity_eq_exp(model : ItoModel(originalMeasure),
    implicit h : Surface, implicit timePartial : Surface, implicit spacePartial : Surface, implicit spaceSecond : Surface,
    regular : SurfaceRegularity(h, timePartial, spacePartial, spaceSecond),
    positive : (forall (time : real, position : real), 0 < h(time, position)), horizon : nonnegativeReal,
    harmonic : model.HarmonicAlong(timePartial, spacePartial, spaceSecond, horizon),
    implicit bound : real,
    bounded : forall (time : nonnegativeReal, sample : Ω), |model.logIntegrand(h, spacePartial, horizon, time, sample)| <= bound)
    returns(equalAlmostEverywhere(originalMeasure, lambda (sample : Ω): model.hDensity(h, horizon, sample),
      lambda (sample : Ω): Real.exp(MathFin.itoIntPred(model.isBrownian, horizon, model.measurableBrownian,
        model.logIntegrand_predictable(regular, positive, horizon), bounded, sample) -
        (1 / 2) * integral(timeMeasure.restrict(Set.Ioc(0, horizon)), lambda (time : nonnegativeReal):
          model.logIntegrand(h, spacePartial, horizon, time, sample) ^ 2)))) {
  return model.log_density_terminal(regular, positive, horizon, harmonic, bounded).mono(lambda sample, logIdentity: proof {
    solve ratioExp : Real.exp(Real.log(h(horizon, model.process(horizon, horizon, sample))) - Real.log(h(0, model.initial)))
      equals model.hDensity(h, horizon, sample)
      from derive { rewrite [Real.exp_sub, Real.exp_log(positive(horizon, model.process(horizon, horizon, sample))),
        Real.exp_log(positive(0, model.initial)), ItoModel.hDensity] };
    return chain { reverseEquality(ratioExp); mapEquality(Real.exp, logIdentity); };
  });
}

proof_theorem ItoModel.hDensity_eq_girsanov(model : ItoModel(originalMeasure),
    implicit h : Surface, implicit timePartial : Surface, implicit spacePartial : Surface, implicit spaceSecond : Surface,
    regular : SurfaceRegularity(h, timePartial, spacePartial, spaceSecond),
    positive : (forall (time : real, position : real), 0 < h(time, position)), horizon : nonnegativeReal,
    harmonic : model.HarmonicAlong(timePartial, spacePartial, spaceSecond, horizon),
    implicit bound : real,
    bounded : forall (time : nonnegativeReal, sample : Ω), |model.logIntegrand(h, spacePartial, horizon, time, sample)| <= bound)
    returns(equalAlmostEverywhere(originalMeasure, lambda (sample : Ω): model.hDensity(h, horizon, sample),
      MathFin.ZTpred(model.isBrownian, horizon, model.measurableBrownian,
        negative_predictable(model.logIntegrand_predictable(regular, positive, horizon)), negative_bound(bounded)))) {
  return model.hDensity_eq_exp(regular, positive, horizon, harmonic, bounded).and(
    bounded_density_exp(model.isBrownian, horizon, model.measurableBrownian,
      negative_predictable(model.logIntegrand_predictable(regular, positive, horizon)), negative_bound(bounded))).and(
        bounded_integral_negative(model.isBrownian, horizon, model.measurableBrownian,
          model.logIntegrand_predictable(regular, positive, horizon), bounded)).mono(lambda sample, identities:
            derive { simplify goal [identities.left.left, identities.left.right, identities.right, neg_neg, neg_sq] });
}

proof_theorem ItoModel.hDensity_positive(model : ItoModel(originalMeasure), implicit h : Surface,
    positive : (forall (time : real, position : real), 0 < h(time, position)),
    horizon : nonnegativeReal, sample : Ω) returns(0 < model.hDensity(h, horizon, sample)) {
  return div_pos(positive(horizon, model.process(horizon, horizon, sample)), positive(0, model.initial));
}

proof_theorem ItoModel.hDensity_normalized(model : ItoModel(originalMeasure),
    implicit h : Surface, implicit timePartial : Surface, implicit spacePartial : Surface, implicit spaceSecond : Surface,
    regular : SurfaceRegularity(h, timePartial, spacePartial, spaceSecond),
    positive : (forall (time : real, position : real), 0 < h(time, position)), horizon : nonnegativeReal,
    harmonic : model.HarmonicAlong(timePartial, spacePartial, spaceSecond, horizon),
    implicit bound : real,
    bounded : forall (time : nonnegativeReal, sample : Ω), |model.logIntegrand(h, spacePartial, horizon, time, sample)| <= bound)
    returns(Integrable(lambda (sample : Ω): model.hDensity(h, horizon, sample), originalMeasure) and
      integral(originalMeasure, lambda (sample : Ω): model.hDensity(h, horizon, sample)) equals 1) {
  const negativePredictable = negative_predictable(model.logIntegrand_predictable(regular, positive, horizon));
  const negativeBound = negative_bound(bounded);
  return match (MathFin.exists_approxSeq(model.measurableBrownian, horizon, negativePredictable, negativeBound, μ = originalMeasure)) {
    case witness(approximants, convergence) {
      const sameDensity = model.hDensity_eq_girsanov(regular, positive, horizon, harmonic, bounded);
      solve integrableDensity : Integrable(lambda (sample : Ω): model.hDensity(h, horizon, sample), originalMeasure)
        from MathFin.memLp_ZTpred_one(model.isBrownian, model.measurableBrownian, horizon,
          negativePredictable, negativeBound, approximants, convergence).integrable(le_rfl).congr(sameDensity.symm);
      solve unitMean : integral(originalMeasure, lambda (sample : Ω): model.hDensity(h, horizon, sample)) equals 1
        from chain { integral_congr_ae(sameDensity);
          MathFin.integral_ZTpred_eq_one(model.isBrownian, model.measurableBrownian, horizon,
            negativePredictable, negativeBound, approximants, convergence); };
      return both(integrableDensity, unitMean);
    }
  };
}

proof_theorem ItoModel.transformedMeasure_eq_girsanov(model : ItoModel(originalMeasure),
    implicit h : Surface, implicit timePartial : Surface, implicit spacePartial : Surface, implicit spaceSecond : Surface,
    regular : SurfaceRegularity(h, timePartial, spacePartial, spaceSecond),
    positive : (forall (time : real, position : real), 0 < h(time, position)), horizon : nonnegativeReal,
    harmonic : model.HarmonicAlong(timePartial, spacePartial, spaceSecond, horizon),
    implicit bound : real,
    bounded : forall (time : nonnegativeReal, sample : Ω), |model.logIntegrand(h, spacePartial, horizon, time, sample)| <= bound)
    returns(model.transformedMeasure(h, horizon) equals originalMeasure.withDensity(lambda (sample : Ω):
      ENNReal.ofReal(MathFin.ZTpred(model.isBrownian, horizon, model.measurableBrownian,
        negative_predictable(model.logIntegrand_predictable(regular, positive, horizon)), negative_bound(bounded), sample)))) {
  return withDensity_congr_ae(model.hDensity_eq_girsanov(regular, positive, horizon, harmonic, bounded).mono(
    lambda sample, identity: mapEquality(ENNReal.ofReal, identity)));
}

proof_theorem ItoModel.transformedMeasure_probability(model : ItoModel(originalMeasure),
    implicit h : Surface, implicit timePartial : Surface, implicit spacePartial : Surface, implicit spaceSecond : Surface,
    regular : SurfaceRegularity(h, timePartial, spacePartial, spaceSecond),
    positive : (forall (time : real, position : real), 0 < h(time, position)), horizon : nonnegativeReal,
    harmonic : model.HarmonicAlong(timePartial, spacePartial, spaceSecond, horizon),
    implicit bound : real,
    bounded : forall (time : nonnegativeReal, sample : Ω), |model.logIntegrand(h, spacePartial, horizon, time, sample)| <= bound)
    returns(IsProbabilityMeasure(model.transformedMeasure(h, horizon))) {
  const normalized = model.hDensity_normalized(regular, positive, horizon, harmonic, bounded);
  return MeasureChange.tilt_probability(normalized.left,
    ae_of_all(originalMeasure, lambda sample: model.hDensity_positive(positive, horizon, sample).le), normalized.right);
}

proof_theorem ItoModel.transformedMeasure_equivalent(model : ItoModel(originalMeasure),
    implicit h : Surface, implicit timePartial : Surface, implicit spacePartial : Surface, implicit spaceSecond : Surface,
    regular : SurfaceRegularity(h, timePartial, spacePartial, spaceSecond),
    positive : (forall (time : real, position : real), 0 < h(time, position)), horizon : nonnegativeReal,
    harmonic : model.HarmonicAlong(timePartial, spacePartial, spaceSecond, horizon),
    implicit bound : real,
    bounded : forall (time : nonnegativeReal, sample : Ω), |model.logIntegrand(h, spacePartial, horizon, time, sample)| <= bound)
    returns(Measure.AbsolutelyContinuous(model.transformedMeasure(h, horizon), originalMeasure) and
      Measure.AbsolutelyContinuous(originalMeasure, model.transformedMeasure(h, horizon))) {
  solve forward : Measure.AbsolutelyContinuous(model.transformedMeasure(h, horizon), originalMeasure)
    from MeasureChange.tilt_absolutelyContinuous(originalMeasure, lambda (sample : Ω): model.hDensity(h, horizon, sample));
  solve backward : Measure.AbsolutelyContinuous(originalMeasure, model.transformedMeasure(h, horizon))
    from MeasureChange.original_absolutelyContinuous(
      model.hDensity_normalized(regular, positive, horizon, harmonic, bounded).left.aestronglyMeasurable.aemeasurable,
      ae_of_all(originalMeasure, lambda sample: model.hDensity_positive(positive, horizon, sample)));
  return both(forward, backward);
}

#check_proof_axioms ItoModel.HarmonicAlong
#check_proof_axioms ItoModel.hDensity
#check_proof_axioms ItoModel.transformedMeasure
#check_proof_axioms ItoModel.logarithmicDrift
#check_proof_axioms ItoModel.log_density_process
#check_proof_axioms ItoModel.log_density_terminal
#check_proof_axioms ItoModel.hDensity_eq_exp
#check_proof_axioms ItoModel.hDensity_eq_girsanov
#check_proof_axioms ItoModel.hDensity_positive
#check_proof_axioms ItoModel.hDensity_normalized
#check_proof_axioms ItoModel.transformedMeasure_eq_girsanov
#check_proof_axioms ItoModel.transformedMeasure_probability
#check_proof_axioms ItoModel.transformedMeasure_equivalent

end DHT.Stochastic
