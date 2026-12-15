module

public import FutureProof.Math.Measure
public import MathFin.Foundations.GirsanovPredictableTheta
public import MathFin.Foundations.ItoIntegralLocalisedPredictable

@[expose] public section

namespace DHT.Stochastic

open MeasureTheory ProbabilityTheory FutureProof
open scoped NNReal ENNReal
open MathFin.ItoIntegralL2 MathFin.ItoIntegralBrownian MathFin.ItoIntegralProcessGeneral
  MathFin.ItoIntegralProcessContinuousModification MathFin.ItoIntegralLocalised
  MathFin.ItoIntegralPredictable

variable {Ω : Type*} [sampleSpace : MeasurableSpace Ω]
  {originalMeasure : Measure Ω} [IsProbabilityMeasure originalMeasure]
  {brownian : ℝ≥0 → Ω → ℝ}

proof_theorem bounded_integral_terminal(
    isBrownian : IsPreBrownianReal(brownian, originalMeasure), horizon : nonnegativeReal,
    measurableBrownian : forall (time : nonnegativeReal), Measurable(brownian(time)),
    continuousBrownian : forall (sample : Ω), Continuous(lambda (time : nonnegativeReal): brownian(time, sample)),
    implicit integrand : fn(nonnegativeReal, Ω) returns(real),
    predictable : IsStronglyPredictable(natFiltration(measurableBrownian), integrand),
    continuousIntegrand : almostEverywhere(originalMeasure, lambda (sample : Ω):
      ContinuousOn(lambda (time : nonnegativeReal): integrand(time, sample), Set.Icc(0, horizon))),
    implicit bound : real,
    bounded : forall (time : nonnegativeReal, sample : Ω), abs(integrand(time, sample)) <= bound)
    returns(equalAlmostEverywhere(originalMeasure,
      predItoIntegral(horizon, measurableBrownian, predictable, horizon, μ = originalMeasure),
      MathFin.itoIntPred(isBrownian, horizon, measurableBrownian, predictable, bounded))) {
  const integrandClass = MathFin.processToLpPredictable(
    horizon, measurableBrownian, predictable, bounded, μ = originalMeasure);
  const continuousIntegral = itoContinuousMod(horizon, measurableBrownian, integrandClass, horizon);
  const sums = lambda (partitions : nat): MathFin.ItoIntegralRiemannBridge.riemannσ(
    integrand, horizon, partitions, B = brownian);
  solve localizedLimit : TendstoInMeasure(originalMeasure, sums, Filter.atTop,
      predItoIntegral(horizon, measurableBrownian, predictable, horizon, μ = originalMeasure))
    from tendstoInMeasure_riemannσ_predItoIntegral(isBrownian, horizon, measurableBrownian,
      continuousBrownian, predictable, continuousIntegrand, le_rfl);
  solve boundedLimit : TendstoInMeasure(originalMeasure, sums, Filter.atTop, continuousIntegral)
    from tendstoInMeasure_riemannσ_of_predictable(isBrownian, horizon, measurableBrownian,
      continuousBrownian, predictable, continuousIntegrand, bounded, le_rfl);
  solve sameLimit : equalAlmostEverywhere(originalMeasure,
      predItoIntegral(horizon, measurableBrownian, predictable, horizon, μ = originalMeasure),
      continuousIntegral)
    from tendstoInMeasure_ae_unique(localizedLimit, boundedLimit);
  solve canonical : equalAlmostEverywhere(originalMeasure, continuousIntegral,
      MathFin.itoIntPred(isBrownian, horizon, measurableBrownian, predictable, bounded))
    from substitute(
      lambda (integral : Lp(real, 2, originalMeasure)):
        equalAlmostEverywhere(originalMeasure, continuousIntegral, integral),
      itoProcessCLM_terminal_eq(isBrownian, horizon, measurableBrownian, integrandClass),
      itoContinuousMod_modification(isBrownian, horizon, measurableBrownian,
        continuousBrownian, integrandClass, le_rfl));
  return chain { sameLimit; canonical; };
}

proof_theorem negative_predictable(
    implicit measurableBrownian : (forall time : nonnegativeReal, Measurable(lambda (sample : Ω): brownian(time, sample))),
    implicit integrand : fn(nonnegativeReal, Ω) returns(real),
    predictable : IsStronglyPredictable(natFiltration(measurableBrownian), integrand))
    returns(IsStronglyPredictable(natFiltration(measurableBrownian),
      lambda (time : nonnegativeReal, sample : Ω): -integrand(time, sample))) {
  return continuous_neg.comp_stronglyMeasurable(predictable);
}

proof_theorem negative_bound(implicit integrand : fn(nonnegativeReal, Ω) returns(real),
    implicit bound : real,
    bounded : forall (time : nonnegativeReal, sample : Ω), |integrand(time, sample)| <= bound)
    returns(forall (time : nonnegativeReal, sample : Ω), |-integrand(time, sample)| <= bound) {
  return lambda time, sample: derive { rewrite [abs_neg] using bounded(time, sample) };
}

proof_theorem bounded_integral_negative(
    isBrownian : IsPreBrownianReal(brownian, originalMeasure), horizon : nonnegativeReal,
    measurableBrownian : (forall time : nonnegativeReal, Measurable(lambda (sample : Ω): brownian(time, sample))),
    implicit integrand : fn(nonnegativeReal, Ω) returns(real),
    predictable : IsStronglyPredictable(natFiltration(measurableBrownian), integrand),
    implicit bound : real,
    bounded : forall (time : nonnegativeReal, sample : Ω), |integrand(time, sample)| <= bound)
    returns(equalAlmostEverywhere(originalMeasure,
      MathFin.itoIntPred(isBrownian, horizon, measurableBrownian, negative_predictable(predictable), negative_bound(bounded)),
      lambda (sample : Ω): -MathFin.itoIntPred(isBrownian, horizon, measurableBrownian, predictable, bounded, sample))) {
  const integrandClass = MathFin.processToLpPredictable(horizon, measurableBrownian, predictable, bounded, μ = originalMeasure);
  solve negativeClass : MathFin.processToLpPredictable(horizon, measurableBrownian,
    negative_predictable(predictable), negative_bound(bounded), μ = originalMeasure) equals -integrandClass
    from Lp.ext(MathFin.processToLpPredictable_coeFn(horizon, measurableBrownian,
      negative_predictable(predictable), negative_bound(bounded), μ = originalMeasure).and(
        Lp.coeFn_neg(integrandClass)).and(MathFin.processToLpPredictable_coeFn(
          horizon, measurableBrownian, predictable, bounded, μ = originalMeasure)).mono(lambda point, values:
            chain { values.left.left;
              mapEquality(lambda (value : real): -value, reverseEquality(values.right));
              reverseEquality(values.left.right); }));
  return derive { rewrite [MathFin.itoIntPred, negativeClass, map_neg]
    using Lp.coeFn_neg(MathFin.ItoIntegralCLM.itoIntegralCLM_T(isBrownian, horizon, measurableBrownian, integrandClass)) };
}

proof_theorem bounded_density_exp(
    isBrownian : IsPreBrownianReal(brownian, originalMeasure), horizon : nonnegativeReal,
    measurableBrownian : (forall time : nonnegativeReal, Measurable(lambda (sample : Ω): brownian(time, sample))),
    implicit integrand : fn(nonnegativeReal, Ω) returns(real),
    predictable : IsStronglyPredictable(natFiltration(measurableBrownian), integrand),
    implicit bound : real,
    bounded : forall (time : nonnegativeReal, sample : Ω), |integrand(time, sample)| <= bound)
    returns(equalAlmostEverywhere(originalMeasure,
      MathFin.ZTpred(isBrownian, horizon, measurableBrownian, predictable, bounded),
      lambda (sample : Ω): Real.exp(
        -MathFin.itoIntPred(isBrownian, horizon, measurableBrownian, predictable, bounded, sample) -
          (1 / 2) * integral(timeMeasure.restrict(Set.Ioc(0, horizon)),
            lambda (time : nonnegativeReal): integrand(time, sample) ^ 2)))) {
  return MathFin.processToLpPredictable_ae_slice(horizon, measurableBrownian, predictable, bounded,
    μ = originalMeasure).mono(lambda sample, representative: proof {
      solve quadratic : integral(timeMeasure.restrict(Set.Ioc(0, horizon)), lambda (time : nonnegativeReal):
        MathFin.processToLpPredictable(horizon, measurableBrownian, predictable, bounded,
          tuple(time, sample), μ = originalMeasure) ^ 2) equals
          integral(timeMeasure.restrict(Set.Ioc(0, horizon)), lambda (time : nonnegativeReal): integrand(time, sample) ^ 2)
        from integral_congr_ae(representative.mono(lambda time, atTime:
          mapEquality(lambda (value : real): value ^ 2, atTime)));
      return derive { simplify goal [MathFin.ZTpred, MathFin.contDoleansExp, quadratic, one_div] };
    });
}

proof_theorem predictable_integral_adapted(
    implicit filtration : Filtration(nonnegativeReal, sampleSpace),
    implicit integrand : fn(nonnegativeReal, Ω) returns(real),
    predictable : IsStronglyPredictable(filtration, integrand))
    returns(StronglyAdapted(filtration, lambda (time : nonnegativeReal, sample : Ω):
      integral(timeMeasure.restrict(Set.Ioc(0, time)), lambda (moment : nonnegativeReal): integrand(moment, sample)))) {
  return lambda time: using(filtration(time)) proof {
    solve clampMeasurable : Measurable(lambda (point : tuple[nonnegativeReal, Ω]):
      tuple((Subtype.mk(min(point.fst, time), min_le_right(point.fst, time)) : Set.Iic(time)), point.snd))
      from continuous_id.min(continuous_const).measurable.comp(measurable_fst).subtype_mk(
        h = lambda (point : tuple[nonnegativeReal, Ω]): min_le_right(point.fst, time)).prodMk(measurable_snd);
    solve jointly : StronglyMeasurable(lambda (point : tuple[nonnegativeReal, Ω]): integrand(min(point.fst, time), point.snd))
      from predictable.isStronglyProgressive(time).comp_measurable(clampMeasurable);
    const integralMeasurable = jointly.integral_prod_left'(μ = timeMeasure.restrict(Set.Ioc(0, time)));
    solve sameIntegral : (lambda (sample : Ω): integral(timeMeasure.restrict(Set.Ioc(0, time)),
      lambda (moment : nonnegativeReal): integrand(min(moment, time), sample))) equals
        (lambda (sample : Ω): integral(timeMeasure.restrict(Set.Ioc(0, time)),
          lambda (moment : nonnegativeReal): integrand(moment, sample)))
      from functionEquality(lambda sample: setIntegral_congr_fun(measurableSet_Ioc,
        lambda moment, withinTime: mapEquality(lambda (stop : nonnegativeReal): integrand(stop, sample),
          min_eq_left(withinTime.right))));
    return substitute(lambda (path : fn(Ω) returns(real)): StronglyMeasurable(path), sameIntegral, integralMeasurable);
  };
}

proof_theorem bounded_brownian_shift(horizon : nonnegativeReal,
    measurableBrownian : (forall time : nonnegativeReal, Measurable(lambda (sample : Ω): brownian(time, sample))),
    implicit integrand : fn(nonnegativeReal, Ω) returns(real),
    predictable : IsStronglyPredictable(natFiltration(measurableBrownian), integrand),
    implicit bound : real,
    bounded : (forall (time : nonnegativeReal, sample : Ω), |integrand(time, sample)| <= bound),
    implicit time : nonnegativeReal, withinHorizon : time <= horizon)
    returns(equalAlmostEverywhere(originalMeasure,
      MathFin.BthetaPred(horizon, measurableBrownian, negative_predictable(predictable), negative_bound(bounded), time,
        μ = originalMeasure), lambda (sample : Ω): brownian(time, sample) -
          integral(timeMeasure.restrict(Set.Ioc(0, time)), lambda (moment : nonnegativeReal): integrand(moment, sample)))) {
  const negativeClass = MathFin.processToLpPredictable(horizon, measurableBrownian,
    negative_predictable(predictable), negative_bound(bounded), μ = originalMeasure);
  return driftContinuousMod_eq_setIntegral(horizon, measurableBrownian, negativeClass, withinHorizon,
    μ = originalMeasure).and(MathFin.processToLpPredictable_ae_slice(horizon, measurableBrownian,
      negative_predictable(predictable), negative_bound(bounded), μ = originalMeasure)).mono(lambda sample, values: proof {
        solve integrated : integral(timeMeasure.restrict(Set.Ioc(0, time)),
          lambda (moment : nonnegativeReal): negativeClass(tuple(moment, sample))) equals
            integral(timeMeasure.restrict(Set.Ioc(0, time)), lambda (moment : nonnegativeReal): -integrand(moment, sample))
          from integral_congr_ae(ae_restrict_of_ae_restrict_of_subset(Set.Ioc_subset_Ioc_right(withinHorizon), values.right));
        return chain {
          mapEquality(lambda (drift : real): brownian(time, sample) + drift, values.left);
          mapEquality(lambda (drift : real): brownian(time, sample) + drift, integrated);
          mapEquality(lambda (drift : real): brownian(time, sample) + drift,
            integral_neg(lambda (moment : nonnegativeReal): integrand(moment, sample)));
          reverseEquality(sub_eq_add_neg(brownian(time, sample), integral(timeMeasure.restrict(Set.Ioc(0, time)),
            lambda (moment : nonnegativeReal): integrand(moment, sample))));
        };
      });
}

#check_proof_axioms bounded_integral_terminal
#check_proof_axioms negative_predictable
#check_proof_axioms negative_bound
#check_proof_axioms bounded_integral_negative
#check_proof_axioms bounded_density_exp
#check_proof_axioms predictable_integral_adapted
#check_proof_axioms bounded_brownian_shift

end DHT.Stochastic
