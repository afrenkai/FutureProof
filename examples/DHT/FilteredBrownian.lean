module

public import FutureProof.Math
public import FutureProof.Math.Measure
public import MathFin.Foundations.ExpMartingaleQBrownian

@[expose] public section

open FutureProof

noncomputable section

namespace DHT.Stochastic

open MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal

variable {Ω : Type*} [sampleSpace : MeasurableSpace Ω]
  {changedMeasure : Measure Ω} [IsProbabilityMeasure changedMeasure]
  {filtration : Filtration ℝ≥0 sampleSpace} {process : ℝ≥0 → Ω → ℝ} {horizon : ℝ≥0}

proof_theorem increment_independent_of_past(
    exponentialMartingale : MathFin.IsExpQMartingale(changedMeasure, filtration, process, horizon),
    implicit earlier : nonnegativeReal, implicit later : nonnegativeReal,
    ordered : earlier <= later, withinHorizon : later <= horizon,
    implicit past : Set(Ω), measurablePast : using(filtration(earlier)) MeasurableSet(past),
    implicit values : Set(real), measurableValues : MeasurableSet(values))
    returns(changedMeasure(past ∩ Set.preimage(lambda (sample : Ω): process(later, sample) - process(earlier, sample), values)) equals
      changedMeasure(past) * changedMeasure(Set.preimage(lambda (sample : Ω): process(later, sample) - process(earlier, sample), values))) {
  const increment = lambda (sample : Ω): process(later, sample) - process(earlier, sample);
  solve measurableIncrement : Measurable(increment)
    from exponentialMartingale.measurable(later).sub(exponentialMartingale.measurable(earlier));
  solve gaussianMoment : forall argument : real,
    integral(gaussianReal(0, later - earlier), lambda (value : real): Real.exp(argument * value)) equals
      Real.exp(((later - earlier : nonnegativeReal) : real) * argument ^ 2 / 2)
    from lambda argument: proof {
      const gaussianMgf = mapEquality(lambda (transform : fn(real) returns(real)): transform(argument),
        mgf_id_gaussianReal(μ = 0, v = later - earlier));
      return chain { gaussianMgf; mapEquality(Real.exp, algebra []); };
    };
  solve eventMoment : forall argument : real,
    mgf(id, changedMeasure.restrict(past).map(increment), argument) equals
      changedMeasure(past).toReal * Real.exp(((later - earlier : nonnegativeReal) : real) * argument ^ 2 / 2)
    from lambda argument: derive {
      rewrite [mgf_id_map(measurableIncrement.aemeasurable.restrict), mgf,
        reverseEquality(setIntegral_condExp(filtration.le(earlier),
          MathFin.integrable_exp_Y_increment(exponentialMartingale, argument, ordered, withinHorizon), measurablePast)),
        integral_congr_ae(MathFin.condExp_Y_increment(exponentialMartingale, argument, ordered, withinHorizon).restrict),
        setIntegral_const, smul_eq_mul, measureReal_def, NNReal.coe_sub(ordered)] using algebra []
    };
  solve finiteGaussianTilt : IsFiniteMeasure(changedMeasure(past) • gaussianReal(0, later - earlier))
    from IsFiniteMeasure(measure_univ_lt_top = derive {
      rewrite [Measure.smul_apply, measure_univ, smul_eq_mul, mul_one] using measure_lt_top(changedMeasure, past)
    });
  solve eventLaw : changedMeasure.restrict(past).map(increment) equals changedMeasure(past) • gaussianReal(0, later - earlier)
    from using(finiteGaussianTilt) reverseEquality(MathFin.measure_eq_of_mgf_id_eq(
      lambda argument: integrable_exp_mul_gaussianReal(argument).smul_measure(measure_ne_top(changedMeasure, past)),
      functionEquality(lambda argument: derive {
        rewrite [eventMoment(argument), mgf, integral_smul_measure, smul_eq_mul, gaussianMoment(argument)]
      })));
  solve incrementProbability : changedMeasure(Set.preimage(increment, values)) equals gaussianReal(0, later - earlier)(values)
    from chain {
      reverseEquality(Measure.map_apply(measurableIncrement, measurableValues));
      mapEquality(lambda (distribution : Measure(real)): distribution(values),
        MathFin.increment_map_eq_gaussianReal_of_expMartingale(exponentialMartingale, ordered, withinHorizon));
    };
  return chain {
    mapEquality(lambda (event : Set(Ω)): changedMeasure(event), Set.inter_comm(past, Set.preimage(increment, values)));
    reverseEquality(Measure.restrict_apply(measurableIncrement(measurableValues)));
    reverseEquality(Measure.map_apply(measurableIncrement, measurableValues));
    mapEquality(lambda (distribution : Measure(real)): distribution(values), eventLaw);
    derive { rewrite [Measure.smul_apply, smul_eq_mul] using
      mapEquality(lambda (probability : ENNReal): changedMeasure(past) * probability, reverseEquality(incrementProbability)) };
  };
}

#check_proof_axioms increment_independent_of_past

end DHT.Stochastic
