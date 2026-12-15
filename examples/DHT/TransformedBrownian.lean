module

public import DHT.LogDensity
public import DHT.FilteredBrownian

@[expose] public section

open FutureProof

noncomputable section

namespace DHT.Stochastic

open MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal
open MathFin.ItoIntegralL2

variable {Ω : Type*} [sampleSpace : MeasurableSpace Ω]
  {originalMeasure : Measure Ω} [IsProbabilityMeasure originalMeasure]

/-- Brownian motion on a finite horizon, with continuous paths and increments
independent of the whole past sigma-algebra. -/
struct FilteredBrownianOn(measure : Measure(Ω), filtration : Filtration(nonnegativeReal, sampleSpace),
    process : fn(nonnegativeReal, Ω) returns(real), horizon : nonnegativeReal) returns(prop) {
  probability : IsProbabilityMeasure(measure);
  adapted : StronglyAdapted(filtration, process);
  continuousPaths : almostEverywhere(measure, lambda (sample : Ω):
    ContinuousOn(lambda (time : nonnegativeReal): process(time, sample), Set.Icc(0, horizon)));
  laws : MathFin.IsBrownianOn(measure, horizon, process);
  independentFromPast : forall (implicit earlier : nonnegativeReal, implicit later : nonnegativeReal),
    earlier <= later implies later <= horizon implies
    forall (implicit past : Set(Ω)), using(filtration(earlier)) MeasurableSet(past) implies
    forall (implicit values : Set(real)), MeasurableSet(values) implies
      measure(past ∩ Set.preimage(lambda (sample : Ω): process(later, sample) - process(earlier, sample), values)) equals
        measure(past) * measure(Set.preimage(lambda (sample : Ω): process(later, sample) - process(earlier, sample), values));
}

fn ItoModel.transformedBrownian(model : ItoModel(originalMeasure), h : Surface, spacePartial : Surface,
    horizon : nonnegativeReal, time : nonnegativeReal, sample : Ω) returns(real) {
  return model.brownian(time, sample) - integral(timeMeasure.restrict(Set.Ioc(0, time)),
    lambda (moment : nonnegativeReal): model.logIntegrand(h, spacePartial, horizon, moment, sample));
}

proof_theorem ItoModel.transformedBrownian_adapted(model : ItoModel(originalMeasure),
    implicit h : Surface, implicit timePartial : Surface, implicit spacePartial : Surface, implicit spaceSecond : Surface,
    regular : SurfaceRegularity(h, timePartial, spacePartial, spaceSecond),
    positive : (forall (time : real, position : real), 0 < h(time, position)), horizon : nonnegativeReal)
    returns(StronglyAdapted(natFiltration(model.measurableBrownian),
      lambda (time : nonnegativeReal, sample : Ω): model.transformedBrownian(h, spacePartial, horizon, time, sample))) {
  const filtered = model.isBrownian.isFilteredPreBrownian(model.measurableBrownian);
  return filtered.stronglyAdapted.sub(predictable_integral_adapted(model.logIntegrand_predictable(regular, positive, horizon)));
}

proof_theorem ItoModel.transformedBrownian_continuous(model : ItoModel(originalMeasure),
    implicit h : Surface, implicit timePartial : Surface, implicit spacePartial : Surface, implicit spaceSecond : Surface,
    regular : SurfaceRegularity(h, timePartial, spacePartial, spaceSecond),
    positive : (forall (time : real, position : real), 0 < h(time, position)), horizon : nonnegativeReal)
    returns(almostEverywhere(model.transformedMeasure(h, horizon), lambda (sample : Ω):
      ContinuousOn(lambda (time : nonnegativeReal): model.transformedBrownian(h, spacePartial, horizon, time, sample), Set.Icc(0, horizon)))) {
  return MeasureChange.tilt_absolutelyContinuous(originalMeasure, lambda (sample : Ω): model.hDensity(h, horizon, sample)).ae_le(
    model.logIntegrand_continuous(regular, positive, horizon).mono(lambda sample, continuousIntegrand:
      model.continuousBrownian(sample).continuousOn.sub(MathFin.ItoFormulaAdapted.continuousOn_driftPath(continuousIntegrand))));
}

proof_theorem ItoModel.transformedBrownian_modification(model : ItoModel(originalMeasure),
    implicit h : Surface, implicit timePartial : Surface, implicit spacePartial : Surface, implicit spaceSecond : Surface,
    regular : SurfaceRegularity(h, timePartial, spacePartial, spaceSecond),
    positive : (forall (time : real, position : real), 0 < h(time, position)), horizon : nonnegativeReal,
    implicit bound : real,
    bounded : (forall (time : nonnegativeReal, sample : Ω), |model.logIntegrand(h, spacePartial, horizon, time, sample)| <= bound),
    implicit time : nonnegativeReal, withinHorizon : time <= horizon)
    returns(equalAlmostEverywhere(model.transformedMeasure(h, horizon),
      MathFin.BthetaPred(horizon, model.measurableBrownian,
        negative_predictable(model.logIntegrand_predictable(regular, positive, horizon)), negative_bound(bounded), time, μ = originalMeasure),
      lambda (sample : Ω): model.transformedBrownian(h, spacePartial, horizon, time, sample))) {
  return MeasureChange.tilt_absolutelyContinuous(originalMeasure, lambda (sample : Ω): model.hDensity(h, horizon, sample)).ae_eq(
    bounded_brownian_shift(horizon, model.measurableBrownian,
      model.logIntegrand_predictable(regular, positive, horizon), bounded, withinHorizon));
}

proof_theorem ItoModel.transformedBrownian_laws(model : ItoModel(originalMeasure),
    implicit h : Surface, implicit timePartial : Surface, implicit spacePartial : Surface, implicit spaceSecond : Surface,
    regular : SurfaceRegularity(h, timePartial, spacePartial, spaceSecond),
    positive : (forall (time : real, position : real), 0 < h(time, position)), horizon : nonnegativeReal,
    harmonic : model.HarmonicAlong(timePartial, spacePartial, spaceSecond, horizon),
    implicit bound : real,
    bounded : (forall (time : nonnegativeReal, sample : Ω), |model.logIntegrand(h, spacePartial, horizon, time, sample)| <= bound))
    returns(MathFin.IsBrownianOn(model.transformedMeasure(h, horizon), horizon,
      lambda (time : nonnegativeReal, sample : Ω): model.transformedBrownian(h, spacePartial, horizon, time, sample))) {
  const negativePredictable = negative_predictable(model.logIntegrand_predictable(regular, positive, horizon));
  const negativeBound = negative_bound(bounded);
  const canonicalProcess : fn(nonnegativeReal, Ω) returns(real) from lambda time, sample:
    MathFin.BthetaPred(horizon, model.measurableBrownian, negativePredictable, negativeBound, time, sample, μ = originalMeasure);
  const canonical = MathFin.Btheta_isQBrownianMotion_predictable_of_bdd(model.isBrownian,
    model.measurableBrownian, negativePredictable, negativeBound, horizon);
  solve changedLaws : MathFin.IsBrownianOn(model.transformedMeasure(h, horizon), horizon, canonicalProcess)
    from substitute(lambda (measure : Measure(Ω)): MathFin.IsBrownianOn(measure, horizon, canonicalProcess),
      reverseEquality(model.transformedMeasure_eq_girsanov(regular, positive, horizon, harmonic, bounded)), canonical);
  return MathFin.IsBrownianOn.congr_modification(lambda time, withinHorizon:
    model.transformedBrownian_modification(regular, positive, horizon, bounded, withinHorizon, time = time), changedLaws);
}

proof_theorem ItoModel.transformedBrownian_independent_of_past(model : ItoModel(originalMeasure),
    implicit h : Surface, implicit timePartial : Surface, implicit spacePartial : Surface, implicit spaceSecond : Surface,
    regular : SurfaceRegularity(h, timePartial, spacePartial, spaceSecond),
    positive : (forall (time : real, position : real), 0 < h(time, position)), horizon : nonnegativeReal,
    harmonic : model.HarmonicAlong(timePartial, spacePartial, spaceSecond, horizon),
    implicit bound : real,
    bounded : (forall (time : nonnegativeReal, sample : Ω), |model.logIntegrand(h, spacePartial, horizon, time, sample)| <= bound),
    implicit earlier : nonnegativeReal, implicit later : nonnegativeReal,
    ordered : earlier <= later, withinHorizon : later <= horizon,
    implicit past : Set(Ω), measurablePast : using(natFiltration(model.measurableBrownian, earlier)) MeasurableSet(past),
    implicit values : Set(real), measurableValues : MeasurableSet(values))
    returns(model.transformedMeasure(h, horizon)(past ∩ Set.preimage(lambda (sample : Ω):
      model.transformedBrownian(h, spacePartial, horizon, later, sample) -
        model.transformedBrownian(h, spacePartial, horizon, earlier, sample), values)) equals
      model.transformedMeasure(h, horizon)(past) * model.transformedMeasure(h, horizon)(Set.preimage(lambda (sample : Ω):
        model.transformedBrownian(h, spacePartial, horizon, later, sample) -
          model.transformedBrownian(h, spacePartial, horizon, earlier, sample), values))) {
  solve probability : IsProbabilityMeasure(model.transformedMeasure(h, horizon))
    from model.transformedMeasure_probability(regular, positive, horizon, harmonic, bounded);
  return using(probability) proof {
    const negativePredictable = negative_predictable(model.logIntegrand_predictable(regular, positive, horizon));
    const negativeBound = negative_bound(bounded);
    const canonicalProcess : fn(nonnegativeReal, Ω) returns(real) from lambda time, sample:
      MathFin.BthetaPred(horizon, model.measurableBrownian, negativePredictable, negativeBound, time, sample, μ = originalMeasure);
    return match (MathFin.exists_approxSeq(model.measurableBrownian, horizon, negativePredictable, negativeBound, μ = originalMeasure)) {
      case witness(approximants, convergence) {
        const canonical = MathFin.isExpQMartingale_BthetaPredictable(model.isBrownian, model.measurableBrownian,
          negativePredictable, negativeBound, horizon, approximants, convergence);
        solve changedMartingale : MathFin.IsExpQMartingale(model.transformedMeasure(h, horizon),
          natFiltration(model.measurableBrownian), canonicalProcess, horizon)
          from substitute(lambda (measure : Measure(Ω)): MathFin.IsExpQMartingale(measure,
            natFiltration(model.measurableBrownian), canonicalProcess, horizon),
            reverseEquality(model.transformedMeasure_eq_girsanov(regular, positive, horizon, harmonic, bounded)), canonical);
        const independence = increment_independent_of_past(changedMartingale, ordered, withinHorizon, measurablePast, measurableValues);
        const sameIncrement = model.transformedBrownian_modification(regular, positive, horizon, bounded, withinHorizon).sub(
          model.transformedBrownian_modification(regular, positive, horizon, bounded, ordered.trans(withinHorizon)));
        solve sameEvent : model.transformedMeasure(h, horizon)(Set.preimage(lambda (sample : Ω):
          canonicalProcess(later, sample) - canonicalProcess(earlier, sample), values)) equals
            model.transformedMeasure(h, horizon)(Set.preimage(lambda (sample : Ω):
              model.transformedBrownian(h, spacePartial, horizon, later, sample) -
                model.transformedBrownian(h, spacePartial, horizon, earlier, sample), values))
          from measure_congr(sameIncrement.mono(lambda sample, identity:
            Iff.of_eq(mapEquality(lambda (value : real): value ∈ values, identity))));
        solve samePastEvent : model.transformedMeasure(h, horizon)(past ∩ Set.preimage(lambda (sample : Ω):
          canonicalProcess(later, sample) - canonicalProcess(earlier, sample), values)) equals
            model.transformedMeasure(h, horizon)(past ∩ Set.preimage(lambda (sample : Ω):
              model.transformedBrownian(h, spacePartial, horizon, later, sample) -
                model.transformedBrownian(h, spacePartial, horizon, earlier, sample), values))
          from measure_congr(sameIncrement.mono(lambda sample, identity:
            Iff.of_eq(mapEquality(lambda (value : real): sample ∈ past and value ∈ values, identity))));
        return chain { reverseEquality(samePastEvent); independence;
          mapEquality(lambda (probability : ENNReal): model.transformedMeasure(h, horizon)(past) * probability, sameEvent); };
      }
    };
  };
}

proof_theorem ItoModel.transformedBrownian_isBrownian(model : ItoModel(originalMeasure),
    implicit h : Surface, implicit timePartial : Surface, implicit spacePartial : Surface, implicit spaceSecond : Surface,
    regular : SurfaceRegularity(h, timePartial, spacePartial, spaceSecond),
    positive : (forall (time : real, position : real), 0 < h(time, position)), horizon : nonnegativeReal,
    harmonic : model.HarmonicAlong(timePartial, spacePartial, spaceSecond, horizon),
    implicit bound : real,
    bounded : (forall (time : nonnegativeReal, sample : Ω), |model.logIntegrand(h, spacePartial, horizon, time, sample)| <= bound))
    returns(FilteredBrownianOn(model.transformedMeasure(h, horizon), natFiltration(model.measurableBrownian),
      lambda (time : nonnegativeReal, sample : Ω): model.transformedBrownian(h, spacePartial, horizon, time, sample), horizon)) {
  return FilteredBrownianOn(
    probability = model.transformedMeasure_probability(regular, positive, horizon, harmonic, bounded),
    adapted = model.transformedBrownian_adapted(regular, positive, horizon),
    continuousPaths = model.transformedBrownian_continuous(regular, positive, horizon),
    laws = model.transformedBrownian_laws(regular, positive, horizon, harmonic, bounded),
    independentFromPast = lambda (implicit earlier : nonnegativeReal, implicit later : nonnegativeReal,
      ordered : earlier <= later, withinHorizon : later <= horizon, implicit past : Set(Ω),
      measurablePast : using(natFiltration(model.measurableBrownian, earlier)) MeasurableSet(past),
      implicit values : Set(real), measurableValues : MeasurableSet(values)):
        model.transformedBrownian_independent_of_past(regular, positive, horizon, harmonic, bounded,
          ordered, withinHorizon, measurablePast, measurableValues));
}

#check_proof_axioms ItoModel.transformedBrownian
#check_proof_axioms ItoModel.transformedBrownian_adapted
#check_proof_axioms ItoModel.transformedBrownian_continuous
#check_proof_axioms ItoModel.transformedBrownian_modification
#check_proof_axioms ItoModel.transformedBrownian_laws
#check_proof_axioms ItoModel.transformedBrownian_independent_of_past
#check_proof_axioms ItoModel.transformedBrownian_isBrownian

end DHT.Stochastic
