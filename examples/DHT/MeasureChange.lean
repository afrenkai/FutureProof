module

public import FutureProof.Math
public import FutureProof.Math.Measure
public import Mathlib.Probability.Martingale.Basic
public import Mathlib.MeasureTheory.Measure.WithDensity

@[expose] public section

open FutureProof

noncomputable section

namespace DHT.MeasureChange

open MeasureTheory ProbabilityTheory

variable {Ω : Type*} [events : MeasurableSpace Ω]

fn tilt(original : Measure(Ω), density : fn(Ω) returns(real)) returns(Measure(Ω)) {
  return original.withDensity(lambda (sample : Ω): ENNReal.ofReal(density(sample)));
}

proof_theorem tilt_probability(implicit original : Measure(Ω),
    implicit density : fn(Ω) returns(real),
    integrableDensity : Integrable(density, original),
    nonnegativeDensity : almostEverywhere(original, lambda (sample : Ω): 0 <= density(sample)),
    unitMean : integral(original, density) equals 1) returns(IsProbabilityMeasure(tilt(original, density))) {
  solve totalMass : tilt(original, density)(Set.univ) equals 1 from derive {
    simplify [tilt, withDensity_apply,
      reverseEquality(ofReal_integral_eq_lintegral_ofReal(integrableDensity, nonnegativeDensity))]
  };
  return IsProbabilityMeasure(measure_univ = totalMass);
}

proof_theorem tilt_absolutelyContinuous(original : Measure(Ω), density : fn(Ω) returns(real))
    returns(Measure.AbsolutelyContinuous(tilt(original, density), original)) {
  return withDensity_absolutelyContinuous(original, lambda (sample : Ω): ENNReal.ofReal(density(sample)));
}

proof_theorem original_absolutelyContinuous(implicit original : Measure(Ω),
    implicit density : fn(Ω) returns(real), measurableDensity : AEMeasurable(density, original),
    positiveDensity : almostEverywhere(original, lambda (sample : Ω): 0 < density(sample)))
    returns(Measure.AbsolutelyContinuous(original, tilt(original, density))) {
  solve positiveWeights : almostEverywhere(original,
    lambda (sample : Ω): not(ENNReal.ofReal(density(sample)) equals 0))
    from positiveDensity.mono(lambda sample, positive: ne_of_gt(ENNReal.ofReal_pos.backward(positive)));
  return withDensity_absolutelyContinuous'(measurableDensity.ennreal_ofReal, positiveWeights);
}

fn hRatio(h : fn(nonnegativeReal, real) returns(real),
    process : fn(nonnegativeReal, Ω) returns(real), initialValue : real,
    time : nonnegativeReal, sample : Ω) returns(real) {
  return h(time, process(time, sample)) / initialValue;
}

fn hMeasure(original : Measure(Ω), h : fn(nonnegativeReal, real) returns(real),
    process : fn(nonnegativeReal, Ω) returns(real), initialValue : real,
    horizon : nonnegativeReal) returns(Measure(Ω)) {
  return tilt(original, lambda (sample : Ω): hRatio(h, process, initialValue, horizon, sample));
}

proof_theorem hMeasure_probability(implicit original : Measure(Ω),
    requires probability : IsProbabilityMeasure(original),
    implicit filtration : Filtration(nonnegativeReal, events),
    requires sigmaFinite : SigmaFiniteFiltration(original, filtration),
    implicit h : fn(nonnegativeReal, real) returns(real),
    implicit process : fn(nonnegativeReal, Ω) returns(real), implicit initialValue : real,
    positiveInitial : 0 < initialValue,
    harmonicMartingale : Martingale(
      lambda (time : nonnegativeReal, sample : Ω): h(time, process(time, sample)), filtration, original),
    initial : equalAlmostEverywhere(original,
      lambda (sample : Ω): h(0, process(0, sample)), lambda (sample : Ω): initialValue),
    horizon : nonnegativeReal,
    nonnegativeTerminal : almostEverywhere(original,
      lambda (sample : Ω): 0 <= h(horizon, process(horizon, sample))))
    returns(IsProbabilityMeasure(hMeasure(original, h, process, initialValue, horizon))) {
  solve integrableRatio : Integrable(
    lambda (sample : Ω): hRatio(h, process, initialValue, horizon, sample), original)
    from harmonicMartingale.integrable(horizon).div_const(initialValue);
  solve nonnegativeRatio : almostEverywhere(original,
    lambda (sample : Ω): 0 <= hRatio(h, process, initialValue, horizon, sample))
    from nonnegativeTerminal.mono(lambda sample, nonnegative: div_nonneg(nonnegative, positiveInitial.le));
  const restrictedMeans = harmonicMartingale.setIntegral_eq(zero_le, MeasurableSet.univ, i = 0, j = horizon);
  solve equalMeans : integral(original, lambda (sample : Ω): h(0, process(0, sample)))
      equals integral(original, lambda (sample : Ω): h(horizon, process(horizon, sample)))
    from substitute(lambda (measure : Measure(Ω)):
      integral(measure, lambda (sample : Ω): h(0, process(0, sample))) equals
        integral(measure, lambda (sample : Ω): h(horizon, process(horizon, sample))),
      Measure.restrict_univ, restrictedMeans);
  solve initialMean : integral(original, lambda (sample : Ω): initialValue) equals initialValue
    from derive { simplify [integral_const] };
  solve terminalMean : integral(original,
      lambda (sample : Ω): h(horizon, process(horizon, sample))) equals initialValue
    from chain { reverseEquality(equalMeans); integral_congr_ae(initial); initialMean; };
  solve unitMeanRatio : integral(original,
      lambda (sample : Ω): hRatio(h, process, initialValue, horizon, sample)) equals 1
    from chain {
      integral_div(initialValue, lambda (sample : Ω): h(horizon, process(horizon, sample)));
      mapEquality(lambda (value : real): value / initialValue, terminalMean);
      div_self(ne_of_gt(positiveInitial));
    };
  return tilt_probability(integrableRatio, nonnegativeRatio, unitMeanRatio);
}

proof_theorem hMeasure_equivalent(implicit original : Measure(Ω),
    implicit h : fn(nonnegativeReal, real) returns(real),
    implicit process : fn(nonnegativeReal, Ω) returns(real), implicit initialValue : real,
    positiveInitial : 0 < initialValue, horizon : nonnegativeReal,
    measurableTerminal : AEMeasurable(lambda (sample : Ω): h(horizon, process(horizon, sample)), original),
    positiveTerminal : almostEverywhere(original, lambda (sample : Ω): 0 < h(horizon, process(horizon, sample))))
    returns(Measure.AbsolutelyContinuous(hMeasure(original, h, process, initialValue, horizon), original)
      and Measure.AbsolutelyContinuous(original, hMeasure(original, h, process, initialValue, horizon))) {
  solve forward : Measure.AbsolutelyContinuous(hMeasure(original, h, process, initialValue, horizon), original)
    from tilt_absolutelyContinuous(original, lambda (sample : Ω): hRatio(h, process, initialValue, horizon, sample));
  solve positiveRatio : almostEverywhere(original,
    lambda (sample : Ω): 0 < hRatio(h, process, initialValue, horizon, sample))
    from positiveTerminal.mono(lambda sample, positive: div_pos(positive, positiveInitial));
  solve backward : Measure.AbsolutelyContinuous(original, hMeasure(original, h, process, initialValue, horizon))
    from original_absolutelyContinuous(measurableTerminal.div_const(initialValue), positiveRatio);
  return both(forward, backward);
}

#check_proof_axioms tilt
#check_proof_axioms tilt_probability
#check_proof_axioms tilt_absolutelyContinuous
#check_proof_axioms original_absolutelyContinuous
#check_proof_axioms hRatio
#check_proof_axioms hMeasure
#check_proof_axioms hMeasure_probability
#check_proof_axioms hMeasure_equivalent

end DHT.MeasureChange
