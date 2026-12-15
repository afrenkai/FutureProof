module

public import FutureProof.Math
public import FutureProof.Math.Measure
public import DHT.SmoothSurface
public import DHT.IntegralBridge

@[expose] public section

open FutureProof

noncomputable section

namespace DHT.Stochastic

open MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal
open MathFin.ItoIntegralL2

variable {Ω : Type*} [sampleSpace : MeasurableSpace Ω]

struct ItoModel(originalMeasure : Measure(Ω),
    requires probability : IsProbabilityMeasure(originalMeasure)) {
  brownian : fn(nonnegativeReal, Ω) returns(real);
  isBrownian : IsPreBrownianReal(brownian, originalMeasure);
  measurableBrownian : forall time : nonnegativeReal, Measurable(lambda (sample : Ω): brownian(time, sample));
  continuousBrownian : forall sample : Ω, Continuous(lambda (time : nonnegativeReal): brownian(time, sample));
  initial : real;
  drift : fn(nonnegativeReal, Ω) returns(real);
  volatility : fn(nonnegativeReal, Ω) returns(real);
  adaptedDrift : forall time : nonnegativeReal,
    using(natFiltration(measurableBrownian, time)) StronglyMeasurable(lambda (sample : Ω): drift(time, sample));
  continuousDrift : forall sample : Ω, Continuous(lambda (time : nonnegativeReal): drift(time, sample));
  adaptedVolatility : forall time : nonnegativeReal,
    using(natFiltration(measurableBrownian, time)) StronglyMeasurable(lambda (sample : Ω): volatility(time, sample));
  continuousVolatility : forall sample : Ω,
    Continuous(lambda (time : nonnegativeReal): volatility(time, sample));
}

variable {originalMeasure : Measure Ω} [IsProbabilityMeasure originalMeasure]

fn ItoModel.process(model : ItoModel(originalMeasure), horizon : nonnegativeReal,
    time : nonnegativeReal, sample : Ω) returns(real) {
  return MathFin.ItoFormulaAdapted.localItoProcess(horizon, model.measurableBrownian,
    model.adaptedVolatility, model.continuousVolatility, model.initial, model.drift,
    time, sample, μ = originalMeasure);
}

fn ItoModel.logIntegrand(model : ItoModel(originalMeasure),
    h : Surface, spacePartial : Surface,
    horizon : nonnegativeReal, time : nonnegativeReal, sample : Ω) returns(real) {
  return spacePartial(time, model.process(horizon, time, sample)) /
    h(time, model.process(horizon, time, sample)) * model.volatility(time, sample);
}

proof_theorem ItoModel.logIntegrand_predictable(model : ItoModel(originalMeasure),
    implicit h : Surface,
    implicit timePartial : Surface,
    implicit spacePartial : Surface,
    implicit spaceSecond : Surface,
    regular : SurfaceRegularity(h, timePartial, spacePartial, spaceSecond),
    positive : forall (time : real, position : real), 0 < h(time, position),
    horizon : nonnegativeReal) returns(
      IsStronglyPredictable(natFiltration(model.measurableBrownian),
        lambda (time : nonnegativeReal, sample : Ω):
          model.logIntegrand(h, spacePartial, horizon, time, sample))) {
  return MathFin.ItoFormulaAdapted.itoIntegrand_isStronglyPredictable(
    model.isBrownian, horizon, model.measurableBrownian, model.continuousBrownian,
    model.adaptedVolatility, model.continuousVolatility, model.adaptedDrift,
    model.continuousDrift, model.initial,
    regular.logarithm(positive).continuousSpacePartial,
    f_x = lambda (time : real, position : real): spacePartial(time, position) / h(time, position));
}

proof_theorem ItoModel.process_continuous(model : ItoModel(originalMeasure),
    horizon : nonnegativeReal) returns(almostEverywhere(originalMeasure,
      lambda (sample : Ω): ContinuousOn(
        lambda (time : nonnegativeReal): model.process(horizon, time, sample), Set.Icc(0, horizon)))) {
  return MathFin.ItoFormulaAdapted.ae_continuousOn_localItoProcess(
    model.isBrownian, horizon, model.measurableBrownian, model.continuousBrownian,
    model.adaptedVolatility, model.continuousVolatility, model.continuousDrift, model.initial);
}

proof_theorem ItoModel.logIntegrand_continuous(model : ItoModel(originalMeasure),
    implicit h : Surface,
    implicit timePartial : Surface,
    implicit spacePartial : Surface,
    implicit spaceSecond : Surface,
    regular : SurfaceRegularity(h, timePartial, spacePartial, spaceSecond),
    positive : forall (time : real, position : real), 0 < h(time, position),
    horizon : nonnegativeReal) returns(almostEverywhere(originalMeasure,
      lambda (sample : Ω): ContinuousOn(
        lambda (time : nonnegativeReal): model.logIntegrand(h, spacePartial, horizon, time, sample),
        Set.Icc(0, horizon)))) {
  return model.process_continuous(horizon).mono(lambda sample, continuousProcess:
    regular.logarithm(positive).continuousSpacePartial.comp_continuousOn(
      NNReal.continuous_coe.continuousOn.prodMk(continuousProcess)).mul(
        model.continuousVolatility(sample).continuousOn));
}

#check_proof_axioms ItoModel.process
#check_proof_axioms ItoModel.logIntegrand
#check_proof_axioms ItoModel.logIntegrand_predictable
#check_proof_axioms ItoModel.process_continuous
#check_proof_axioms ItoModel.logIntegrand_continuous

end DHT.Stochastic
