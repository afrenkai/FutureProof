module

public import FutureProof.Math
public import FutureProof.Math.Measure
public import DHT.DoobTransform

@[expose] public section

open FutureProof MeasureTheory

noncomputable section

namespace DHT

universe u

fn timeDerivative(field : Surface, time : real, position : real) returns(real) {
  return derivative(lambda moment: field(moment, position), time);
}

fn spaceDerivative(field : Surface, time : real, position : real) returns(real) {
  return derivative(lambda point: field(time, point), position);
}

fn spaceCurvature(field : Surface, time : real, position : real) returns(real) {
  return derivative(lambda point: spaceDerivative(field, time, point), position);
}

fn timeSlope(field : Surface) returns(Surface) {
  return lambda (time : real, position : real): timeDerivative(field, time, position);
}

fn spaceSlope(field : Surface) returns(Surface) {
  return lambda (time : real, position : real): spaceDerivative(field, time, position);
}

fn curvature(field : Surface) returns(Surface) {
  return lambda (time : real, position : real): spaceCurvature(field, time, position);
}

fn smoothSurface(field : Surface) returns(prop) {
  return Stochastic.SurfaceRegularity(field, timeSlope(field), spaceSlope(field), curvature(field));
}

struct Diffusion {
  outcomes : Type u;
  events : MeasurableSpace(outcomes);
  measure : using(events) Measure(outcomes);
  probability : using(events) IsProbabilityMeasure(measure);
  model : using(events, probability) Stochastic.ItoModel(measure);
}

export FutureProof (nonnegativeReal)

fn Diffusion.path(diffusion : Diffusion, horizon : nonnegativeReal, time : nonnegativeReal,
    sample : diffusion.outcomes) returns(real) {
  return using(diffusion.events, diffusion.probability)
    Stochastic.ItoModel.process(diffusion.model, horizon, time, sample);
}

fn Diffusion.logSlope(diffusion : Diffusion, h : Surface, horizon : nonnegativeReal,
    time : nonnegativeReal, sample : diffusion.outcomes) returns(real) {
  return using(diffusion.events, diffusion.probability)
    Stochastic.ItoModel.logIntegrand(diffusion.model, h, spaceSlope(h), horizon, time, sample);
}

fn Diffusion.Follows(diffusion : Diffusion, mu : fn(real) returns(real),
    sigma : fn(real) returns(real), horizon : nonnegativeReal) returns(prop) {
  return using(diffusion.events, diffusion.probability)
    Stochastic.ItoModel.DiffusionAlong(diffusion.model, mu, sigma, horizon);
}

fn Diffusion.Harmonic(diffusion : Diffusion, h : Surface, horizon : nonnegativeReal) returns(prop) {
  return using(diffusion.events, diffusion.probability)
    Stochastic.ItoModel.HarmonicAlong(diffusion.model, timeSlope(h), spaceSlope(h), curvature(h), horizon);
}

fn Diffusion.EquivalentMeasure(diffusion : Diffusion, h : Surface, horizon : nonnegativeReal) returns(prop) {
  return using(diffusion.events, diffusion.probability)
    Stochastic.ItoModel.EquivalentMeasure(diffusion.model, h, horizon);
}

fn Diffusion.DrivenIntegral(diffusion : Diffusion, sigma : fn(real) returns(real),
    h : Surface, horizon : nonnegativeReal) returns(prop) {
  return using(diffusion.events, diffusion.probability)
    Stochastic.ItoModel.DrivenIntegral(diffusion.model, sigma, h, spaceSlope(h), horizon);
}

fn Diffusion.TransformedEquation(diffusion : Diffusion, mu : fn(real) returns(real),
    sigma : fn(real) returns(real), h : Surface, horizon : nonnegativeReal) returns(prop) {
  return using(diffusion.events, diffusion.probability)
    Stochastic.ItoModel.TransformedEquation(diffusion.model, mu, sigma, h, spaceSlope(h), horizon);
}

fn Diffusion.DoobTransform(diffusion : Diffusion, mu : fn(real) returns(real),
    sigma : fn(real) returns(real), h : Surface, horizon : nonnegativeReal) returns(prop) {
  return using(diffusion.events, diffusion.probability)
    Stochastic.DoobHTransformOn(diffusion.model, mu, sigma, h, spaceSlope(h), horizon);
}

proof_theorem Diffusion.harmonicFrom(diffusion : Diffusion,
    implicit mu : fn(real) returns(real), implicit sigma : fn(real) returns(real),
    implicit h : Surface, horizon : nonnegativeReal,
    coefficients : diffusion.Follows(mu, sigma, horizon),
    backwardEquation : forall (time : real, position : real),
      timeDerivative(h, time, position) + mu(position) * spaceDerivative(h, time, position) +
        sigma(position) ^ 2 / 2 * spaceCurvature(h, time, position) equals 0)
    returns(diffusion.Harmonic(h, horizon)) {
  return using(diffusion.events, diffusion.probability)
    Stochastic.ItoModel.harmonic_of_backward_equation(diffusion.model, coefficients, backwardEquation);
}

proof_theorem Diffusion.reweight(diffusion : Diffusion, implicit h : Surface,
    regular : smoothSurface(h),
    positive : forall (time : real, position : real), 0 < h(time, position),
    horizon : nonnegativeReal, harmonic : diffusion.Harmonic(h, horizon), implicit bound : real,
    bounded : forall (time : nonnegativeReal, sample : diffusion.outcomes),
      abs(diffusion.logSlope(h, horizon, time, sample)) <= bound)
    returns(diffusion.EquivalentMeasure(h, horizon)) {
  return using(diffusion.events, diffusion.probability)
    Stochastic.ItoModel.transformedMeasure_equivalent(
      diffusion.model, regular, positive, horizon, harmonic, bounded);
}

proof_theorem Diffusion.shiftNoise(diffusion : Diffusion,
    implicit mu : fn(real) returns(real), implicit sigma : fn(real) returns(real), implicit h : Surface,
    regular : smoothSurface(h),
    positive : forall (time : real, position : real), 0 < h(time, position),
    horizon : nonnegativeReal, harmonic : diffusion.Harmonic(h, horizon),
    coefficients : diffusion.Follows(mu, sigma, horizon), continuousSigma : continuous(sigma),
    implicit bound : real,
    bounded : forall (time : nonnegativeReal, sample : diffusion.outcomes),
      abs(diffusion.logSlope(h, horizon, time, sample)) <= bound)
    returns(diffusion.DrivenIntegral(sigma, h, horizon)) {
  return using(diffusion.events, diffusion.probability)
    Stochastic.ItoModel.transformed_diffusion_integral(
      diffusion.model, regular, positive, horizon, harmonic, coefficients, continuousSigma, bounded);
}

proof_theorem Diffusion.shiftDrift(diffusion : Diffusion,
    implicit mu : fn(real) returns(real), implicit sigma : fn(real) returns(real), implicit h : Surface,
    regular : smoothSurface(h),
    positive : forall (time : real, position : real), 0 < h(time, position),
    horizon : nonnegativeReal, coefficients : diffusion.Follows(mu, sigma, horizon))
    returns(diffusion.TransformedEquation(mu, sigma, h, horizon)) {
  return using(diffusion.events, diffusion.probability)
    Stochastic.ItoModel.transformed_diffusion_equation(
      diffusion.model, regular, positive, horizon, coefficients);
}

proof_theorem Diffusion.assembleTransform(diffusion : Diffusion,
    implicit mu : fn(real) returns(real), implicit sigma : fn(real) returns(real),
    implicit h : Surface, implicit horizon : nonnegativeReal,
    measureChange : diffusion.EquivalentMeasure(h, horizon),
    noiseIntegral : diffusion.DrivenIntegral(sigma, h, horizon),
    dynamics : diffusion.TransformedEquation(mu, sigma, h, horizon))
    returns(diffusion.DoobTransform(mu, sigma, h, horizon)) {
  return using(diffusion.events, diffusion.probability)
    Stochastic.DoobHTransformOn(equivalent = measureChange, integral = noiseIntegral, equation = dynamics);
}

proof_theorem Diffusion.transform(diffusion : Diffusion,
    implicit mu : fn(real) returns(real), implicit sigma : fn(real) returns(real), implicit h : Surface,
    regular : smoothSurface(h),
    positive : forall (time : real, position : real), 0 < h(time, position),
    horizon : nonnegativeReal, coefficients : diffusion.Follows(mu, sigma, horizon),
    continuousSigma : continuous(sigma),
    backwardEquation : forall (time : real, position : real),
      timeDerivative(h, time, position) + mu(position) * spaceDerivative(h, time, position) +
        sigma(position) ^ 2 / 2 * spaceCurvature(h, time, position) equals 0,
    implicit bound : real,
    bounded : forall (time : nonnegativeReal, sample : diffusion.outcomes),
      abs(diffusion.logSlope(h, horizon, time, sample)) <= bound)
    returns(diffusion.DoobTransform(mu, sigma, h, horizon)) {
  solve harmonic : diffusion.Harmonic(h, horizon)
    from diffusion.harmonicFrom(horizon, coefficients, backwardEquation);
  solve measureChange : diffusion.EquivalentMeasure(h, horizon)
    from diffusion.reweight(regular, positive, horizon, harmonic, bounded);
  solve noiseIntegral : diffusion.DrivenIntegral(sigma, h, horizon)
    from diffusion.shiftNoise(regular, positive, horizon, harmonic, coefficients, continuousSigma, bounded);
  solve dynamics : diffusion.TransformedEquation(mu, sigma, h, horizon)
    from diffusion.shiftDrift(regular, positive, horizon, coefficients);
  return diffusion.assembleTransform(measureChange, noiseIntegral, dynamics);
}

end DHT
