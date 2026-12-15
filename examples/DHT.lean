module

public import FutureProof.Math
public import FutureProof
public import DHT.Diffusion

@[expose] public section

/-!
The one-dimensional Doob h-transform, written in FutureProof.

For A = ∂t + μ(x) ∂x + σ(x)²/2 ∂xx, a positive backward-harmonic h gives

  Aʰ f = A(h f)/h
       = ∂t f + (μ + σ² ∂x h/h) ∂x f + σ²/2 ∂xx f.

`doobHTransform` proves this identity using actual real derivatives. Its drift
and volatility are the coefficients in the supplied image:

  dZₜ = (μ(Zₜ) + σ(Zₜ)² ∂x h(t,Zₜ)/h(t,Zₜ)) dt + σ(Zₜ) dWₜ.

The analytic identities, the Itô-derived h-ratio density, normalization and
equivalence of the h-measure, and the transformed Brownian motion are checked.
The full finite-horizon stochastic theorem is proved below as stochasticDoobHTransform.
It assumes a positive C1,2 backward-harmonic h, continuous volatility, and a bounded
logarithmic integrand. Its conclusion includes an equivalent probability measure,
a filtered Brownian driver, the continuous Itô integral, and the displayed SDE in
integral form, almost surely simultaneously at every time in the horizon.
FutureProof.Math supplies checked calculus and algebra operations for the proofs below.
-/

open FutureProof
noncomputable section

namespace DHT

fn product(h : Surface, test : Surface) returns(Surface) {
  return lambda (time : real, position : real): h(time, position) * test(time, position);
}

fn logarithm(h : Surface) returns(Surface) {
  return lambda (time : real, position : real): log(h(time, position));
}

-- Derivative hypotheses for the local generator calculation.
-- The first spatial derivative is assumed to exist along the whole time slice.
struct RegularAt(field : Surface, time : real, position : real) returns(prop) {
  inTime : differentiableAt(lambda moment: field(moment, position), time);
  inSpace : differentiable(lambda point: field(time, point));
  twiceInSpace : differentiableAt(
    lambda point: spaceDerivative(field, time, point), position);
}

fn generator(mu : fn(real) returns(real), sigma : fn(real) returns(real),
    field : Surface, time : real, position : real) returns(real) {
  return timeDerivative(field, time, position) +
    mu(position) * spaceDerivative(field, time, position) +
    sigma(position) ^ 2 / 2 * spaceCurvature(field, time, position);
}

fn transformedGenerator(mu : fn(real) returns(real), sigma : fn(real) returns(real),
    h : Surface, test : Surface, time : real, position : real) returns(real) {
  return generator(mu, sigma, product(h, test), time, position) / h(time, position);
}

proof_theorem doobHTransform(
    mu : fn(real) returns(real), sigma : fn(real) returns(real),
    h : Surface, test : Surface, time : real, position : real,
    positive : 0 < h(time, position),
    hRegular : RegularAt(h, time, position),
    testRegular : RegularAt(test, time, position),
    backwardEquation : generator(mu, sigma, h, time, position) equals 0)
    returns(transformedGenerator(mu, sigma, h, test, time, position) equals
      timeDerivative(test, time, position) +
        (mu(position) + sigma(position) ^ 2 * spaceDerivative(h, time, position) /
          h(time, position)) * spaceDerivative(test, time, position) +
        sigma(position) ^ 2 / 2 * spaceCurvature(test, time, position)) {
  solve timeProduct : timeDerivative(product(h, test), time, position) equals
      timeDerivative(h, time, position) * test(time, position) +
        h(time, position) * timeDerivative(test, time, position)
    from differentiate [hRegular.inTime, testRegular.inTime];
  solve spaceProduct : spaceDerivative(product(h, test), time, position) equals
      spaceDerivative(h, time, position) * test(time, position) +
        h(time, position) * spaceDerivative(test, time, position)
    from differentiate [hRegular.inSpace, testRegular.inSpace];
  solve curvatureProduct : spaceCurvature(product(h, test), time, position) equals
      spaceCurvature(h, time, position) * test(time, position) +
        2 * spaceDerivative(h, time, position) * spaceDerivative(test, time, position) +
        h(time, position) * spaceCurvature(test, time, position)
    from differentiate [hRegular.inSpace, testRegular.inSpace,
      hRegular.twiceInSpace, testRegular.twiceInSpace];
  solve expansion : generator(mu, sigma, product(h, test), time, position) equals
      (timeDerivative(h, time, position) * test(time, position) +
        h(time, position) * timeDerivative(test, time, position)) +
      mu(position) * (spaceDerivative(h, time, position) * test(time, position) +
        h(time, position) * spaceDerivative(test, time, position)) +
      sigma(position) ^ 2 / 2 *
        (spaceCurvature(h, time, position) * test(time, position) +
          2 * spaceDerivative(h, time, position) * spaceDerivative(test, time, position) +
          h(time, position) * spaceCurvature(test, time, position))
    from derive { rewrite [generator, timeProduct, spaceProduct, curvatureProduct] };
  return derive {
    rewrite [transformedGenerator, expansion] using
      algebra [positive, backwardEquation, generator]
  };
}

proof_theorem logarithmicDerivative(h : Surface, time : real, position : real,
    positive : 0 < h(time, position), regular : RegularAt(h, time, position))
    returns(spaceDerivative(lambda (moment : real, point : real): log(h(moment, point)),
        time, position) equals spaceDerivative(h, time, position) / h(time, position)) {
  return differentiate [regular.inSpace, positive];
}

proof_theorem logarithmicGenerator(
    mu : fn(real) returns(real), sigma : fn(real) returns(real),
    h : Surface, time : real, position : real,
    positive : forall (point : real), 0 < h(time, point),
    regular : RegularAt(h, time, position),
    backwardEquation : generator(mu, sigma, h, time, position) equals 0)
    returns(generator(mu, sigma, logarithm(h), time, position) equals
      -(sigma(position) * spaceDerivative(h, time, position) / h(time, position)) ^ 2 / 2) {
  solve timeLog : timeDerivative(logarithm(h), time, position) equals
      timeDerivative(h, time, position) / h(time, position)
    from differentiate [regular.inTime, positive(position)];
  solve spaceLog : spaceDerivative(logarithm(h), time, position) equals
      spaceDerivative(h, time, position) / h(time, position)
    from differentiate [regular.inSpace, positive(position)];
  solve curvatureLog : spaceCurvature(logarithm(h), time, position) equals
      spaceCurvature(h, time, position) / h(time, position) -
        (spaceDerivative(h, time, position) / h(time, position)) ^ 2
    from differentiate [positive, regular.inSpace, regular.twiceInSpace];
  solve expansion : generator(mu, sigma, logarithm(h), time, position) equals
      timeDerivative(h, time, position) / h(time, position) +
        mu(position) * (spaceDerivative(h, time, position) / h(time, position)) +
        sigma(position) ^ 2 / 2 * (spaceCurvature(h, time, position) / h(time, position) -
          (spaceDerivative(h, time, position) / h(time, position)) ^ 2)
    from derive { rewrite [generator, timeLog, spaceLog, curvatureLog] };
  return chain {
    expansion;
    algebra [positive(position), backwardEquation, generator];
  };
}

proof_theorem constantTransform(mu : fn(real) returns(real), sigma : fn(real) returns(real),
    test : Surface, time : real, position : real)
    returns(transformedGenerator(mu, sigma, lambda (moment : real, point : real): 1,
      test, time, position) equals generator(mu, sigma, test, time, position)) {
  simplify goal [transformedGenerator, product, generator, timeDerivative, spaceDerivative, spaceCurvature, derivative]
}


proof_theorem stochasticDoobHTransform(
    model : Diffusion,
    mu : fn(real) returns(real), sigma : fn(real) returns(real),
    h : Surface, horizon : nonnegativeReal,
    regular : smoothSurface(h),
    positive : forall (time : real, position : real), 0 < h(time, position),
    coefficients : model.Follows(mu, sigma, horizon),
    continuousVolatility : continuous(sigma),
    backwardEquation : forall (time : real, position : real),
      generator(mu, sigma, h, time, position) equals 0,
    bound : real,
    boundedLogSlope : forall (time : nonnegativeReal, sample : model.outcomes),
      abs(model.logSlope(h, horizon, time, sample)) <= bound)
    returns(model.DoobTransform(mu, sigma, h, horizon)) {
  solve harmonic : model.Harmonic(h, horizon)
    from model.harmonicFrom(horizon, coefficients, backwardEquation);
  solve measureChange : model.EquivalentMeasure(h, horizon)
    from model.reweight(regular, positive, horizon, harmonic, boundedLogSlope);
  solve noiseIntegral : model.DrivenIntegral(sigma, h, horizon)
    from model.shiftNoise(regular, positive, horizon, harmonic,
      coefficients, continuousVolatility, boundedLogSlope);
  solve dynamics : model.TransformedEquation(mu, sigma, h, horizon)
    from model.shiftDrift(regular, positive, horizon, coefficients);
  return model.assembleTransform(measureChange, noiseIntegral, dynamics);
}

#check_proof_axioms stochasticDoobHTransform
#check_proof_axioms doobHTransform
#check_proof_axioms logarithmicDerivative
#check_proof_axioms logarithmicGenerator
#check_proof_axioms constantTransform

end DHT
