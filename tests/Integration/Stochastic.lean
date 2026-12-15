import DHT
import Integration.StochasticGraphs

#check_proof_axioms DHT.Stochastic.bounded_integral_terminal

#check_proof_axioms DHT.Stochastic.convergence_in_measure_transfer
#check_proof_axioms DHT.Stochastic.convergence_in_measure_sub
#check_proof_axioms DHT.Stochastic.integrable_time_of_continuousOn
#check_proof_axioms DHT.Stochastic.weighted_drift_riemann_limit
#check_proof_axioms DHT.Stochastic.ContinuousItoIntegralOn.unique
#check_proof_axioms DHT.Stochastic.ContinuousItoIntegralOn.congr_rate
#check_proof_axioms DHT.Stochastic.riemann_sum_stronglyMeasurable
#check_proof_axioms DHT.Stochastic.riemann_sum_sub_driver
#check_proof_axioms DHT.Stochastic.ItoModel.integral_agrees_with_native
#check_proof_axioms DHT.Stochastic.ItoModel.volatility_predictable
#check_proof_axioms DHT.Stochastic.ItoModel.driftCorrection_predictable
#check_proof_axioms DHT.Stochastic.ItoModel.transformedIntegral_adapted
#check_proof_axioms DHT.Stochastic.ItoModel.transformedIntegral_continuous
#check_proof_axioms DHT.Stochastic.ItoModel.transformedIntegral_approximation
#check_proof_axioms DHT.Stochastic.ItoModel.transformedIntegral_isItoIntegral
#check_proof_axioms DHT.Stochastic.ItoModel.transformed_process_equation
#check_proof_axioms DHT.Stochastic.ItoModel.harmonic_of_backward_equation
#check_proof_axioms DHT.Stochastic.ItoModel.doob_h_transform
#check_proof_axioms DHT.Diffusion.transform
#check_proof_axioms DHT.stochasticDoobHTransform

#check_proof_axioms DHT.Stochastic.ItoModel.transformed_diffusion_integral
#check_proof_axioms DHT.Stochastic.ItoModel.transformed_diffusion_equation
#check_proof_axioms DHT.Diffusion.harmonicFrom
#check_proof_axioms DHT.Diffusion.reweight
#check_proof_axioms DHT.Diffusion.shiftNoise
#check_proof_axioms DHT.Diffusion.shiftDrift
#check_proof_axioms DHT.Diffusion.assembleTransform

#check_proof_axioms DHT.MeasureChange.hMeasure_probability
#check_proof_axioms DHT.MeasureChange.hMeasure_equivalent
#check_proof_axioms MathFin.Btheta_isQBrownianMotion_predictable_of_bdd
#check_proof_axioms MathFin.ItoFormulaAdapted.ito_formula_adapted_unbounded_process
#check_proof_axioms DHT.Stochastic.increment_independent_of_past
#check_proof_axioms DHT.Stochastic.SurfaceRegularity.logarithm
#check_proof_axioms DHT.Stochastic.logarithmic_ito_drift
#check_proof_axioms DHT.Stochastic.ItoModel.hDensity_normalized
#check_proof_axioms DHT.Stochastic.ItoModel.transformedMeasure_probability
#check_proof_axioms DHT.Stochastic.ItoModel.transformedMeasure_equivalent
#check_proof_axioms DHT.Stochastic.ItoModel.transformedBrownian_isBrownian

open Lean Elab Term Meta FutureProof DHT

namespace StochasticTests

proof_fill
proof_theorem repairedStochastic(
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
    from hole;
  solve measureChange : model.EquivalentMeasure(h, horizon)
    from hole;
  solve noiseIntegral : model.DrivenIntegral(sigma, h, horizon)
    from hole;
  solve dynamics : model.TransformedEquation(mu, sigma, h, horizon)
    from hole;
  return model.assembleTransform(measureChange, noiseIntegral, dynamics);
}
 with {
  harmonic from model.harmonicFrom(horizon, coefficients, backwardEquation);
  measureChange from model.reweight(regular, positive, horizon, harmonic, boundedLogSlope);
  noiseIntegral from model.shiftNoise(regular, positive, horizon, harmonic,
      coefficients, continuousVolatility, boundedLogSlope);
  dynamics from model.shiftDrift(regular, positive, horizon, coefficients);
}

#check_proof_axioms repairedStochastic

end StochasticTests
