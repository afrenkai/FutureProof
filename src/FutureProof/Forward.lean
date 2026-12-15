module

public import FutureProof.Math.Measure
public import DHT

@[expose] public section

open FutureProof DHT MeasureTheory
noncomputable section

namespace FutureProof

def marginal (density : Surface) (time : ℝ) : Measure ℝ :=
  volume.withDensity fun position => ENNReal.ofReal (density time position)

fn diffusivity(sigma : Surface) : Surface :=
  lambda time, position: sigma(time, position) ^ 2 / 2

fn flux(drift : Surface, sigma : Surface, density : Surface) : Surface :=
  lambda time, position: product(drift, density)(time, position) -
    spaceDerivative(product(diffusivity(sigma), density), time, position)

fn velocity(drift : Surface, sigma : Surface, density : Surface) : Surface :=
  lambda time, position: flux(drift, sigma, density)(time, position) / density(time, position)

fn forwardDiffusion(drift : Surface, sigma : Surface, density : Surface,
    time : real, position : real) : real :=
  -spaceDerivative(product(drift, density), time, position) +
    spaceCurvature(product(diffusivity(sigma), density), time, position)

end FutureProof
