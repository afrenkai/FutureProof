import DHT.DoobTransform

namespace DHT.Stochastic

open MeasureTheory ProbabilityTheory Filter Topology
open scoped NNReal ENNReal
open MathFin.ItoIntegralL2 MathFin.ItoIntegralRiemannBridge MathFin.QuadraticVariationL2
open MathFin.ItoIntegralBrownian MathFin.ItoIntegralProcessGeneral
  MathFin.ItoIntegralProcessContinuousModification MathFin.ItoIntegralLocalised
  MathFin.ItoIntegralPredictable

variable {Ω : Type*} [sampleSpace : MeasurableSpace Ω]
  {originalMeasure : Measure Ω} [probability : IsProbabilityMeasure originalMeasure]
  {changedMeasure : Measure Ω} [changedProbability : IsProbabilityMeasure changedMeasure]
  {brownian : ℝ≥0 → Ω → ℝ} {filtration : Filtration ℝ≥0 sampleSpace}
  {process : ℝ≥0 → Ω → ℝ} {horizon : ℝ≥0}

-- IntegralBridge: original theorem types.
example : ∀ {measurableBrownian : ∀ time, Measurable (brownian time)}
    {integrand : ℝ≥0 → Ω → ℝ}
    (predictable : IsStronglyPredictable (natFiltration measurableBrownian) integrand),
    IsStronglyPredictable (natFiltration measurableBrownian)
      (fun time sample => -integrand time sample) :=
  @negative_predictable Ω sampleSpace brownian

example : ∀ {integrand : ℝ≥0 → Ω → ℝ} {bound : ℝ}
    (bounded : ∀ time sample, |integrand time sample| ≤ bound),
    ∀ time sample, |-integrand time sample| ≤ bound :=
  @negative_bound Ω sampleSpace

example : ∀ (isBrownian : IsPreBrownianReal brownian originalMeasure) (horizon : ℝ≥0)
    (measurableBrownian : ∀ time, Measurable (brownian time))
    {integrand : ℝ≥0 → Ω → ℝ}
    (predictable : IsStronglyPredictable (natFiltration measurableBrownian) integrand)
    {bound : ℝ} (bounded : ∀ time sample, |integrand time sample| ≤ bound),
    MathFin.itoIntPred isBrownian horizon measurableBrownian
        (negative_predictable predictable) (negative_bound bounded) =ᵐ[originalMeasure]
      fun sample => -MathFin.itoIntPred isBrownian horizon measurableBrownian predictable bounded sample :=
  @bounded_integral_negative Ω sampleSpace originalMeasure probability brownian

example : ∀ (isBrownian : IsPreBrownianReal brownian originalMeasure) (horizon : ℝ≥0)
    (measurableBrownian : ∀ time, Measurable (brownian time))
    {integrand : ℝ≥0 → Ω → ℝ}
    (predictable : IsStronglyPredictable (natFiltration measurableBrownian) integrand)
    {bound : ℝ} (bounded : ∀ time sample, |integrand time sample| ≤ bound),
    MathFin.ZTpred isBrownian horizon measurableBrownian predictable bounded =ᵐ[originalMeasure]
      fun sample => Real.exp
        (-MathFin.itoIntPred isBrownian horizon measurableBrownian predictable bounded sample -
          (1 / 2) * ∫ time : ℝ≥0 in Set.Ioc 0 horizon,
            integrand time sample ^ 2 ∂timeMeasure) :=
  @bounded_density_exp Ω sampleSpace originalMeasure probability brownian

example : ∀ {filtration : Filtration ℝ≥0 sampleSpace} {integrand : ℝ≥0 → Ω → ℝ}
    (predictable : IsStronglyPredictable filtration integrand),
    StronglyAdapted filtration
      (fun time sample => ∫ moment : ℝ≥0 in Set.Ioc 0 time,
        integrand moment sample ∂timeMeasure) :=
  @predictable_integral_adapted Ω sampleSpace

example : ∀ (horizon : ℝ≥0)
    (measurableBrownian : ∀ time, Measurable (brownian time))
    {integrand : ℝ≥0 → Ω → ℝ}
    (predictable : IsStronglyPredictable (natFiltration measurableBrownian) integrand)
    {bound : ℝ} (bounded : ∀ time sample, |integrand time sample| ≤ bound)
    {time : ℝ≥0} (withinHorizon : time ≤ horizon),
    MathFin.BthetaPred (μ := originalMeasure) horizon measurableBrownian
        (negative_predictable predictable) (negative_bound bounded) time =ᵐ[originalMeasure]
      fun sample => brownian time sample -
        ∫ moment : ℝ≥0 in Set.Ioc 0 time, integrand moment sample ∂timeMeasure :=
  @bounded_brownian_shift Ω sampleSpace originalMeasure probability brownian

-- IntegralLimits: original theorem types.
example : ∀ {original changed : Measure Ω} [changedFinite : IsFiniteMeasure changed]
    {sequence : ℕ → Ω → ℝ} {limit : Ω → ℝ}
    (dominated : changed ≪ original)
    (measurableSequence : ∀ index, AEStronglyMeasurable (sequence index) changed)
    (converges : TendstoInMeasure original sequence atTop limit),
    TendstoInMeasure changed sequence atTop limit :=
  @convergence_in_measure_transfer Ω sampleSpace

example : ∀ {measure : Measure Ω} [measureFinite : IsFiniteMeasure measure]
    {first second : ℕ → Ω → ℝ} {firstLimit secondLimit : Ω → ℝ}
    (measurableFirst : ∀ index, AEStronglyMeasurable (first index) measure)
    (measurableSecond : ∀ index, AEStronglyMeasurable (second index) measure)
    (firstConverges : TendstoInMeasure measure first atTop firstLimit)
    (secondConverges : TendstoInMeasure measure second atTop secondLimit),
    TendstoInMeasure measure (fun index sample => first index sample - second index sample)
      atTop (fun sample => firstLimit sample - secondLimit sample) :=
  @convergence_in_measure_sub Ω sampleSpace

example : ∀ {rate : ℝ≥0 → ℝ} {horizon : ℝ≥0}
    (continuousRate : ContinuousOn rate (Set.Icc 0 horizon)),
    Integrable rate (timeMeasure.restrict (Set.Ioc 0 horizon)) :=
  @integrable_time_of_continuousOn 

example : ∀ {rate weight : ℝ≥0 → ℝ} {horizon : ℝ≥0}
    (continuousRate : ContinuousOn rate (Set.Icc 0 horizon))
    (continuousWeight : ContinuousOn weight (Set.Icc 0 horizon)),
    Tendsto
      (fun index => ∑ cell ∈ Finset.range index, weight (MathFin.unifPart horizon index cell) *
        ((∫ time : ℝ≥0 in Set.Ioc 0 (MathFin.unifPart horizon index (cell + 1)), rate time ∂timeMeasure) -
          ∫ time : ℝ≥0 in Set.Ioc 0 (MathFin.unifPart horizon index cell), rate time ∂timeMeasure))
      atTop (𝓝 (∫ time : ℝ≥0 in Set.Ioc 0 horizon, weight time * rate time ∂timeMeasure)) :=
  @weighted_drift_riemann_limit 

-- LogDensity: original theorem types.
example : ∀ (model : ItoModel originalMeasure)
    {h timePartial spacePartial spaceSecond : ℝ → ℝ → ℝ}
    (regular : SurfaceRegularity h timePartial spacePartial spaceSecond)
    (positive : ∀ time position, 0 < h time position) (horizon : ℝ≥0)
    (harmonic : model.HarmonicAlong timePartial spacePartial spaceSecond horizon),
    ∀ᵐ sample ∂originalMeasure, ∀ time ∈ Set.Icc 0 horizon,
      Real.log (h time (model.process horizon time sample)) - Real.log (h 0 model.initial) =
        predItoIntegral (μ := originalMeasure) horizon model.measurableBrownian
          (model.logIntegrand_predictable regular positive horizon) time sample -
        (1 / 2) * ∫ moment : ℝ≥0 in Set.Ioc 0 time,
          model.logIntegrand h spacePartial horizon moment sample ^ 2 ∂timeMeasure :=
  @ItoModel.log_density_process Ω sampleSpace originalMeasure probability

example : ∀ (model : ItoModel originalMeasure)
    {h timePartial spacePartial spaceSecond : ℝ → ℝ → ℝ}
    (regular : SurfaceRegularity h timePartial spacePartial spaceSecond)
    (positive : ∀ time position, 0 < h time position) (horizon : ℝ≥0)
    (harmonic : model.HarmonicAlong timePartial spacePartial spaceSecond horizon)
    {bound : ℝ}
    (bounded : ∀ time sample, |model.logIntegrand h spacePartial horizon time sample| ≤ bound),
    (fun sample => Real.log (h horizon (model.process horizon horizon sample)) -
        Real.log (h 0 model.initial)) =ᵐ[originalMeasure]
      fun sample =>
        MathFin.itoIntPred model.isBrownian horizon model.measurableBrownian
          (model.logIntegrand_predictable regular positive horizon) bounded sample -
        (1 / 2) * ∫ time : ℝ≥0 in Set.Ioc 0 horizon,
          model.logIntegrand h spacePartial horizon time sample ^ 2 ∂timeMeasure :=
  @ItoModel.log_density_terminal Ω sampleSpace originalMeasure probability

example : ∀ (model : ItoModel originalMeasure)
    {h timePartial spacePartial spaceSecond : ℝ → ℝ → ℝ}
    (regular : SurfaceRegularity h timePartial spacePartial spaceSecond)
    (positive : ∀ time position, 0 < h time position) (horizon : ℝ≥0)
    (harmonic : model.HarmonicAlong timePartial spacePartial spaceSecond horizon)
    {bound : ℝ}
    (bounded : ∀ time sample, |model.logIntegrand h spacePartial horizon time sample| ≤ bound),
    model.hDensity h horizon =ᵐ[originalMeasure]
      fun sample => Real.exp
        (MathFin.itoIntPred model.isBrownian horizon model.measurableBrownian
          (model.logIntegrand_predictable regular positive horizon) bounded sample -
          (1 / 2) * ∫ time : ℝ≥0 in Set.Ioc 0 horizon,
            model.logIntegrand h spacePartial horizon time sample ^ 2 ∂timeMeasure) :=
  @ItoModel.hDensity_eq_exp Ω sampleSpace originalMeasure probability

example : ∀ (model : ItoModel originalMeasure)
    {h timePartial spacePartial spaceSecond : ℝ → ℝ → ℝ}
    (regular : SurfaceRegularity h timePartial spacePartial spaceSecond)
    (positive : ∀ time position, 0 < h time position) (horizon : ℝ≥0)
    (harmonic : model.HarmonicAlong timePartial spacePartial spaceSecond horizon)
    {bound : ℝ}
    (bounded : ∀ time sample, |model.logIntegrand h spacePartial horizon time sample| ≤ bound),
    model.hDensity h horizon =ᵐ[originalMeasure]
      MathFin.ZTpred model.isBrownian horizon model.measurableBrownian
        (negative_predictable (model.logIntegrand_predictable regular positive horizon))
        (negative_bound bounded) :=
  @ItoModel.hDensity_eq_girsanov Ω sampleSpace originalMeasure probability

example : ∀ (model : ItoModel originalMeasure)
    {h : ℝ → ℝ → ℝ} (positive : ∀ time position, 0 < h time position)
    (horizon : ℝ≥0) (sample : Ω),
    0 < model.hDensity h horizon sample :=
  @ItoModel.hDensity_positive Ω sampleSpace originalMeasure probability

example : ∀ (model : ItoModel originalMeasure)
    {h timePartial spacePartial spaceSecond : ℝ → ℝ → ℝ}
    (regular : SurfaceRegularity h timePartial spacePartial spaceSecond)
    (positive : ∀ time position, 0 < h time position) (horizon : ℝ≥0)
    (harmonic : model.HarmonicAlong timePartial spacePartial spaceSecond horizon)
    {bound : ℝ}
    (bounded : ∀ time sample, |model.logIntegrand h spacePartial horizon time sample| ≤ bound),
    Integrable (model.hDensity h horizon) originalMeasure ∧
      ∫ sample, model.hDensity h horizon sample ∂originalMeasure = 1 :=
  @ItoModel.hDensity_normalized Ω sampleSpace originalMeasure probability

example : ∀ (model : ItoModel originalMeasure)
    {h timePartial spacePartial spaceSecond : ℝ → ℝ → ℝ}
    (regular : SurfaceRegularity h timePartial spacePartial spaceSecond)
    (positive : ∀ time position, 0 < h time position) (horizon : ℝ≥0)
    (harmonic : model.HarmonicAlong timePartial spacePartial spaceSecond horizon)
    {bound : ℝ}
    (bounded : ∀ time sample, |model.logIntegrand h spacePartial horizon time sample| ≤ bound),
    model.transformedMeasure h horizon = originalMeasure.withDensity
      (fun sample => ENNReal.ofReal (MathFin.ZTpred model.isBrownian horizon
        model.measurableBrownian
        (negative_predictable (model.logIntegrand_predictable regular positive horizon))
        (negative_bound bounded) sample)) :=
  @ItoModel.transformedMeasure_eq_girsanov Ω sampleSpace originalMeasure probability

example : ∀ (model : ItoModel originalMeasure)
    {h timePartial spacePartial spaceSecond : ℝ → ℝ → ℝ}
    (regular : SurfaceRegularity h timePartial spacePartial spaceSecond)
    (positive : ∀ time position, 0 < h time position) (horizon : ℝ≥0)
    (harmonic : model.HarmonicAlong timePartial spacePartial spaceSecond horizon)
    {bound : ℝ}
    (bounded : ∀ time sample, |model.logIntegrand h spacePartial horizon time sample| ≤ bound),
    IsProbabilityMeasure (model.transformedMeasure h horizon) :=
  @ItoModel.transformedMeasure_probability Ω sampleSpace originalMeasure probability

example : ∀ (model : ItoModel originalMeasure)
    {h timePartial spacePartial spaceSecond : ℝ → ℝ → ℝ}
    (regular : SurfaceRegularity h timePartial spacePartial spaceSecond)
    (positive : ∀ time position, 0 < h time position) (horizon : ℝ≥0)
    (harmonic : model.HarmonicAlong timePartial spacePartial spaceSecond horizon)
    {bound : ℝ}
    (bounded : ∀ time sample, |model.logIntegrand h spacePartial horizon time sample| ≤ bound),
    model.transformedMeasure h horizon ≪ originalMeasure ∧
      originalMeasure ≪ model.transformedMeasure h horizon :=
  @ItoModel.transformedMeasure_equivalent Ω sampleSpace originalMeasure probability

-- FilteredBrownian: original theorem types.
example : ∀ (exponentialMartingale : MathFin.IsExpQMartingale changedMeasure filtration process horizon)
    {earlier later : ℝ≥0} (ordered : earlier ≤ later) (withinHorizon : later ≤ horizon)
    {past : Set Ω} (measurablePast : MeasurableSet[filtration earlier] past)
    {values : Set ℝ} (measurableValues : MeasurableSet values),
    changedMeasure (past ∩ (fun sample => process later sample - process earlier sample) ⁻¹' values) =
      changedMeasure past *
        changedMeasure ((fun sample => process later sample - process earlier sample) ⁻¹' values) :=
  @increment_independent_of_past Ω sampleSpace changedMeasure changedProbability filtration process horizon

-- TransformedBrownian: original theorem types.
example : ∀ (model : ItoModel originalMeasure)
    {h timePartial spacePartial spaceSecond : ℝ → ℝ → ℝ}
    (regular : SurfaceRegularity h timePartial spacePartial spaceSecond)
    (positive : ∀ time position, 0 < h time position) (horizon : ℝ≥0),
    StronglyAdapted (natFiltration model.measurableBrownian)
      (model.transformedBrownian h spacePartial horizon) :=
  @ItoModel.transformedBrownian_adapted Ω sampleSpace originalMeasure probability

example : ∀ (model : ItoModel originalMeasure)
    {h timePartial spacePartial spaceSecond : ℝ → ℝ → ℝ}
    (regular : SurfaceRegularity h timePartial spacePartial spaceSecond)
    (positive : ∀ time position, 0 < h time position) (horizon : ℝ≥0),
    ∀ᵐ sample ∂model.transformedMeasure h horizon,
      ContinuousOn (fun time => model.transformedBrownian h spacePartial horizon time sample)
        (Set.Icc 0 horizon) :=
  @ItoModel.transformedBrownian_continuous Ω sampleSpace originalMeasure probability

example : ∀ (model : ItoModel originalMeasure)
    {h timePartial spacePartial spaceSecond : ℝ → ℝ → ℝ}
    (regular : SurfaceRegularity h timePartial spacePartial spaceSecond)
    (positive : ∀ time position, 0 < h time position) (horizon : ℝ≥0)
    {bound : ℝ}
    (bounded : ∀ time sample, |model.logIntegrand h spacePartial horizon time sample| ≤ bound)
    {time : ℝ≥0} (withinHorizon : time ≤ horizon),
    MathFin.BthetaPred (μ := originalMeasure) horizon model.measurableBrownian
        (negative_predictable (model.logIntegrand_predictable regular positive horizon))
        (negative_bound bounded) time =ᵐ[model.transformedMeasure h horizon]
      model.transformedBrownian h spacePartial horizon time :=
  @ItoModel.transformedBrownian_modification Ω sampleSpace originalMeasure probability

example : ∀ (model : ItoModel originalMeasure)
    {h timePartial spacePartial spaceSecond : ℝ → ℝ → ℝ}
    (regular : SurfaceRegularity h timePartial spacePartial spaceSecond)
    (positive : ∀ time position, 0 < h time position) (horizon : ℝ≥0)
    (harmonic : model.HarmonicAlong timePartial spacePartial spaceSecond horizon)
    {bound : ℝ}
    (bounded : ∀ time sample, |model.logIntegrand h spacePartial horizon time sample| ≤ bound),
    MathFin.IsBrownianOn (model.transformedMeasure h horizon) horizon
      (model.transformedBrownian h spacePartial horizon) :=
  @ItoModel.transformedBrownian_laws Ω sampleSpace originalMeasure probability

example : ∀ (model : ItoModel originalMeasure)
    {h timePartial spacePartial spaceSecond : ℝ → ℝ → ℝ}
    (regular : SurfaceRegularity h timePartial spacePartial spaceSecond)
    (positive : ∀ time position, 0 < h time position) (horizon : ℝ≥0)
    (harmonic : model.HarmonicAlong timePartial spacePartial spaceSecond horizon)
    {bound : ℝ}
    (bounded : ∀ time sample, |model.logIntegrand h spacePartial horizon time sample| ≤ bound)
    {earlier later : ℝ≥0} (ordered : earlier ≤ later) (withinHorizon : later ≤ horizon)
    {past : Set Ω} (measurablePast : MeasurableSet[natFiltration model.measurableBrownian earlier] past)
    {values : Set ℝ} (measurableValues : MeasurableSet values),
    model.transformedMeasure h horizon
        (past ∩ (fun sample => model.transformedBrownian h spacePartial horizon later sample -
          model.transformedBrownian h spacePartial horizon earlier sample) ⁻¹' values) =
      model.transformedMeasure h horizon past *
        model.transformedMeasure h horizon
          ((fun sample => model.transformedBrownian h spacePartial horizon later sample -
            model.transformedBrownian h spacePartial horizon earlier sample) ⁻¹' values) :=
  @ItoModel.transformedBrownian_independent_of_past Ω sampleSpace originalMeasure probability

example : ∀ (model : ItoModel originalMeasure)
    {h timePartial spacePartial spaceSecond : ℝ → ℝ → ℝ}
    (regular : SurfaceRegularity h timePartial spacePartial spaceSecond)
    (positive : ∀ time position, 0 < h time position) (horizon : ℝ≥0)
    (harmonic : model.HarmonicAlong timePartial spacePartial spaceSecond horizon)
    {bound : ℝ}
    (bounded : ∀ time sample, |model.logIntegrand h spacePartial horizon time sample| ≤ bound),
    FilteredBrownianOn (model.transformedMeasure h horizon)
      (natFiltration model.measurableBrownian)
      (model.transformedBrownian h spacePartial horizon) horizon :=
  @ItoModel.transformedBrownian_isBrownian Ω sampleSpace originalMeasure probability

-- ChangeIntegrator: original theorem types.
example : ∀ (model : ItoModel originalMeasure),
    IsStronglyPredictable (natFiltration model.measurableBrownian) model.volatility :=
  @ItoModel.volatility_predictable Ω sampleSpace originalMeasure probability

example : ∀ (model : ItoModel originalMeasure)
    {h timePartial spacePartial spaceSecond : ℝ → ℝ → ℝ}
    (regular : SurfaceRegularity h timePartial spacePartial spaceSecond)
    (positive : ∀ time position, 0 < h time position) (horizon : ℝ≥0),
    IsStronglyPredictable (natFiltration model.measurableBrownian)
      (model.driftCorrection h spacePartial horizon) :=
  @ItoModel.driftCorrection_predictable Ω sampleSpace originalMeasure probability

example : ∀ (model : ItoModel originalMeasure)
    {h timePartial spacePartial spaceSecond : ℝ → ℝ → ℝ}
    (regular : SurfaceRegularity h timePartial spacePartial spaceSecond)
    (positive : ∀ time position, 0 < h time position) (horizon : ℝ≥0),
    StronglyAdapted (natFiltration model.measurableBrownian)
      (model.transformedIntegral h spacePartial horizon) :=
  @ItoModel.transformedIntegral_adapted Ω sampleSpace originalMeasure probability

example : ∀ (model : ItoModel originalMeasure)
    {h timePartial spacePartial spaceSecond : ℝ → ℝ → ℝ}
    (regular : SurfaceRegularity h timePartial spacePartial spaceSecond)
    (positive : ∀ time position, 0 < h time position) (horizon : ℝ≥0),
    ∀ᵐ sample ∂model.transformedMeasure h horizon,
      ContinuousOn (fun time => model.transformedIntegral h spacePartial horizon time sample)
        (Set.Icc 0 horizon) :=
  @ItoModel.transformedIntegral_continuous Ω sampleSpace originalMeasure probability

example : ∀ (model : ItoModel originalMeasure)
    {h timePartial spacePartial spaceSecond : ℝ → ℝ → ℝ}
    (regular : SurfaceRegularity h timePartial spacePartial spaceSecond)
    (positive : ∀ time position, 0 < h time position) (horizon : ℝ≥0)
    (harmonic : model.HarmonicAlong timePartial spacePartial spaceSecond horizon)
    {bound : ℝ}
    (bounded : ∀ time sample, |model.logIntegrand h spacePartial horizon time sample| ≤ bound)
    {time : ℝ≥0} (withinHorizon : time ≤ horizon),
    TendstoInMeasure (model.transformedMeasure h horizon)
      (riemannσ (B := model.transformedBrownian h spacePartial horizon) model.volatility time)
      atTop (model.transformedIntegral h spacePartial horizon time) :=
  @ItoModel.transformedIntegral_approximation Ω sampleSpace originalMeasure probability

example : ∀ (model : ItoModel originalMeasure)
    {h timePartial spacePartial spaceSecond : ℝ → ℝ → ℝ}
    (regular : SurfaceRegularity h timePartial spacePartial spaceSecond)
    (positive : ∀ time position, 0 < h time position) (horizon : ℝ≥0)
    (harmonic : model.HarmonicAlong timePartial spacePartial spaceSecond horizon)
    {bound : ℝ}
    (bounded : ∀ time sample, |model.logIntegrand h spacePartial horizon time sample| ≤ bound),
    ContinuousItoIntegralOn (model.transformedMeasure h horizon)
      (natFiltration model.measurableBrownian) (model.transformedBrownian h spacePartial horizon)
      model.volatility (model.transformedIntegral h spacePartial horizon) horizon :=
  @ItoModel.transformedIntegral_isItoIntegral Ω sampleSpace originalMeasure probability

example : ∀ (model : ItoModel originalMeasure)
    {h timePartial spacePartial spaceSecond : ℝ → ℝ → ℝ}
    (regular : SurfaceRegularity h timePartial spacePartial spaceSecond)
    (positive : ∀ time position, 0 < h time position) (horizon : ℝ≥0),
    ∀ᵐ sample ∂model.transformedMeasure h horizon, ∀ time ∈ Set.Icc 0 horizon,
      model.process horizon time sample = model.initial +
        (∫ moment : ℝ≥0 in Set.Ioc 0 time,
          model.drift moment sample + model.driftCorrection h spacePartial horizon moment sample ∂timeMeasure) +
        model.transformedIntegral h spacePartial horizon time sample :=
  @ItoModel.transformed_process_equation Ω sampleSpace originalMeasure probability

-- DoobTransform: original theorem types.
example : ∀ (model : ItoModel originalMeasure)
    {mu sigma : ℝ → ℝ} {timePartial spacePartial spaceSecond : ℝ → ℝ → ℝ}
    {horizon : ℝ≥0} (coefficients : model.DiffusionAlong mu sigma horizon)
    (backwardEquation : ∀ time position,
      timePartial time position + mu position * spacePartial time position +
        sigma position ^ 2 / 2 * spaceSecond time position = 0),
    model.HarmonicAlong timePartial spacePartial spaceSecond horizon :=
  @ItoModel.harmonic_of_backward_equation Ω sampleSpace originalMeasure probability

example : ∀ (model : ItoModel originalMeasure)
    {mu sigma : ℝ → ℝ} {h timePartial spacePartial spaceSecond : ℝ → ℝ → ℝ}
    (regular : SurfaceRegularity h timePartial spacePartial spaceSecond)
    (positive : ∀ time position, 0 < h time position) (horizon : ℝ≥0)
    (harmonic : model.HarmonicAlong timePartial spacePartial spaceSecond horizon)
    (coefficients : model.DiffusionAlong mu sigma horizon)
    (continuousSigma : Continuous sigma)
    {bound : ℝ}
    (bounded : ∀ time sample, |model.logIntegrand h spacePartial horizon time sample| ≤ bound),
    model.DrivenIntegral sigma h spacePartial horizon :=
  @ItoModel.transformed_diffusion_integral Ω sampleSpace originalMeasure probability

example : ∀ (model : ItoModel originalMeasure)
    {mu sigma : ℝ → ℝ} {h timePartial spacePartial spaceSecond : ℝ → ℝ → ℝ}
    (regular : SurfaceRegularity h timePartial spacePartial spaceSecond)
    (positive : ∀ time position, 0 < h time position) (horizon : ℝ≥0)
    (coefficients : model.DiffusionAlong mu sigma horizon),
    model.TransformedEquation mu sigma h spacePartial horizon :=
  @ItoModel.transformed_diffusion_equation Ω sampleSpace originalMeasure probability

example : ∀ (model : ItoModel originalMeasure)
    {mu sigma : ℝ → ℝ} {h timePartial spacePartial spaceSecond : ℝ → ℝ → ℝ}
    (regular : SurfaceRegularity h timePartial spacePartial spaceSecond)
    (positive : ∀ time position, 0 < h time position) (horizon : ℝ≥0)
    (coefficients : model.DiffusionAlong mu sigma horizon)
    (continuousSigma : Continuous sigma)
    (backwardEquation : ∀ time position,
      timePartial time position + mu position * spacePartial time position +
        sigma position ^ 2 / 2 * spaceSecond time position = 0)
    {bound : ℝ}
    (bounded : ∀ time sample, |model.logIntegrand h spacePartial horizon time sample| ≤ bound),
    DoobHTransformOn model mu sigma h spacePartial horizon :=
  @ItoModel.doob_h_transform Ω sampleSpace originalMeasure probability

end DHT.Stochastic
