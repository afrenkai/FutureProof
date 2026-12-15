module

public import FutureProof.Math
public import FutureProof.Math.Measure
public import DHT.IntegralBridge
public import MathFin.Foundations.AdaptedDrift
public import MathFin.Foundations.LocalisationInMeasure

@[expose] public section

open FutureProof

namespace DHT.Stochastic

open MeasureTheory ProbabilityTheory Filter Topology
open scoped NNReal ENNReal
open MathFin.ItoIntegralL2 MathFin.ItoIntegralRiemannBridge MathFin.QuadraticVariationL2

variable {Ω : Type*} [sampleSpace : MeasurableSpace Ω]

proof_theorem convergence_in_measure_transfer(implicit original : Measure(Ω),
    implicit changed : Measure(Ω), requires changedFinite : IsFiniteMeasure(changed),
    implicit sequence : fn(nat, Ω) returns(real), implicit limit : fn(Ω) returns(real),
    dominated : Measure.AbsolutelyContinuous(changed, original),
    measurableSequence : (forall index : nat, AEStronglyMeasurable(lambda (sample : Ω): sequence(index, sample), changed)),
    converges : TendstoInMeasure(original, sequence, atTop, limit))
    returns(TendstoInMeasure(changed, sequence, atTop, limit)) {
  return exists_seq_tendstoInMeasure_atTop_iff(measurableSequence).backward(
    lambda subsequence, increasing: match (converges.comp(increasing.tendsto_atTop).exists_seq_tendsto_ae) {
      case witness(further, both(increasingFurther, pointwise)) {
        return witness(further, both(increasingFurther, dominated.ae_le(pointwise)));
      }
    });
}

proof_theorem convergence_in_measure_sub(implicit measure : Measure(Ω),
    requires measureFinite : IsFiniteMeasure(measure),
    implicit first : fn(nat, Ω) returns(real), implicit second : fn(nat, Ω) returns(real),
    implicit firstLimit : fn(Ω) returns(real), implicit secondLimit : fn(Ω) returns(real),
    measurableFirst : (forall index : nat, AEStronglyMeasurable(lambda (sample : Ω): first(index, sample), measure)),
    measurableSecond : (forall index : nat, AEStronglyMeasurable(lambda (sample : Ω): second(index, sample), measure)),
    firstConverges : TendstoInMeasure(measure, first, atTop, firstLimit),
    secondConverges : TendstoInMeasure(measure, second, atTop, secondLimit))
    returns(TendstoInMeasure(measure,
      lambda (index : nat, sample : Ω): first(index, sample) - second(index, sample),
      atTop, lambda (sample : Ω): firstLimit(sample) - secondLimit(sample))) {
  return exists_seq_tendstoInMeasure_atTop_iff(
    lambda index: measurableFirst(index).sub(measurableSecond(index))).backward(
      lambda subsequence, increasing:
        match (firstConverges.comp(increasing.tendsto_atTop).exists_seq_tendsto_ae) {
          case witness(firstFurther, both(firstIncreasing, firstPointwise)) {
            return match (secondConverges.comp(
              increasing.comp(firstIncreasing).tendsto_atTop).exists_seq_tendsto_ae) {
              case witness(secondFurther, both(secondIncreasing, secondPointwise)) {
                return witness(lambda index: firstFurther(secondFurther(index)),
                  both(firstIncreasing.comp(secondIncreasing),
                    firstPointwise.and(secondPointwise).mono(lambda sample, converges:
                      converges.left.comp(secondIncreasing.tendsto_atTop).sub(converges.right))));
              }
            };
          }
        });
}

proof_theorem integrable_time_of_continuousOn(implicit rate : fn(nonnegativeReal) returns(real),
    implicit horizon : nonnegativeReal, continuousRate : ContinuousOn(rate, Set.Icc(0, horizon)))
    returns(Integrable(rate, timeMeasure.restrict(Set.Ioc(0, horizon)))) {
  return match (MathFin.LocalisationInMeasure.exists_nat_abs_le_Icc(continuousRate)) {
    case witness(bound, bounded) {
      const clamped = lambda (time : nonnegativeReal): rate(min(time, horizon));
      solve continuousClamp : Continuous(clamped) from continuousRate.comp_continuous(
        continuous_id.min(continuous_const), lambda time: both(zero_le, min_le_right(time, horizon)));
      solve boundedClamp : forall time : nonnegativeReal, |clamped(time)| <= (bound : real)
        from lambda time: bounded(min(time, horizon), both(zero_le, min_le_right(time, horizon)));
      solve finiteInterval : not(timeMeasure(Set.Ioc(0, horizon)) equals ⊤)
        from derive { simplify goal [timeMeasure_Ioc, ENNReal.ofReal_ne_top] };
      solve clampedIntegrable : Integrable(clamped, timeMeasure.restrict(Set.Ioc(0, horizon)))
        from Measure.integrableOn_of_bounded(finiteInterval, continuousClamp.aestronglyMeasurable,
          ae_of_all(timeMeasure.restrict(Set.Ioc(0, horizon)), lambda time:
            Real.norm_eq_abs(clamped(time)).trans_le(boundedClamp(time))));
      return clampedIntegrable.congr(ae_restrict_mem(measurableSet_Ioc).mono(lambda time, withinHorizon:
        mapEquality(rate, min_eq_left(withinHorizon.right))));
    }
  };
}

proof_theorem weighted_drift_riemann_limit(implicit rate : fn(nonnegativeReal) returns(real),
    implicit weight : fn(nonnegativeReal) returns(real), implicit horizon : nonnegativeReal,
    continuousRate : ContinuousOn(rate, Set.Icc(0, horizon)),
    continuousWeight : ContinuousOn(weight, Set.Icc(0, horizon)))
    returns(Tendsto(lambda (index : nat): Finset.sum(Finset.range(index), lambda (cell : nat):
      weight(MathFin.unifPart(horizon, index, cell)) *
        (integral(timeMeasure.restrict(Set.Ioc(0, MathFin.unifPart(horizon, index, cell + 1))), rate) -
          integral(timeMeasure.restrict(Set.Ioc(0, MathFin.unifPart(horizon, index, cell))), rate))),
      atTop, nhds(integral(timeMeasure.restrict(Set.Ioc(0, horizon)),
        lambda (time : nonnegativeReal): weight(time) * rate(time))))) {
  return match (MathFin.LocalisationInMeasure.exists_nat_abs_le_Icc(continuousRate)) {
    case witness(rateBound, boundedRate) {
      return match (MathFin.LocalisationInMeasure.exists_nat_abs_le_Icc(continuousWeight)) {
        case witness(weightBound, boundedWeight) {
          const clampedRate = lambda (time : nonnegativeReal, sample : Unit): rate(min(time, horizon));
          const clampedWeight = lambda (time : nonnegativeReal): weight(min(time, horizon));
          solve rateContinuous : forall sample : Unit, Continuous(lambda (time : nonnegativeReal): clampedRate(time, sample))
            from lambda sample: continuousRate.comp_continuous(continuous_id.min(continuous_const),
              lambda time: both(zero_le, min_le_right(time, horizon)));
          solve weightContinuous : Continuous(clampedWeight) from continuousWeight.comp_continuous(
            continuous_id.min(continuous_const), lambda time: both(zero_le, min_le_right(time, horizon)));
          solve rateBounded : forall (time : nonnegativeReal, sample : Unit), |clampedRate(time, sample)| <= (rateBound : real)
            from lambda time, sample: boundedRate(min(time, horizon), both(zero_le, min_le_right(time, horizon)));
          solve weightBounded : forall time : nonnegativeReal, |clampedWeight(time)| <= (weightBound : real)
            from lambda time: boundedWeight(min(time, horizon), both(zero_le, min_le_right(time, horizon)));
          const base = MathFin.AdaptedDrift.tendsto_sum_mul_driftPath_sub(rateContinuous, rateBounded,
            horizon, Unit.unit, weightContinuous.continuousOn, weightBounded);
          solve integralClamp : forall (stop : nonnegativeReal, withinHorizon : stop <= horizon),
            MathFin.AdaptedDrift.driftPath(clampedRate, stop, Unit.unit) equals
              integral(timeMeasure.restrict(Set.Ioc(0, stop)), rate)
            from lambda stop, withinHorizon: setIntegral_congr_fun(measurableSet_Ioc,
              lambda time, withinStop: mapEquality(rate, min_eq_left(withinStop.right.trans(withinHorizon))));
          solve sameSum : forall index : nat,
            Finset.sum(Finset.range(index), lambda (cell : nat): clampedWeight(MathFin.unifPart(horizon, index, cell)) *
              (MathFin.AdaptedDrift.driftPath(clampedRate, MathFin.unifPart(horizon, index, cell + 1), Unit.unit) -
                MathFin.AdaptedDrift.driftPath(clampedRate, MathFin.unifPart(horizon, index, cell), Unit.unit))) equals
            Finset.sum(Finset.range(index), lambda (cell : nat): weight(MathFin.unifPart(horizon, index, cell)) *
              (integral(timeMeasure.restrict(Set.Ioc(0, MathFin.unifPart(horizon, index, cell + 1))), rate) -
                integral(timeMeasure.restrict(Set.Ioc(0, MathFin.unifPart(horizon, index, cell))), rate)))
            from lambda index: Finset.sum_congr(same(Finset.range(index)), lambda cell, withinRange: proof {
              const leftBound = MathFin.unifPart_le_T(Finset.mem_range.forward(withinRange).le, T = horizon);
              const rightBound = MathFin.unifPart_le_T(Nat.succ_le_of_lt(Finset.mem_range.forward(withinRange)), T = horizon);
              return combineEqualities(lambda (value : real, difference : real): value * difference,
                mapEquality(weight, min_eq_left(leftBound)),
                combineEqualities(lambda (first : real, second : real): first - second,
                  integralClamp(MathFin.unifPart(horizon, index, cell + 1), rightBound),
                  integralClamp(MathFin.unifPart(horizon, index, cell), leftBound)));
            });
          solve sameLimit : integral(timeMeasure.restrict(Set.Ioc(0, horizon)),
            lambda (time : nonnegativeReal): clampedWeight(time) * clampedRate(time, Unit.unit)) equals
              integral(timeMeasure.restrict(Set.Ioc(0, horizon)), lambda (time : nonnegativeReal): weight(time) * rate(time))
            from setIntegral_congr_fun(measurableSet_Ioc, lambda time, withinHorizon:
              mapEquality(lambda (moment : nonnegativeReal): weight(moment) * rate(moment),
                min_eq_left(withinHorizon.right)));
          const sameTarget = substitute(lambda (value : real): Tendsto(
            lambda (index : nat): Finset.sum(Finset.range(index), lambda (cell : nat):
              clampedWeight(MathFin.unifPart(horizon, index, cell)) *
                (MathFin.AdaptedDrift.driftPath(clampedRate, MathFin.unifPart(horizon, index, cell + 1), Unit.unit) -
                  MathFin.AdaptedDrift.driftPath(clampedRate, MathFin.unifPart(horizon, index, cell), Unit.unit))),
            atTop, nhds(value)), sameLimit, base);
          return sameTarget.congr'(Filter.Eventually.of_forall(sameSum));
        }
      };
    }
  };
}

#check_proof_axioms convergence_in_measure_transfer
#check_proof_axioms convergence_in_measure_sub
#check_proof_axioms integrable_time_of_continuousOn
#check_proof_axioms weighted_drift_riemann_limit

end DHT.Stochastic
