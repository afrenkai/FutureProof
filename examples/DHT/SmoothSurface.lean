module

public import FutureProof.Math
public import DHT.Backend
public import MathFin.Foundations.ItoFormulaAdaptedProcess

@[expose] public section

open FutureProof

namespace DHT

type Surface = fn(real, real) returns(real);

namespace Stochastic

struct SurfaceRegularity(h : Surface,
    timePartial : Surface,
    spacePartial : Surface,
    spaceSecond : Surface) returns(prop) {
  timeRule : forall (time : real, position : real),
    HasDerivAt(lambda (moment : real): h(moment, position), timePartial(time, position), time);
  spaceRule : forall (time : real, position : real),
    HasDerivAt(lambda (point : real): h(time, point), spacePartial(time, position), position);
  curvatureRule : forall (time : real, position : real),
    HasDerivAt(lambda (point : real): spacePartial(time, point), spaceSecond(time, position), position);
  continuousTimePartial : Continuous(lambda (point : tuple[real, real]): timePartial(point.fst, point.snd));
  continuousSpacePartial : Continuous(lambda (point : tuple[real, real]): spacePartial(point.fst, point.snd));
  continuousSpaceSecond : Continuous(lambda (point : tuple[real, real]): spaceSecond(point.fst, point.snd));
}

proof_theorem SurfaceRegularity.continuous(
    implicit h : Surface,
    implicit timePartial : Surface,
    implicit spacePartial : Surface,
    implicit spaceSecond : Surface,
    regular : SurfaceRegularity(h, timePartial, spacePartial, spaceSecond))
    returns(Continuous(lambda (point : tuple[real, real]): h(point.fst, point.snd))) {
  return MathFin.continuous_uncurry_of_continuous_partials(regular.timeRule, regular.spaceRule,
    regular.continuousTimePartial, regular.continuousSpacePartial);
}

proof_theorem SurfaceRegularity.logarithm(
    implicit h : Surface,
    implicit timePartial : Surface,
    implicit spacePartial : Surface,
    implicit spaceSecond : Surface,
    regular : SurfaceRegularity(h, timePartial, spacePartial, spaceSecond),
    positive : forall (time : real, position : real), 0 < h(time, position)) returns(
      SurfaceRegularity(
        lambda (time : real, position : real): Real.log(h(time, position)),
        lambda (time : real, position : real): timePartial(time, position) / h(time, position),
        lambda (time : real, position : real): spacePartial(time, position) / h(time, position),
        lambda (time : real, position : real): spaceSecond(time, position) / h(time, position) -
          (spacePartial(time, position) / h(time, position)) ^ 2)) {
  const nonzero : forall point : tuple[real, real], not(h(point.fst, point.snd) equals 0)
    from lambda (point : tuple[real, real]): ne_of_gt(positive(point.fst, point.snd));
  solve quotientCurvature : forall (time : real, position : real),
    HasDerivAt(lambda (point : real): spacePartial(time, point) / h(time, point),
      spaceSecond(time, position) / h(time, position) -
        (spacePartial(time, position) / h(time, position)) ^ 2, position)
    from lambda (time : real, position : real): proof {
      const nonzeroAt = ne_of_gt(positive(time, position));
      solve sameSlope :
        (spaceSecond(time, position) * h(time, position) -
          spacePartial(time, position) * spacePartial(time, position)) / h(time, position) ^ 2
        equals spaceSecond(time, position) / h(time, position) -
          (spacePartial(time, position) / h(time, position)) ^ 2
        from algebra [nonzeroAt];
      const quotientDerivative = regular.curvatureRule(time, position).fun_div(
        regular.spaceRule(time, position), nonzeroAt);
      return substitute(lambda (slope : real): HasDerivAt(
        lambda (point : real): spacePartial(time, point) / h(time, point), slope, position),
        sameSlope, quotientDerivative);
    };
  solve logarithmicTime : forall (time : real, position : real),
    HasDerivAt(lambda (moment : real): Real.log(h(moment, position)),
      timePartial(time, position) / h(time, position), time)
    from lambda (time : real, position : real): regular.timeRule(time, position).log(
      ne_of_gt(positive(time, position)));
  solve logarithmicSpace : forall (time : real, position : real),
    HasDerivAt(lambda (point : real): Real.log(h(time, point)),
      spacePartial(time, position) / h(time, position), position)
    from lambda (time : real, position : real): regular.spaceRule(time, position).log(
      ne_of_gt(positive(time, position)));
  solve continuousLogTime : Continuous(lambda (point : tuple[real, real]):
    timePartial(point.fst, point.snd) / h(point.fst, point.snd))
    from regular.continuousTimePartial.div(regular.continuous, nonzero);
  solve continuousLogSpace : Continuous(lambda (point : tuple[real, real]):
    spacePartial(point.fst, point.snd) / h(point.fst, point.snd))
    from regular.continuousSpacePartial.div(regular.continuous, nonzero);
  solve continuousLogCurvature : Continuous(lambda (point : tuple[real, real]):
    spaceSecond(point.fst, point.snd) / h(point.fst, point.snd) -
      (spacePartial(point.fst, point.snd) / h(point.fst, point.snd)) ^ 2)
    from regular.continuousSpaceSecond.div(regular.continuous, nonzero).sub(
      regular.continuousSpacePartial.div(regular.continuous, nonzero).pow(2));
  return SurfaceRegularity(timeRule = logarithmicTime, spaceRule = logarithmicSpace,
    curvatureRule = quotientCurvature, continuousTimePartial = continuousLogTime,
    continuousSpacePartial = continuousLogSpace, continuousSpaceSecond = continuousLogCurvature);
}

proof_theorem logarithmic_ito_drift(h : real, ht : real, hx : real, hxx : real,
    drift : real, volatility : real, positive : 0 < h,
    harmonic : ht + drift * hx + volatility ^ 2 / 2 * hxx equals 0) returns(
      ht / h + hx / h * drift + (1 / 2) * ((hxx / h - (hx / h) ^ 2) * volatility ^ 2)
        equals -(1 / 2) * (volatility * hx / h) ^ 2) {
  return algebra [ne_of_gt(positive), harmonic];
}

#check_proof_axioms SurfaceRegularity.continuous
#check_proof_axioms SurfaceRegularity.logarithm
#check_proof_axioms logarithmic_ito_drift

end Stochastic

end DHT
