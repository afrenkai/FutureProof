import DHT.MeasureChange

open FutureProof MeasureTheory DHT.MeasureChange

namespace RewriteRecipeTests

namespace Functions
fn addSeven(value : nat) returns(nat) { return value + 7; }
end Functions

open Functions

proof_theorem callbackExpansion(transform : fn(nat) returns(nat))
    returns((lambda (value : nat): addSeven(transform(value))) equals
      (lambda (value : nat): transform(value) + 7)) {
  return derive { rewrite [addSeven] };
}

proof_theorem qualifiedExpansion(value : nat) returns(Functions.addSeven(value) equals value + 7) {
  return derive { rewrite [Functions.addSeven] };
}

proof_theorem shadowedRule(first : nat, last : nat, addSeven : first equals last)
    returns(first + 7 equals last + 7) {
  return derive { rewrite [addSeven] };
}

proof_theorem reversedEvidence(first : nat, last : nat, equal : first equals last)
    returns(last + 7 equals first + 7) {
  return derive { rewrite [reverseEquality(equal)] };
}

variable {Ω : Type*} [events : MeasurableSpace Ω]

proof_theorem densityMass(original : Measure(Ω), density : fn(Ω) returns(real))
    returns(tilt(original, density)(Set.univ) equals
      lintegral(original, lambda (sample : Ω): ENNReal.ofReal(density(sample)))) {
  return derive { rewrite [tilt,
    withDensity_apply(lambda (sample : Ω): ENNReal.ofReal(density(sample)), MeasurableSet.univ),
    Measure.restrict_univ] };
}

proof_theorem ratioIntegral(original : Measure(Ω), h : fn(nonnegativeReal, real) returns(real),
    process : fn(nonnegativeReal, Ω) returns(real), initialValue : real, horizon : nonnegativeReal)
    returns(integral(original, lambda (sample : Ω): hRatio(h, process, initialValue, horizon, sample))
      equals integral(original, lambda (sample : Ω): h(horizon, process(horizon, sample))) / initialValue) {
  return derive { rewrite [hRatio, integral_div] };
}

proof_fill
proof_theorem repairedRatio(original : Measure(Ω), h : fn(nonnegativeReal, real) returns(real),
    process : fn(nonnegativeReal, Ω) returns(real), initialValue : real, horizon : nonnegativeReal)
    returns(integral(original, lambda (sample : Ω): hRatio(h, process, initialValue, horizon, sample))
      equals integral(original, lambda (sample : Ω): h(horizon, process(horizon, sample))) / initialValue) {
  solve normalizedIntegral : integral(original,
      lambda (sample : Ω): hRatio(h, process, initialValue, horizon, sample))
      equals integral(original, lambda (sample : Ω): h(horizon, process(horizon, sample))) / initialValue
    from hole;
  return normalizedIntegral;
} with {
  normalizedIntegral from derive { rewrite [hRatio, integral_div] };
}

#check_failure (lambda (original : Measure(Ω), density : fn(Ω) returns(real)):
  (derive { rewrite [tilt,
    withDensity_apply(lambda (sample : Ω): ENNReal.ofReal(1), MeasurableSet.univ),
    Measure.restrict_univ] } : tilt(original, density)(Set.univ) equals
      lintegral(original, lambda (sample : Ω): ENNReal.ofReal(density(sample)))))

#check_failure (derive { rewrite [Functions.addSeven] } : 1 equals 2)
#check_failure (derive { rewrite [truth] } : 1 equals 2)

#check_proof_axioms callbackExpansion
#check_proof_axioms qualifiedExpansion
#check_proof_axioms shadowedRule
#check_proof_axioms reversedEvidence
#check_proof_axioms densityMass
#check_proof_axioms ratioIntegral
#check_proof_axioms repairedRatio


proof_theorem localCallback(value : nat) returns(value + 7 equals value + 7) {
  const shifted = lambda (number : nat): number + 7;
  solve agrees : forall number : nat, shifted(number) equals number + 7
    from lambda number: derive { simplify goal [shifted] };
  return agrees(value);
}

proof_theorem dependentLocalSize(values : vec<nat, 3>) returns(values equals values) {
  const size : nat from 3;
  const sameValues : vec<nat, size> from values;
  solve agrees : sameValues equals values from derive { reflexive };
  return agrees;
}

proof_theorem localAlgebra(value : real) returns((value + 1) ^ 2 equals value ^ 2 + 2 * value + 1) {
  const shifted = lambda (number : real): number + 1;
  solve expansion : shifted(value) ^ 2 equals value ^ 2 + 2 * value + 1
    from algebra [shifted];
  return expansion;
}

#check_failure (lambda (value : nat): (proof {
  const shifted = lambda (number : nat): number + 7;
  solve falseClaim : shifted(value) equals value + 8 from derive { simplify goal [shifted] };
  return falseClaim;
} : value + 7 equals value + 8))

#check_proof_axioms localCallback
#check_proof_axioms dependentLocalSize
#check_proof_axioms localAlgebra
#check_proof_axioms functionEquality


proof_theorem rewriteMappedValue(value : nat) returns(value + 1 equals 1 + value) {
  return chain {
    mapEquality(lambda (number : nat): number + 1, same(value));
    derive { rewrite [Nat.add_comm(value, 1)] };
  };
}

fn genericOffset(implicit element : Type, requires addition : Add(element), value : element, offset : element)
    returns(element) { return value + offset; }

proof_theorem genericDefinition(value : real) returns(genericOffset(value, 1) ^ 2 equals value ^ 2 + 2 * value + 1) {
  return algebra [genericOffset];
}

proof_theorem localDerivative(value : real)
    returns(derivative(lambda (number : real): number, value) equals 1) {
  const identity = lambda (number : real): number;
  solve slope : derivative(identity, value) equals 1 from differentiate [];
  return slope;
}

#check_proof_axioms rewriteMappedValue
#check_proof_axioms genericDefinition
#check_proof_axioms localDerivative


fn exponentialLogFact(value : real, positive : 0 < value) returns(Real.exp(Real.log(value)) equals value) {
  return Real.exp_log(positive);
}

proof_theorem useDefinedFact(value : real, positive : 0 < value)
    returns(Real.exp(Real.log(value)) equals value) {
  return algebra [exponentialLogFact, positive];
}

#check_failure (lambda (transform : fn(real) returns(real)):
  (algebra [transform] : transform(0) equals 0))

#check_proof_axioms exponentialLogFact
#check_proof_axioms useDefinedFact

end RewriteRecipeTests
