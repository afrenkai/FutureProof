import FutureProof.Math
import FutureProof.Math.Measure

open Lean Elab Term FutureProof MeasureTheory

namespace RelationChainTests

proof_theorem mixedBounds(first : real, middle : real, last : real,
    lower : first <= middle, upper : middle < last) returns(first < last) {
  return chain { lower; upper; };
}

proof_theorem equalityThenBound(first : real, middle : real, last : real,
    sameValue : first equals middle, upper : middle < last) returns(last > first) {
  return chain { sameValue; upper; };
}

proof_theorem equivalentThrough(first : prop, middle : prop, last : prop,
    left : first iff middle, right : middle iff last) returns(first iff last) {
  return chain { left; right; };
}

fn hasLength(values : list[nat], length : nat) returns(prop) {
  return values.length equals length;
}

fn fitsUnder(values : list[nat], limit : nat) returns(prop) {
  return values.length <= limit;
}

struct SizedValue(element : Type) { value : element; }
fn boxedLength(values : list[nat]) returns(SizedValue(nat)) {
  return SizedValue(value = values.length);
}

#guard boxedLength([1, 2, 3]).value equals 3
#check_failure (SizedValue(nat)(value = "bad") : SizedValue(str))

impl lengthBoundComposition() returns(Trans(hasLength,
    lambda (lower : nat, upper : nat): lower <= upper, fitsUnder)) {
  return Trans(trans = lambda (implicit values : list[nat], implicit length : nat, implicit limit : nat,
      size : hasLength(values, length), bound : length <= limit):
    substitute(lambda (actual : nat): actual <= limit, reverseEquality(size), bound));
}

proof_theorem boundFromLength(values : list[nat], length : nat, limit : nat,
    size : hasLength(values, length), bound : length <= limit) returns(fitsUnder(values, limit)) {
  return chain { size; bound; };
}

proof_theorem composeWithRule(relation : fn(nat, nat) returns(prop),
    requires rule : Trans(relation, relation, relation), first : nat, middle : nat, last : nat,
    lower : relation(first, middle), upper : relation(middle, last)) returns(relation(first, last)) {
  return chain { lower; upper; };
}

proof_theorem inferComposition(first : nat, middle : nat, last : nat,
    lower : first <= middle, upper : middle <= last) returns(first <= last) {
  const combined = composeWithRule(lambda (left : nat, right : nat): left <= right,
    first, middle, last, lower, upper);
  return combined;
}

proof_theorem equalOnSameMeasure(implicit outcome : Type, requires space : MeasurableSpace(outcome),
    measure : Measure(outcome), first : fn(outcome) returns(real), middle : fn(outcome) returns(real),
    last : fn(outcome) returns(real),
    left : equalAlmostEverywhere(measure, first, middle),
    right : equalAlmostEverywhere(measure, middle, last))
    returns(equalAlmostEverywhere(measure, first, last)) {
  return chain { left; right; };
}

proof_fill
proof_theorem repairedBounds(first : real, middle : real, last : real,
    lower : first <= middle, upper : middle < last) returns(first < last) {
  solve left : first <= middle from hole;
  solve right : middle < last from hole;
  return chain { left; right; };
} with {
  left from lower;
  right from upper;
}

proof_theorem zeroMeasureAgreement()
    returns(equalAlmostEverywhere((0 : Measure(nat)), lambda (sample : nat): 1,
      lambda (sample : nat): 2)) {
  return derive { simplify [equalAlmostEverywhere, Filter.EventuallyEq, MeasureTheory.ae_zero, Filter.eventually_bot] };
}

#check_failure (chain { zeroMeasureAgreement(); } :
  (lambda (sample : nat): 1) equals (lambda (sample : nat): 2))

run_cmd do
  let declaration ← `(command|
    proof_theorem independentBounds(first : real, middle : real, last : real,
        lower : first <= middle, upper : middle < last) returns(first < last) {
      solve left : first <= middle from hole;
      solve right : middle < last from upper;
      return chain { left; right; };
    })
  let source ← liftMacroM (FutureProof.Planning.parseSource declaration)
  let draft ← FutureProof.Planning.inspectSource source
  unless draft.nodes.size == 3 && draft.nodes.map (fun node => node.parents) == #[#[], #[], #[0, 1]] &&
      draft.nodes[0]!.status == .open && draft.nodes[1]!.status == .checked &&
      draft.nodes[2]!.status == .waiting do
    throwError "relational obligations are not independently repairable: {(toJson draft).compress}"

fn sumsToFive(first : nat, second : nat) returns(prop) { return first + second equals 5; }

run_cmd Command.liftTermElabM do
  let universeLevel ← Meta.mkFreshLevelMVar
  Meta.withLocalDeclD `carrier (mkSort universeLevel) fun carrier => do
    unless ← Meta.isDefEq (mkSort universeLevel) (mkSort (Level.succ Level.zero)) do
      throwError "could not assign the fixture universe"
    let unresolvedClosure ← Meta.mkLambdaFVars #[carrier] (mkConst ``True.intro)
    unless unresolvedClosure.hasMVar do throwError "the fixture no longer retains its assigned universe"
    let declaration ← `(command| proof_theorem resolvedUniverse() returns(True) { return truth; })
    let source ← liftMacroM (FutureProof.Planning.parseSource declaration)
    let draft ← FutureProof.Planning.inspectBody source
    unless draft.complete do throwError "an assigned universe prevented draft inspection"

run_cmd Command.liftTermElabM do
  let invalid : Array (Term × String) := #[
    (← `(chain { truth; }), "dsl.relation_required"),
    (← `(lambda (first : real, middle : real, other : real, last : real,
        lower : first <= middle, upper : other < last):
      (chain { lower; upper; } : first < last)), "dsl.chain_disconnected"),
    (← `(lambda (first : nat, middle : nat, last : nat,
        left : sumsToFive(first, middle), right : sumsToFive(middle, last)):
      (chain { left; right; } : sumsToFive(first, last))), "dsl.chain_not_composable")
  ]
  for (source, expectedCode) in invalid do
    let previous ← Core.getMessageLog
    let caught ← try
      discard <| withoutErrToSorry <| ensureComplete source (← elabTermEnsuringType source none)
      pure (none : Option Exception)
    catch error => pure (some error)
    let emitted ← Core.getMessageLog
    Core.setMessageLog previous
    let logged := (emitted.toArray.extract previous.toArray.size emitted.toArray.size).find?
      (fun message => message.severity == .error)
    let some diagnostic := (logged.map (·.data)).or (caught.map (·.toMessageData))
      | throwError "an invalid relation chain was accepted"
    let message ← diagnostic.toString
    unless diagnostic.hasTag (· == `FutureProof.diagnostic) && diagnosticContains message expectedCode &&
        !diagnosticContains message "failed to synthesize" && !diagnosticContains message "invalid 'calc'" &&
        !diagnosticContains message "Required implementation: Trans" do
      throwError "expected {expectedCode}: {message}"

run_cmd Command.liftTermElabM do
  let samples : Array (Term × String) := #[
    (← `(lambda (first : real, middle : real, last : real,
        lower : first <= middle, upper : middle < last): chain { lower; upper; }), "chain"),
    (← `(lambda (measure : Measure(nat), first : fn(nat) returns(real), last : fn(nat) returns(real)):
      Filter.EventuallyEq (MeasureTheory.ae measure) first last), "equalAlmostEverywhere"),
    (← `(lambda (equalAlmostEverywhere : nat, measure : Measure(nat)):
      Filter.EventuallyEq (MeasureTheory.ae measure) (fun sample : Nat => sample + 1)
        (fun sample : Nat => 1 + sample)), "equalAlmostEverywhere"),
    (← `(lambda (measure : Measure(nat)):
      Filter.Eventually (fun sample : Nat => sample = sample) (MeasureTheory.ae measure)), "almostEverywhere"),
    (← `(lambda (measure : Measure(nat)):
      almostEverywhere(measure, lambda (sample : nat): sample equals sample)), "almostEverywhere")
  ]
  for (source, expectedName) in samples do
    let value ← withoutErrToSorry <| ensureComplete source (← elabTermEnsuringType source none)
    let rendered ← withOptions (fun options => (options.setBool `futureproof.pretty true).setBool `pp.proofs true) do
      return (← PrettyPrinter.ppExpr value).pretty
    unless diagnosticContains rendered expectedName && !diagnosticContains rendered "Trans.trans" &&
        !diagnosticContains rendered "EventuallyEq" && !diagnosticContains rendered "Filter.Eventually" &&
        !diagnosticContains rendered "=ᵐ" && !diagnosticContains rendered "∀ᵐ" do
      throwError "a relation exposed backend notation: {rendered}"
    let .ok printed := Parser.runParserCategory (← getEnv) `term rendered
      | throwError "a relation printed invalid FutureProof: {rendered}"
    discard <| withoutErrToSorry <| ensureComplete printed
      (← elabTermEnsuringType printed (some (← Lean.Meta.inferType value)))

#check_proof_axioms mixedBounds
#check_proof_axioms equalityThenBound
#check_proof_axioms equivalentThrough
#check_proof_axioms lengthBoundComposition
#check_proof_axioms boundFromLength
#check_proof_axioms composeWithRule
#check_proof_axioms inferComposition
#check_proof_axioms equalOnSameMeasure
#check_proof_axioms repairedBounds
#check_proof_axioms zeroMeasureAgreement

end RelationChainTests
