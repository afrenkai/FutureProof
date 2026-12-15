import Frontend.Parameters
import Backend.WorkerSupport

open Lean Elab Term Meta FutureProof FutureProof.WorkerTests

namespace InterfaceTests

/-- Converts a value to a string. -/
interface Format(element : Type) { render : fn(element) returns(str); }

impl natFormat() returns(Format(nat)) {
  return Format(nat)(render = lambda value: toString(value));
}

fn describe(implicit element : Type, requires formatter : Format(element), value : element) returns(str) {
  return formatter.render(value);
}

impl optionalFormat(implicit element : Type, requires formatter : Format(element)) returns(Format(optional[element])) {
  return Format(optional[element])(render = lambda value: match (value) {
    case none { return "none"; }
    case some(item) { return "some(" ++ formatter.render(item) ++ ")"; }
  });
}

impl listFormat(implicit element : Type, requires formatter : Format(element)) returns(Format(list[element])) {
  return Format(list[element])(render = lambda values: String.intercalate(", ", values.map(formatter.render)));
}

example : describe(3) equals "3" := rfl
example : describe(some(3)) equals "some(3)" := rfl
example : describe([1, 2]) equals "1, 2" := rfl
example : Format.render(4) equals "4" := rfl

section
local impl localNatFormat() returns(Format(nat)) {
  return Format(nat)(render = lambda value: "local:" ++ toString(value));
}
example : Format.render(3) equals "local:3" := rfl
end

example : Format.render(3) equals "3" := rfl

interface NamedFormat(element : Type) extends(Format(element)) { label : str; }
impl integerFormat() returns(NamedFormat(int)) {
  return NamedFormat(int)(render = lambda value: toString(value), label = "integer");
}
example : Format.render((3 : int)) equals "3" := rfl

interface DefaultShift { apply : fn(value : nat, amount : nat = 2) returns(nat) = ParameterTests.increase; }
impl defaultShift() returns(DefaultShift) { return DefaultShift(); }
example : DefaultShift.apply(3) equals 5 := rfl
example : ParameterTests.typedDefault(DefaultShift.apply) equals 5 := rfl

/-- A callback with its default argument. -/
struct CallbackDefault { apply : fn(value : nat, amount : nat = 2) returns(nat) = ParameterTests.increase; }
example : CallbackDefault().apply(3) equals 5 := rfl

interface Associative(element : Type) {
  combine : fn(element, element) returns(element);
  law : forall first second third : element,
    combine(combine(first, second), third) equals combine(first, combine(second, third));
}

impl checkedAddition() returns(Associative(nat)) {
  solve associativity : forall first second third : nat,
    (first + second) + third equals first + (second + third)
    from derive { using Nat.add_assoc };
  return Associative(nat)(combine = lambda left, right: left + right, law = associativity);
}

proof_theorem additionAssociative(first : nat, second : nat, third : nat)
    returns((first + second) + third equals first + (second + third)) {
  return Associative.law(first, second, third);
}

/-- Reflexive equality evidence. -/
struct EqualityEvidence(value : nat) returns(prop) { checked : value equals value; }
proof_theorem equalityEvidence(value : nat) returns(EqualityEvidence(value)) {
  return EqualityEvidence(value)(checked = same(value));
}

/-- Identity of a supplied callback. -/
struct CallbackIdentity(element : Type,
    callback : fn(element) returns(element)) returns(prop) {
  identity : forall value : element, callback(value) equals value;
}
example : CallbackIdentity(nat, lambda value: value) :=
  CallbackIdentity(identity = lambda value: same(value))

run_cmd do
  for (name, documentation) in #[
      (`InterfaceTests.Format, "Converts a value to a string."),
      (`InterfaceTests.CallbackDefault, "A callback with its default argument."),
      (`InterfaceTests.EqualityEvidence, "Reflexive equality evidence."),
      (`InterfaceTests.CallbackIdentity, "Identity of a supplied callback.")] do
    unless (← Lean.findDocString? (← getEnv) name).map (fun text => text.trimAscii.toString) == some documentation do
      throwError "A DSL record lost its documentation: {name}"

universe u
struct Universal(implicit element : Sort u) returns(Sort (max 1 u)) { value : element; }
example : (Universal(value = 3) : Universal(element = nat)).value equals 3 := rfl
example : (Universal(value = True.intro) : Universal(element = True)).value equals True.intro := rfl

interface ParallelFacts returns(prop) { first : True; second : True; }
run_cmd resetWorkers
set_option futureproof.maxWorkers 2 in
impl parallelFacts() returns(ParallelFacts) {
  solve left : True from firstWorker;
  solve right : True from secondWorker;
  return ParallelFacts(first = left, second = right);
}
proof_theorem checkedFact() returns(True) { return ParallelFacts.first; }

namespace Rejections

def rejects (source : Syntax) (name : Name) (code : String) : Command.CommandElabM Unit := do
  let initialMessages := (← get).messages
  let failure ← try
    Command.withScope (fun scope => {scope with opts := futureproof.backendErrors.set scope.opts true}) do
      Command.elabCommand source
    pure none
  catch error =>
    if error.isInterrupt then throw error
    pure (some error)
  let messages := (← get).messages.toArray
  let logged := (messages.extract initialMessages.toArray.size messages.size).find? (fun message => message.severity == .error)
  modify fun state => {state with messages := initialMessages}
  let failure := failure.or (logged.map fun message => Exception.error source message.data)
  let some error := failure | throwError "an invalid declaration was accepted: {name}"
  let message ← error.toMessageData.toString
  unless error.toMessageData.hasTag (· == `FutureProof.diagnostic) && diagnosticContains message code do
    throwError "invalid declaration {name} expected {code}: {message}"
  let some declared := source.getArgs.find? Syntax.isIdent | throwError "test declaration has no name"
  let declared := (← getCurrNamespace) ++ declared.getId
  if (← getEnv).contains declared then throwError "a rejected declaration was exported: {declared}"

end Rejections

run_cmd do
  Rejections.rejects (← `(command| interface Negative { apply : fn(Negative) returns(nat); }))
    `InterfaceTests.Negative "dsl.invalid_interface"

run_cmd do
  Rejections.rejects (← `(command| struct DataInProp returns(prop) { value : nat; }))
    `InterfaceTests.DataInProp "dsl.proof_record_field"

run_cmd do
  let source := "struct UnstableUniverse(implicit element : Sort u) returns(Sort u) { value : element; }"
  let .ok declaration := Parser.runParserCategory (← getEnv) `command source
    | throwError "invalid universe test could not be parsed"
  Rejections.rejects declaration `InterfaceTests.UnstableUniverse "dsl.result_sort"

run_cmd do
  Rejections.rejects (← `(command| impl notInterface() returns(nat) { return 3; }))
    `InterfaceTests.notInterface "dsl.invalid_implementation"

run_cmd do
  Rejections.rejects (← `(command| impl missingField() returns(Format(nat)) { return Format(nat)(); }))
    `InterfaceTests.missingField "dsl.record_fields"

run_cmd do
  Rejections.rejects (← `(command| impl unfinished() returns(ParallelFacts) { return hole; }))
    `InterfaceTests.unfinished "dsl.unresolved_hole"

run_cmd do
  Rejections.rejects (← `(command| impl wrongLaw() returns(ParallelFacts) { return ParallelFacts(first = 3, second = True.intro); }))
    `InterfaceTests.wrongLaw "dsl.type_mismatch"

run_cmd do
  Rejections.rejects (← `(command| interface FailedDerivation { method : fn(nat) returns(nat); } deriving NotADerivation))
    `InterfaceTests.FailedDerivation "dsl."

run_cmd do
  for name in #[`InterfaceTests.additionAssociative, `InterfaceTests.equalityEvidence,
      `InterfaceTests.parallelFacts, `InterfaceTests.checkedAddition, `InterfaceTests.checkedFact] do
    unless (← Lean.collectAxioms name).isEmpty do throwError "an interface proof introduced an axiom"

run_cmd do
  let environment ← getEnv
  for source in #["interface Broken { method : nat }", "impl broken() returns(nat) { return 3 }",
      "struct Broken() returns(prop { checked : True; }"] do
    match Parser.runParserCategory environment `command source with
    | .error message =>
        unless diagnosticContains message "dsl.syntax" do throwError "interface syntax error escaped the DSL: {message}"
    | .ok parsed => throwError "malformed declaration parsed successfully: {parsed}"

end InterfaceTests
