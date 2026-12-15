import Repair.Planning

open Lean Elab Term Meta FutureProof FutureProof.Planning

namespace ParameterTests

universe u
fn polymorphic(implicit element : Sort u, value : element) returns(element) { return value; }
example : polymorphic(True.intro) equals True.intro := rfl

fn increase(value : nat, amount : nat = 2) returns(nat) { return value + amount; }
fn defaultNumber(value : nat = 4) returns(nat) { return value; }
fn dependentDefault(first : nat = 4, second : nat = first + 1) returns(nat) { return second; }
fn inferredIdentity(implicit element : Type, value : element) returns(element) { return value; }
fn combine(implicit element : Type, requires addition : Add(element), left : element, right : element) returns(element) {
  return left + right;
}
fn makeAdder(amount : nat = 2) returns(fn(nat) returns(nat)) {
  return lambda (value : nat): value + amount;
}

example : increase(3) equals 5 := rfl
example : increase(3, amount = 7) equals 10 := rfl
example : increase(amount = 7, value = 3) equals 10 := rfl
example : defaultNumber() equals 4 := rfl
example : defaultNumber(value = 9) equals 9 := rfl
example : dependentDefault() equals 5 := rfl
example : dependentDefault(first = 10) equals 11 := rfl
example : dependentDefault(10, second = 20) equals 20 := rfl
example : inferredIdentity(3) equals 3 := rfl
example : inferredIdentity(3, element = nat) equals 3 := rfl
example : inferredIdentity(element = str, value = "hello") equals "hello" := rfl
example : combine(2, right = 3) equals 5 := rfl
example : combine(2, 3, addition = Add(nat)(add = lambda left, right: left * right)) equals 6 := rfl
example : makeAdder()(3) equals 5 := rfl
example : (lambda (value : nat, amount : nat = 2): value + amount)(3) equals 5 := rfl
example : (lambda (value : nat = 7): value)() equals 7 := rfl

fn typedDefault(transform : fn(value : nat, amount : nat = 2) returns(nat)) returns(nat) {
  return transform(3);
}
example : typedDefault(increase) equals 5 := rfl
example : typedDefault(combine) equals 5 := rfl
fn lexicalCapability(requires addition : Add(nat)) returns(nat) { return typedDefault(combine); }
example : lexicalCapability() equals 5 := rfl
example : lexicalCapability(addition = Add(nat)(add = lambda left, right: left * right)) equals 6 := rfl
fn defaultCallback(transform : fn(value : nat, amount : nat = 2) returns(nat) = increase) returns(nat) {
  return transform(3);
}
example : defaultCallback() equals 5 := rfl

struct Callback { run : fn(value : nat, amount : nat = 2) returns(nat); }
example : Callback(run = increase).run(3) equals 5 := rfl
example : Callback(run = combine).run(3) equals 5 := rfl
example : (some(increase)).map(lambda transform: transform(3)) equals some(5) := rfl

struct InferredBox(implicit element : Type) { value : element; }
enum Wrapped(implicit element : Type) { case value(item : element); }
struct DefaultBox(implicit element : Type, requires zero : OfNat(element, 0)) { value : element = 0; }

fn unwrap(box : InferredBox(element = nat)) returns(nat) { return box.value; }
example : unwrap(InferredBox(value = 3)) equals 3 := rfl
example : (DefaultBox() : DefaultBox(element = nat)).value equals 0 := rfl
example : (Wrapped.value(3) : Wrapped(element = nat)) equals Wrapped.value(3) := rfl

proof_theorem genericIdentity(implicit element : Type, value : element) returns(value equals value) {
  return same(value);
}

proof_theorem genericOperation(implicit element : Type, requires addition : Add(element), value : element)
    returns((value + value) equals (value + value)) { return same(value + value); }

proof_theorem parallelGeneric(implicit element : Type, requires addition : Add(element), left : element, right : element)
    returns(((left + left) equals (left + left)) and ((right + right) equals (right + right))) {
  solve first : (left + left) equals (left + left) from derive { reflexive };
  solve second : (right + right) equals (right + right) from derive { reflexive };
  return both(first, second);
}

proof_theorem defaultClaim(value : nat = 3) returns(value equals value) { return same(value); }
example : defaultClaim() equals same(3) := rfl
example : genericIdentity(3) equals same(3) := rfl
example : genericOperation(3) equals same(3 + 3) := rfl

proof_fill
proof_theorem repairedGeneric(implicit element : Type, requires addition : Add(element), value : element)
    returns((value + value) equals (value + value)) { return hole; }
with { return from same(value + value); }

proof_fill
proof_theorem repairedNestedGeneric(implicit element : Type, requires addition : Add(element), value : element)
    returns((value + value) equals (value + value)) { return proof { return hole; }; }
with { at [0, 0, 0] from same(value + value); }

run_cmd do
  let draft ← DraftTests.inspectSource (← `(command|
    proof_theorem genericDraft(implicit element : Type, requires addition : Add(element), value : element)
        returns((value + value) equals (value + value)) { const doubled = value + value; return hole; }))
  unless !draft.complete && !draft.nodes.any (fun node => node.status == .failed) && draft.nodes[1]!.context.any (fun fact => fact.name == "addition") &&
      draft.nodes[1]!.context.any (fun fact => fact.name == "element") do
    throwError "generic draft lost its inferred parameter or required capability"

/-- error: [dsl.duplicate_argument] call: An argument is supplied more than once.
Hint: Supply each parameter once, using either its position or its name. -/
#guard_msgs in
#check increase(3, value = 4)

/-- error: [dsl.argument_order] call: A positional argument follows a named argument.
Hint: Put positional arguments first, followed by name = value arguments. -/
#guard_msgs in
#check increase(amount = 3, 4)

/-- error: [dsl.duplicate_argument] call: An argument is supplied more than once.
Hint: Supply each parameter once, using either its position or its name. -/
#guard_msgs in
#check increase(value = 3, value = 4)

#check_failure (defaultNumber(value = "bad"))
#check_failure (increase(3, absent = 2))
#check_failure (proof { return increase(3, amount = "bad"); })

/-- error: [dsl.type_mismatch] function badDefault: The supplied value has the wrong type.
Expected: nat
Received: str
Hint: Change the value or its type annotation; check function arguments and container elements. -/
#guard_msgs in
fn badDefault(value : nat = "bad") returns(nat) { return value; }

/-- error: [dsl.duplicate_name] function duplicateParameter: A binding name is defined more than once.
Hint: Give each binding a distinct name. -/
#guard_msgs in
fn duplicateParameter(value : nat, value : nat) returns(nat) { return value; }

run_cmd do
  for name in #[`ParameterTests.genericIdentity, `ParameterTests.genericOperation,
      `ParameterTests.defaultClaim, `ParameterTests.repairedGeneric,
      `ParameterTests.repairedNestedGeneric, `ParameterTests.parallelGeneric] do
    unless (← Lean.collectAxioms name).isEmpty do throwError "parameter lowering introduced an axiom"
  for name in #[`ParameterTests.badDefault, `ParameterTests.duplicateParameter, `ParameterTests.genericDraft] do
    if (← getEnv).contains name then throwError "an invalid declaration or unfinished draft was exported"

run_cmd Command.liftTermElabM do
  let defaultType ← diagnosticExpression (← getConstInfo `ParameterTests.increase).type
  unless diagnosticContains defaultType "amount : nat = 2" && !diagnosticContains defaultType "optParam" do
    throwError "default-argument feedback does not use the DSL signature: {defaultType}"
  let genericType ← diagnosticExpression (← getConstInfo `ParameterTests.combine).type
  unless diagnosticContains genericType "implicit element : Type" && diagnosticContains genericType "requires addition" do
    throwError "generic feedback omitted inferred types or capabilities: {genericType}"

end ParameterTests
