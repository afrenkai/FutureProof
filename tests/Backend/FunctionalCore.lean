import FutureProof
open FutureProof

namespace FunctionalCoreTests

fn addOne(value : nat) returns(nat) { return value + 1; }
fn answer() returns(nat) { return 42; }
fn twice(transform : fn(nat) returns(nat), value : nat) returns(nat) {
  return transform(transform(value));
}
fn buildThree(build : fn(size : nat) returns(vec<nat, size>)) returns(vec<nat, 3>) {
  return build(3);
}

fn fallback(value : optional[nat], defaultValue : nat) returns(nat) {
  return match (value) {
    case none { return defaultValue; }
    case some(number) { return number; }
  };
}

fn sum(values : list[nat]) returns(nat) {
  return match (values) {
    case [] { return 0; }
    case [head, *tail] { return head + sum(tail); }
  };
}

example : twice(addOne, 5) equals 7 := rfl
example : answer() equals 42 := rfl
example : fallback(some(7), 0) equals 7 := rfl
example : fallback(none, 9) equals 9 := rfl
example : sum([1, 2, 3]) equals 6 := rfl
example : (lambda (left : nat, right : nat): left + right)(2, 3) equals 5 := rfl
example : [1, *[2, 3]] equals [1, 2, 3] := rfl

proof_theorem eliminateFalse(target : prop, impossible : False) returns(target) {
  return match (impossible) {};
}

proof_theorem swapChoice(p : prop, q : prop, evidence : p or q) returns(q or p) {
  return match (evidence) {
    case either_left(left) { return either_right(left); }
    case either_right(right) { return either_left(right); }
  };
}

enum Tree(element : Type) {
  case leaf(value : element);
  case branch(left : Tree(element), right : Tree(element));
} deriving Repr

fn treeSum(tree : Tree(nat)) returns(nat) {
  return match (tree) {
    case Tree.leaf(value) { return value; }
    case Tree.branch(left, right) { return treeSum(left) + treeSum(right); }
  };
}

struct Point { x : nat; y : nat = 7; } deriving Repr, DecidableEq
struct NamedPoint extends(Point) { label : str; } deriving Repr
struct Box(element : Type) { value : optional[element]; }

example : Point(x = 2).y equals 7 := rfl
example : Point(y = 4, x = 2).x equals 2 := rfl
example : NamedPoint(x = 1, label = "origin").y equals 7 := rfl
example : Box(nat)(value = some(3)).value equals some(3) := rfl
example : twice(value = 5, transform = addOne) equals 7 := rfl
example : treeSum(Tree.branch(Tree.leaf(2), Tree.leaf(3))) equals 5 := rfl

enum Even returns(fn(nat) returns(prop)) {
  case zero returns(Even(0));
  case next(value : nat, previous : Even(value)) returns(Even(value + 2));
}

proof_theorem fourIsEven() returns(Even(4)) {
  return Even.next(2, Even.next(0, Even.zero));
}

enum Empty {}
fn impossibleValue(value : Empty) returns(nat) { return match (value) {}; }

struct DefaultPoint { x : nat = 4; }
example : DefaultPoint().x equals 4 := rfl

universe u
fn identity(element : Type u, value : element) returns(element) { return value; }
example : identity(nat, 3) equals 3 := rfl

enum ValueKind { case number; case text; }
fn valueType(kind : ValueKind) returns(Type) {
  return match (kind) {
    case ValueKind.number { return nat; }
    case ValueKind.text { return str; }
  };
}
fn defaultValue(kind : ValueKind) returns(valueType(kind)) {
  return match (kind) {
    case ValueKind.number { return 7; }
    case ValueKind.text { return "seven"; }
  };
}
example : defaultValue(ValueKind.number) equals 7 := rfl
example : defaultValue(ValueKind.text) equals "seven" := rfl

fn addOptions(first : optional[nat], second : optional[nat]) returns(nat) {
  return match (first, second) {
    case some(left), some(right) { return left + right; }
    case remainingLeft, remainingRight { return remainingLeft.getD(0) + remainingRight.getD(0); }
  };
}
example : addOptions(some(2), none) equals 2 := rfl
example : addOptions(some(2), some(3)) equals 5 := rfl

proof_theorem reversePair(p : prop, q : prop, evidence : p and q) returns(q and p) {
  return match (evidence) { case both(left, right) { return both(right, left); } };
}

proof_theorem copyExists(element : Type, predicate : fn(element) returns(prop),
    evidence : exists value : element, predicate(value)) returns(exists value : element, predicate(value)) {
  return match (evidence) {
    case witness(value, statement) { return witness(value, statement); }
  };
}

struct Batch { count : nat; values : vec<nat, count>; }
example : Batch(count = 2, values = vec<1, 2>).values equals vec<1, 2> := rfl

/-- error: [dsl.missing_cases] match: Some inputs have no matching case.
Expected: nat
Available: value: optional[nat]
Hint: Add a case for every remaining constructor, or use a final named case to handle the remaining input. -/
#guard_msgs in
fn missingCase(value : optional[nat]) returns(nat) {
  return match (value) { case some(number) { return number; } };
}

/-- error: [dsl.termination] function neverSmaller: Recursive calls repeat the same inputs.
Hint: Recurse on a smaller input; decreases(...) cannot make an unchanged recursive call terminate. -/
#guard_msgs in
fn neverSmaller(value : nat) returns(nat) { return neverSmaller(value); }

/-- error: [dsl.non_positive_recursion] enum Bad: A recursive data type appears in a callback input.
Hint: Store recursive values directly or return them from a callback; callback inputs must be independent of this recursive group. -/
#guard_msgs in
enum Bad { case broken(callback : fn(Bad) returns(nat)); }

struct Required { value : nat; }
#check_failure (Required(absent = 1))
#check_failure (Required(value = 1, value = 2))
#check_failure (Required())
#check_failure (twice(absent = 1))
#check_failure (proof { return (lambda (number : nat): number + 1)("bad"); })

run_cmd do
  for name in #[`FunctionalCoreTests.missingCase, `FunctionalCoreTests.neverSmaller, `FunctionalCoreTests.Bad] do
    if (← Lean.getEnv).contains name then throwError "a rejected declaration was exported"
  for name in #[`FunctionalCoreTests.swapChoice, `FunctionalCoreTests.fourIsEven,
      `FunctionalCoreTests.reversePair, `FunctionalCoreTests.copyExists] do
    unless (← Lean.collectAxioms name).isEmpty do
      throwError "a functional DSL proof introduced an axiom"

run_cmd Lean.Elab.Command.liftTermElabM do
  let type ← Lean.Elab.Term.elabType (← `(fn(nat) returns(nat)))
  unless (← FutureProof.diagnosticExpression type) == "fn(nat) returns(nat)" do
    throwError "function type diagnostics do not use DSL syntax"

end FunctionalCoreTests
