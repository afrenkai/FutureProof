import Backend.DeclarationContracts

open Lean Elab Term Meta FutureProof DeclarationPlanningTests

namespace CallContractTests

fn makeCallback() returns(fn(value : nat = 7) returns(nat)) {
  return lambda (value : nat = 7): value;
}

fn invokeCallback() returns(nat) {
  const callback = makeCallback();
  return callback();
}

example : invokeCallback() equals 7 := rfl
example : makeCallback()(4) equals 4 := rfl
example : makeCallback()(value = 5) equals 5 := rfl

fn makeAdder(amount : nat = 2) returns(fn(value : nat = 7) returns(nat)) {
  return lambda (value : nat = 7): amount + value;
}

example : makeAdder()() equals 9 := rfl
example : makeAdder(3)(4) equals 7 := rfl
example : makeAdder(amount = 3)(value = 4) equals 7 := rfl

fn number(value : nat = 3) returns(nat) { return value; }
fn callbackAlias() returns(nat) {
  const callback = number;
  return callback();
}
example : callbackAlias() equals 3 := rfl

fn invokeZero(callback : fn() returns(nat)) returns(nat) { return callback(); }
fn zero() returns(nat) { return 9; }
example : invokeZero(zero) equals 9 := rfl

struct Callback { run : fn(value : nat = 4) returns(nat); }
fn boxed() returns(Callback) {
  return Callback(run = lambda (value : nat = 4): value + 1);
}
example : boxed().run() equals 5 := rfl
example : boxed().run(value = 6) equals 7 := rfl

fn useCallback(callback : fn(value : nat = 7) returns(nat)) returns(nat) { return callback(); }
example : useCallback(makeCallback()) equals 7 := rfl

fn twice(first : nat, second : nat) returns(nat) { return first + second; }

run_cmd do
  rejectsText "fn factoryIsNotCallback() returns(nat) { return useCallback(makeCallback); }"
    `factoryIsNotCallback "dsl.function_shape"
  rejectsText "fn numberIsNotCallable() returns(nat) { return 3(); }"
    `numberIsNotCallable "dsl.not_callable"
  rejectsText "fn localIsNotCallable(value : nat) returns(nat) { return value(); }"
    `localIsNotCallable "dsl.not_callable"
  rejectsText "fn missingArgument() returns(nat) { return twice(2); }"
    `missingArgument "dsl.argument_count"
  rejectsText "fn crossedGroup() returns(nat) { return makeAdder(2, 3); }"
    `crossedGroup "dsl.argument_count"
  rejectsText "fn wrongGroupName() returns(nat) { return makeAdder(value = 3)(); }"
    `wrongGroupName "dsl.argument_name"

fn keepVector(implicit count : nat, values : vec<nat, count>) returns(vec<nat, count>) {
  return values;
}
example : keepVector(vec<1, 2>).toArray equals #[1, 2] := rfl

proof_fill
fn repairedFactory(amount : nat) returns(fn(value : nat = 3) returns(nat)) {
  return lambda (value : nat = 3): proof { return hole; };
} with { at [0, 0, 0] from amount + value; }

example : repairedFactory(2)() equals 5 := rfl
example : repairedFactory(2)(4) equals 6 := rfl

run_cmd do
  Lean.Elab.Command.liftTermElabM do
    let factory ← diagnosticExpression (← getConstInfo ``makeAdder).type
    unless factory == "fn(amount : nat = 2) returns(fn(value : nat = 7) returns(nat))" do
      throwError "Unreadable factory signature: {factory}"
    let zeroArgument ← diagnosticExpression (← getConstInfo ``makeCallback).type
    unless zeroArgument == "fn() returns(fn(value : nat = 7) returns(nat))" do
      throwError "Lost zero-argument factory group: {zeroArgument}"

end CallContractTests
