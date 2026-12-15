import Backend.CallContracts
open Lean Elab Term Meta FutureProof
set_option linter.unusedVariables false
namespace CallableTypeTests

abbrev NamedCallbackType := fn(value : nat = 7) returns(nat)
abbrev Factory := fn() returns(NamedCallbackType)

fn callbackAlias() returns(NamedCallbackType) { return lambda (value : nat = 7): value; }
fn useAlias(callback : NamedCallbackType) returns(nat) { return callback(); }
example : useAlias(callbackAlias()) equals 7 := rfl
example : callbackAlias()(value = 4) equals 4 := rfl

fn factoryAlias() returns(Factory) { return CallContractTests.makeCallback; }
example : factoryAlias()()(value = 4) equals 4 := rfl

fn optionalNamedCallbackType() returns(optional[NamedCallbackType]) { return some(callbackAlias()); }
fn optionalValue() returns(nat) {
  return match (optionalNamedCallbackType()) {
    case some(callback) { return callback(); }
    case none { return 0; }
  };
}
example : optionalValue() equals 7 := rfl

fn inferredNamedCallbackTypes() returns(nat) {
  const callbacks = [CallContractTests.makeCallback];
  return callbacks[0]()(value = 4);
}
example : inferredNamedCallbackTypes() equals 4 := rfl

struct AliasRecord { callback : NamedCallbackType; }
fn recordValue() returns(nat) {
  const boxed = AliasRecord(callback = callbackAlias());
  return boxed.callback();
}
example : recordValue() equals 7 := rfl

run_cmd do
  DeclarationPlanningTests.rejectsText "fn wrongAlias() returns(nat) { return useAlias(CallContractTests.makeCallback); }"
    `CallableTypeTests.wrongAlias "dsl.function_shape"

namespace Containers
abbrev Callback := fn(value : nat = 7) returns(nat)
abbrev Factory := fn() returns(Callback)
fn fromArray() returns(nat) {
  const callbacks = #[CallContractTests.makeCallback];
  return callbacks[0]()(4);
}
example : fromArray() equals 4 := rfl
fn fromOptional() returns(nat) {
  const callback = some(CallContractTests.makeCallback);
  return callback.getD(CallContractTests.makeCallback)()(4);
}
example : fromOptional() equals 4 := rfl

fn fromOptionalFunction() returns(nat) {
  return Option.getD(some(CallContractTests.makeCallback), CallContractTests.makeCallback)()(4);
}
example : fromOptionalFunction() equals 4 := rfl
fn fromMap() returns(nat) {
  const callbacks = [1, 2].map(lambda value: CallContractTests.makeCallback);
  return callbacks[0]()(4);
}
example : fromMap() equals 4 := rfl
fn callbackType(element : Type) returns(Type) { return fn(value : element) returns(element); }
fn useGeneric(implicit element : Type, value : element, callback : callbackType(element)) returns(element) { return callback(value); }
example : useGeneric(3, CallContractTests.number) equals 3 := rfl
end Containers

namespace NestedGroups
fn needsTwoFactories(callback : fn() returns(fn() returns(fn(value : nat = 7) returns(nat)))) returns(nat) {
  return callback()()();
}
run_cmd do
  DeclarationPlanningTests.rejectsText "fn wrongDepth() returns(nat) { return CallableTypeTests.NestedGroups.needsTwoFactories(CallContractTests.makeCallback); }"
    `CallableTypeTests.NestedGroups.wrongDepth "dsl.function_shape"
run_cmd do
  DeclarationPlanningTests.rejectsText "fn bareAnswer() returns(nat) { return CallContractTests.zero; }"
    `CallableTypeTests.NestedGroups.bareAnswer "dsl.call_required"
end NestedGroups

run_cmd Lean.Elab.Command.liftTermElabM do
  let expression ← elabTerm (← `(List.map(CallContractTests.number, [1]))) none
  let rendered ← diagnosticExpression expression
  unless (rendered.splitOn "id(").length == 1 do
    throwError "Internal function wrappers leaked into a displayed expression: {rendered}"

namespace Computed
fn callbackType(grouped : bool) returns(Type) {
  return match (grouped) {
    case true { return fn(left : nat, right : nat) returns(nat); }
    case false { return fn(left : nat) returns(fn(right : nat) returns(nat)); }
  };
}
fn add(left : nat, right : nat) returns(nat) { return left + right; }
fn curried(left : nat) returns(fn(right : nat) returns(nat)) {
  return lambda (right : nat): left + right;
}
fn grouped(callback : callbackType(true)) returns(nat) { return callback(left = 2, right = 3); }
fn separate(callback : callbackType(false)) returns(nat) { return callback(2)(3); }
example : grouped(add) equals 5 := rfl
example : separate(curried) equals 5 := rfl

fn defaultType(selected : bool) returns(Type) {
  return match (selected) {
    case true { return fn(value : nat = 7) returns(nat); }
    case false { return fn(value : nat) returns(fn() returns(nat)); }
  };
}
fn defaultCallback(value : nat = 7) returns(nat) { return value; }
fn useDefault(callback : defaultType(true)) returns(nat) { return callback(); }
example : useDefault(defaultCallback) equals 7 := rfl

struct Signature { value : Type; }
fn selectedSignature() returns(Signature) {
  return Signature(value = fn(left : nat, right : nat) returns(nat));
}
fn projected(callback : selectedSignature().value) returns(nat) { return callback(2, 3); }
example : projected(add) equals 5 := rfl

fn stored() returns(nat) {
  const callbacks : list[callbackType(true)] from [add, add];
  return callbacks[0](2, 3) + callbacks[1](left = 4, right = 5);
}
example : stored() equals 14 := rfl

run_cmd do
  DeclarationPlanningTests.rejectsText "fn wrongShape() returns(nat) { const callback : callbackType(true) from curried; return callback(2, 3); }"
    `wrongShape "dsl.function_shape"
  DeclarationPlanningTests.rejectsText "fn wrongGroup(callback : callbackType(true)) returns(nat) { return callback(2)(3); }"
    `wrongGroup "dsl.argument_count"
  DeclarationPlanningTests.rejectsText "fn wrongContainer() returns(nat) { const callbacks : list[callbackType(true)] from [add, curried]; return callbacks[0](2, 3); }"
    `wrongContainer "dsl.function_shape"
  DeclarationPlanningTests.rejectsText "fn wrongProjection() returns(nat) { return projected(curried); }"
    `wrongProjection "dsl.function_shape"
  let rejected ← DeclarationPlanningTests.inspectText "fn badDiagnostic() returns(nat) { const callback : callbackType(true) from curried; return 0; }"
  let some diagnostic := rejected.nodes.findSome? (fun node => node.diagnostic)
    | throwError "A grouped callback mismatch has no diagnostic"
  let .ok actual := diagnostic.getObjValAs? String "actualType"
    | throwError "A grouped callback mismatch omits its received signature: {diagnostic}"
  let .ok expected := diagnostic.getObjValAs? String "expectedType"
    | throwError "A grouped callback mismatch omits its expected signature"
  unless actual == "fn(left : nat) returns(fn(right : nat) returns(nat))" &&
      expected == "fn(left : nat, right : nat) returns(nat)" do
    throwError "A function mismatch does not display its argument groups: {diagnostic}"
fn nestedType(count : nat) returns(Type) {
  return match (count) {
    case 0 { return fn() returns(nat); }
    case Nat.succ(previous) { return fn(nat) returns(nestedType(previous)); }
  };
}
fn applyNested(callback : nestedType(2)) returns(nat) { return callback(2)(3)(); }
example : applyNested(lambda (left : nat): lambda (right : nat): lambda: left + right) equals 5 := rfl
fn chosen(grouped : bool, callback : callbackType(grouped)) returns(nat) {
  return match (grouped) {
    case true { return callback(2, 3); }
    case false { return callback(2)(3); }
  };
}
example : chosen(true, add) equals 5 := rfl
example : chosen(false, curried) equals 5 := rfl

end Computed

end CallableTypeTests
