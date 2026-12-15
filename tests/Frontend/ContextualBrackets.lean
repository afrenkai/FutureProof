import Repair.DeclarationPlanning

example : list[Nat] = List Nat := rfl
example : array[Nat] = Array Nat := rfl
example : optional[Nat] = Option Nat := rfl
example : io[Nat] = IO Nat := rfl
example : result[Nat, String] = Except String Nat := rfl
example : tuple[Nat, String] = Prod Nat String := rfl

open Lean Elab Term Meta FutureProof

namespace ContextualBracketsTests

fn resultIndex(result : array[nat]) returns(optional[nat]) { return result[0]?; }
fn arrayIndex(array : array[nat]) returns(optional[nat]) { return array[0]?; }
fn listIndex(list : list[nat]) returns(optional[nat]) { return list[0]?; }
fn optionalIndex(optional : array[nat]) returns(optional[nat]) { return optional[0]?; }
fn ioIndex(io : array[nat]) returns(optional[nat]) { return io[0]?; }
fn tupleIndex(tuple : array[nat]) returns(optional[nat]) { return tuple[0]?; }

fn copy(array : array[nat]) returns(array[nat]) { return array; }
fn checked(result : array[nat], bound : 0 < len(result)) returns(nat) { return result[0]; }
fn explicitBound(result : array[nat], bound : 0 < len(result)) returns(nat) { return result[0]'bound; }
fn unchecked(result : array[nat]) returns(nat) { return result[0]!; }
fn typeHead(array : array[Type], bound : 0 < len(array)) returns(Type) { return array[0]; }
fn callbacks(inputs : list[array[nat]]) returns(list[optional[nat]]) {
  return inputs.map(lambda result: result[0]?);
}

example : resultIndex(array(3)) = some(3) := rfl
example : arrayIndex(array(3)) = some(3) := rfl
example : listIndex([3]) = some(3) := rfl
example : optionalIndex(array(3)) = some(3) := rfl
example : ioIndex(array(3)) = some(3) := rfl
example : tupleIndex(array(3)) = some(3) := rfl
example : copy(array(3)) = array(3) := rfl
example : typeHead(array(nat), by decide) = Nat := rfl
example : callbacks([array(3), array()]) = [some(3), none] := rfl
example : (let list := [7]; list[0]) = 7 := rfl

namespace Qualified
def result : Array Nat := #[8]
end Qualified
example : Qualified.result[0]? = some(8) := rfl

proof_fill
fn repaired(result : array[nat]) returns(optional[nat]) { return result[(hole : nat)]?; }
with { at [0, 0, 0] from 0; }

proof_theorem indexedSingleton(value : nat) returns(resultIndex(array(value)) equals some(value)) {
  reflexive
}
#check_proof_axioms indexedSingleton
#check_proof_axioms repaired

run_cmd do
  let draft ← DeclarationPlanningTests.inspectText
    "fn indexDraft(result : array[nat]) returns(optional[nat]) { return result[(hole : nat)]?; }"
  let obligations := draft.nodes.filter (fun node => node.status == .open)
  unless obligations.size == 1 && obligations[0]!.goal == "nat" &&
      obligations[0]!.context.any (fun binding => binding.name == "result" && binding.type == "array[nat]") do
    throwError "index holes lost their type or collection context: {draft.render}"
  for entry in #[
    ("fn noOptional() returns(optional[]) { return none; }", `noOptional, "dsl.type_syntax"),
    ("fn noIo() returns(io[]) { return pure(0); }", `noIo, "dsl.type_syntax"),
    ("fn oneResult() returns(result[nat]) { return success(0); }", `oneResult, "dsl.type_syntax"),
    ("fn oneTuple() returns(tuple[nat]) { return 0; }", `oneTuple, "dsl.type_syntax"),
    ("fn wrongIndex(result : array[nat]) returns(optional[nat]) { return result[true]?; }", `wrongIndex, "dsl.unsupported_operation")
  ] do
    DeclarationPlanningTests.rejectsText entry.1 entry.2.1 entry.2.2

end ContextualBracketsTests
