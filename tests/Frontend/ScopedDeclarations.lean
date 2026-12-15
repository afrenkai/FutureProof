import Repair.HeaderInspection
open Lean Elab Term Meta FutureProof FutureProof.Planning
set_option Elab.async false

namespace ScopedDeclarationTests

structure Value where
  number : Nat

structure ChildValue where
  number : Nat

namespace Scoped
scoped instance : Inhabited Value := ⟨⟨42⟩⟩
namespace Child
scoped instance : Inhabited ChildValue := ⟨⟨7⟩⟩
end Child
end Scoped

def Scoped.nativeValue : Value := default
fn Scoped.dslValue() returns(Value) { return default; }
fn Scoped.defaultValue(value : Value = default) returns(Value) { return value; }
fn Scoped.Child.values() returns(tuple(Value, ChildValue)) { return tuple(default, default); }
#check_proof_axioms Scoped.dslValue
#check_proof_axioms Scoped.defaultValue
#check_proof_axioms Scoped.Child.values

run_cmd do
  let outside ← DeclarationHeaderTests.inspectText
    "fn outsideValue() returns(Value) { return default; }"
  unless !outside.complete && outside.nodes.any (fun node => node.status == .failed) do
    throwError "a scoped instance was visible outside its namespace"
  for source in #[
      "fn Scoped.inspectedValue() returns(Value) { return default; }",
      "fn Scoped.inspectedDefault(value : Value = default) returns(Value) { return value; }",
      "fn Scoped.Child.inspectedChild() returns(tuple(Value, ChildValue)) { return tuple(default, default); }",
      "mutual { fn Scoped.first() returns(Value) { return default; } fn Scoped.second() returns(Value) { return default; } }",
      "mutual { fn Scoped.Child.first() returns(tuple(Value, ChildValue)) { return tuple(default, default); } fn Scoped.Child.second() returns(Value) { return default; } }"] do
    let draft ← DeclarationHeaderTests.inspectText source
    unless draft.complete && draft.declarationChecked do
      throwError "declaration inspection lost its scoped instances: {source}"
  let after ← DeclarationHeaderTests.inspectText
    "fn outsideAfter() returns(Value) { return default; }"
  unless !after.complete && after.nodes.any (fun node => node.status == .failed) do
    throwError "inspection leaked a scoped instance into the next declaration"

run_cmd Command.runTermElabM fun sectionVariables => do
  discard <| pure sectionVariables
  let instanceType ← mkAppM ``Inhabited #[mkConst ``Value]
  let before ← synthInstance? instanceType
  let inside ← withDeclarationNamespace `Scoped (synthInstance? instanceType)
  let after ← synthInstance? instanceType
  unless before.isNone && inside.isSome && after.isNone do
    throwError "temporary namespace activation did not restore typeclass resolution"
  try
    withDeclarationNamespace `Scoped do
      unless (← synthInstance? instanceType).isSome do
        throwError "the temporary namespace did not activate its instance"
      throwError "expected scope exit"
  catch error =>
    unless (← error.toMessageData.toString) == "expected scope exit" do throw error
  unless (← synthInstance? instanceType).isNone do
    throwError "failed inspection leaked its scoped instance"

proof_fill
fn Scoped.repairedValue(flag : bool) returns(Value) {
  return if (flag equals true) { return hole; } else { return default; };
} with { at [0, 0, 0] from default; }
#check_proof_axioms Scoped.repairedValue

proof_fill
mutual {
  fn Scoped.repairedFirst() returns(Value) { return hole; }
  fn Scoped.repairedSecond() returns(Value) { return default; }
} with { at [0, 0] from default; }
#check_proof_axioms Scoped.repairedFirst
#check_proof_axioms Scoped.repairedSecond

proof_theorem scopedValuesCorrect() returns(
    Scoped.nativeValue.number equals 42 and Scoped.dslValue().number equals 42 and
    Scoped.defaultValue().number equals 42 and Scoped.Child.values().fst.number equals 42 and
    Scoped.Child.values().snd.number equals 7 and Scoped.repairedValue(true).number equals 42 and
    Scoped.repairedFirst().number equals 42 and Scoped.repairedSecond().number equals 42) {
  return derive { compute };
}
#check_proof_axioms scopedValuesCorrect

end ScopedDeclarationTests
