import Backend.Effects

open Lean Elab Term Meta FutureProof DeclarationPlanningTests

namespace DeclarationContractTests

run_cmd do
  rejectsText "fn missingType(value : MisspelledNat) returns(MisspelledNat) { return value; }"
    `missingType "dsl.unknown_name"
  rejectsText "proof_theorem missingGoal(evidence : MissingProposition) returns(MissingProposition) { return evidence; }"
    `missingGoal "dsl.unknown_name"
  rejectsText "struct MissingField { value : MissingElement; }"
    `MissingField "dsl.unknown_name"
  rejectsText "interface MissingMethod { apply : fn(MissingInput) returns(nat); }"
    `MissingMethod "dsl.unknown_name"
  rejectsText "enum MissingCase { case item(value : MissingElement); }"
    `MissingCase "dsl.unknown_name"
  rejectsText "impl missingInterface() returns(MissingCapability) { return hole; }"
    `missingInterface "dsl.unknown_name"
  rejectsText "#proof_plan fn missingDraft(value : MisspelledNat) returns(MisspelledNat) { return hole; }"
    `missingDraft "dsl.unknown_name"
  rejectsText "struct MissingLegacy where value : MissingElement"
    `MissingLegacy "dsl.unknown_name"

universe u

fn explicitIdentity(implicit element : Sort u, value : element) returns(element) {
  return value;
}

example : explicitIdentity(3) equals 3 := rfl
example : explicitIdentity(True.intro) equals True.intro := rfl

section
variable {element : Type u}

fn ambientIdentity(value : element) returns(element) { return value; }
example : ambientIdentity(3) equals 3 := rfl
end

def nativeImplicitIdentity (value : NativeElement) : NativeElement := value
example : nativeImplicitIdentity 3 = 3 := rfl

end DeclarationContractTests
