import Std

namespace Assembly

/-- A context is the type of assignments to the variables in scope. -/
inductive Block : Type → Type 1 where
  | done {context : Type} : Block context
  | bind {context : Type} (claim : context → Prop)
      (rest : Block (Subtype claim)) : Block context

namespace Block

variable {context : Type}

section
set_option linter.unusedVariables false

def size : {scope : Type} → Block scope → Nat
  | scope, .done => 0
  | scope, .bind claim rest => rest.size + 1

def job : {scope : Type} → Block scope → Nat → Prop
  | scope, .done, index => False
  | scope, .bind claim rest, 0 => ∀ env, claim env
  | scope, .bind claim rest, index + 1 => rest.job index

def conclusion : {scope : Type} → Block scope → (scope → Prop) → Prop
  | scope, .done, goal => ∀ env, goal env
  | scope, .bind claim rest, goal => rest.conclusion (fun env => goal env.val)

end

theorem assemble (block : Block context) (goal : context → Prop)
    (body : block.conclusion goal)
    (jobs : ∀ index, index < block.size → block.job index) :
    ∀ env, goal env := by
  induction block with
  | done => exact body
  | bind claim rest inductionStep =>
    have head : ∀ env, claim env := jobs 0 (Nat.zero_lt_succ rest.size)
    have tail : ∀ index, index < rest.size → rest.job index :=
      fun index bound => jobs (index + 1) (Nat.succ_lt_succ bound)
    intro env
    exact inductionStep (fun extended => goal extended.val) body tail ⟨env, head env⟩

def complete (block : Block context) (order : List Nat) : Prop :=
  order.Perm (List.range block.size) ∧ ∀ index ∈ order, block.job index

theorem scheduleIndependent (block : Block context) {first second : List Nat}
    (permutation : first.Perm second) :
    block.complete first ↔ block.complete second := by
  unfold complete
  constructor
  · rintro ⟨coverage, checked⟩
    exact ⟨permutation.symm.trans coverage, fun index member =>
      checked index (permutation.mem_iff.mpr member)⟩
  · rintro ⟨coverage, checked⟩
    exact ⟨permutation.trans coverage, fun index member =>
      checked index (permutation.mem_iff.mp member)⟩

theorem discharge (block : Block context) (goal : context → Prop)
    (body : block.conclusion goal) (order : List Nat) (checked : block.complete order) :
    ∀ env, goal env :=
  block.assemble goal body fun index bound =>
    checked.2 index (checked.1.mem_iff.mpr (List.mem_range.mpr bound))

theorem missingJob (block : Block context) (order : List Nat) (index : Nat)
    (bound : index < block.size) (missing : index ∉ order) : ¬block.complete order :=
  fun checked => missing (checked.1.mem_iff.mpr (List.mem_range.mpr bound))

end Block
end Assembly
