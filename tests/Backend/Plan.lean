import Backend.PlanSupport

set_option linter.defProp false

open Lean Elab
open FutureProof FutureProof.Plan FutureProof.PlanTests

example : 2 + 2 = 4 := derive { reflexive }

run_cmd Command.liftTermElabM do
  let rejected ← try
    discard <| sealProof (Lean.mkConst ``True) (Lean.mkNatLit 0)
    pure false
  catch error =>
    if error.isInterrupt then throw error
    pure true
  unless rejected do throwError "kernel proof validation accepted a value with the wrong type"

example (proposition : Prop) (evidence : proposition) : proposition := derive { simplify goal [] }
example (left right : Nat) (equality : left = right) : left = right := derive { simplify goal [equality] }
example (left right : Nat) (equality : left = right) : left + 1 = right + 1 := derive { simplify goal [] }
example (element : Type) [inhabited : Inhabited element] :
    (default : element) = default := derive { simplify goal [] }
example (value : Nat) : value + 0 = value := derive { simplify goal only [Nat.add_zero] }
example (left right : Nat) (equality : left = right) :
    left + 1 = right + 1 := derive { simplify goal only [equality] }
example (left right : Nat) (equality : left = right) :
    left = right := derive { simplify goal only [(by exact equality)] }
example (element : Type) [inhabited : Inhabited element] :
    (default : element) = default := derive { simplify goal only [] }
example (proposition : Prop) (evidence : proposition) : True := by
  fail_if_success exact (derive { simplify goal only [] } : proposition)
  trivial

structure PlanRuleFacts (proposition : Prop) : Prop where
  evidence : proposition

example (proposition : Prop) (facts : PlanRuleFacts proposition) :
    proposition := derive { simplify goal only [facts.evidence] }

open Lean Meta in
run_cmd do
  Command.runTermElabM fun sectionVariables => do
    discard <| pure sectionVariables
    withLocalDeclD `Element (mkSort Level.one) fun element =>
      withLocalDeclD `value element fun value =>
        withLetDecl `alias element value fun alias =>
          withLocalDeclD `unrelated (mkConst ``True) fun unrelated => do
            let goal ← mkFreshExprSyntheticOpaqueMVar (← mkEq alias alias)
            let some narrowed ← explicitGoal? goal.mvarId! #[]
              | throwError "explicit proof context was not prepared"
            let context := (← narrowed.getDecl).lctx
            unless context.contains element.fvarId! && context.contains value.fvarId! &&
                context.contains alias.fvarId! && !context.contains unrelated.fvarId! do
              throwError "explicit proof context lost a dependency or retained an unrelated fact"

example : True := derive { any { using invalidKernelWitness; using True.intro; } }
#check_failure (derive { using invalidKernelWitness } : True)
example : True := derive { any { using (by sorry); using True.intro; } }
example (p q : Prop) (hp : p) (hq : q) : p ∧ q := derive { all { assumption; assumption; } }
example : (2 = 2) ∧ ((3 = 3) ∧ (4 = 4)) := derive {
  all { reflexive; all { reflexive; reflexive; }; }
}

set_option futureproof.maxWorkers 2 in
theorem firstCheckedAlternative : True := derive {
  any { using (by untilCancelled); using (by afterOtherStarted); }
}

run_cmd do
  if futureproof.parallel.get (← getOptions) then
    let deadline := (← IO.monoMsNow) + 5000
    while !(← strategyStopped.get) do
      if (← IO.monoMsNow) >= deadline then throwError "the losing solver was not cancelled"
      IO.sleep 1

universe u
example (element : Type u) (value : element) : value = value := derive { reflexive }

/-- error: [dsl.unknown_name] simplify: Unknown name missingRecipeLemma.
Expected: (1 equals 1)
Hint: Use a parameter, an earlier binding, or an imported declaration; check the spelling. -/
#guard_msgs in
example : 1 = 1 := derive { simplify [missingRecipeLemma] }

/-- error: [dsl.unknown_name] using: Unknown name missingParallelLemma.
Expected: True
Hint: Use a parameter, an earlier binding, or an imported declaration; check the spelling. -/
#guard_msgs in
example : True and True := derive {
  all { using missingParallelLemma; using True.intro; }
}

/-- error: [dsl.invalid_decomposition] decompose: all requires a conjunction or equivalence.
Expected: True
Hint: Use all for independent parts of an and or iff goal; otherwise supply a recipe for the whole goal. -/
#guard_msgs in
example : True := derive { all { assumption; assumption; } }

example (p q : Prop) (forward : p → q) (backward : q → p) : p iff q :=
  derive { all { using forward; using backward; } }

example (p : Prop) (evidence : p) : (p and p) and (p iff p) := derive {
  all { all { assumption; assumption; }; all { using (lambda value: value); using (lambda value: value); }; }
}

example (p : Prop) : p iff p := derive { reflexive }
example : 40 + 2 equals 42 := derive { compute }
#check_failure (derive { compute } : 40 + 2 equals 43)

proof_theorem directListInduction() returns (forall xs : list[nat], xs.length + 0 equals xs.length) {
  induction { simplify [] }
}
