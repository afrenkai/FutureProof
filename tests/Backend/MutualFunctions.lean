import Backend.MeasuredRecursion
open Lean Elab Term Meta FutureProof FutureProof.Planning

namespace MutualFunctionTests

mutual {
  fn countA(value : nat) returns(nat) decreases(value) {
    return if (value equals 0) { return 0; } else { return countB(value - 1) + 1; };
  }
  fn countB(value : nat) returns(nat) decreases(value) {
    return if (value equals 0) { return 0; } else { return countA(value - 1) + 1; };
  }
}
#check_proof_axioms countA
#check_proof_axioms countB

proof_theorem pairedIdentity() returns(forall (value : nat), countA(value) equals value and countB(value) equals value) {
  return derive { induction { simplify goal [countA, countB] } };
}
#check_proof_axioms pairedIdentity

mutual {
  fn lengthA(implicit element : Type, values : list[element]) returns(nat) decreases structurally(values) {
    return match (values) {
      case [] { return 0; }
      case [head, *tail] { return lengthB(tail) + 1; }
    };
  }
  fn lengthB(implicit element : Type, values : list[element]) returns(nat) decreases structurally(values) {
    return match (values) {
      case [] { return 0; }
      case [head, *tail] { return lengthA(tail) + 1; }
    };
  }
}
#check_proof_axioms lengthA
#check_proof_axioms lengthB

mutual {
  fn factoryEven() returns(fn(value : nat) returns(bool)) decreases(value) {
    const callback : fn(value : nat) returns(bool) from lambda (value : nat):
      if (value equals 0) { return true; } else { return factoryOdd()(value - 1); };
    return callback;
  }
  fn factoryOdd() returns(fn(value : nat) returns(bool)) decreases(value) {
    const callback : fn(value : nat) returns(bool) from lambda (value : nat):
      if (value equals 0) { return false; } else { return factoryEven()(value - 1); };
    return callback;
  }
}
#check_proof_axioms factoryEven
#check_proof_axioms factoryOdd

mutual {
  fn curried(value : nat) returns(fn(offset : nat = 2) returns(nat)) decreases(value) {
    return lambda (offset : nat = 2):
      if (value equals 0) { return offset; } else { return flat(value - 1, offset) + 1; };
  }
  fn flat(value : nat = 3, offset : nat = 2) returns(nat) decreases(value) {
    return if (value equals 0) { return offset; } else { return curried(value - 1)(offset) + 1; };
  }
}
#check_proof_axioms curried
#check_proof_axioms flat

proof_theorem examples() returns(
    lengthA([1, 2, 3]) equals 3 and lengthB([true, false]) equals 2 and
    factoryEven()(4) equals true and factoryOdd()(4) equals false and
    curried(4)() equals 6 and flat() equals 5) {
  return derive { simplify goal [lengthA, lengthB, factoryEven, factoryOdd, curried, flat] };
}
#check_proof_axioms examples

def inspectText (text : String) : Command.CommandElabM Draft := do
  let .ok command := Parser.runParserCategory (← getEnv) `command text
    | throwError "mutual draft fixture did not parse"
  let source ← liftMacroM (parseDeclarationSource command)
  let draft ← inspectDeclarationSource source
  for member in source.members do
    if (← getEnv).contains ((← getCurrNamespace) ++ member.name.getId) then
      throwError "draft inspection exported a group member"
  return draft

run_cmd do
  let draft ← inspectText "mutual { fn draftEven(value : nat) returns(bool) decreases(value) { return if (value equals 0) { return hole; } else { return draftOdd(value - 1); }; } fn draftOdd(value : nat) returns(bool) decreases(value) { return if (value equals 0) { return hole; } else { return draftEven(value - 1); }; } }"
  let holes := draft.nodes.filter (fun node => node.status == .open)
  unless !draft.complete && !draft.declarationChecked && draft.declarationKind == "function_group" && holes.size == 2 &&
      holes[0]!.path == #[0, 0, 0, 0] && holes[1]!.path == #[1, 0, 0, 0] &&
      holes.all (fun node => node.goal == "bool" && node.context.countP (·.isRecursive) == 2) &&
      draft.nodes[draft.result]!.status == .waiting do
    throwError "mutual body holes lost their types, peer context, or scoped paths"
  let evidence ← inspectText "mutual { fn leftMeasured(value : nat) returns(nat) decreases(value) using(derive { arithmetic [] }) { return if (value equals 0) { return 0; } else { return rightMeasured(value - 1) + 1; }; } fn rightMeasured(value : nat) returns(nat) decreases(value) using(hole) { return if (value equals 0) { return 0; } else { return leftMeasured(value - 1) + 1; }; } }"
  let missing := evidence.nodes.filter (fun node => node.status == .open)
  unless missing.size == 1 && missing[0]!.path == #[1, 1] && missing[0]!.goal == "((value - 1) < value)" &&
      evidence.nodes[evidence.result]!.waitingOn == #[missing[0]!.index] do
    throwError "a group decrease hole was attributed to the wrong member"

proof_fill
mutual {
  fn repairedEven(value : nat) returns(bool) decreases(value) {
    return if (value equals 0) { return hole; } else { return repairedOdd(value - 1); };
  }
  fn repairedOdd(value : nat) returns(bool) decreases(value) {
    return if (value equals 0) { return hole; } else { return repairedEven(value - 1); };
  }
} with { at [0, 0, 0, 0] from true; at [1, 0, 0, 0] from false; }
#check_proof_axioms repairedEven
#check_proof_axioms repairedOdd

proof_fill
mutual {
  fn evidenceA(value : nat) returns(nat) decreases(value) using(derive { arithmetic [] }) {
    return if (value equals 0) { return 0; } else { return evidenceB(value - 1) + 1; };
  }
  fn evidenceB(value : nat) returns(nat) decreases(value) using(hole) {
    return if (value equals 0) { return 0; } else { return evidenceA(value - 1) + 1; };
  }
} with { at [1, 1] from derive { arithmetic [] }; }
#check_proof_axioms evidenceA
#check_proof_axioms evidenceB

proof_fill
mutual {
  fn namedA() returns(nat) { const base : nat from hole; return base; }
  fn namedB() returns(nat) { const base : nat from hole; return base; }
} with { namedA.base from 2; namedB.base from 3; }
#check_proof_axioms namedA
#check_proof_axioms namedB

proof_theorem repairsWork() returns(
    repairedEven(4) equals true and repairedOdd(4) equals false and evidenceA(3) equals 3 and
    evidenceB(3) equals 3 and namedA() equals 2 and namedB() equals 3) {
  return derive { simplify goal [repairedEven, repairedOdd, evidenceA, evidenceB, namedA, namedB] };
}
#check_proof_axioms repairsWork

run_cmd Command.withScope (fun scope => {scope with opts := Elab.async.set scope.opts false}) do
  DeclarationPlanningTests.rejectsText
    "mutual { fn atomicFirst() returns(nat) { return 0; } fn atomicSecond() returns(nat) { return true; } }"
    `atomicFirst "dsl.type_mismatch"
  if (← getEnv).contains ((← getCurrNamespace) ++ `atomicSecond) then
    throwError "a failed group exported its second member"
  DeclarationPlanningTests.rejectsText
    "mutual { fn cyclicFirst() returns(False) { return cyclicSecond(); } fn cyclicSecond() returns(False) { return cyclicFirst(); } }"
    `cyclicFirst "dsl.termination"
  if (← getEnv).contains ((← getCurrNamespace) ++ `cyclicSecond) then
    throwError "a recursive proof cycle exported a group member"
  DeclarationPlanningTests.rejectsText
    "mutual { fn duplicated() returns(nat) { return 0; } fn duplicated() returns(nat) { return 1; } }"
    `duplicated "dsl.duplicate_name"
  DeclarationPlanningTests.rejectsText "mutual {}" `emptyGroup "dsl.mutual_group"
  DeclarationPlanningTests.rejectsText "mutual { #check Nat }" `nonFunction "dsl.mutual_group"
  DeclarationPlanningTests.rejectsText
    "proof_fill mutual { fn ambiguousFirst() returns(nat) { const base : nat from hole; return base; } fn ambiguousSecond() returns(nat) { const base : nat from hole; return base; } } with { base from 2; }"
    `ambiguousFirst "dsl.invalid_replacement"
  DeclarationPlanningTests.rejectsText
    "proof_fill mutual { fn duplicateRepair() returns(nat) { return hole; } } with { at [0, 0] from 2; at [0, 0] from 3; }"
    `duplicateRepair "dsl.invalid_replacement"
  let cycle ← inspectText
    "mutual { fn draftCycleFirst() returns(False) { return draftCycleSecond(); } fn draftCycleSecond() returns(False) { return draftCycleFirst(); } }"
  unless !cycle.complete && !cycle.declarationChecked && cycle.nodes.any (fun node => node.status == .failed) do
    throwError "a mutual assumption cycle bypassed the final declaration check"

set_option futureproof.parallel false in
run_cmd do
  let draft ← inspectText
    "mutual { fn serialA(value : nat) returns(nat) decreases(value) { return if (value equals 0) { return 0; } else { return serialB(value - 1) + 1; }; } fn serialB(value : nat) returns(nat) decreases(value) { return if (value equals 0) { return 0; } else { return serialA(value - 1) + 1; }; } }"
  unless draft.complete && draft.declarationChecked do
    throwError "mutual inspection failed with parallel workers disabled"

end MutualFunctionTests
