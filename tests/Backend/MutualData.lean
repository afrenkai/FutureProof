import Repair.DeclarationHeaders
import Backend.FunctionalCore

open Lean Elab Term Meta FutureProof FutureProof.Planning
set_option Elab.async false

namespace MutualDataTests

mutual {
  enum Tree {
    case leaf(value : nat);
    case branch(children : Forest);
  } deriving Repr, BEq, DecidableEq
  enum Forest {
    case empty;
    case more(first : Tree, rest : Forest);
  } deriving Repr, BEq, DecidableEq
}

fn sample() returns(Tree) {
  return Tree.branch(Forest.more(Tree.leaf(3), Forest.more(Tree.leaf(4), Forest.empty())));
}

mutual {
  fn treeSize(tree : Tree) returns(nat) {
    return match (tree) {
      case Tree.leaf(value) { return 1; }
      case Tree.branch(children) { return forestSize(children) + 1; }
    };
  }
  fn forestSize(forest : Forest) returns(nat) {
    return match (forest) {
      case Forest.empty { return 0; }
      case Forest.more(first, rest) { return treeSize(first) + forestSize(rest); }
    };
  }
}
#check_proof_axioms treeSize
#check_proof_axioms forestSize

run_cmd do
  unless sample() == sample() do throwError "derived mutual equality rejected the same value"

proof_theorem sizeComputes() returns(treeSize(sample()) equals 3) {
  return derive { compute };
}
#check_proof_axioms sizeComputes

proof_theorem everyTreeHasANode(tree : Tree) returns(treeSize(tree) > 0) {
  return match (tree) {
    case Tree.leaf(value) { return Nat.zero_lt_succ(0); }
    case Tree.branch(children) { return Nat.zero_lt_succ(forestSize(children)); }
  };
}
#check_proof_axioms everyTreeHasANode

fn append(first : Forest, second : Forest) returns(Forest) {
  return match (first) {
    case Forest.empty { return second; }
    case Forest.more(tree, rest) { return Forest.more(tree, append(rest, second)); }
  };
}
#check_proof_axioms append

fn appendSize(first : Forest, second : Forest)
    returns(forestSize(append(first, second)) equals forestSize(first) + forestSize(second)) {
  return match (first) {
    case Forest.empty { return derive { simplify goal [append, forestSize] }; }
    case Forest.more(tree, rest) {
      const restLaw : forestSize(append(rest, second)) equals forestSize(rest) + forestSize(second)
        from appendSize(rest, second);
      return derive { simplify goal [append, forestSize, restLaw, Nat.add_assoc] };
    }
  };
}
#check_proof_axioms appendSize

universe u
mutual {
  enum GenericTree(implicit element : Type u) {
    case leaf(value : element);
    case branch(children : GenericForest(element = element));
  } deriving Repr
  enum GenericForest(implicit element : Type u) {
    case empty;
    case more(first : GenericTree(element = element), rest : GenericForest(element = element));
  } deriving Repr
}

fn genericSample() returns(GenericTree(element = nat)) {
  return GenericTree.branch(GenericForest.more(GenericTree.leaf(7), GenericForest.empty()));
}

fn genericPrint(value : GenericTree(element = nat)) returns(str) { return reprStr(value); }
#check_proof_axioms genericSample
#check_proof_axioms genericPrint

mutual {
  enum Even returns(fn(nat) returns(prop)) {
    case zero returns(Even(0));
    case successor(value : nat, previous : Odd(value)) returns(Even(value + 1));
  }
  enum Odd returns(fn(nat) returns(prop)) {
    case successor(value : nat, previous : Even(value)) returns(Odd(value + 1));
  }
}

proof_theorem fourIsEven() returns(Even(4)) {
  return Even.successor(3, Odd.successor(2, Even.successor(1, Odd.successor(0, Even.zero))));
}
#check_proof_axioms fourIsEven

proof_theorem nextIsOdd(value : nat, evidence : Even(value)) returns(Odd(value + 1)) {
  return Odd.successor(value, evidence);
}
#check_proof_axioms nextIsOdd

mutual {
  enum Common.Tree { case leaf; case branch(children : Forest); }
  enum Common.Forest { case empty; case more(first : Tree, rest : Forest); }
}
fn commonSample() returns(Common.Tree) {
  return Common.Tree.branch(Common.Forest.more(Common.Tree.leaf, Common.Forest.empty));
}
#check_proof_axioms commonSample

mutual {
  enum Left.Tree { case leaf; case branch(children : Right.Forest); }
  enum Right.Forest { case empty; case more(first : Left.Tree, rest : Right.Forest); }
}
fn separateSample() returns(Left.Tree) { return Left.Tree.branch(Right.Forest.empty); }
#check_proof_axioms separateSample

enum MutualDataAbsolute.Forest { case shadow; }

fn namedType(label : Lean.Name) returns(Type) {
  return match (label) {
    case Lean.Name.str(Lean.Name.str(Lean.Name.str(Lean.Name.anonymous, rootName), familyName), typeName) { return nat; }
    case other { return bool; }
  };
}

mutual {
  enum _root_.MutualDataAbsolute.Tree {
    case leaf(value : _root_.MutualDataTests.namedType(`_root_.MutualDataAbsolute.Tree));
    case branch(children : _root_.MutualDataAbsolute.Forest);
  }
  enum _root_.MutualDataAbsolute.Forest { case empty; case more(first : _root_.MutualDataAbsolute.Tree); }
}
fn rootedSample() returns(_root_.MutualDataAbsolute.Tree) {
  return _root_.MutualDataAbsolute.Tree.branch(_root_.MutualDataAbsolute.Forest.empty);
}
#check_proof_axioms rootedSample
fn rootedLeaf() returns(_root_.MutualDataAbsolute.Tree) { return _root_.MutualDataAbsolute.Tree.leaf(7); }
#check_proof_axioms rootedLeaf

enum _root_.MutualDataAbsolute.Single {
  case leaf;
  case more(rest : _root_.MutualDataAbsolute.Single);
}
fn rootedSingle() returns(_root_.MutualDataAbsolute.Single) {
  return _root_.MutualDataAbsolute.Single.more(_root_.MutualDataAbsolute.Single.leaf);
}
#check_proof_axioms rootedSingle

mutual {
  enum DataAndProof {
    case empty;
    case packed(evidence : ProofAndData);
  }
  enum ProofAndData returns(prop) {
    case holds(value : DataAndProof);
  }
}
proof_theorem mixedFamilyEvidence() returns(ProofAndData) { return ProofAndData.holds(DataAndProof.empty); }
#check_proof_axioms mixedFamilyEvidence

#guard_msgs in
fn functionEvidence() returns(True) { return True.intro; }
#check_proof_axioms functionEvidence

#guard_msgs in
mutual {
  fn firstEvidence() returns(True) { return True.intro; }
  fn secondEvidence() returns(True) { return firstEvidence(); }
}
#check_proof_axioms firstEvidence
#check_proof_axioms secondEvidence

#guard_msgs in
proof_fill fn repairedEvidence() returns(True) { return hole; } with { at [0] from True.intro; }
#check_proof_axioms repairedEvidence

/--
warning: Definition `nativeEvidence` is a proposition; use `theorem` instead of `def`

Note: This linter can be disabled with `set_option linter.defProp false`
-/
#guard_msgs in
def nativeEvidence : True := True.intro

/--
warning: Definition `quotedNativeEvidence` is a proposition; use `theorem` instead of `def`

Note: This linter can be disabled with `set_option linter.defProp false`
-/
#guard_msgs in
def quotedNativeEvidence : True := by
  run_tac do
    let quoted ← `(command| fn quoted() returns(True) { return True.intro; })
    discard <| pure quoted
  exact True.intro


def rejectsGroup (text : String) (names : Array Name) (code : String) : Command.CommandElabM Unit := do
  DeclarationPlanningTests.rejectsText text names[0]! code
  for name in names do
    if (← getEnv).contains (declarationFullName (← getCurrNamespace) name) then
      throwError "a rejected data group exported a declaration: {name}"

run_cmd do
  rejectsGroup
    "mutual { enum ParameterA(element : Type) { case wrap(next : ParameterB(element, 0)); } enum ParameterB(element : Type, count : nat) { case wrap(next : ParameterA(element)); } }"
    #[`ParameterA, `ParameterB] "dsl.mutual_parameters"
  rejectsGroup
    "mutual { enum CountTree(value : nat) { case wrap(rest : CountForest(true)); } enum CountForest(value : bool) { case wrap(next : CountTree(0)); } }"
    #[`CountTree, `CountForest] "dsl.mutual_parameters"
  rejectsGroup
    "mutual { enum Alias { case first; } enum _root_.MutualDataTests.Alias { case second; } }"
    #[`Alias, `Alias.first] "dsl.duplicate_name"
  rejectsGroup
    "#proof_plan mutual { enum DraftTree { case leaf; } enum DraftForest { case empty; } }"
    #[`DraftTree, `DraftForest] "dsl.draft_syntax"
  rejectsGroup
    "mutual { enum Duplicate { case first; } enum Duplicate { case second; } }"
    #[`Duplicate, `Duplicate.first] "dsl.duplicate_name"
  rejectsGroup
    "mutual { enum Mixed { case value; } fn mixed() returns(nat) { return 0; } }"
    #[`Mixed, `mixed] "dsl.mutual_group"
  rejectsGroup
    "mutual { enum MissingA { case value(other : MissingType); } enum MissingB { case empty; } }"
    #[`MissingA, `MissingB] "dsl.unknown_name"
  rejectsGroup
    "mutual { enum NegativeA { case bad(callback : fn(NegativeB) returns(nat)); } enum NegativeB { case wrap(first : NegativeA); } }"
    #[`NegativeA, `NegativeB] "dsl.non_positive_recursion"
  rejectsGroup
    "mutual { enum FailedDerivationA { case value; } deriving Repr enum FailedDerivationB { case value; } deriving MissingDerivation }"
    #[`FailedDerivationA, `FailedDerivationB, `instReprFailedDerivationA] "dsl.unknown_name"

end MutualDataTests
