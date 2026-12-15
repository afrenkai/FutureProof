/- UTF-8 source offsets: éπ. -/
import FutureProof
import BenchmarkFixtures.RadixPass

open FutureProof RadixPass

namespace RepairTasks

interface Format { render : fn(nat) returns(str); }
interface Checked returns(prop) { law : True; }

fn callbackIdentityType(element : Type) returns(Type) {
  return fn(value : element) returns(element);
}

#proof_task_json
proof_theorem pair(p : prop, q : prop, hp : p, hq : q) returns(p and q) {
  return both(hole, hole);
}

#proof_task_json
fn sum(values : list[nat]) returns(nat) {
  return match (values) {
    case [] { return hole; }
    case [head, *tail] { return head + sum(tail); }
  };
}

#proof_task_json
impl format() returns(Format) {
  return Format(render = lambda (value : nat): hole);
}

section
#proof_task_json
local impl localProof() returns(Checked) {
  return Checked(law = hole);
}
end

#proof_task_json
proof_theorem radix(digit : fn(nat) returns(bool), values : list[nat])
    returns(lower(digit, pass(digit, values)) equals lower(digit, values)) {
  return hole;
}

#proof_task_json
proof_theorem «law.with.dot»() returns(True) { return hole; }

#proof_task_json
fn message() returns(str) { return hole; }

#proof_task_json
fn ioAction() returns(io[nat]) {
  const action : io[nat] from pure(3);
  return action.bind(lambda value: hole);
}

#proof_task_json
fn callbackFactory(amount : nat = 2) returns(fn(value : nat = 3) returns(nat)) {
  return lambda (value : nat = 3): proof { return hole; };
}

#proof_task_json
fn aliasCallbackFactory() returns(callbackIdentityType(nat)) {
  return lambda (value : nat): proof { return hole; };
}

#proof_task_json
fn deferredValue(offset : nat) returns(fn() returns(nat)) {
  return lambda: proof { return hole; };
}

#proof_task_json
proof_theorem delayedProof(p : prop, evidence : p) returns(p) {
  const callback : fn() returns(p) from lambda: proof { return hole; };
  return callback();
}


fn selectedCallbackType(grouped : bool) returns(Type) {
  return match (grouped) {
    case true { return fn(left : nat, right : nat) returns(nat); }
    case false { return fn(left : nat) returns(fn(right : nat) returns(nat)); }
  };
}

#proof_task_json
fn selectedCallback(callback : selectedCallbackType(true)) returns(nat) {
  return hole;
}

#proof_task_json
fn measuredCountdown(value : nat) returns(nat) decreases(value) {
  return if (value equals 0) { return hole; } else { return measuredCountdown(value - 1) + 1; };
}

#proof_task_json
fn missingDecrease(value : nat) returns(nat) decreases(value) using(hole) {
  return if (value equals 0) { return 0; } else { return missingDecrease(value - 1) + 1; };
}

#proof_task_json
mutual {
  fn mutualEven(value : nat) returns(bool) decreases(value) {
    return if (value equals 0) { return hole; } else { return mutualOdd(value - 1); };
  }
  fn mutualOdd(value : nat) returns(bool) decreases(value) {
    return if (value equals 0) { return hole; } else { return mutualEven(value - 1); };
  }
}

#proof_task_json
mutual {
  fn mutualMeasuredA(value : nat) returns(nat) decreases(value) using(derive { arithmetic [] }) {
    return if (value equals 0) { return 0; } else { return mutualMeasuredB(value - 1) + 1; };
  }
  fn mutualMeasuredB(value : nat) returns(nat) decreases(value) using(hole) {
    return if (value equals 0) { return 0; } else { return mutualMeasuredA(value - 1) + 1; };
  }
}

#proof_task_json
fn measureExpression(value : nat) returns(nat) decreases((hole : nat)) {
  return if (value equals 0) { return 0; } else { return measureExpression(value - 1) + 1; };
}

#proof_task_json
fn wrongMeasureExpression(value : nat) returns(nat) decreases(("bad" : nat)) {
  return if (value equals 0) { return 0; } else { return wrongMeasureExpression(value - 1) + 1; };
}

#proof_task_json
fn Functions.qualifiedCount(value : nat) returns(nat) decreases(value) {
  return if (value equals 0) { return hole; } else { return qualifiedCount(value - 1) + 1; };
}

#proof_task_json
fn _root_.RepairAbsolute.absoluteResult() returns(nat) { return hole; }

#proof_task_json
fn combinedHeader(value : nat) returns(nat) decreases((tuple(hole, hole) : tuple(nat, nat))) {
  return if (value equals 0) { return hole; } else { return combinedHeader(value - 1) + 1; };
}

#proof_task_json
fn returnedHeader() returns(fn() returns(fn(value : nat) returns(nat))) decreases((hole : nat)) {
  return lambda: lambda (value : nat):
    if (value equals 0) { return 0; } else { return returnedHeader()()(value - 1) + 1; };
}

#proof_task_json
mutual {
  fn headerEven(value : nat) returns(bool) decreases((hole : nat)) {
    return if (value equals 0) { return hole; } else { return headerOdd(value - 1); };
  }
  fn headerOdd(value : nat) returns(bool) decreases((hole : nat)) {
    return if (value equals 0) { return hole; } else { return headerEven(value - 1); };
  }
}

#proof_task_json
fn structuralHeader(values : list[nat]) returns(nat) decreases structurally((hole : list[nat])) {
  return match (values) {
    case [] { return 0; }
    case [head, *tail] { return structuralHeader(tail) + 1; }
  };
}

#proof_task_json
proof_theorem completed(value : nat) returns(value equals value) { reflexive }

interface RequiredDisplay(element : Type) { render : fn(element) returns(str); }
fn displayValue(implicit element : Type, requires renderer : RequiredDisplay(element), value : element) returns(str) {
  return renderer.render(value);
}

#proof_task_json
fn missingDisplay(value : nat) returns(str) { return displayValue(value); }

#proof_task_json
fn ambiguousDisplay() returns(str) { return displayValue([]); }

#proof_task_json
fn jointEvidence(value : nat) returns(nat) decreases(value) using(hole) {
  return if (value equals 0) { return hole; } else { return jointEvidence(value - 1) + 1; };
}

#proof_task_json
fn sharedEvidence(value : nat) returns(nat) decreases(value) using(hole) {
  return if (value > 1) { return sharedEvidence(value - 1) + sharedEvidence(value - 2); } else { return hole; };
}

#proof_task_json
mutual {
  fn mutualSharedA(value : nat) returns(nat) decreases(value) using(hole) {
    return if (value > 1) { return mutualSharedB(value - 1) + mutualSharedB(value - 2); } else { return hole; };
  }
  fn mutualSharedB(value : nat) returns(nat) decreases(value) using(hole) {
    return if (value equals 0) { return hole; } else { return mutualSharedA(value - 1); };
  }
}

#proof_task_json
fn firstOnlyEvidence(value : nat) returns(nat) decreases(value) using(proof {
  const first : ((value - 1) < value) from derive { arithmetic [] };
  return first;
}) {
  return if (value > 1) { return firstOnlyEvidence(value - 1) + firstOnlyEvidence(value - 2); } else { return 0; };
}

fn repairPredecessor(value : nat) returns(nat) { return value - 1; }

#proof_task_json
fn automaticShared(value : nat) returns(nat) decreases(value) {
  return if (value > 0) { return automaticShared(value - 1) + automaticShared(repairPredecessor(value)) + 1; } else { return hole; };
}

#proof_task_json
fn automaticJoint(value : nat) returns(nat) decreases((hole : nat)) {
  return if (value > 0) { return automaticJoint(repairPredecessor(value)) + 1; } else { return hole; };
}

#proof_task_json
mutual {
  fn automaticLeft(value : nat) returns(nat) decreases(value) {
    return if (value > 0) { return automaticRight(repairPredecessor(value)) + 1; } else { return hole; };
  }
  fn automaticRight(value : nat) returns(nat) decreases(value) {
    return if (value > 0) { return automaticLeft(repairPredecessor(value)) + 1; } else { return hole; };
  }
}

mutual {
  enum ProofTree {
    case leaf(value : nat);
    case branch(children : ProofForest);
  }
  enum ProofForest {
    case empty;
    case more(first : ProofTree, rest : ProofForest);
  }
}

mutual {
  fn proofTreeSize(tree : ProofTree) returns(nat) {
    return match (tree) {
      case ProofTree.leaf(value) { return 1; }
      case ProofTree.branch(children) { return proofForestSize(children) + 1; }
    };
  }
  fn proofForestSize(forest : ProofForest) returns(nat) {
    return match (forest) {
      case ProofForest.empty { return 0; }
      case ProofForest.more(first, rest) { return proofTreeSize(first) + proofForestSize(rest); }
    };
  }
}

fn appendProofForest(first : ProofForest, second : ProofForest) returns(ProofForest) {
  return match (first) {
    case ProofForest.empty { return second; }
    case ProofForest.more(tree, rest) { return ProofForest.more(tree, appendProofForest(rest, second)); }
  };
}

#proof_task_json
fn appendForestSize(first : ProofForest, second : ProofForest)
    returns(proofForestSize(appendProofForest(first, second)) equals proofForestSize(first) + proofForestSize(second)) {
  return match (first) {
    case ProofForest.empty { return derive { simplify goal [appendProofForest, proofForestSize] }; }
    case ProofForest.more(tree, rest) {
      const restLaw : proofForestSize(appendProofForest(rest, second)) equals proofForestSize(rest) + proofForestSize(second)
        from appendForestSize(rest, second);
      return hole;
    }
  };
}

mutual {
  enum ParityEven returns(fn(nat) returns(prop)) {
    case zero returns(ParityEven(0));
    case successor(value : nat, previous : ParityOdd(value)) returns(ParityEven(value + 1));
  }
  enum ParityOdd returns(fn(nat) returns(prop)) {
    case successor(value : nat, previous : ParityEven(value)) returns(ParityOdd(value + 1));
  }
}

#proof_task_json
proof_theorem nextParity(value : nat, evidence : ParityEven(value)) returns(ParityOdd(value + 1)) {
  return hole;
}

#proof_task_json
fn arrayElement(seed : nat) returns(array[nat]) {
  return array(seed, hole, seed + 2);
}

#proof_task_json
fn arrayCallback(seed : nat) returns(array[fn(value : nat = 7) returns(nat)]) {
  return array(lambda (value : nat = 7): hole);
}

#proof_task_json
fn scanReducer(values : list[nat]) returns(list[nat]) { return values.scan(hole); }

#proof_task_json
fn reducerLaw() returns(Reducer(nat)) {
  return Reducer(nat)(identity = 0, combine = lambda first, second: first + second,
    associative = lambda first, second, third: hole,
    left_identity = lambda value: derive { arithmetic [] },
    right_identity = lambda value: derive { reflexive });
}

end RepairTasks
