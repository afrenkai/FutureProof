import FutureProof
open FutureProof
universe u

def dependentPair (α : Type u) (value : α) : (β : Type u) × β :=
  proof {
    const carrier : Type u from α;
    const element : carrier from value;
    return ⟨carrier, element⟩;
  }

def lexicalShadowing : Nat := proof {
  const identity = fun value : Nat => value;
  const value = 7;
  return identity(value);
}

theorem implicitDependency (p q : Prop) (hypothesis : p ∧ q) : p :=
  proof {
    solve projected : p from hypothesis.left;
    solve recovered : p from (by assumption);
    return recovered;
  }

theorem auxiliaryDeclarations : (2 = 2) ∧ (3 = 3) :=
  proof {
    solve leftProof : 2 = 2 from (by decide +kernel);
    solve rightProof : 3 = 3 from (by decide +kernel);
    return both(leftProof, rightProof);
  }

def matchingData (value : Nat) : Nat × Nat := proof {
  const firstValue = match value with
    | 0 => 0
    | Nat.succ predecessor => predecessor;
  const secondValue = match value with
    | 0 => 1
    | Nat.succ predecessor => predecessor + 1;
  return (firstValue, secondValue);
}

proof_theorem quantified(n: nat) returns (exists m : nat, m equals n) {
  return witness(n, same(n));
}

proof_theorem universal() returns (forall n : nat, n equals n) {
  return (fun n => same(n));
}

fn adjusted(n : nat) : nat := proof {
  const base = n + 1;
  const total = if n equals 0 then base + 2 else base + 3;
  assert total equals total from same(total);
  total
}

example : adjusted(0) = 3 := rfl
example : adjusted(4) = 8 := rfl

theorem conditionalEvidence (n : Nat) : (n equals 0) or (not (n equals 0)) :=
  proof {
    return if (evidence : n equals 0) {
      return leftChoice(evidence);
    } else {
      return rightChoice(evidence);
    };
  }

proof_theorem immutableBindings() : (1 = 1) ∧ (2 = 2) := proof {
  const initial = 1;
  const updated = initial + 1;
  const initialProof : initial equals 1 from same(initial);
  const updatedProof : updated equals 2 from same(updated);
  both(initialProof, updatedProof)
}

set_option futureproof.parallel false in
theorem sequentialAuxiliary : (4 = 4) ∧ (5 = 5) := proof {
  solve leftProof : 4 = 4 from (by decide +kernel);
  solve rightProof : 5 = 5 from (by decide +kernel);
  return both(leftProof, rightProof);
}

set_option futureproof.maxWorkers 1 in
example : (6 = 6) ∧ (7 = 7) := proof {
  solve leftProof : 6 = 6 from (by rfl);
  solve rightProof : 7 = 7 from (by rfl);
  return both(leftProof, rightProof);
}

def pythonMethodCalls : Nat := proof {
  const entries : Array Nat from #[1, 2, 3];
  const total = entries.foldl((fun accumulated entry => accumulated + entry), 0);
  return total;
}

example : pythonMethodCalls = 6 := rfl

theorem parallelPatterns (n : Nat) : (n = n) ∧ (n = n) := proof {
  solve firstProof : n = n from (match n with
    | 0 => rfl
    | Nat.succ predecessor => (show Nat.succ predecessor = Nat.succ predecessor from rfl));
  solve secondProof : n = n from (match n with
    | 0 => rfl
    | Nat.succ predecessor => (show Nat.succ predecessor = Nat.succ predecessor from rfl));
  return FutureProof.both(firstProof, secondProof);
}

theorem polymorphicWorkers (α : Type u) (value : α) : (value = value) ∧ (value = value) := proof {
  solve firstProof : value = value from (by rfl);
  solve secondProof : value = value from (by rfl);
  return both(firstProof, secondProof);
}

theorem nestedWorkers : ((8 = 8) ∧ (9 = 9)) ∧ ((10 = 10) ∧ (11 = 11)) := proof {
  solve firstPair : (8 = 8) ∧ (9 = 9) from (proof {
    solve firstProof : 8 = 8 from (by decide +kernel);
    solve secondProof : 9 = 9 from (by decide +kernel);
    return both(firstProof, secondProof);
  });
  solve secondPair : (10 = 10) ∧ (11 = 11) from (proof {
    solve firstProof : 10 = 10 from (by decide +kernel);
    solve secondProof : 11 = 11 from (by decide +kernel);
    return both(firstProof, secondProof);
  });
  return both(firstPair, secondPair);
}
