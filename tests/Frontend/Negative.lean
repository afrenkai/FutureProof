import FutureProof

/-- error: [dsl.incomplete_proof] return: The proof contains an unproved claim.
Expected: False
Hint: Replace every unfinished claim with a checked proof or a proof recipe. -/
#guard_msgs in
example : False := proof { return (by sorry); }

/-- error: [dsl.incomplete_proof] binding missing: The proof contains an unproved claim.
Expected: False
Hint: Replace every unfinished claim with a checked proof or a proof recipe. -/
#guard_msgs in
example : False := proof {
  solve missing : False from (by sorry);
  return missing;
}

/-- error: [dsl.duplicate_name] proof: A binding name is defined more than once.
Expected: nat
Hint: Give each binding a distinct name. -/
#guard_msgs in
example : Nat := proof {
  const value = 1;
  const value = 2;
  return value;
}

#check_failure (proof { const copied = later; const later = 1; return copied; } : Nat)
#check_failure (proof { return ?missing; } : Nat)
#check_failure (proof { assert False; return 1; } : Nat)

/-- error: [dsl.proposition_required] proof: This proof operation requires an explicit proposition.
Expected: prop
Hint: Annotate the proof with its goal; use const for data values. -/
#guard_msgs in
example : Nat := proof { assert Nat from 1; return 1; }

/-- error: [dsl.graph_syntax] proof graph: The graph command needs a proof block.
Hint: Write #proof_graph proof { ... return expression; } or #proof_graph_json proof { ... return expression; }. -/
#guard_msgs in
#proof_graph Nat

/-- error: [dsl.incomplete_proof] binding missing: The proof contains an unproved claim.
Expected: False
Available: firstProof: True
Hint: Replace every unfinished claim with a checked proof or a proof recipe. -/
#guard_msgs in
example : True := proof {
  solve firstProof : True from True.intro;
  solve missing : False from (by sorry);
  solve lastProof : True from True.intro;
  return firstProof;
}
