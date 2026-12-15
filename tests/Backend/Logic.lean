import FutureProof

open Lean Elab Term FutureProof

namespace LogicTests

proof_theorem swap(first : prop, second : prop, related : first iff second)
    returns(second iff first) {
  return match (related) {
    case equivalence(toSecond, toFirst) { return equivalence(toFirst, toSecond); }
  };
}

proof_theorem useForward(first : prop, second : prop, related : first iff second, evidence : first)
    returns(second) {
  return related.forward(evidence);
}

proof_theorem useBackward(first : prop, second : prop, related : first iff second, evidence : second)
    returns(first) {
  const action : fn(second) returns(first) from related.backward;
  return action(evidence);
}

fn impossibleVector(size : nat, first : prop, related : first iff False, evidence : first)
    returns(vec<nat, size>) {
  return match (related.forward(evidence)) {};
}

enum Choice { case first; case second; }

fn chooseNumber(choice : Choice) returns(nat) {
  return match (choice) {
    case Choice.first { return 1; }
    case Choice.second { return 2; }
  };
}

#guard chooseNumber(Choice.first) equals 1
#guard chooseNumber(Choice.second) equals 2

proof_fill
proof_theorem repairedEquivalence(first : prop, second : prop,
    toSecond : fn(first) returns(second), toFirst : fn(second) returns(first))
    returns(first iff second) {
  solve forward : fn(first) returns(second) from hole;
  solve backward : fn(second) returns(first) from hole;
  return equivalence(forward, backward);
} with {
  forward from toSecond;
  backward from toFirst;
}

run_cmd do
  let declaration ← `(command|
    proof_theorem independentEquivalence(first : prop, second : prop,
        toSecond : fn(first) returns(second), toFirst : fn(second) returns(first))
        returns(first iff second) {
      solve forward : fn(first) returns(second) from hole;
      solve backward : fn(second) returns(first) from toFirst;
      return equivalence(forward, backward);
    })
  let source ← liftMacroM (FutureProof.Planning.parseSource declaration)
  let draft ← FutureProof.Planning.inspectSource source
  unless !draft.complete && draft.nodes.size == 3 &&
      draft.nodes.map (fun node => node.parents) == #[#[], #[], #[0, 1]] &&
      draft.nodes[0]!.status == .open && draft.nodes[1]!.status == .checked &&
      draft.nodes[2]!.status == .waiting do
    throwError "equivalence directions are not independently repairable: {(toJson draft).compress}"

run_cmd Command.liftTermElabM do
  let samples : Array (Term × String) := #[
    (← `(lambda (first : prop, second : prop,
        forward : fn(first) returns(second), backward : fn(second) returns(first)):
      Iff.intro(forward, backward)), "equivalence"),
    (← `(lambda (equivalence : nat, first : prop, second : prop,
        forward : fn(first) returns(second), backward : fn(second) returns(first)):
      Iff.intro(forward, backward)), "equivalence"),
    (← `(Iff.intro(lambda (evidence : True): evidence,
      lambda (evidence : True): evidence)), "equivalence"),
    (← `(lambda (first : prop, second : prop, related : first iff second):
      Iff.mp related), "forward"),
    (← `(lambda (first : prop, second : prop, related : first iff second, evidence : second):
      Iff.mpr related evidence), "backward"),
    (← `(lambda (first : prop, second : prop, related : first iff second, evidence : first):
      related.forward(evidence)), "forward"),
    (← `(lambda (first : prop, second : prop, related : first iff second):
      related.backward), "backward"),
    (← `(equivalence(lambda (evidence : True): evidence,
      lambda (evidence : True): evidence)), "equivalence"),
    (← `(lambda (related : True iff (forall (number : nat), number equals number)):
      Iff.mp related truth 3), "forward")
  ]
  for (source, expectedName) in samples do
    let value ← withoutErrToSorry <| ensureComplete source (← Term.elabTermEnsuringType source none)
    let rendered ← withOptions (fun options => (options.setBool `futureproof.pretty true).setBool `pp.proofs true) do
      return (← PrettyPrinter.ppExpr value).pretty
    unless diagnosticContains rendered expectedName && !diagnosticContains rendered "Iff.intro" &&
        !diagnosticContains rendered "Iff.mp" && !diagnosticContains rendered "Iff.mpr" &&
        !diagnosticContains rendered "Iff.forward" && !diagnosticContains rendered "Iff.backward" do
      throwError "a logical operation exposed the backend: {rendered}"
    let .ok printed := Parser.runParserCategory (← getEnv) `term rendered
      | throwError "a logical operation printed invalid FutureProof: {rendered}"
    discard <| withoutErrToSorry <| ensureComplete printed
      (← Term.elabTermEnsuringType printed (some (← Lean.Meta.inferType value)))

run_cmd Command.liftTermElabM do
  let invalid : Array Term := #[
    ← `(lambda (first : prop, second : prop, choice : first or second):
      (match (choice) {
        case either_left(firstEvidence) { return 1; }
        case either_right(secondEvidence) { return 2; }
      } : nat)),
    ← `(lambda (evidence : exists (value : nat), value equals value):
      (match (evidence) {
        case witness(value, relation) { return value; }
      } : nat))
  ]
  for source in invalid do
    let previous ← Core.getMessageLog
    let caught ← try
      discard <| withoutErrToSorry <| ensureComplete source (← Term.elabTermEnsuringType source none)
      pure (none : Option Exception)
    catch error => pure (some error)
    let emitted ← Core.getMessageLog
    Core.setMessageLog previous
    let logged := (emitted.toArray.extract previous.toArray.size emitted.toArray.size).find?
      (fun message => message.severity == .error)
    let some diagnostic := (logged.map (·.data)).or (caught.map (·.toMessageData))
      | throwError "logical evidence was allowed to choose a data result"
    let message ← diagnostic.toString
    unless diagnostic.hasTag (· == `FutureProof.diagnostic) &&
        diagnosticContains message "dsl.proof_data_elimination" &&
        diagnosticContains message "data enum" && !diagnosticContains message "recursor" &&
        !diagnosticContains message "casesOn" do
      throwError "a proof/data restriction exposed the backend: {message}"

#check_proof_axioms swap
#check_proof_axioms useForward
#check_proof_axioms useBackward
#check_proof_axioms impossibleVector
#check_proof_axioms repairedEquivalence
#check_proof_axioms FutureProof.equivalence
#check_proof_axioms Iff.forward
#check_proof_axioms Iff.backward

end LogicTests
