import Examples.TraverseA

open Lean Elab Term Meta FutureProof ApplicativeTraversal

namespace ApplicativeTraversalTests

def nativeTraverse {effect : Type → Type} [Applicative effect] {input output : Type}
    (check : input → effect output) : List input → effect (List output)
  | [] => pure []
  | value :: rest => List.cons <$> check value <*> nativeTraverse check rest

proof_theorem agreesWithLean(implicit effect : fn(Type) returns(Type),
    implicit input : Type, implicit output : Type, requires effects : Applicative(effect),
    check : fn(input) returns(effect(output)))
    returns(forall values : list[input], traverseA(check, values) equals nativeTraverse(check, values)) {
  return derive { induction { simplify [traverseA, nativeTraverse, lift2, id] } };
}
#check_proof_axioms agreesWithLean

example : traverseA(lambda (value : nat): some(value + 1), []) equals some([]) := rfl
example : traverseA(lambda (value : nat): some(toString(value)), [1, 2]) equals some(["1", "2"]) := rfl
example : traverseA(lambda (value : nat): if value == 2 then none else some(value), [1, 2, 3]) equals none := rfl
example : traverseA(lambda (value : nat): (success(value + 1) : result[nat, str]), [1, 2]) equals success([2, 3]) := rfl
example : traverseA(lambda (value : nat): (failure(toString(value)) : result[nat, str]), [1, 2]) equals failure("1") := rfl

struct Trace(element : Type) { events : list[nat]; value : element; }

instance : Applicative Trace where
  pure value := Trace(events = [], value = value)
  seq transform pending :=
    let next := pending ()
    Trace(events = transform.events ++ next.events, value = transform.value next.value)

fn traced(value : nat) returns(Trace(nat)) {
  return Trace(events = [value], value = value + 10);
}
example : traverseA(traced, [1, 2, 3]) equals Trace(events = [1, 2, 3], value = [11, 12, 13]) := rfl

abbrev LoggedOption := OptionT (StateM (list[nat]))
def recordAndFail (value : nat) : LoggedOption nat :=
  fun events => (if value == 2 then none else some (value + 10), events ++ [value])
example : (traverseA(recordAndFail, [1, 2, 3])).run.run([]) equals (none, [1, 2]) := rfl
example : (traverseA(recordAndFail, [1, 3])).run.run([]) equals (some([11, 13]), [1, 3]) := rfl

/-- info: (none, [1, 2]) -/
#guard_msgs in
#eval (traverseA(recordAndFail, [1, 2, 3])).run.run([])

run_cmd Command.liftTermElabM do
  let declaration ← getConstInfo ``ApplicativeTraversal.traverseA
  for displayed in #[← diagnosticExpression declaration.type, (← PrettyPrinter.ppExpr declaration.type).pretty] do
    unless diagnosticContains displayed "Applicative" && !diagnosticContains displayed "Monad" &&
        !diagnosticContains displayed "→" do
      throwError "Traversal lost its readable applicative type: {displayed}"
    let .ok parsed := Parser.runParserCategory (← getEnv) `term displayed
      | throwError "The displayed traversal type does not parse: {displayed}"
    let restored ← ensureComplete parsed (← elabType parsed)
    unless ← isDefEq declaration.type restored do
      throwError "The displayed traversal type changed its meaning: {displayed}"

end ApplicativeTraversalTests
