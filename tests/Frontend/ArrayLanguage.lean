import Repair.DeclarationPlanning

open Lean Elab Term Meta FutureProof FutureProof.Planning

namespace ArrayLanguageTests

universe inputLevel outputLevel

example (element : Type inputLevel) : array[element] = Array element := rfl
example : array[array[nat]] = Array (Array Nat) := rfl
example : array[nat,] = Array Nat := rfl
example (first second : element) : array(first, second) = #[first, second] := rfl
example : (array() : array[nat]) = #[] := rfl
example : array(1) = #[1] := rfl
example : array(1, 2,) = #[1, 2] := rfl
example : array(array(1, 2), array(3, 4)) = #[#[1, 2], #[3, 4]] := rfl
example : (array(nat, str) : array[Type]) = #[Nat, String] := rfl

fn withArray(values : array[nat] = array(1, 2)) returns(nat) { return len(values); }

fn callbackArray(seed : nat) returns(array[fn(value : nat = 7) returns(nat)]) {
  return array(lambda (value : nat = 7): seed + value);
}

example : withArray() = 2 := rfl
example : callbackArray(3)[0]() = 10 := rfl

set_option futureproof.collectionMinChunkSize 1 in
def verifyRuntime : IO Unit := do
  let mapped := array(1, 2, 3, 4).map(lambda value: value + 1)
  let selected := mapped.filter(lambda value: value > 3)
  let expanded := selected.bind(lambda value: array(value, value + 1))
  unless mapped == array(2, 3, 4, 5) && selected == array(4, 5) &&
      expanded == array(4, 5, 5, 6) do
    throw (IO.userError "canonical array operations changed their results")

#eval verifyRuntime

fn pairOrLength(values : array[nat]) returns(nat) {
  return match (values) {
    case array(first, second) { return first + second; }
    case rest { return len(rest); }
  };
}
example : pairOrLength(array(2, 3)) = 5 := rfl
example : pairOrLength(array()) = 0 := rfl
example : pairOrLength(array(1, 2, 3)) = 3 := rfl

struct Point { x : nat; y : nat; }
fn nestedPattern(values : array[Point]) returns(nat) {
  return match (values) {
    case array(Point(x = horizontal, y = vertical)) { return horizontal + vertical; }
    case rest { return len(rest); }
  };
}
example : nestedPattern(array(Point(x = 2, y = 3))) = 5 := rfl

fn storedCallback() returns(nat) {
  const functions : array[fn(value : nat = 7) returns(nat)] from
    array(lambda (value : nat = 7): value + 1);
  return functions[0]();
}
example : storedCallback() = 8 := rfl

fn mapped() returns(array[nat]) {
  return array(1, 2, 3).map(lambda value: value + 1);
}
proof_theorem mappedResult() returns(mapped() equals array(2, 3, 4)) { compute }

example (callback : input → output) (first second : input) :
    array(first, second).map(callback) = Array.map callback #[first, second] := rfl

proof_fill
fn repairedArray(seed : nat) returns(array[nat]) {
  return array(seed, hole, seed + 2);
} with { at [0, 0, 0] from seed + 1; }

example : repairedArray(3) = array(3, 4, 5) := rfl
#check_proof_axioms repairedArray
#check_proof_axioms mappedResult

def checkRendered (source : Term) (required : String) : TermElabM Unit := do
  let value ← FutureProof.ensureComplete source (← elabTerm source none)
  let rendered ← FutureProof.diagnosticExpression value
  unless FutureProof.diagnosticContains rendered required do
    throwError "collection value is not readable: {rendered}"
  if rendered.contains '✝' || FutureProof.diagnosticContains rendered "#[" ||
      FutureProof.diagnosticContains rendered "List.toArray" ||
      FutureProof.diagnosticContains rendered "Vector.mk" then
    throwError "a backend collection representation leaked: {rendered}"
  let .ok parsed := Parser.runParserCategory (← getEnv) `term rendered
    | throwError "printed collection syntax cannot be parsed: {rendered}"
  let type ← inferType value
  let rebuilt ← FutureProof.ensureComplete parsed (← elabTermEnsuringType parsed (some type))
  unless ← isDefEq value rebuilt do throwError "printing changed a collection value"

run_cmd Command.liftTermElabM do
  checkRendered (← `((array(1, 2) : array[nat]))) "array(1, 2)"
  checkRendered (← `((array() : array[nat]))) "array()"
  checkRendered (← `((vec<1, 2> : vec<nat, 2>))) "vec<1, 2>"
  checkRendered (← `((array([1, 2], [3]) : array[list[nat]]))) "array([1, 2], [3])"
  checkRendered (← `((array(nat, str) : array[Type]))) "array(nat, str)"
  checkRendered (← `(lambda (values : list[nat]): values.toArray())) "toArray"
  checkRendered
    (← `((array(lambda (value : nat = 7): value + 1) : array[fn(value : nat = 7) returns(nat)])))
    "array(lambda"

run_cmd do
  let draft ← DeclarationPlanningTests.inspectText
    "fn elementDraft(seed : nat) returns(array[nat]) { return array(seed, hole, seed + 2); }"
  let openNodes := draft.nodes.filter (fun node => node.status == .open)
  unless openNodes.size == 1 && openNodes[0]!.goal == "nat" &&
      openNodes[0]!.path == #[0, 0, 0] &&
      openNodes[0]!.context.any (fun fact => fact.name == "seed" && fact.type == "nat") do
    throwError "an array element hole lost its type, source path, or context"
  let literal ← DeclarationPlanningTests.inspectText
    "proof_theorem arrayClaim() returns(array(1, 2) equals array(1, 2)) { return hole; }"
  unless FutureProof.diagnosticContains literal.goal "array(1, 2)" &&
      !FutureProof.diagnosticContains literal.goal "List.toArray" do
    throwError "array proof goals exposed the backend representation"
  for entry in #[
    ("fn noElementType() returns(array[]) { return array(); }", `noElementType, "dsl.type_syntax"),
    ("fn twoElementTypes() returns(array[nat, bool]) { return array(); }", `twoElementTypes, "dsl.type_syntax"),
    ("fn valueAsType() returns(array(1, 2)) { return array(); }", `valueAsType, "dsl.type_syntax"),
    ("fn badElementType() returns(array[1]) { return array(); }", `badElementType, "dsl.type_mismatch"),
    ("fn mixedElements() returns(array[nat]) { return array(1, \"bad\"); }", `mixedElements, "dsl.type_mismatch")
  ] do
    DeclarationPlanningTests.rejectsText entry.1 entry.2.1 entry.2.2

end ArrayLanguageTests

