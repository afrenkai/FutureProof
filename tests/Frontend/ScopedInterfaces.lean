import FutureProof

open Lean Elab Term Meta FutureProof

namespace ScopedInterfaceTests

type Formatter(item : Type) = fn(item) returns(str);
type Items(item : Type) = list[item];

interface Format(item : Type) { render : Formatter(item); }

fn renderWith(formatter : Format(nat), value : nat) returns(str) {
  return using(formatter) Format.render(value);
}

fn preferLast(first : Format(nat), second : Format(nat), value : nat) returns(str) {
  return using(first, second) Format.render(value);
}

fn formattedItems(formatter : Format(nat), values : Items(nat)) returns(Items(str)) {
  return using(formatter) values.map(Format.render);
}

#guard renderWith(Format(nat)(render = lambda value: "value:" ++ toString(value)), 3) == "value:3"
#guard preferLast(Format(nat)(render = lambda value: "first"),
  Format(nat)(render = lambda value: "second"), 3) == "second"
#guard formattedItems(Format(nat)(render = lambda value: toString(value + 1)), [1, 2]) == ["2", "3"]

#check_failure Format.render(3)
#check_failure using(3) 1

struct Dial { base : nat; }

fn Dial.offset(dial : Dial, amount : nat) returns(nat) { return dial.base + amount; }

fn Dial.scale(factor : nat, dial : Dial) returns(nat) { return factor * dial.base; }

#guard Dial(base = 3).scale(4) == 12

fn Dial.offsetter(dial : Dial, shift : nat) returns(fn(nat) returns(nat)) {
  return lambda (value : nat): dial.base + shift + value;
}

run_cmd Command.liftTermElabM do
  let samples : Array (Term × String) := #[
    (← `(lambda (formatter : Format(nat)): using(formatter) Format.render(2)), "using"),
    (← `(lambda (first : Format(nat), second : Format(nat)): using(first, second) Format.render(2)), "using"),
    (← `(lambda (selectedInterface : Format(nat)): using(selectedInterface) Format.render(2)), "using"),
    (← `(lambda (dial : Dial): dial.offset(2)), ".offset("),
    (← `(lambda (dial : Dial): dial.scale(4)), ".scale("),
    (← `(lambda (formatter : Format(nat), values : list[nat]): using(formatter) values.map(Format.render)), "using"),
    (← `(lambda (dial : Dial): dial.offsetter(2)(3)), ".offsetter(")
  ]
  for (source, expectedName) in samples do
    let value ← withoutErrToSorry <| ensureComplete source (← elabTermEnsuringType source none)
    let rendered ← withOptions (fun options => (options.setBool `futureproof.pretty true).setBool `pp.proofs true) do
      return (← PrettyPrinter.ppExpr value).pretty
    unless (rendered.splitOn expectedName).length > 1 && (rendered.splitOn "letI").length == 1 do
      throwError "a scoped interface exposed backend notation: {rendered}"
    let .ok printed := Parser.runParserCategory (← getEnv) `term rendered
      | throwError "a scoped interface printed invalid FutureProof: {rendered}"
    let restored ← withoutErrToSorry <| ensureComplete printed
      (← elabTermEnsuringType printed (some (← inferType value)))
    unless ← isDefEq value restored do
      throwError "displaying a scoped call changed its meaning: {rendered}"

#check_proof_axioms renderWith
#check_proof_axioms preferLast
#check_proof_axioms formattedItems

end ScopedInterfaceTests
