import FutureProof
open FutureProof

example : (lambda x: x + 1)(4) = 5 := rfl
example : (lambda x, y: x + y)(2, 3) = 5 := rfl
example : (lambda x: lambda y: x + y)(2)(3) = 5 := rfl
example : (lambda f: f(4))(lambda x: x * 2) = 8 := rfl
example : (let offset := 10; (lambda x: x + offset)(3)) = 13 := rfl
example : (let x := 10; ((lambda x: x + 1)(2), x)) = (3, 10) := rfl

example (values : list[nat]) : values.map(lambda x: x + 1) = List.map (fun x => x + 1) values := rfl
example : [1, 2, 3].map(lambda x: x * 2) = [2, 4, 6] := rfl
example : [1, 2].map(lambda x: (x, x + 1)) = [(1, 2), (2, 3)] := rfl
example : ([] : list[nat]).map(lambda x: x * 2) = [] := rfl
example : [1, 2, 3].filter(lambda x: x > 1) = [2, 3] := rfl
example : [1, 2, 3].filter(lambda x: x == 2) = [2] := rfl
example : ([] : list[nat]).filter(lambda x: x > 0) = [] := rfl
example : [1, 2, 3].filter(lambda x: x > 1).map(lambda x: x * 2) = [4, 6] := rfl
example : [1, 2, 3].map(lambda x: x * 2).filter(lambda x: x > 2) = [4, 6] := rfl
example : [[1, 2], [3]].map(lambda row: row.map(lambda x: x + 1)) = [[2, 3], [4]] := rfl
example : [1, 2, 3].foldl(lambda total, x: total + x, 0) = 6 := rfl
example : [value + 1 for value in [1, 2]].map(lambda x: x * 2) = [4, 6] := rfl
example : [(lambda x: x + 1)(value) for value in [1, 2]] = [2, 3] := rfl
example : List.map(lambda x: x + 1, [1, 2]) = [2, 3] := rfl
example : #[1, 2, 3].filter(lambda x: x > 1).map(lambda x: x + 1) = #[3, 4] := by decide +kernel
example : vec<1, 2, 3>.map(lambda x: x + 1) = vec<2, 3, 4> := by decide +kernel
example : (some 3).map(lambda x: x + 1) = some 4 := rfl
example : (none : Option nat).map(lambda x: x + 1) = none := rfl
example : (some 3).bind(lambda x: some (x + 1)) = some 4 := rfl

#check_failure (proof { return (([1, 2] : list[nat]).filter(lambda x: x)); })
#check_failure (proof { return ((lambda x: x + 1)("text")); })
#check_failure (proof { return ([1, 2].map(lambda x: x), x); })

proof_theorem mappedLength(values : list[nat]) returns
    (len(values.map(lambda x: x + 1)) equals len(values)) {
  simplify [len, Length.length]
}

example : optional[nat] = Option Nat := rfl
example : optional[list[nat]] = Option (List Nat) := rfl
example : list[optional[nat]] = List (Option Nat) := rfl
example : optional[optional[nat]] = Option (Option Nat) := rfl
example : (some(3) : optional[nat]).map(lambda x: x + 1) = some(4) := rfl
example : (none : optional[nat]).map(lambda x: x + 1) = none := rfl
example : (some(3) : optional[nat]).bind(lambda x: some(x + 1)) = some(4) := rfl
example : (none : optional[nat]).bind(lambda x: some(x + 1)) = none := rfl
example : (some(3) : optional[nat]).bind(lambda x: if x == 3 then none else some(x)) = none := rfl
example : optional[nat] := proof {
  const result : optional[nat] from some(3);
  return result.bind(lambda x: some(x + 1));
}

universe u

namespace FunctionalRecordTests

struct OptionalBox (element : Type u) where
  value : optional[element]
  deriving Repr

struct NamedBox (element : Type u) extends OptionalBox element where
  label : str
  deriving Repr

example : (OptionalBox.mk(some(3)) : OptionalBox(nat)).value = some(3) := rfl
example : (NamedBox.mk(OptionalBox.mk(none), "empty") : NamedBox(nat)).value = none := rfl

end FunctionalRecordTests
