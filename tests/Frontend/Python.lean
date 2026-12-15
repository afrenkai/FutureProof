import FutureProof
open FutureProof

universe u

example (element : Type u) : list[element] = List element := rfl
example : list[list[Nat]] = List (List Nat) := rfl
example : array[Nat] = Array Nat := rfl
example : tuple[nat, str] = (Nat × String) := rfl
example : ([] : list[nat]) = [] := rfl
example : len([1, 2, 3]) = 3 := rfl
example : len((#[] : array[nat])) = 0 := rfl
example : len("λ猫") = 2 := rfl
example : range(0) = [] := rfl
example : range(4) = [0, 1, 2, 3] := rfl
example : [value + 1 for value in ([] : list[nat])] = [] := rfl
example : [value * 2 for value in [1, 2, 3]] = [2, 4, 6] := rfl
example : [value for value in [1, 2, 3] if value > 1] = [2, 3] := rfl
example : [value for value in [1, 2, 3] if value == 2] = [2] := rfl
example : [value for value in [1, 2, 3] if value > 9] = [] := rfl
example : (true : bool) = true := rfl
example : [value + 1 for value in range(3)] = [1, 2, 3] := rfl
example : [len(row) for row in [[1], [2, 3]]] = [1, 2] := rfl

example : [if value > 0 then value else 0 for value in [0, 1]] = [0, 1] := rfl
example : [value for value in (if true then [1, 2] else [])] = [1, 2] := rfl
example : (let value := 9; ([value + 1 for value in [1, 2]], value)) = ([2, 3], 9) := rfl

#check_failure (proof { return (fun (values : list[nat]) => [value for value in values if 3]); })
#check_failure (proof { return ([value for value in [1, 2]], value); })

def pythonCollections : list[nat] := proof {
  const values : list[nat] from [1, 2, 3];
  const doubled = [value * 2 for value in values];
  const selected = [value for value in doubled if value > 2];
  assert len(selected) equals 2;
  return selected;
}

theorem pythonCollectionsResult : pythonCollections = [4, 6] := rfl

example : tuple[nat, str] := (len([1, 2]), "hello")

def selectedNumbers : list[nat] := proof {
  const values = [value * 2 for value in range(4)];
  const selected = [value for value in values if value > 2];
  assert len(selected) equals 2;
  return selected;
}

example : selectedNumbers = [4, 6] := rfl
