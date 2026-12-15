import FutureProof
open FutureProof

universe u

example (element : Type u) : list[element] = List element := rfl
example : list[list[nat]] = List (List Nat) := rfl
example : tuple(nat, str) = (Nat × String) := rfl
example : tuple(nat, str, bool) = (Nat × String × Bool) := rfl
example : tuple(nat, str,) = (Nat × String) := rfl
example : tuple() = Unit := rfl
example : vec<nat, 3> = Vector Nat 3 := rfl
example (length : Nat) : vec<nat, length> = Vector Nat length := rfl
example : vec<vec<nat, 2>, 2> = Vector (Vector Nat 2) 2 := rfl

example : ([1, 2, 3] : list[nat]) = [1, 2, 3] := rfl
example : ([1] : list[nat]) = [1] := rfl
example : ([] : list[nat]) = [] := rfl
example : ((1, "x") : tuple(nat, str)) = (1, "x") := rfl
example : ((1, "x", true) : tuple(nat, str, bool)) = (1, "x", true) := rfl
example : (() : tuple()) = () := rfl
example : ([nat] : list[Type]) = [Nat] := rfl
example : ([nat, str] : list[Type]) = [Nat, String] := rfl
example : ((nat, str) : tuple(Type, Type)) = (Nat, String) := rfl
example : ((nat, 1) : tuple(Type, nat)) = (Nat, 1) := rfl
example : vec<1, 2, 3> = #v[1, 2, 3] := rfl
example : (vec<> : vec<nat, 0>) = #v[] := rfl
example : vec<1, 2,> = #v[1, 2] := rfl
example : vec<vec<1, 2>, vec<3, 4>> = #v[#v[1, 2], #v[3, 4]] := rfl
example : len(vec<1, 2, 3>) = 3 := rfl
example : vec<(if 2 > 1 then 3 else 4), 5> = #v[3, 5] := rfl

#check_failure (proof { return (vec<1, 2> : vec<nat, 3>); })
#check_failure (proof { return (vec<> : vec<nat, 1>); })
#check_failure (proof { return ([1, "x"] : list[nat]); })
#check_failure (proof { return ((1, "x") : tuple(nat, nat)); })
#check_failure (proof { return (list[nat] : List Type); })
example : (tuple(nat, str) : tuple(Type, Type)) = (Nat, String) := rfl
#check_failure (proof { return list[1]; })
#check_failure (proof { return list[1, 2, 3]; })
#check_failure (proof { return list[]; })
example : tuple(1, "x") = (1, "x") := rfl
example : tuple(1, "x", true) = (1, "x", true) := rfl
example : tuple(nat, 1) = (Nat, 1) := rfl
example : (tuple() : tuple()) = () := rfl
example : tuple(tuple(1, 2), 3) = ((1, 2), 3) := rfl
#check_failure (proof { return (list[nat, str] : Type); })
#check_failure (proof { return (vec<nat> : Type); })
#check_failure (proof { return tuple(nat); })

def collectionNotation : tuple(list[nat], vec<nat, 2>) := proof {
  const values : list[nat] from [1, 2, 3];
  const length = 2;
  const coordinates : vec<nat, length> from vec<4, 5>;
  solve firstEntry : coordinates[0] equals 4 from (by rfl);
  solve secondEntry : coordinates[1] equals 5 from (by rfl);
  assert len(coordinates) equals length;
  return (values, coordinates);
}

theorem collectionNotationResult : collectionNotation = ([1, 2, 3], #v[4, 5]) := rfl

def collectionTypeValues : tuple(list[Type], tuple(Type, Type)) := proof {
  const values = [nat, str];
  const pair = (nat, str);
  return (values, pair);
}

example : collectionTypeValues = ([Nat, String], (Nat, String)) := rfl

fn tupleTotal(value : tuple(nat, nat)) returns(nat) {
  return match (value) { case tuple(left, right) { return left + right; } };
}

example : tupleTotal(tuple(2, 3)) = 5 := rfl

fn emptyTupleValue(value : tuple()) returns(nat) {
  return match (value) { case tuple() { return 0; } };
}

example : emptyTupleValue(tuple()) = 0 := rfl
