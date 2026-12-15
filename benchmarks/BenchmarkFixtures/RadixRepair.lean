import FutureProof
import BenchmarkFixtures.RadixPass

open FutureProof RadixPass

proof_theorem passPermutation(digit : fn(nat) returns(bool), values : list[nat]) :
    List.Perm(pass(digit, values), values) := proof {
  List.Perm.trans(List.perm_append_comm, List.filter_append_perm(digit, values))
}

proof_theorem passLength(digit : fn(nat) returns(bool), values : list[nat]) :
    pass(digit, values).length equals values.length := proof {
  List.Perm.length_eq(passPermutation(digit, values))
}

proof_theorem lowerStable(digit : fn(nat) returns(bool), values : list[nat]) :
    lower(digit, pass(digit, values)) equals lower(digit, values) :=
  derive { simplify [pass, lower, upper, List.filter_filter] }

proof_theorem upperStable(digit : fn(nat) returns(bool), values : list[nat]) :
    upper(digit, pass(digit, values)) equals upper(digit, values) :=
  derive { simplify [pass, lower, upper, List.filter_filter] }

proof_theorem passMap(digit : fn(nat) returns(bool), transform : fn(nat) returns(nat), values : list[nat]) :
    pass(digit, values.map(transform)) equals
      pass((lambda value: digit(transform(value))), values).map(transform) :=
  derive { simplify [pass, lower, upper, List.filter_map, Function.comp_def] }

proof_theorem passChunks(digit : fn(nat) returns(bool), left : list[nat], right : list[nat]) :
    pass(digit, left ++ right) equals
      (lower(digit, left) ++ lower(digit, right)) ++ (upper(digit, left) ++ upper(digit, right)) :=
  derive { simplify [pass, lower, upper] }

proof_fill
proof_theorem passIdempotent(digit : fn(nat) returns(bool), values : list[nat]) :
    pass(digit, pass(digit, values)) equals pass(digit, values) := proof {
  low : lower(digit, pass(digit, values)) equals lower(digit, values);
  high : upper(digit, pass(digit, values)) equals upper(digit, values);
  derive { simplify [pass, low, high] }
} with {
  low from lowerStable(digit, values);
  high from upperStable(digit, values);
}

fn inOrder(digit : fn(nat) returns(bool)) returns(fn(nat, nat) returns(prop)) {
  return lambda left, right: (digit(left) equals false) or (digit(right) equals true);
}

proof_theorem passOrdered(digit : fn(nat) returns(bool), values : list[nat]) :
    List.Pairwise(inOrder(digit), pass(digit, values)) := proof {
  low : ∀ value ∈ lower(digit, values), digit(value) equals false := derive { simplify [lower] };
  high : ∀ value ∈ upper(digit, values), digit(value) equals true := derive { simplify [upper] };

  lows : List.Pairwise(inOrder(digit), lower(digit, values)) :=
    List.pairwise_of_forall_mem_list(lambda left, member, right, other: either_left(low(left, member)));
  highs : List.Pairwise(inOrder(digit), upper(digit, values)) :=
    List.pairwise_of_forall_mem_list(lambda left, other, right, member: either_right(high(right, member)));
  across : ∀ left ∈ lower(digit, values), ∀ right ∈ upper(digit, values), inOrder(digit)(left, right) :=
    lambda left, member, right, other: either_left(low(left, member));
  List.pairwise_append.mpr(both(lows, both(highs, across)))
}
