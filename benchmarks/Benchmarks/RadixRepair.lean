import FutureProof
import Benchmarks.RadixPass

open FutureProof RadixPass

theorem passPermutation(digit : (nat) -> bool, values : list[nat]) ->
    List.Perm(pass(digit, values), values) {
  return List.Perm.trans(List.perm_append_comm, List.filter_append_perm(digit, values));
}

theorem passLength(digit : (nat) -> bool, values : list[nat]) ->
    pass(digit, values).length equals values.length {
  return List.Perm.length_eq(passPermutation(digit, values));
}

theorem lowerStable(digit : (nat) -> bool, values : list[nat]) ->
    lower(digit, pass(digit, values)) equals lower(digit, values) {
  simplify [pass, lower, upper, List.filter_filter]
}

theorem upperStable(digit : (nat) -> bool, values : list[nat]) ->
    upper(digit, pass(digit, values)) equals upper(digit, values) {
  simplify [pass, lower, upper, List.filter_filter]
}

theorem passMap(digit : (nat) -> bool, transform : (nat) -> nat, values : list[nat]) ->
    pass(digit, values.map(transform)) equals
      pass((lambda value: digit(transform(value))), values).map(transform) {
  simplify [pass, lower, upper, List.filter_map, Function.comp_def]
}

theorem passChunks(digit : (nat) -> bool, left : list[nat], right : list[nat]) ->
    pass(digit, left ++ right) equals
      (lower(digit, left) ++ lower(digit, right)) ++ (upper(digit, left) ++ upper(digit, right)) {
  simplify [pass, lower, upper]
}

fill
theorem passIdempotent(digit : (nat) -> bool, values : list[nat]) ->
    pass(digit, pass(digit, values)) equals pass(digit, values) {
  low : lower(digit, pass(digit, values)) equals lower(digit, values);
  high : upper(digit, pass(digit, values)) equals upper(digit, values);
  return derive { simplify [pass, low, high] };
} with {
  low = lowerStable(digit, values);
  high = upperStable(digit, values);
}

fn inOrder(digit : (nat) -> bool) -> (nat, nat) -> prop {
  return lambda left, right: (digit(left) equals false) or (digit(right) equals true);
}

theorem passOrdered(digit : (nat) -> bool, values : list[nat]) ->
    List.Pairwise(inOrder(digit), pass(digit, values)) {
  low : ∀ value ∈ lower(digit, values), digit(value) equals false = derive { simplify [lower] };
  high : ∀ value ∈ upper(digit, values), digit(value) equals true = derive { simplify [upper] };
  lows : List.Pairwise(inOrder(digit), lower(digit, values)) =
    List.pairwise_of_forall_mem_list(lambda left, member, right, other: either_left(low(left, member)));
  highs : List.Pairwise(inOrder(digit), upper(digit, values)) =
    List.pairwise_of_forall_mem_list(lambda left, other, right, member: either_right(high(right, member)));
  across : ∀ left ∈ lower(digit, values), ∀ right ∈ upper(digit, values), inOrder(digit)(left, right) =
    lambda left, member, right, other: either_left(low(left, member));
  return List.pairwise_append.mpr(both(lows, both(highs, across)));
}

theorem packingIndependent(ready : array[bool], workers : nat) ->
    packReady(ready, workers) equals packReady(ready, 1) {
  simplify [packReady, prefixOffsets_eq]
}

theorem radixScanIndependent(keys : array[nat], cutoff : nat, workers : nat, scanWorkers : nat) ->
    radixOrder(keys, cutoff, workers, scanWorkers) equals radixOrder(keys, cutoff, workers, 1) {
  simplify [radixOrder, scatterDigit, prefixOffsets_eq]
}

check passPermutation
check passLength
check lowerStable
check upperStable
check passMap
check passChunks
check passIdempotent
check passOrdered
check packingIndependent
check radixScanIndependent
