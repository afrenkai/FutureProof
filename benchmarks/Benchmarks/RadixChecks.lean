import FutureProof
import Benchmarks.RadixPass

open FutureProof RadixPass

namespace Benchmarks

theorem passProperties(digit : (nat) -> bool, values : list[nat]) ->
    (lower(digit, pass(digit, values)) equals lower(digit, values))
    and (upper(digit, pass(digit, values)) equals upper(digit, values))
    and (forall (transform : (nat) -> nat),
          pass(digit, values.map(transform)) equals
            pass((lambda value: digit(transform(value))), values).map(transform))
    and (forall (left : list[nat], right : list[nat]),
          pass(digit, left ++ right) equals
            (lower(digit, left) ++ lower(digit, right)) ++ (upper(digit, left) ++ upper(digit, right))) {
  all {
    any { reflexive; simplify [pass, lower, upper, List.filter_filter]; };
    any { reflexive; simplify [pass, lower, upper, List.filter_filter]; };
    any { reflexive; simplify [pass, lower, upper, List.filter_map, Function.comp_def]; };
    any { reflexive; simplify [pass, lower, upper, List.filter_append]; };
  }
}

theorem passLengthCheck(digit : (nat) -> bool, values : list[nat]) ->
    pass(digit, values).length equals values.length {
  any {
    reflexive;
    using (List.Perm.length_eq(List.Perm.trans(List.perm_append_comm, List.filter_append_perm(digit, values))));
  }
}

fill
theorem passHoles(digit : (nat) -> bool, values : list[nat]) ->
    (lower(digit, pass(digit, values)) equals lower(digit, values))
    and (upper(digit, pass(digit, values)) equals upper(digit, values)) {
  low : lower(digit, pass(digit, values)) equals lower(digit, values) = hole;
  high : upper(digit, pass(digit, values)) equals upper(digit, values) = hole;
  return both(low, high);
} with {
  low = derive { simplify [pass, lower, upper, List.filter_filter] };
  high = derive { simplify [pass, lower, upper, List.filter_filter] };
}

check passProperties
check passLengthCheck
check passHoles

reject (derive { reflexive } :
  forall (digit : (nat) -> bool, values : list[nat]), pass(digit, values).length equals values.length)
reject (derive { reflexive } :
  forall (digit : (nat) -> bool, values : list[nat]), lower(digit, pass(digit, values)) equals lower(digit, values))
reject (derive { reflexive } :
  forall (digit : (nat) -> bool, values : list[nat]), upper(digit, pass(digit, values)) equals upper(digit, values))
reject (hole : True)

end Benchmarks
