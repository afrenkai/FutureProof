import FutureProof

open FutureProof

namespace ApplicativeTraversal

fn traverseA(implicit effect : fn(Type) returns(Type),
    implicit input : Type, implicit output : Type, requires effects : Applicative(effect),
    check : fn(input) returns(effect(output)), values : list[input]) : effect(list[output]) :=
  match values with
  | [] => pure([])
  | value :: rest =>
    lift2(lambda checked, remaining: [checked, *remaining],
      check(value), lambda: traverseA(check, rest))

#check_proof_axioms traverseA

end ApplicativeTraversal
