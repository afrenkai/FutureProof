import Lean

namespace RadixPass

def lower (digit : Nat → Bool) (values : List Nat) : List Nat :=
  values.filter (fun value => !(digit value))

def upper (digit : Nat → Bool) (values : List Nat) : List Nat :=
  values.filter digit

def pass (digit : Nat → Bool) (values : List Nat) : List Nat :=
  lower digit values ++ upper digit values

end RadixPass
