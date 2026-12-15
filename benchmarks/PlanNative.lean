import FutureProof

namespace NativeSearchExamples

def oddSum : Nat → Nat
  | 0 => 0
  | n + 1 => oddSum n + 2 * n + 1

theorem sumOfOdds : ∀ n : Nat, oddSum n = n * n := by
  intro n
  induction n with
  | zero => rfl
  | succ n inductionHypothesis =>
    simp only [oddSum, inductionHypothesis, Nat.add_mul, Nat.mul_add, Nat.mul_one, Nat.one_mul]
    omega

theorem tenThousandOdds : oddSum 10000 = 100000000 := sumOfOdds 10000

theorem appendLengths (xs ys : List Nat) : (xs ++ ys).length = xs.length + ys.length := by
  simp

theorem additionFormula : ∀ n : Nat, n + 0 = n := by simp

end NativeSearchExamples

theorem independentArithmetic (n : Nat) : (((((n + 1 = 1 + n ∧ n + 2 = 2 + n) ∧ (n + 3 = 3 + n ∧ n + 4 = 4 + n)) ∧ ((n + 5 = 5 + n ∧ n + 6 = 6 + n) ∧ (n + 7 = 7 + n ∧ n + 8 = 8 + n))) ∧ (((n + 9 = 9 + n ∧ n + 10 = 10 + n) ∧ (n + 11 = 11 + n ∧ n + 12 = 12 + n)) ∧ ((n + 13 = 13 + n ∧ n + 14 = 14 + n) ∧ (n + 15 = 15 + n ∧ n + 16 = 16 + n)))) ∧ ((((n + 17 = 17 + n ∧ n + 18 = 18 + n) ∧ (n + 19 = 19 + n ∧ n + 20 = 20 + n)) ∧ ((n + 21 = 21 + n ∧ n + 22 = 22 + n) ∧ (n + 23 = 23 + n ∧ n + 24 = 24 + n))) ∧ (((n + 25 = 25 + n ∧ n + 26 = 26 + n) ∧ (n + 27 = 27 + n ∧ n + 28 = 28 + n)) ∧ ((n + 29 = 29 + n ∧ n + 30 = 30 + n) ∧ (n + 31 = 31 + n ∧ n + 32 = 32 + n))))) := by
  repeat' constructor
  all_goals omega

theorem sharedArithmetic (n : Nat) : (n + 11 = 11 + n) ∧ (n + 11 = 11 + n) := by
  constructor <;> omega
