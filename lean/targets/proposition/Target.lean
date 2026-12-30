import Mathlib

open scoped BigOperators

def wishpool_target_prop : Prop :=
  ∀ n r : ℕ, 1 ≤ n →
    0 ≤ 1 / (Nat.factorial r : ℝ) - (Nat.choose (n - 1) r : ℝ) / (n : ℝ) ^ r ∧
    1 / (Nat.factorial r : ℝ) - (Nat.choose (n - 1) r : ℝ) / (n : ℝ) ^ r ≤
      (r : ℝ) * ((r : ℝ) + 1) / (2 * (n : ℝ) * (Nat.factorial r : ℝ))
