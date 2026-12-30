import Mathlib
import Target

theorem Lev.desc_bounds (n : ℕ) (hn : 1 ≤ n) (r : ℕ) :
    ((n - 1).descFactorial r : ℝ) ≤ (n : ℝ) ^ r ∧
    (2 * (n : ℝ) - (r : ℝ) * ((r : ℝ) + 1)) * (n : ℝ) ^ r ≤
      2 * (n : ℝ) * ((n - 1).descFactorial r : ℝ) := by
  have hn' : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  induction r with
  | zero => simp
  | succ r ih =>
    obtain ⟨h1, h2⟩ := ih
    have hd0 : (0 : ℝ) ≤ ((n - 1).descFactorial r : ℝ) := by positivity
    have hN : (0 : ℝ) < (n : ℝ) ^ r := by positivity
    have hm0 : (0 : ℝ) ≤ ((n - 1 - r : ℕ) : ℝ) := by positivity
    have hmle : ((n - 1 - r : ℕ) : ℝ) ≤ (n : ℝ) := by
      have : n - 1 - r ≤ n := by omega
      exact_mod_cast this
    have hmge : (n : ℝ) - ((r : ℝ) + 1) ≤ ((n - 1 - r : ℕ) : ℝ) := by
      by_cases h : r + 1 ≤ n
      · have : n - 1 - r = n - (r + 1) := by omega
        rw [this, Nat.cast_sub h]; push_cast; linarith
      · have h' : (n : ℝ) < (r : ℝ) + 1 := by
          have : n < r + 1 := by omega
          exact_mod_cast this
        linarith
    rw [Nat.descFactorial_succ]
    push_cast
    rw [pow_succ]
    set d : ℝ := ((n - 1).descFactorial r : ℝ) with hd
    set N : ℝ := (n : ℝ) ^ r with hNdef
    set m : ℝ := ((n - 1 - r : ℕ) : ℝ) with hmdef
    constructor
    · nlinarith [mul_le_mul hmle h1 hd0 (by linarith : (0 : ℝ) ≤ (n : ℝ))]
    · by_cases hc : (r : ℝ) + 1 ≤ (n : ℝ)
      · have hr0 : (0 : ℝ) ≤ (r : ℝ) := by positivity
        have e1 : 2 * (n : ℝ) * d * ((n : ℝ) - ((r : ℝ) + 1)) ≤ 2 * (n : ℝ) * d * m :=
          mul_le_mul_of_nonneg_left hmge (by positivity)
        have e2 : (2 * (n : ℝ) - (r : ℝ) * ((r : ℝ) + 1)) * N * ((n : ℝ) - ((r : ℝ) + 1)) ≤
            2 * (n : ℝ) * d * ((n : ℝ) - ((r : ℝ) + 1)) :=
          mul_le_mul_of_nonneg_right h2 (by linarith)
        have e3 : (0 : ℝ) ≤ (r : ℝ) * ((r : ℝ) + 1) ^ 2 * N := by positivity
        nlinarith [e1, e2, e3]
      · rw [not_le] at hc
        have hr0 : (0 : ℝ) ≤ (r : ℝ) := by positivity
        have e1 : (0 : ℝ) ≤ 2 * (n : ℝ) * (m * d) := by positivity
        have e2 : (2 * (n : ℝ) - ((r : ℝ) + 1) * ((r : ℝ) + 1 + 1)) ≤ 0 := by nlinarith
        have e3 : (2 * (n : ℝ) - ((r : ℝ) + 1) * ((r : ℝ) + 1 + 1)) * (N * (n : ℝ)) ≤ 0 :=
          mul_nonpos_of_nonpos_of_nonneg e2 (by positivity)
        linarith

theorem Lev.elem_target : ∀ n r : ℕ, 1 ≤ n →
    0 ≤ 1 / (Nat.factorial r : ℝ) - (Nat.choose (n - 1) r : ℝ) / (n : ℝ) ^ r ∧
    1 / (Nat.factorial r : ℝ) - (Nat.choose (n - 1) r : ℝ) / (n : ℝ) ^ r ≤
      (r : ℝ) * ((r : ℝ) + 1) / (2 * (n : ℝ) * (Nat.factorial r : ℝ)) := by
  intro n r hn
  obtain ⟨h1, h2⟩ := Lev.desc_bounds n hn r
  have hn' : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  have hf : (0 : ℝ) < (Nat.factorial r : ℝ) := by exact_mod_cast Nat.factorial_pos r
  have hN : (0 : ℝ) < (n : ℝ) ^ r := by positivity
  have hc : (Nat.choose (n - 1) r : ℝ) = ((n - 1).descFactorial r : ℝ) / (Nat.factorial r : ℝ) := by
    rw [Nat.descFactorial_eq_factorial_mul_choose]; push_cast; field_simp
  rw [hc]
  constructor
  · rw [sub_nonneg, div_div, div_le_div_iff₀ (by positivity) hf]
    nlinarith
  · rw [div_div, div_sub_div _ _ hf.ne' (by positivity), div_le_div_iff₀ (by positivity) (by positivity)]
    have key : (0 : ℝ) ≤ (r : ℝ) * ((r : ℝ) + 1) * (n : ℝ) ^ r -
        2 * (n : ℝ) * ((n : ℝ) ^ r - ((n - 1).descFactorial r : ℝ)) := by linarith
    have key2 := mul_nonneg (mul_pos hf hf).le key
    nlinarith [key2]

theorem wishpool_solution : wishpool_target_prop := Lev.elem_target
