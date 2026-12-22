import OMAStatements.S_oeis_a093525
import Mathlib

/-!
From `3.14 < π < 3.15` we get `0.017394 < v < 0.0174`, so `1 / 60 < v < 1 / 57` and
`|v - 1 / 57| = 1 / 57 - v < 0.00015`. For `n ≥ 58` we have `1 / n ≤ 1 / 58` and
`v - 1 / 58 > 1 / 57 - v` because `2 v > 1 / 57 + 1 / 58`. For `1 ≤ n ≤ 56` we have
`1 / n ≥ 1 / 56 > 1 / 57`, so `1 / n - v > 1 / 57 - v`. For `n < 0` we have `1 / n < 0` and
`v - 1 / n > v > 1 / 57 - v`.
-/

theorem OMA.solution : type_of% @OMA.S_oeis_a093525.main := by
  intro v
  have hv : v = 13 / 720 - Real.pi ^ 2 / 15015 := rfl
  have h1 := Real.pi_gt_d2
  have h2 := Real.pi_lt_d2
  have hlo : (9.8596 : ℝ) < Real.pi ^ 2 := by nlinarith
  have hhi : Real.pi ^ 2 < (9.9225 : ℝ) := by nlinarith
  have hv1 : (0.017394 : ℝ) < v := by
    rw [hv]
    linarith
  have hv2 : v < (0.0174 : ℝ) := by
    rw [hv]
    linarith
  refine ⟨by linarith, ?_⟩
  intro n hn0 hn57
  have h57 : |v - 1 / 57| = 1 / 57 - v := by
    rw [abs_of_neg (by linarith)]
    ring
  rw [h57]
  have hcases : 58 ≤ n ∨ (1 ≤ n ∧ n ≤ 56) ∨ n ≤ -1 := by omega
  rcases hcases with h | ⟨ha, hb⟩ | h
  · have h3 : (58 : ℝ) ≤ (n : ℝ) := by exact_mod_cast h
    have h4 : (1 : ℝ) / (n : ℝ) ≤ 1 / 58 := one_div_le_one_div_of_le (by norm_num) h3
    exact lt_abs.mpr (Or.inl (by linarith))
  · have h3 : (0 : ℝ) < (n : ℝ) := by exact_mod_cast ha
    have h5 : (n : ℝ) ≤ 56 := by exact_mod_cast hb
    have h4 : (1 : ℝ) / 56 ≤ 1 / (n : ℝ) := one_div_le_one_div_of_le h3 h5
    exact lt_abs.mpr (Or.inr (by linarith))
  · have h3 : (n : ℝ) < 0 := by exact_mod_cast (by omega : n < 0)
    have h4 : (1 : ℝ) / (n : ℝ) < 0 := one_div_neg.mpr h3
    exact lt_abs.mpr (Or.inl (by linarith))
