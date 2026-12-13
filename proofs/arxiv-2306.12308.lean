import OMAStatements.S_arxiv_2306_12308
import Mathlib


theorem OMA.solution : type_of% @OMA.S_arxiv_2306_12308.main := by
  intro M t hM ht0 htle
  have hM2 : 1 ≤ M ^ 2 := by nlinarith
  rcases eq_or_lt_of_le ht0 with h0 | hpos
  · subst h0
    simp
    nlinarith
  · have hx : 0 < Real.sqrt t := Real.sqrt_pos.mpr hpos
    have ht : t = Real.sqrt t ^ 2 := (Real.sq_sqrt ht0).symm
    have hlogt : Real.log t ≤ 8 * M ^ 2 := by
      have := Real.log_le_log hpos htle
      rwa [Real.log_exp] at this
    set x := Real.sqrt t with hxdef
    rw [ht, Real.log_pow] at hlogt ⊢
    push_cast at hlogt ⊢
    have hlog1 : Real.log x ≤ x - 1 := Real.log_le_sub_one_of_pos hx
    have h9 : 9 * (x - 1) ^ 2 ≤ 9 * M ^ 2 * (x - 1) ^ 2 := by nlinarith [sq_nonneg (x - 1)]
    by_cases hx4 : x ≤ 4
    · have h1 : x ^ 2 * Real.log x ≤ x ^ 2 * (x - 1) :=
        mul_le_mul_of_nonneg_left hlog1 (sq_nonneg x)
      have h2 : (x - 1) ^ 2 * (2 * x + 1) ≤ 9 * (x - 1) ^ 2 := by
        nlinarith [sq_nonneg (x - 1)]
      nlinarith
    · push Not at hx4
      by_cases hl3 : Real.log x ≤ 3
      · have h1 : x ^ 2 * Real.log x ≤ x ^ 2 * 3 := mul_le_mul_of_nonneg_left hl3 (sq_nonneg x)
        nlinarith
      · push Not at hl3
        have he : Real.exp 3 < x := by
          rw [← Real.exp_log hx]; exact Real.exp_lt_exp.mpr hl3
        have he3 : (18 : ℝ) < Real.exp 3 := by
          have h := Real.exp_one_gt_d9
          have : Real.exp 3 = Real.exp 1 ^ 3 := by
            rw [← Real.exp_nat_mul]; norm_num
          rw [this]
          have h27 : (2.7 : ℝ) < Real.exp 1 := by linarith
          have := pow_lt_pow_left₀ h27 (by norm_num) (by norm_num : (3 : ℕ) ≠ 0)
          linarith [show (2.7 : ℝ) ^ 3 = 19.683 by norm_num]
        have hx18 : 18 < x := by linarith
        have h1 : x ^ 2 * (2 * Real.log x) ≤ x ^ 2 * (8 * M ^ 2) :=
          mul_le_mul_of_nonneg_left hlogt (sq_nonneg x)
        nlinarith [mul_le_mul_of_nonneg_left hx18.le (by positivity : (0:ℝ) ≤ (M ^ 2 + 1) * x)]
