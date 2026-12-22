import OMAReductions.R_Green14_green_14_polynomial_k_eq_3_R1
import Mathlib
open Real Filter in
theorem OMA.solution : OMA.R_Green14_green_14_polynomial_k_eq_3_R1.H2 := by
  intro c hc o ho d h
  obtain ⟨C, hC, h⟩ := h.exists_pos
  have hl := tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  obtain ⟨r, hb, h1, h2, h3, h4⟩ := (h.bound.and (((tendsto_order.1 ho).2 (1/12) (by norm_num)).and ((hl.eventually_ge_atTop 1).and ((((tendsto_rpow_atTop (by norm_num : (0:ℝ) < 1/4)).comp hl).eventually_ge_atTop ((d + |log C| + 1) / c)).and (eventually_gt_atTop 0))))).exists
  simp only [Function.comp, norm_eq_abs, abs_of_pos (exp_pos _), abs_of_pos (pow_pos (Nat.cast_pos.2 h4 : (0:ℝ) < r) d)] at hb h2 h3
  have e := (le_log_iff_exp_le (by positivity)).2 hb
  rw [log_mul hC.ne' (by positivity), log_pow] at e
  have f := rpow_le_rpow_of_exponent_le h2 (by linarith : (5/4:ℝ) ≤ 4/3 - o r)
  rw [show (5/4:ℝ) = 1 + 1/4 by norm_num, rpow_add (by linarith), rpow_one] at f
  have g := (div_le_iff₀ hc).1 h3
  nlinarith [mul_le_mul_of_nonneg_left f hc.le, mul_le_mul_of_nonneg_left g (by linarith : (0:ℝ) ≤ log r), le_abs_self (log C), mul_le_mul_of_nonneg_right h2 (abs_nonneg (log C))]
