import OMAStatements.S_arxiv_1909_00459
import Mathlib
theorem OMA.disproof : ¬ (type_of% @OMA.S_arxiv_1909_00459.main) := by
  intro h
  have H := h 4 (by norm_num) (Real.exp 1) (Real.exp 1) (Real.exp_pos 1).le (Real.exp_pos 1).le
  simp only [OMA.S_arxiv_1909_00459.f] at H
  have hl0 := Real.log_pos (by norm_num : (1:ℝ) < 2)
  have he : Real.posLog (Real.exp 1) = 1 := by
    rw [Real.posLog_apply, Real.log_exp]; norm_num
  have h2e : Real.posLog (Real.exp 1 + Real.exp 1) = Real.log 2 + 1 := by
    rw [Real.posLog_apply, show Real.exp 1 + Real.exp 1 = 2 * Real.exp 1 by ring,
      Real.log_mul (by norm_num) (Real.exp_pos 1).ne', Real.log_exp]
    rw [max_eq_right (by linarith)]
  rw [he, h2e] at H
  have r4 : ∀ t : ℝ, t ^ (4:ℝ) = t ^ (4:ℕ) := fun t => by
    rw [show (4:ℝ) = ((4:ℕ):ℝ) by norm_num, Real.rpow_natCast]
  rw [r4, r4, r4] at H
  have hl2 := Real.log_two_lt_d9
  have hl1 := Real.log_two_gt_d9
  have he0 := Real.exp_pos 1
  have a : Real.log 2 ^ 4 < (0.7 : ℝ) ^ 4 :=
    pow_lt_pow_left₀ (by norm_num at hl2 ⊢; linarith) hl0.le (by norm_num)
  have b : (1.6 : ℝ) ^ 4 < (Real.log 2 + 1) ^ 4 :=
    pow_lt_pow_left₀ (by norm_num at hl1 ⊢; linarith) (by norm_num) (by norm_num)
  norm_num at a b
  have key : 4 * (1 + Real.log 2 ^ 4) < 1 + (Real.log 2 + 1) ^ 4 := by linarith
  norm_num at H
  nlinarith [mul_lt_mul_of_pos_right key he0]
