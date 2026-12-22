import OMAStatements.S_mse_5091826
import Mathlib
open intervalIntegral Real Set

open OMA.S_mse_5091826

theorem mse5091826_one (x : ℝ) (hx : 0 ≤ x) : imageOfOne x = 2 * √ x := by
  unfold imageOfOne
  rw [integral_comp_sub_left (fun u => (√ u)⁻¹) x]
  simp only [sub_self, sub_zero]
  have h : ∫ u in (0:ℝ)..x, (√ u)⁻¹ = ∫ u in (0:ℝ)..x, u ^ (-(1:ℝ) / 2) := by
    apply integral_congr
    intro u hu
    rw [uIcc_of_le hx] at hu
    simp only
    rw [sqrt_eq_rpow, ← rpow_neg hu.1]
    norm_num
  rw [h, integral_rpow (Or.inl (by norm_num))]
  rw [zero_rpow (by norm_num), sqrt_eq_rpow]
  norm_num
  ring

theorem OMA.solution : type_of% @OMA.S_mse_5091826.main := by
  refine ⟨mse5091826_one, ?_⟩
  have h : ∫ x in (0:ℝ)..1, (imageOfOne x) ^ 2 = ∫ x in (0:ℝ)..1, 4 * x := by
    apply integral_congr
    intro x hx
    rw [uIcc_of_le zero_le_one] at hx
    simp only
    rw [mse5091826_one x hx.1, mul_pow, sq_sqrt hx.1]
    norm_num
  rw [h, integral_const_mul, integral_id]
  norm_num
