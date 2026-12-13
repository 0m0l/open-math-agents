import OMAStatements.S_arxiv_2510_23430
import Mathlib

open OMA.S_arxiv_2510_23430

theorem OMA.solution : type_of% @OMA.S_arxiv_2510_23430.main := by
  intro p x y _ _ _ _ hy hxy
  have hy1 : (0 : ℝ) < 1 + y := by linarith
  refine ⟨fun z hz => ?_, fun m => ?_⟩
  · set r : ℝ := y / (1 + y) with hr
    have hr0 : 0 ≤ r := div_nonneg hy hy1.le
    have hr1 : r < 1 := by rw [hr, div_lt_one hy1]; linarith
    have hnorm : ‖(r : ℂ) * z‖ < 1 := by
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hr0]
      calc r * ‖z‖ ≤ r * 1 := mul_le_mul_of_nonneg_left hz hr0
        _ < 1 := by linarith
    have hg := (hasSum_geometric_of_norm_lt_one hnorm).mul_left
      (((y - x) / (1 + y) ^ 2 : ℝ) * z)
    have hyc : (1 + (y : ℂ)) ≠ 0 := by exact_mod_cast hy1.ne'
    have hne : (1 : ℂ) - (r : ℂ) * z ≠ 0 := by
      intro h
      have : (r : ℂ) * z = 1 := by linear_combination -h
      rw [this, norm_one] at hnorm
      exact lt_irrefl _ hnorm
    have hden : (1 : ℂ) - (y : ℂ) * (z - 1) = (1 + y) * (1 - (r : ℂ) * z) := by
      rw [hr]; push_cast; field_simp; ring
    have hden0 : (1 : ℂ) - (y : ℂ) * (z - 1) ≠ 0 := by rw [hden]; exact mul_ne_zero hyc hne
    have e1 : (fun m : ℕ => (coeff x y m : ℂ) * z ^ (m + 1)) =
        fun m => (((y - x) / (1 + y) ^ 2 : ℝ) : ℂ) * z * ((r : ℂ) * z) ^ m := by
      funext m
      rw [hr, coeff, mul_pow]; push_cast
      rw [div_pow]
      field_simp
      ring
    have e2 : (1 - (x : ℂ) * (z - 1)) / (1 - (y : ℂ) * (z - 1)) - (1 + (x : ℂ)) / (1 + (y : ℂ)) =
        (((y - x) / (1 + y) ^ 2 : ℝ) : ℂ) * z * (1 - (r : ℂ) * z)⁻¹ := by
      have hinv : ((1 : ℂ) - (r : ℂ) * z)⁻¹ = (1 + y) / (1 - y * (z - 1)) := by
        rw [hden]; field_simp
      rw [hinv]
      push_cast
      field_simp
      have hD : (1 : ℂ) - z * y + y ≠ 0 := by intro h; apply hden0; linear_combination h
      linear_combination (1 + (x : ℂ)) * mul_inv_cancel₀ hD
    rw [e1, e2]
    exact hg
  · unfold coeff
    exact div_nonneg (mul_nonneg (by linarith) (pow_nonneg hy _)) (pow_pos hy1 _).le
