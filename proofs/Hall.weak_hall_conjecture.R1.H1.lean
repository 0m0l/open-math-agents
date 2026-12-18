import OMAReductions.R_Hall_weak_hall_conjecture_R1
import Mathlib
theorem OMA.solution : OMA.R_Hall_weak_hall_conjecture_R1.H1 := by
  rintro ⟨C, hC, hI⟩ ε hε
  refine ⟨min C 2⁻¹, by positivity, fun x y h => ?_⟩
  have := hI x y h
  have : (1:ℝ) ≤ |y^2 - x^3| := by exact_mod_cast Int.one_le_abs (sub_ne_zero.2 h)
  have := min_le_left C 2⁻¹
  have := Real.rpow_nonneg (abs_nonneg (x:ℝ)) (2⁻¹-ε)
  rcases eq_or_ne x 0 with rfl | hx
  · simp at *
    nlinarith [min_le_right C 2⁻¹, Real.zero_rpow_le_one (2⁻¹ - ε), sq_abs (y:ℝ)]
  · nlinarith [Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast Int.one_le_abs hx : (1:ℝ) ≤ |(x:ℝ)|) (by linarith : 2⁻¹ - ε ≤ 2⁻¹)]
