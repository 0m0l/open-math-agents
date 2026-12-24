import OMAStatements.S_mo_161231
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_161231.main := by
  have h1 : Complex.Gammaℝ 1 = 1 := Complex.Gammaℝ_one
  have h2 : Complex.Gammaℂ 1 = 1 / (Real.pi : ℂ) := Complex.Gammaℂ_one
  refine ⟨fun s => Complex.Gammaℝ_mul_Gammaℝ_add_one s, by rw [h1, one_mul], h2, ?_⟩
  rw [h1, h2, one_mul]
  intro h
  have hpi : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  have h3 : (Real.pi : ℂ) = 1 := by
    field_simp at h
    exact h
  have h4 : Real.pi = 1 := by exact_mod_cast h3
  linarith [Real.pi_gt_three]
