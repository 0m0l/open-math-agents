import OMAReductions.R_mo_357028_R1

open MeasureTheory
open OMA.S_mo_357028

/-- The proposed extremal meets both boundary conditions and has zero mean. -/
theorem OMA.solution : OMA.R_mo_357028_R1.H2 := by
  change Admissible extremal
  refine ⟨?_, ?_, ?_⟩
  · unfold extremal
    fun_prop
  · intro x _
    simp [extremal, Real.sin_pi]
  · have hcos : (∫ x in (0 : ℝ)..1, Real.cos (Real.pi * x)) = 0 := by
      rw [intervalIntegral.integral_comp_mul_left Real.cos Real.pi_ne_zero]
      simp [integral_cos, Real.sin_pi]
    change (∫ x in (0 : ℝ)..1, ∫ y in (0 : ℝ)..1,
      Real.cos (Real.pi * x) * Real.sin (Real.pi * y)) = 0
    simp only [intervalIntegral.integral_const_mul, intervalIntegral.integral_mul_const,
      hcos, zero_mul]
