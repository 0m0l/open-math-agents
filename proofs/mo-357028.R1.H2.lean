import OMAReductions.R_mo_357028_R1
import Mathlib

-- Step mo-357028.R1.H2: hypothesis H2 of reduction mo-357028.R1
-- Credit: @pankajarm

theorem cos_int_zero : ∫ x in (0:ℝ)..1, Real.cos (Real.pi * x) = 0 := by
  rw [intervalIntegral.integral_comp_mul_left (fun x => Real.cos x) Real.pi_ne_zero]
  simp [integral_cos]

theorem OMA.solution : OMA.R_mo_357028_R1.H2 := by
  refine ⟨?_, ?_, ?_⟩
  · unfold OMA.S_mo_357028.extremal
    fun_prop
  · intro x _
    simp [OMA.S_mo_357028.extremal]
  · unfold OMA.S_mo_357028.extremal
    simp only
    simp_rw [intervalIntegral.integral_const_mul]
    rw [intervalIntegral.integral_mul_const, cos_int_zero, zero_mul]
