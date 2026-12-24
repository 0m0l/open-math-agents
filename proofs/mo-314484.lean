import OMAStatements.S_mo_314484
import Mathlib

/-- Evaluation at v is a continuous linear map so it commutes with the Bochner integral, and differentiation under the integral is Mathlib's dominated-derivative theorem followed by scaling. -/
theorem OMA.solution : type_of% @OMA.S_mo_314484.main := by
  intro E _ μ n k ω ω' bound c x₀ s hs hmeas hint hmeas' hbound hbint hdiff
  refine ⟨fun v => ?_, ?_⟩
  · have h := ContinuousLinearMap.integral_comp_comm
      (ContinuousAlternatingMap.apply ℝ (Fin n → ℝ) ℝ v) hint
    simp only [ContinuousAlternatingMap.apply_apply] at h
    rw [ContinuousAlternatingMap.smul_apply, smul_eq_mul, h]
  · exact (hasFDerivAt_integral_of_dominated_of_fderiv_le (𝕜 := ℝ) hs hmeas hint hmeas' hbound
      hbint hdiff).const_smul c
