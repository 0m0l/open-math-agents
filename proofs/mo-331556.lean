import OMAStatements.S_mo_331556
import Mathlib.Analysis.SpecialFunctions.Exponential

theorem OMA.solution : type_of% @OMA.S_mo_331556.main := by
  intro E _ _ _ A B hAB
  refine ⟨?_, ?_, ?_⟩
  · intro x
    simp [NormedSpace.exp_zero]
  · intro t x
    have h1 := hasDerivAt_exp_smul_const' A t
    have h2 : HasFDerivAt (fun u : ℝ => (NormedSpace.exp (u • A)) x)
        (((ContinuousLinearMap.apply ℝ E x).comp
          (ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) (A * NormedSpace.exp (t • A))))) t :=
      (ContinuousLinearMap.apply ℝ E x).hasFDerivAt.comp t h1.hasFDerivAt
    simpa [HasDerivAt, ContinuousLinearMap.comp_apply] using h2.hasDerivAt
  · intro s t x
    have hcomm : Commute (t • A) (s • B) := by
      change (t • A) * (s • B) = (s • B) * (t • A)
      rw [smul_mul_assoc, mul_smul_comm, smul_mul_assoc, mul_smul_comm, smul_comm t s, hAB]
    letI : NormedAlgebra ℚ (E →L[ℝ] E) := NormedAlgebra.restrictScalars ℚ ℝ (E →L[ℝ] E)
    have hexp : NormedSpace.exp (t • A) * NormedSpace.exp (s • B) =
        NormedSpace.exp (s • B) * NormedSpace.exp (t • A) := by
      rw [← NormedSpace.exp_add_of_commute hcomm, add_comm,
        NormedSpace.exp_add_of_commute hcomm.symm]
    exact congrArg (fun T : E →L[ℝ] E => T x) hexp
