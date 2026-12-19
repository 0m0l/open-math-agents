import OMAStatements.S_mo_104250
import Mathlib
-- Credit: @pankajarm

open scoped TensorProduct

theorem OMA.sq104250 (V : Type) [AddCommGroup V] [Module ℝ V] (J : V →ₗ[ℝ] V)
    (hJ : ∀ v : V, J (J v) = -v) (w : ℂ ⊗[ℝ] V) :
    J.baseChange ℂ (J.baseChange ℂ w) = -w := by
  have h : (J.baseChange ℂ).comp (J.baseChange ℂ) = -LinearMap.id := by
    rw [← LinearMap.baseChange_comp]
    have : J.comp J = -LinearMap.id := LinearMap.ext fun v => by simp [hJ]
    rw [this, LinearMap.baseChange_neg, LinearMap.baseChange_id]
  exact congrArg (fun f => f w) h

theorem OMA.solution : type_of% @OMA.S_mo_104250.main := by
  intro V _ _ J hJ
  refine ⟨OMA.sq104250 V J hJ, fun w => (J.baseChange ℂ).map_smul _ _, fun w => ?_⟩
  rw [(J.baseChange ℂ).map_smul, OMA.sq104250 V J hJ, smul_neg, smul_neg, smul_smul,
    Complex.I_mul_I, neg_one_smul, neg_neg]
