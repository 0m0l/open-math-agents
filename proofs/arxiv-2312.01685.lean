import OMAStatements.S_arxiv_2312_01685
import Mathlib


open OMA.S_arxiv_2312_01685 in
theorem OMA.solution : type_of% @OMA.S_arxiv_2312_01685.main := by
  intro H _ _ _ A μ hA hμ
  have hK : ∀ k, k ∈ (A - μ⁻¹ • ContinuousLinearMap.id ℝ H).ker → A k = μ⁻¹ • k := by
    intro k hk
    simpa [sub_eq_zero] using hk
  ext x
  simp only [eigenspaceProjection, ContinuousLinearMap.coe_comp, Function.comp_apply,
    FunLike.coe_smul, Pi.smul_apply]
  have key : (A - μ⁻¹ • ContinuousLinearMap.id ℝ H).ker.starProjection (A x) =
      μ⁻¹ • (A - μ⁻¹ • ContinuousLinearMap.id ℝ H).ker.starProjection x := by
    apply Submodule.eq_starProjection_of_mem_of_inner_eq_zero
    · exact Submodule.smul_mem _ _ (Submodule.starProjection_apply_mem _ _)
    · intro w hw
      have h1 : inner ℝ (A x) w = inner ℝ x (A w) := hA x w
      rw [inner_sub_left, h1, hK w hw, inner_smul_right, real_inner_smul_left, ← mul_sub,
        ← inner_sub_left, Submodule.starProjection_inner_eq_zero _ _ hw, mul_zero]
  rw [key, smul_smul, mul_inv_cancel₀ hμ.ne', one_smul]
