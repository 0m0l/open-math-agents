import OMAStatements.S_mo_439189
import Mathlib.Tactic.Module

open scoped TensorProduct

theorem OMA.solution : type_of% @OMA.S_mo_439189.main := by
  intro V _ _ J hJ
  dsimp only
  set Jc : (ℂ ⊗[ℝ] V) →ₗ[ℂ] (ℂ ⊗[ℝ] V) := J.baseChange ℂ
  have hJc : Jc.comp Jc = -LinearMap.id := by
    rw [← LinearMap.baseChange_comp, hJ]
    ext v
    simp
  have hJc_apply : ∀ x : ℂ ⊗[ℝ] V, Jc (Jc x) = -x := fun x => by
    have := LinearMap.congr_fun hJc x
    simpa using this
  have hIhalf : Complex.I * ((2 : ℂ)⁻¹ * Complex.I) = -(2 : ℂ)⁻¹ := by
    rw [mul_left_comm, Complex.I_mul_I, mul_neg_one]
  have hII : (2 : ℂ)⁻¹ * Complex.I * ((2 : ℂ)⁻¹ * Complex.I) = -((2 : ℂ)⁻¹ * (2 : ℂ)⁻¹) := by
    rw [mul_mul_mul_comm, Complex.I_mul_I, mul_neg_one]
  refine ⟨hJc, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · refine LinearMap.ext fun x => ?_
    simp only [LinearMap.comp_apply, LinearMap.smul_apply, LinearMap.sub_apply,
      LinearMap.id_apply, map_smul, map_sub, hJc_apply, smul_sub, smul_neg, smul_smul, hII]
    module
  · refine LinearMap.ext fun x => ?_
    simp only [LinearMap.comp_apply, LinearMap.smul_apply, LinearMap.add_apply,
      LinearMap.id_apply, map_smul, map_add, hJc_apply, smul_add, smul_neg, smul_smul, hII]
    module
  · refine LinearMap.ext fun x => ?_
    simp only [LinearMap.add_apply, LinearMap.smul_apply, LinearMap.sub_apply,
      LinearMap.id_apply, smul_sub, smul_add]
    module
  · refine LinearMap.ext fun x => ?_
    simp only [LinearMap.comp_apply, LinearMap.smul_apply, LinearMap.sub_apply,
      LinearMap.add_apply, LinearMap.id_apply, LinearMap.zero_apply, map_smul,
      map_add, hJc_apply, smul_add, smul_sub, smul_neg, smul_smul, hII]
    module
  · refine LinearMap.ext fun x => ?_
    simp only [LinearMap.comp_apply, LinearMap.smul_apply, LinearMap.sub_apply,
      LinearMap.id_apply, map_smul, map_sub, hJc_apply, smul_sub, smul_neg, smul_smul, hIhalf]
    module
  · refine LinearMap.ext fun x => ?_
    simp only [LinearMap.comp_apply, LinearMap.smul_apply, LinearMap.add_apply,
      LinearMap.id_apply, map_smul, map_add, hJc_apply, smul_add, smul_neg, smul_smul,
      neg_mul, hIhalf, neg_neg]
    module
  · intro g hg
    have hgc : (g.baseChange ℂ).comp Jc = Jc.comp (g.baseChange ℂ) := by
      rw [← LinearMap.baseChange_comp, hg, LinearMap.baseChange_comp]
    have hgc_apply : ∀ x, g.baseChange ℂ (Jc x) = Jc (g.baseChange ℂ x) := fun x =>
      LinearMap.congr_fun hgc x
    constructor
    · refine LinearMap.ext fun x => ?_
      simp only [LinearMap.comp_apply, LinearMap.smul_apply, LinearMap.sub_apply,
        LinearMap.id_apply, map_smul, map_sub, hgc_apply]
    · refine LinearMap.ext fun x => ?_
      simp only [LinearMap.comp_apply, LinearMap.smul_apply, LinearMap.add_apply,
        LinearMap.id_apply, map_smul, map_add, hgc_apply]
