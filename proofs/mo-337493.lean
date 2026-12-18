import OMAStatements.S_mo_337493
import Mathlib

open scoped ContDiff in
open OMA.S_mo_337493 in
theorem OMA.solution : type_of% @OMA.S_mo_337493.main := by
  intro U curve o hU hc hv ho
  have hT : ContDiffOn ℝ ∞ (tangent curve) U := by
    have h1 : ContDiffOn ℝ ∞ (fun q => fderiv ℝ curve q) U :=
      hc.fderiv_of_isOpen hU (by simp)
    exact h1.clm_apply contDiffOn_const
  have hN : ContDiffOn ℝ ∞ (fun q => ‖tangent curve q‖) U := hT.norm ℝ hv
  have hN0 : ∀ q ∈ U, ‖tangent curve q‖ ≠ 0 := fun q hq => norm_ne_zero_iff.mpr (hv q hq)
  have he1 : ContDiffOn ℝ ∞ (fun q => ‖tangent curve q‖⁻¹ • tangent curve q) U :=
    (hN.inv hN0).smul hT
  have hfr : ∀ q ∈ U, ∀ f₁ f₂ : ℂ, IsMovingFrame o (tangent curve q) f₁ f₂ →
      f₁ = ‖tangent curve q‖⁻¹ • tangent curve q ∧ f₂ = o • (Complex.I * f₁) := by
    intro q hq f₁ f₂ ⟨_, _, _, h4, h5⟩
    refine ⟨?_, h5⟩
    calc f₁ = ‖tangent curve q‖⁻¹ • (‖tangent curve q‖ • f₁) := (inv_smul_smul₀ (hN0 q hq) f₁).symm
      _ = _ := by rw [h4]
  have ho1 : |o| = 1 := by rcases ho with rfl | rfl <;> simp
  refine ⟨fun q => ‖tangent curve q‖⁻¹ • tangent curve q,
    fun q => o • (Complex.I * (‖tangent curve q‖⁻¹ • tangent curve q)), he1,
    (contDiffOn_const.mul he1).const_smul o, ?_, ?_⟩
  · intro q hq
    have hn1 : ‖‖tangent curve q‖⁻¹ • tangent curve q‖ = 1 := by
      rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (hN0 q hq)]
    refine ⟨hn1, ?_, ?_, ?_, rfl⟩
    · rw [norm_smul, norm_mul, hn1, Complex.norm_I, Real.norm_eq_abs, ho1]; ring
    · set e := ‖tangent curve q‖⁻¹ • tangent curve q
      rw [inner_smul_right]
      simp only [Complex.inner, Complex.mul_re, Complex.mul_im, Complex.conj_re, Complex.conj_im,
        Complex.I_re, Complex.I_im]
      ring
    · rw [smul_inv_smul₀ (hN0 q hq)]
  · intro f₁ f₂ hf
    constructor
    · intro q hq
      exact (hfr q hq _ _ (hf q hq)).1
    · intro q hq
      obtain ⟨h1, h2⟩ := hfr q hq _ _ (hf q hq)
      simp only
      rw [h2, h1]
