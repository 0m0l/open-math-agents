import OMAStatements.S_arxiv_1903_07042
import Mathlib

open Matrix

theorem OMA.solution : type_of% @OMA.S_arxiv_1903_07042.main := by
  intro d a m S A₁₁ A₁₂ A₂₁ A₂₂ B₁ B₂ C₁ C₂ D hS hA₂₂ x dx w u y
  intro Ared Bred Cred Dred
  have hSS : S⁻¹ * S = 1 := Matrix.nonsing_inv_mul S hS
  have hSS' : S * S⁻¹ = 1 := Matrix.mul_nonsing_inv S hS
  have hAA : A₂₂⁻¹ * A₂₂ = 1 := Matrix.nonsing_inv_mul A₂₂ hA₂₂
  have hAA' : A₂₂ * A₂₂⁻¹ = 1 := Matrix.mul_nonsing_inv A₂₂ hA₂₂
  have hw_iff : 0 = A₂₁ *ᵥ x + A₂₂ *ᵥ w + B₂ *ᵥ u ↔
      w = -(A₂₂⁻¹ *ᵥ (A₂₁ *ᵥ x + B₂ *ᵥ u)) := by
    constructor
    · intro h2
      have hA22w : A₂₂ *ᵥ w = -(A₂₁ *ᵥ x + B₂ *ᵥ u) := by
        ext i
        have hi := congrFun h2 i
        simp only [Pi.zero_apply, Pi.add_apply, Pi.neg_apply] at hi ⊢
        linarith
      calc w = (1 : Matrix (Fin a) (Fin a) ℝ) *ᵥ w := (Matrix.one_mulVec w).symm
        _ = (A₂₂⁻¹ * A₂₂) *ᵥ w := by rw [hAA]
        _ = A₂₂⁻¹ *ᵥ (A₂₂ *ᵥ w) := (Matrix.mulVec_mulVec w A₂₂⁻¹ A₂₂).symm
        _ = A₂₂⁻¹ *ᵥ (-(A₂₁ *ᵥ x + B₂ *ᵥ u)) := by rw [hA22w]
        _ = -(A₂₂⁻¹ *ᵥ (A₂₁ *ᵥ x + B₂ *ᵥ u)) := Matrix.mulVec_neg _ _
    · intro hw
      rw [hw]
      have hmul : A₂₂ *ᵥ (-(A₂₂⁻¹ *ᵥ (A₂₁ *ᵥ x + B₂ *ᵥ u))) = -(A₂₁ *ᵥ x + B₂ *ᵥ u) := by
        rw [Matrix.mulVec_neg, Matrix.mulVec_mulVec, hAA', Matrix.one_mulVec]
      rw [hmul]
      ext i
      simp only [Pi.zero_apply, Pi.add_apply, Pi.neg_apply]
      ring
  have hy_eq : C₁ *ᵥ x + C₂ *ᵥ (-(A₂₂⁻¹ *ᵥ (A₂₁ *ᵥ x + B₂ *ᵥ u))) + D *ᵥ u =
      Cred *ᵥ x + Dred *ᵥ u := by
    dsimp [Cred, Dred]
    simp only [Matrix.mulVec_neg, Matrix.mulVec_add, Matrix.mulVec_mulVec, Matrix.sub_mulVec,
      Matrix.mul_assoc]
    ext i
    simp only [Pi.add_apply, Pi.sub_apply, Pi.neg_apply]
    ring
  have hS_rhs : S⁻¹ *ᵥ (A₁₁ *ᵥ x + A₁₂ *ᵥ (-(A₂₂⁻¹ *ᵥ (A₂₁ *ᵥ x + B₂ *ᵥ u))) + B₁ *ᵥ u) =
      Ared *ᵥ x + Bred *ᵥ u := by
    dsimp [Ared, Bred]
    simp only [Matrix.mulVec_neg, Matrix.mulVec_add, Matrix.mulVec_mulVec, Matrix.mul_sub,
      Matrix.sub_mulVec, Matrix.mul_assoc]
    ext i
    simp only [Pi.add_apply, Pi.sub_apply, Pi.neg_apply]
    ring
  constructor
  · rintro ⟨h1, h2, h3⟩
    have hw : w = -(A₂₂⁻¹ *ᵥ (A₂₁ *ᵥ x + B₂ *ᵥ u)) := hw_iff.mp h2
    refine ⟨?_, hw, ?_⟩
    · calc dx = (1 : Matrix (Fin d) (Fin d) ℝ) *ᵥ dx := (Matrix.one_mulVec dx).symm
        _ = (S⁻¹ * S) *ᵥ dx := by rw [hSS]
        _ = S⁻¹ *ᵥ (S *ᵥ dx) := (Matrix.mulVec_mulVec dx S⁻¹ S).symm
        _ = S⁻¹ *ᵥ (A₁₁ *ᵥ x + A₁₂ *ᵥ w + B₁ *ᵥ u) := by rw [h1]
        _ = S⁻¹ *ᵥ (A₁₁ *ᵥ x + A₁₂ *ᵥ (-(A₂₂⁻¹ *ᵥ (A₂₁ *ᵥ x + B₂ *ᵥ u))) + B₁ *ᵥ u) := by rw [hw]
        _ = Ared *ᵥ x + Bred *ᵥ u := hS_rhs
    · rw [h3, hw, hy_eq]
  · rintro ⟨h1, hw, h3⟩
    refine ⟨?_, hw_iff.mpr hw, ?_⟩
    · calc S *ᵥ dx = S *ᵥ (Ared *ᵥ x + Bred *ᵥ u) := by rw [h1]
        _ = S *ᵥ (S⁻¹ *ᵥ (A₁₁ *ᵥ x + A₁₂ *ᵥ (-(A₂₂⁻¹ *ᵥ (A₂₁ *ᵥ x + B₂ *ᵥ u))) + B₁ *ᵥ u)) := by
            rw [← hS_rhs]
        _ = (S * S⁻¹) *ᵥ (A₁₁ *ᵥ x + A₁₂ *ᵥ (-(A₂₂⁻¹ *ᵥ (A₂₁ *ᵥ x + B₂ *ᵥ u))) + B₁ *ᵥ u) :=
            Matrix.mulVec_mulVec _ S S⁻¹
        _ = A₁₁ *ᵥ x + A₁₂ *ᵥ (-(A₂₂⁻¹ *ᵥ (A₂₁ *ᵥ x + B₂ *ᵥ u))) + B₁ *ᵥ u := by
            rw [hSS', Matrix.one_mulVec]
        _ = A₁₁ *ᵥ x + A₁₂ *ᵥ w + B₁ *ᵥ u := by rw [← hw]
    · rw [h3, hw, hy_eq]
