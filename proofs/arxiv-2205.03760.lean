import OMAStatements.S_arxiv_2205_03760
import Mathlib

open Matrix

theorem OMA.solution : type_of% @OMA.S_arxiv_2205_03760.main := by
  intro m n S γ hγ Q A B
  have h1 : (Sᵀ * S).PosSemidef := by
    have := posSemidef_conjTranspose_mul_self S
    rwa [Matrix.conjTranspose_eq_transpose_of_trivial] at this
  have h2 : (S * Sᵀ).PosSemidef := by
    have := posSemidef_self_mul_conjTranspose S
    rwa [Matrix.conjTranspose_eq_transpose_of_trivial] at this
  have hA : A.PosDef := Matrix.PosDef.posSemidef_add h1 (Matrix.PosDef.one.smul hγ)
  have hB : B.PosDef := Matrix.PosDef.posSemidef_add h2 (Matrix.PosDef.one.smul hγ)
  have hAu : IsUnit A := hA.isUnit
  have hBu : IsUnit B := hB.isUnit
  have hAd : IsUnit A.det := (Matrix.isUnit_iff_isUnit_det A).1 hAu
  have hBd : IsUnit B.det := (Matrix.isUnit_iff_isUnit_det B).1 hBu
  have hpush : A * Sᵀ = Sᵀ * B := by
    simp only [A, B, Q, Matrix.add_mul, Matrix.mul_add, Matrix.mul_assoc, Matrix.smul_mul,
      Matrix.mul_smul, Matrix.one_mul, Matrix.mul_one]
  have hpush2 : Sᵀ * B⁻¹ = A⁻¹ * Sᵀ := by
    calc Sᵀ * B⁻¹ = A⁻¹ * (A * Sᵀ) * B⁻¹ := by
          rw [← Matrix.mul_assoc, nonsing_inv_mul _ hAd, Matrix.one_mul]
      _ = A⁻¹ * (Sᵀ * B) * B⁻¹ := by rw [hpush]
      _ = A⁻¹ * Sᵀ := by
          rw [Matrix.mul_assoc, Matrix.mul_assoc, mul_nonsing_inv _ hBd, Matrix.mul_one]
  refine ⟨⟨(Matrix.mulVec_injective_iff_isUnit).2 hAu, (Matrix.mulVec_surjective_iff_isUnit).2 hAu⟩,
    ⟨(Matrix.mulVec_injective_iff_isUnit).2 hBu, (Matrix.mulVec_surjective_iff_isUnit).2 hBu⟩,
    hpush2, fun c => ?_, ?_⟩
  · rw [← hpush2, ← mulVec_mulVec]
    funext j
    simp [mulVec, dotProduct, transpose_apply]
  · calc 1 - S * A⁻¹ * Sᵀ = 1 - S * (A⁻¹ * Sᵀ) := by rw [Matrix.mul_assoc]
      _ = 1 - S * (Sᵀ * B⁻¹) := by rw [← hpush2]
      _ = 1 - (B - γ • 1) * B⁻¹ := by
          rw [← Matrix.mul_assoc]
          congr 2
          simp only [B, Q, add_sub_cancel_right]
      _ = γ • B⁻¹ := by
          rw [Matrix.sub_mul, mul_nonsing_inv _ hBd, Matrix.smul_mul, Matrix.one_mul]
          abel
