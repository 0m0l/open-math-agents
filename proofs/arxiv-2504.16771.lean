import OMAStatements.S_arxiv_2504_16771
import Mathlib

open Matrix

theorem OMA.solution : type_of% @OMA.S_arxiv_2504_16771.main := by
  intro n A₁ A₂ m₁ m₂ h₁ _
  have hinv : A₁ * A₁⁻¹ = 1 := Matrix.mul_nonsing_inv A₁ h₁
  have hinv' : A₁⁻¹ * A₁ = 1 := Matrix.nonsing_inv_mul A₁ h₁
  refine ⟨⟨?_, ?_⟩, ?_, ?_⟩
  · rw [Matrix.mulVec_neg, Matrix.mulVec_mulVec, hinv, Matrix.one_mulVec, one_smul,
      neg_add_cancel]
  · intro x t h
    refine ⟨t, ?_, by ring⟩
    have h2 : A₁ *ᵥ x = -(t • m₁) := eq_neg_of_add_eq_zero_left h
    have h3 : A₁⁻¹ *ᵥ (A₁ *ᵥ x) = A₁⁻¹ *ᵥ (-(t • m₁)) := by rw [h2]
    rw [Matrix.mulVec_mulVec, hinv', Matrix.one_mulVec] at h3
    rw [h3, Matrix.mulVec_neg, Matrix.mulVec_smul, smul_neg]
  · rw [one_smul, Matrix.mulVec_neg, Matrix.mulVec_mulVec]
  · intro x t
    rw [Matrix.mulVec_add, Matrix.mulVec_mulVec, Matrix.mul_assoc, hinv', Matrix.mul_one,
      Matrix.mulVec_smul, smul_add, smul_neg]
    abel
