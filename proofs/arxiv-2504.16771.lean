import OMAStatements.S_arxiv_2504_16771

open Matrix

theorem OMA.solution : type_of% @OMA.S_arxiv_2504_16771.main := by
  intro n A₁ A₂ m₁ m₂ h₁ _
  refine ⟨⟨?_, ?_⟩, ?_, ?_⟩
  · rw [mulVec_neg, mulVec_mulVec, mul_nonsing_inv _ h₁, one_mulVec, one_smul,
      neg_add_cancel]
  · intro x t hx
    refine ⟨t, ?_, (mul_one t).symm⟩
    have h := congrArg (fun v => A₁⁻¹ *ᵥ v) (eq_neg_of_add_eq_zero_left hx)
    simpa only [mulVec_mulVec, nonsing_inv_mul _ h₁, one_mulVec, mulVec_neg,
      mulVec_smul, smul_neg] using h
  · rw [mulVec_neg, mulVec_mulVec, one_smul]
  · intro x t
    rw [mulVec_add, mulVec_mulVec, Matrix.mul_assoc, nonsing_inv_mul _ h₁,
      Matrix.mul_one, mulVec_smul, smul_add, smul_neg]
    abel
