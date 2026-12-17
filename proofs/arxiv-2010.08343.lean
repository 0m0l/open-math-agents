import OMAStatements.S_arxiv_2010_08343

open Matrix in
theorem OMA.solution : type_of% @OMA.S_arxiv_2010_08343.main := by
  intro F _ _ k r A G H
  constructor
  · intro y
    refine ⟨Sum.elim 0 y, ?_⟩
    simp [H, fromCols_mulVec_sumElim]
  · intro c
    simp only [H, G, fromCols_mulVec, vecMul_fromCols, Matrix.vecMul_one, Matrix.one_mulVec,
      Matrix.neg_mulVec, Matrix.mulVec_transpose]
    constructor
    · intro h
      refine ⟨c ∘ Sum.inl, ?_⟩
      have h' : c ∘ Sum.inr = (c ∘ Sum.inl) ᵥ* A := by
        rw [neg_add_eq_zero] at h; exact h.symm
      ext (i | i)
      · rfl
      · simp only [Sum.elim_inr]
        rw [← h']
        rfl
    · rintro ⟨x, rfl⟩
      simp
