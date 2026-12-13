import OMAStatements.S_mo_159779

theorem OMA.solution : type_of% @OMA.S_mo_159779.main := by
  intro n A B
  have hc : (Matrix.fromBlocks A B B A).charpoly = (A + B).charpoly * (A - B).charpoly := by
    let P : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℂ := Matrix.fromBlocks 1 1 1 (-1)
    have hQP : ((1/2:ℂ) • P) * P = 1 := by
      simp only [P, Matrix.fromBlocks_multiply, Matrix.fromBlocks_smul, Matrix.mul_one,
        Matrix.mul_neg]
      rw [← Matrix.fromBlocks_one, Matrix.fromBlocks_inj]
      refine ⟨?_, ?_, ?_, ?_⟩ <;> module
    have hM : Matrix.fromBlocks A B B A =
        P * (Matrix.fromBlocks (A + B) 0 0 (A - B) * ((1/2:ℂ) • P)) := by
      simp only [P, Matrix.mul_smul, Matrix.fromBlocks_multiply, Matrix.fromBlocks_smul,
        Matrix.one_mul, Matrix.mul_one, Matrix.mul_neg, Matrix.neg_mul]
      rw [Matrix.fromBlocks_inj]
      refine ⟨?_, ?_, ?_, ?_⟩ <;> module
    rw [hM, Matrix.charpoly_mul_comm, Matrix.mul_assoc, hQP, Matrix.mul_one,
      Matrix.charpoly_fromBlocks_zero₁₂]
  refine ⟨hc, fun μ => ?_⟩
  rw [hc]
  simp only [Polynomial.IsRoot.def, Polynomial.eval_mul, mul_eq_zero]
