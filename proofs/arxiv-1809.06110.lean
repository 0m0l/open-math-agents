import OMAStatements.S_arxiv_1809_06110

open OMA.S_arxiv_1809_06110

theorem OMA.solution : type_of% @OMA.S_arxiv_1809_06110.main := by
  intro Q hS hT hc
  obtain ⟨c, hc⟩ := hc
  have e : ∀ i j, (35 : ℝ) • (firstProjection * Q * firstProjection) i j -
        (10 : ℝ) • (firstProjection * Q) i j - (10 : ℝ) • (Q * firstProjection) i j +
        (2 : ℝ) • Q i j = (c • (1 : Matrix (Fin 3) (Fin 3) ℝ)) i j := by
    intro i j
    have := congrFun (congrFun hc i) j
    simpa using this
  have h00 := e 0 0
  have h01 := e 0 1
  have h02 := e 0 2
  have h10 := e 1 0
  have h11 := e 1 1
  have h12 := e 1 2
  have h20 := e 2 0
  have h21 := e 2 1
  have h22 := e 2 2
  simp [firstProjection, Matrix.mul_apply, Fin.sum_univ_three, Matrix.diagonal,
    Matrix.one_apply] at h00 h01 h02 h10 h11 h12 h20 h21 h22
  rw [Matrix.trace_fin_three] at hT
  ext i j
  fin_cases i <;> fin_cases j <;> simp <;> linarith
