import OMAStatements.S_arxiv_1907_01594

open OMA.S_arxiv_1907_01594

theorem OMA.solution : type_of% @OMA.S_arxiv_1907_01594.main := by
  intro t row ht hrow
  constructor
  · ext ⟨i, j⟩
    fin_cases i <;> fin_cases j <;>
      simp [basisOperator, e0, e1, e2, e3, Matrix.mulVec, dotProduct,
        Fintype.sum_prod_type, Fin.sum_univ_two, ht] <;> ring
  · ext ⟨i, j⟩
    fin_cases i <;> fin_cases j <;>
      simp [basisOperator, e0, e1, e2, e3, Matrix.vecMul, dotProduct,
        Fintype.sum_prod_type, Fin.sum_univ_two, hrow] <;> ring
