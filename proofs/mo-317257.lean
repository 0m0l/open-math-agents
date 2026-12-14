import OMAStatements.S_mo_317257

open OMA.S_mo_317257

theorem OMA.solution : type_of% @OMA.S_mo_317257.main := by
  refine ⟨?_, ?_, ?_⟩ <;> apply Matrix.ext <;> intro i j <;>
    simp only [Matrix.sub_apply, Matrix.neg_apply, Matrix.smul_apply, Matrix.mul_apply,
      Fin.sum_univ_two] <;>
    fin_cases i <;> fin_cases j <;> norm_num [L, Λ, H, nsmul_eq_mul]
