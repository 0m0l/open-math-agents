import OMAStatements.S_mo_386620
open OMA.S_mo_386620

theorem OMA.solution : type_of% @OMA.S_mo_386620.main := by
  constructor
  · intro A B C
    simp [omega, Matrix.trace, Matrix.mul_apply, Fin.sum_univ_succ]
    <;> ring_nf <;> simp
  · refine ⟨!![0,1,0;0,0,0;0,0,0], !![0,0,0;0,0,1;0,0,0], !![0,0,0;0,0,0;1,0,0], ?_⟩
    norm_num [omega, Matrix.trace, Matrix.mul_apply, Fin.sum_univ_succ]