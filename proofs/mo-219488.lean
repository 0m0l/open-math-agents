import OMAStatements.S_mo_219488

open OMA.S_mo_219488

theorem OMA.solution : type_of% @OMA.S_mo_219488.main := by
  intro a b d
  simp only [Fin.sum_univ_two, Matrix.sub_apply, Matrix.mul_apply]
  norm_num [symmetricMatrix, ones]
  ring
