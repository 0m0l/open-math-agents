import OMAStatements.S_mo_103888

theorem OMA.solution : type_of% @OMA.S_mo_103888.main := by
  simp only [Real.dist_eq]
  norm_num [abs_of_neg, abs_of_pos]
