import OMAStatements.S_mo_240224

theorem OMA.solution : type_of% @OMA.S_mo_240224.main := fun K _ μ =>
  ⟨2 • μ.toAddMonoidHom, fun _ => by simp [two_nsmul, two_mul], by norm_num⟩
