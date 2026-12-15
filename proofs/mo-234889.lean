import OMAStatements.S_mo_234889

open OMA.S_mo_234889

theorem OMA.solution : type_of% @OMA.S_mo_234889.main := by
  intro P _
  unfold delta colSum rowSum
  simp [add_sub_add_left_eq_sub, add_sub_add_right_eq_sub]
