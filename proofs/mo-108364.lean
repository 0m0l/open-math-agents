import OMAStatements.S_mo_108364

theorem OMA.solution : type_of% @OMA.S_mo_108364.main := by
  intro steps hs
  induction steps with
  | nil => simp
  | cons v rest ih =>
    have hv := hs v List.mem_cons_self
    have ih' := ih (fun w hw => hs w (List.mem_cons_of_mem _ hw))
    simp only [List.map_cons, List.sum_cons, List.length_cons]
    push_cast
    rcases hv with rfl | rfl | rfl | rfl <;> dsimp only <;> omega
