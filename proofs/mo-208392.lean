import OMAStatements.S_mo_208392

theorem OMA.solution : type_of% @OMA.S_mo_208392.main := by
  intro n A
  exact ⟨A.det_eq_prod_roots_charpoly, A.trace_eq_sum_roots_charpoly⟩
