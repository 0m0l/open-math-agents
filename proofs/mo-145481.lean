import OMAStatements.S_mo_145481

theorem OMA.solution : type_of% @OMA.S_mo_145481.main := by
  intro f U hU hne hf
  exact Complex.exists_mem_frontier_isMaxOn_norm hU hne hf
