import OMAStatements.S_mo_319418

theorem OMA.solution : type_of% @OMA.S_mo_319418.main := by
  refine ⟨{(0, 0), (0, 1), (1, 1), (1, 3), (2, 0), (3, 5), (4, 2), (4, 3), (5, 2), (5, 4)},
    by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
