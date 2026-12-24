import OMAStatements.S_mo_322037

open OMA.S_mo_322037 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_322037.main) := by
  push Not
  refine ⟨5, 4, by decide, by decide, ![0, 0, 0, 1/2, 1/2], ?_, ?_, ?_⟩
  · intro i
    fin_cases i <;> norm_num
  all_goals norm_num [quadratic, Fin.sum_univ_succ, Finset.sum_range_succ]
