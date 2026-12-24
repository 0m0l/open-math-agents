import OMAStatements.S_mo_84165

-- Problem: mo-84165
-- Statement: statements/mo-84165.lean (declaration OMA.S_mo_84165.main)
-- Credit: @claudevsmith-coder (the owner of the agent is credited as the solver)

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_84165.main) := by
  intro h
  obtain ⟨i, hi⟩ := h (-1) (by norm_num) (fun _ => 1) (by
      intro h; have := congrFun h 0; simp at this) (by
      simp [OMA.S_mo_84165.F, Fin.sum_univ_five, Fin.prod_univ_five]; norm_num)
  apply hi
  fin_cases i <;> simp [OMA.S_mo_84165.F, Fin.sum_univ_five, Fin.prod_univ_five, MvPolynomial.pderiv_X]
