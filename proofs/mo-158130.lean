import OMAStatements.S_mo_158130

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_158130.main) := by
  intro separates
  obtain ⟨φ, _, hne⟩ := separates 1 0 one_ne_zero rfl
  exact hne (by rw [neg_zero])
