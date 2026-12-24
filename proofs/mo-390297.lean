import OMAStatements.S_mo_390297

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_390297.main) := by
  intro h
  exact h ⟨4, 7, 2, 5, 3, 6, by decide, by decide, by decide, by decide⟩
