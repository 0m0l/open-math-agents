import OMAStatements.S_oeis_a063520

theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a063520.main) :=
  fun h => ((h 2 (by decide)).mp ⟨8, 3, 1, by decide, by decide, by decide, by decide⟩).1 rfl
