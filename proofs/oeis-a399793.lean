import OMAStatements.S_oeis_a399793

-- n = 13: {1, 2, 9, 10, 11, 12, 13} is a bad set of size 7 > 13 / 2 = 6.
theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a399793.main) := fun h =>
  absurd ((h 13 le_rfl).2 (show 7 ∈ _ from ⟨{1, 2, 9, 10, 11, 12, 13}, by decide,
    fun ⟨f, hf, s⟩ => by simp [abs_le] at hf s; omega, by decide⟩)) (by decide)
