import OMAStatements.S_oeis_a270088

theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a270088.main) := by
  rintro ⟨_, r, _⟩
  have : S_oeis_a270088.a 2 = 40 := by decide
  have := r 5 (by decide)
  grind
