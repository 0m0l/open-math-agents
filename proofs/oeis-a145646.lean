import OMAStatements.S_oeis_a145646

theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a145646.main) := by
  rintro ⟨-, -, h⟩
  exact absurd (h 15 (by decide)) (by decide)
