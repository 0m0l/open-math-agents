import OMAStatements.S_oeis_a238938

theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a238938.main) := by
  intro h
  have h := (Set.ext_iff.mp h (2 ^ 72)).mp ⟨⟨72, rfl⟩, by decide +kernel⟩
  exact absurd h (by decide +kernel)
