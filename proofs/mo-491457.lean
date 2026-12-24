import OMAStatements.S_mo_491457

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_491457.main) := by
  intro h
  have e : (⟨-1, 2⟩ : GaussianInt) = ⟨-1, -2⟩ :=
    (h 5 (by decide) (by decide)).unique
      ⟨by decide, ⟨⟨0, 1⟩, by decide⟩⟩
      ⟨by decide, ⟨⟨-1, 0⟩, by decide⟩⟩
  exact absurd e (by decide)
