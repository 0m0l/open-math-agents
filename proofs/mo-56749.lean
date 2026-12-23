import OMAStatements.S_mo_56749

theorem OMA.solution : type_of% @OMA.S_mo_56749.main := by
  intro m n t
  constructor
  · rintro ⟨a, b, ha, hb, rfl⟩
    omega
  · intro ht
    refine ⟨min t m, t - min t m, min_le_right _ _, by omega, by omega⟩
