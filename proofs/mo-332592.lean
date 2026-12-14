import OMAStatements.S_mo_332592

theorem OMA.solution : type_of% @OMA.S_mo_332592.main := by
  intro a ε ha ha1 hε E
  have hE : E = Set.Icc 0 (min 1 (a + ε)) := by
    ext x
    simp only [E, Set.mem_setOf_eq, Set.mem_Icc, le_min_iff]
    constructor
    · rintro ⟨⟨hx0, hx1⟩, y, ⟨hy0, hya⟩, hxy⟩
      exact ⟨hx0, hx1, by linarith [(abs_le.mp hxy).2]⟩
    · rintro ⟨hx0, hx1, hxa⟩
      refine ⟨⟨hx0, hx1⟩, min x a, ⟨le_min hx0 ha, min_le_right _ _⟩, ?_⟩
      rcases le_total x a with h | h
      · rw [min_eq_left h, sub_self, abs_zero]
        exact hε
      · rw [min_eq_right h, abs_of_nonneg (by linarith)]
        linarith
  refine ⟨hE, ?_⟩
  rw [hE, Real.volume_Icc, sub_zero]
