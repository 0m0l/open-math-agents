import OMAStatements.S_mo_446179

theorem OMA.solution : type_of% @OMA.S_mo_446179.main := by
  intro p q r s
  refine ⟨?_, ?_, ?_⟩
  · constructor
    · intro h
      have h1 := h 1 0 0 1
      have h2 := h 0 1 1 0
      simp only [Prod.mk.injEq] at h1 h2
      constructor <;> linarith
    · rintro ⟨rfl, rfl⟩ a b c d
      ext <;> dsimp <;> ring
  · intro a b
    constructor
    · intro h
      have h1 := h 0 1
      have h2 := h 1 0
      constructor <;> linarith
    · rintro ⟨rfl, rfl⟩ c d
      ring
  · intro a b
    ext <;> dsimp <;> ring
