import OMAStatements.S_mo_439793

theorem OMA.solution : type_of% @OMA.S_mo_439793.main := by
  rintro ⟨A, hA⟩
  have key : ∀ A : Matrix (Fin 2) (Fin 4) (ZMod 2),
      (∀ i j : Fin 4, i ≠ j → A.col i ≠ 0 ∧ A.col i ≠ A.col j) → False := by
    decide +kernel
  apply key A
  intro i j hij
  have h := hA i j hij
  refine ⟨fun h0 => h.ne_zero (i := 0) (by simpa using h0), fun he => ?_⟩
  have := h.injective (a₁ := 0) (a₂ := 1) (by simpa using he)
  exact absurd this (by decide)
