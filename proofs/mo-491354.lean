import OMAStatements.S_mo_491354

/-!
Source: https://mathoverflow.net/questions/491354
Credit: @Kay0k1

Algebraic obstruction to a unital DGA cobordism map: if a source generator has differential one and the target admits an augmentation annihilating boundaries, no such map exists. No geometric realization of a cobordism is asserted.
-/

theorem OMA.solution : type_of% @OMA.S_mo_491354.main := by
  rintro A B K _ _ _ d δ ε h ⟨x, hx⟩ ⟨F, hf⟩
  have e := h (F x)
  rw [← hf x, hx, map_one, map_one] at e
  exact one_ne_zero e
