import OMAStatements.S_mo_335417
theorem OMA.solution : type_of% @OMA.S_mo_335417.main := by
  intro n x y next D
  refine ⟨⟨|D|, ?_⟩, ?_⟩
  · push_cast; rfl
  · intro h
    have h2 : (3 : ℚ) * (|D| : ℤ) = 2 := by
      push_cast
      linarith
    have h3 : (3 : ℤ) * |D| = 2 := by exact_mod_cast h2
    omega
