import OMAReductions.R_oeis_a351494_R1

-- Step oeis-a351494.R1.H1
/-! If n x² + 2x − 1 = 0 then (nx + 1)² = n(nx² + 2x) + 1 = n + 1, so n + 1 is a rational square,
hence a square of a natural number. -/

theorem OMA.solution : OMA.R_oeis_a351494_R1.H1 := by
  intro n hn hsq x hx
  apply hsq
  have h : ((n + 1 : ℕ) : ℚ) = (n * x + 1) * (n * x + 1) := by
    push_cast; linear_combination (-(n : ℚ)) * hx
  have : IsSquare ((n + 1 : ℕ) : ℚ) := ⟨_, h⟩
  exact_mod_cast this
