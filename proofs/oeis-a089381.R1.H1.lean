import OMAReductions.R_oeis_a089381_R1

/-- For each of the thirty starting values, the third and fifth iterates coincide. -/
theorem OMA.solution : OMA.R_oeis_a089381_R1.H1 := by
  intro k hk₁ hk₃₀
  refine ⟨3, 2, by decide, ?_⟩
  interval_cases k <;> decide
