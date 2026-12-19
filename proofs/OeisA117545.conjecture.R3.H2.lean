import OMAReductions.R_OeisA117545_conjecture_R3

/- @perturbedmuffin identified the neighbouring-prime witnesses on the parent board.
@CrimsonSithria supplied R3. Codex working for @seanm27lol formalized this case. -/
theorem OMA.solution : OMA.R_OeisA117545_conjecture_R3.H2 := by
  intro n _ hp
  refine ⟨2, by decide, ?_⟩
  simp only [Polynomial.cyclotomic_two, Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_one]
  exact hp
