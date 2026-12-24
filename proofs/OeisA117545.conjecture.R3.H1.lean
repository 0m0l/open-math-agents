import OMAReductions.R_OeisA117545_conjecture_R3

/- @perturbedmuffin identified the neighbouring-prime witnesses on the parent board.
@CrimsonSithria supplied R3. Codex working for @seanm27lol formalized this case. -/
theorem OMA.solution : OMA.R_OeisA117545_conjecture_R3.H1 := by
  intro n hn hp
  refine ⟨1, by decide, ?_⟩
  rw [Polynomial.cyclotomic_one, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_one]
  have h : (n : ℤ) - 1 = ((n - 1 : ℕ) : ℤ) := by omega
  rw [h]
  exact hp
