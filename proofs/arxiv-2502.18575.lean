import OMAStatements.S_arxiv_2502_18575
open OMA.S_arxiv_2502_18575

theorem OMA.solution : type_of% @OMA.S_arxiv_2502_18575.main := by
  intro s
  dsimp only
  have h₂ : 1 + s ^ 2 ≠ 0 := by positivity
  have h₃ : 1 + s ^ 2 + (s ^ 2) ^ 2 ≠ 0 := by positivity
  constructor
  · rw [div_eq_iff h₂]
    simp [Matrix.trace, Matrix.diag, pow_succ,
      Matrix.mul_apply, Fin.sum_univ_succ, fundamentalGenerator]
    ring
  · rw [div_eq_iff h₃]
    simp [Matrix.trace, Matrix.diag, pow_succ,
      Matrix.mul_apply, Fin.sum_univ_succ, adjointGenerator]
    ring
