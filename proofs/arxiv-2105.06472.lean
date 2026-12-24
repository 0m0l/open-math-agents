import OMAStatements.S_arxiv_2105_06472

open OMA.S_arxiv_2105_06472

theorem OMA.solution : type_of% @OMA.S_arxiv_2105_06472.main := by
  intro a b c d
  dsimp only
  intro h
  constructor
  · rw [Matrix.inv_def, h, Ring.inverse_one, one_smul, Matrix.adjugate_fin_two_of]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Matrix.one_apply] <;> ring
  · rw [Matrix.det_fin_two_of] at h
    linear_combination h
