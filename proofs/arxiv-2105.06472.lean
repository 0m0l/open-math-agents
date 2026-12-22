import OMAStatements.S_arxiv_2105_06472

theorem OMA.solution : type_of% @OMA.S_arxiv_2105_06472.main := by
  intro a b c d
  dsimp only
  intro hdet
  rw [Matrix.det_fin_two_of] at hdet
  have hinv : (!![1 + a, b; c, 1 + d] : Matrix (Fin 2) (Fin 2) ℝ)⁻¹ = !![1 + d, -b; -c, 1 + a] := by
    apply Matrix.inv_eq_left_inv
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two] <;> linarith
  refine ⟨?_, by linarith⟩
  rw [hinv]
  ext i j
  fin_cases i <;> fin_cases j <;> simp <;> ring
