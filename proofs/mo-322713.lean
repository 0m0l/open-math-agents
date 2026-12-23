import OMAStatements.S_mo_322713

theorem OMA.solution : type_of% @OMA.S_mo_322713.main := by
  intro T hsym
  have h10 : T 1 0 = T 0 1 := by
    have h := congr_fun (congr_fun hsym 0) 1
    simpa [Matrix.transpose_apply] using h
  dsimp only
  constructor
  · rw [Matrix.det_fin_two, h10]
    push_cast
    have hi : Complex.I ^ 2 = -1 := Complex.I_sq
    linear_combination -((T 0 1 : ℂ) ^ 2 / 4) * hi
  · rw [Matrix.det_fin_two, Matrix.trace_fin_two, Fin.sum_univ_two, Fin.sum_univ_two, Fin.sum_univ_two, h10]
    ring
