import OMAStatements.S_mo_460581

theorem OMA.solution : type_of% @OMA.S_mo_460581.main := by
  intro a b h P
  have hPP : P * P = P := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [P, Matrix.mul_apply, Fin.sum_univ_two]
    · linear_combination a ^ 2 * h
    · linear_combination a * b * h
    · linear_combination a * b * h
    · linear_combination b ^ 2 * h
  refine ⟨?_, by rw [hPP, hPP, sub_self], fun v => ?_⟩
  · ext i j
    fin_cases i <;> fin_cases j <;> simp [P, mul_comm]
  · simp [P, Fin.sum_univ_two]
    nlinarith [sq_nonneg (a * v 0 + b * v 1)]
