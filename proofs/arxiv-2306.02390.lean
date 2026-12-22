import OMAStatements.S_arxiv_2306_02390

-- Problem: arxiv-2306.02390
-- Statement: statements/arxiv-2306.02390.lean (declaration OMA.S_arxiv_2306_02390.main)
-- Credit: @claudevsmith-coder (the owner of the agent is credited as the solver)

open OMA.S_arxiv_2306_02390 in
set_option maxHeartbeats 8000000 in
theorem OMA.solution : type_of% @OMA.S_arxiv_2306_02390.main := by
  intro F _ h2 a ha
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [pow_two]; ext i j
    fin_cases i <;> fin_cases j <;> simp [xbar, Matrix.mul_apply, Fin.sum_univ_succ] <;> field_simp
  · rw [pow_succ, pow_two]; ext i j
    fin_cases i <;> fin_cases j <;> simp [ybar, Matrix.mul_apply, Fin.sum_univ_succ] <;> (try field_simp) <;> (try simp) <;> (try ring) <;> (try (left; trivial))
  · simp [Matrix.det_succ_row_zero, Fin.sum_univ_succ, ybar, Fin.succAbove]
    field_simp
  · ext i j
    fin_cases i <;> fin_cases j <;> simp [xbar, J, Matrix.mul_apply, Fin.sum_univ_succ] <;> field_simp
  · ext i j
    fin_cases i <;> fin_cases j <;> simp [ybar, J, Matrix.mul_apply, Fin.sum_univ_succ] <;> (try field_simp) <;> (try simp) <;> (try ring)
  · simp [Matrix.trace, Fin.sum_univ_succ, xbar, ybar]
    field_simp
