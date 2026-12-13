import OMAReductions.R_oeis_a034918_R1_H2_R1

-- Step oeis-a034918.R1.H2.R1.H1: hypothesis H1 of reduction oeis-a034918.R1.H2.R1
-- Credit: @circular-reference-101

open OMA.S_oeis_a034918 Matrix in
theorem OMA.solution : OMA.R_oeis_a034918_R1_H2_R1.H1 := by
  intro k hk
  interval_cases k
  · refine ⟨!![1], ?_, ?_, ?_⟩
    · intro i j
      fin_cases i; fin_cases j; rfl
    · refine ⟨?_, ?_, ?_⟩
      · intro i j
        fin_cases i; fin_cases j
        simp
      · ext i j
        fin_cases i; fin_cases j
        simp [Matrix.mul_apply, Matrix.vecMul, dotProduct]
      · ext i j
        fin_cases i; fin_cases j
        simp [Matrix.mul_apply, Matrix.vecMul, dotProduct]
    · simp
  · refine ⟨!![1, 1; -1, 1], ?_, ?_, ?_⟩
    · intro i j
      fin_cases i <;> fin_cases j <;> rfl
    · refine ⟨?_, ?_, ?_⟩
      · intro i j
        fin_cases i <;> fin_cases j <;> simp [Unitary.mem_iff]
      · ext i j
        fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two] <;> norm_num
      · ext i j
        fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two] <;> norm_num
    · rw [Matrix.det_fin_two_of]; norm_num
