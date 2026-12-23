import OMAStatements.S_mo_445293

open OMA.S_mo_445293

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_445293.main) := by
  intro h
  let A : Mat ℝ := !![0, -1; 1, 0]
  let B : Mat ℝ := !![0, 1; -1, 0]
  let U : Mat ℤ := !![0, 1; 1, 0]
  have hA : A * A = -1 := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [A, Matrix.mul_apply, Fin.sum_univ_two]
  have hB : B * B = -1 := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [B, Matrix.mul_apply, Fin.sum_univ_two]
  have hU : SameModuliPoint A B := by
    refine ⟨U, Or.inr ?_, ?_⟩
    · simp [U, Matrix.det_fin_two]
    · ext i j
      fin_cases i <;> fin_cases j <;> simp [A, B, U, Matrix.mul_apply, Fin.sum_univ_two]
  have hEq := congrFun (congrFun (h A B hA hB hU) (Sum.inr 0)) (Sum.inr 1)
  norm_num [ProductJ, A, B] at hEq
