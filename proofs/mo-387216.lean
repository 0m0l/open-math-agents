import OMAStatements.S_mo_387216

open OMA.S_mo_387216 Complex

theorem OMA.solution : type_of% @OMA.S_mo_387216.main := by
  have table : PY * PX = (-I) • PZ ∧ PX * PZ = (-I) • PY ∧ PZ * PZ = PI ∧
      PX * PY = I • PZ ∧ PY * PZ = I • PX ∧ PX * PI = PX ∧ PY * PY = PI := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
      ext i j <;> fin_cases i <;> fin_cases j <;>
      simp [PX, PY, PZ, PI, Matrix.mul_apply, Fin.sum_univ_two]
  obtain ⟨a,b,c,d,e,f,g⟩ := table
  simp only [str3, ← Matrix.mul_kronecker_mul, a, b, c, d, e, f, g,
    Matrix.smul_kronecker, Matrix.kronecker_smul, smul_smul]
  simp
