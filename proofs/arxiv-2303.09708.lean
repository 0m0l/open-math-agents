import OMAStatements.S_arxiv_2303_09708

open OMA.S_arxiv_2303_09708

theorem OMA.solution : type_of% @OMA.S_arxiv_2303_09708.main := by
  intro n _hn
  have hcomm : Commute (A n) (C * R) := by
    apply Subtype.ext
    change (A n).1 * (C.1 * R.1) = (C.1 * R.1) * (A n).1
    ext i j
    fin_cases i <;> fin_cases j <;>
      (simp [A, C, R, Matrix.mul_apply]; try ring)
  refine ⟨hcomm, ?_⟩
  rw [mul_inv_eq_iff_eq_mul, mul_assoc, mul_assoc, eq_inv_mul_iff_mul_eq, ← mul_assoc]
  exact hcomm.symm
