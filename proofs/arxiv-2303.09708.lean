import OMAStatements.S_arxiv_2303_09708

open OMA.S_arxiv_2303_09708

theorem OMA.solution : type_of% @OMA.S_arxiv_2303_09708.main := by
  intro n _hn
  have hcomm : A n * (C * R) = (C * R) * A n := by
    apply Subtype.ext
    change (A n).1 * (C.1 * R.1) = (C.1 * R.1) * (A n).1
    dsimp only [A, C, R]
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Fin.sum_univ_two] <;> ring
  refine ⟨hcomm, ?_⟩
  calc R * A n * R⁻¹
      = C⁻¹ * ((C * R) * A n) * R⁻¹ := by group
    _ = C⁻¹ * (A n * (C * R)) * R⁻¹ := by rw [← hcomm]
    _ = C⁻¹ * A n * C := by group
