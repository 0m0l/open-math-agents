import OMAStatements.S_mo_510485

open OMA.S_mo_510485 MvPolynomial

theorem OMA.solution : type_of% @OMA.S_mo_510485.main := by
  unfold lhs newVariable coefficient
  intro h
  let ⟨_, _, _, h⟩ := h 1 2 6480 0 0 (by simp) (by simp) (X 0 ^ 2) (X 0 * X 2) (by simp)
    (by grw [totalDegree_mul]; simp)
  simp at h
  grind [h 0, h 1, h (-1), h (-80)]
