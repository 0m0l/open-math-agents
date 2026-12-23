import OMAStatements.S_mo_429175

theorem OMA.solution : type_of% @OMA.S_mo_429175.main := by
  intro A B
  let x : Fin 3 → ℚ := ![1, 0, 0]
  have hx : x ≠ 0 := by
    intro h
    have h0 := congr_fun h 0
    simp [x] at h0
  by_cases hA : A 0 0 = 0
  · refine ⟨1, 0, Or.inl one_ne_zero, x, hx, ?_⟩
    simp [x, Fin.sum_univ_three, hA]
  · refine ⟨B 0 0, A 0 0, Or.inr hA, x, hx, ?_⟩
    simp [x, Fin.sum_univ_three]
    ring
