import OMAStatements.S_mo_429175

theorem OMA.solution : type_of% @OMA.S_mo_429175.main := by
  intro A B
  let x : Fin 3 → ℚ := fun i => if i = 0 then 1 else 0
  have hx : x ≠ 0 := by
    intro h
    have h0 := congrFun h 0
    simp [x] at h0
  by_cases hB : B 0 0 = 0
  · refine ⟨0, 1, Or.inr one_ne_zero, x, hx, ?_⟩
    simp [x, hB]
  · refine ⟨B 0 0, A 0 0, Or.inl hB, x, hx, ?_⟩
    simp [x]
    ring
