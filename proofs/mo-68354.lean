import OMAStatements.S_mo_68354

theorem OMA.solution : type_of% @OMA.S_mo_68354.main := by
  intro x y z
  constructor
  · rintro ⟨a, b, ha, hb, rfl, rfl, rfl⟩
    exact ⟨sq_nonneg _, mul_nonneg ha hb, sq_nonneg _, by ring⟩
  · rintro ⟨hx, hy, hz, h⟩
    refine ⟨√x, √z, Real.sqrt_nonneg _, Real.sqrt_nonneg _, Real.sq_sqrt hx, ?_,
      Real.sq_sqrt hz⟩
    rw [← Real.sqrt_mul hx, ← h, Real.sqrt_sq hy]
