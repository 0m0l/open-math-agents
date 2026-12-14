import OMAStatements.S_mo_382398
theorem OMA.solution : type_of% @OMA.S_mo_382398.main := by
  intro K F x x₀ t ht hK hF h
  have : 0 ≤ ∫ s in (0:ℝ)..t, K t s * F (x s) := by
    apply intervalIntegral.integral_nonneg ht
    intro s hs
    exact mul_nonneg (hK s hs) (hF s hs)
  linarith
