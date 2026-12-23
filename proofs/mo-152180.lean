import OMAStatements.S_mo_152180
/-- Direct application of Mathlib's `Complex.Gamma_mul_Gamma_eq_betaIntegral`. -/
theorem OMA.solution : type_of% @OMA.S_mo_152180.main := by
  intro s t hs ht
  exact Complex.Gamma_mul_Gamma_eq_betaIntegral hs ht
