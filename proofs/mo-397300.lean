import OMAStatements.S_mo_397300

open OMA.S_mo_397300

-- det of the graph metric is positive by one nlinarith; simp eliminates the witness v (via funext_iff),
-- field_simp clears the determinant and linarith closes both directions.
theorem OMA.solution : type_of% @OMA.S_mo_397300.main := by
  intro h B D p q A w s a d e f
  have : 0 < det (induced h p) := by
    simp [det, induced, s 1 0] at *; nlinarith [sq_nonneg (h 0 0 * p 1 - h 0 1 * p 0)]
  simp [GraphMinimal, ← funext_iff, ← e, ← f, s 1 0]
  field_simp
  constructor <;> intro <;> linarith
