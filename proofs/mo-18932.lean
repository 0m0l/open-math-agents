import OMAStatements.S_mo_18932
/-- Multiplicativity of `Ideal.absNorm` (a monoid-with-zero hom). -/
theorem OMA.solution : type_of% @OMA.S_mo_18932.main := by
  intro S _ _ _ _ I J
  exact map_mul Ideal.absNorm I J
