import OMAStatements.S_mo_488086

open OMA.S_mo_488086

theorem OMA.solution : type_of% @OMA.S_mo_488086.main := by
  intro k l r m _ _ _ f g n
  simp only [U, bracket, OMA.S_mo_488086.translate, Dpow, map_smul, map_sum, PowerSeries.coeff_mk,
    PowerSeries.coeff_mul, smul_eq_mul, mul_assoc, Finset.sum_mul]
