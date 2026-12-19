import OMAStatements.S_oeis_a185095

open OMA.S_oeis_a185095

theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a185095.main) := by
  intro h
  have he := h.1 2 0 (by norm_num)
  have hr : R 2 0 = 2 := by
    unfold R row term
    rw [PowerSeries.coeff_zero_eq_constantCoeff_apply, map_mul,
      PowerSeries.constantCoeff_inv]
    norm_num [Finset.sum_range_succ, map_add, map_mul, map_pow,
      PowerSeries.constantCoeff_C, PowerSeries.constantCoeff_X, map_ofNat]
  rw [hr] at he
  norm_num at he
