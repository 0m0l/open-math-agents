import OMAStatements.S_oeis_a005379

open OMA.S_oeis_a005379 PowerSeries in
theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a005379.main) := by
  intro h
  ring_nf at h
  apply_fun coeff 34 at h
  simp only [map_add, map_sub, coeff_mul_X_pow', coeff_succ_mul_X, coeff_X_pow, gf, coeff_mk] at h
  revert h
  decide +kernel
