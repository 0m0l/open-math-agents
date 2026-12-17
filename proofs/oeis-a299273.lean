import OMAStatements.S_oeis_a299273

open PowerSeries OMA.S_oeis_a299273 Finset

theorem OMA.solution : type_of% @OMA.S_oeis_a299273.main := by
  have h := (eq_mul_inv_iff_mul_eq (by simp)).1 (ext fun n ↦ (by
    cases n <;> simp [a, coeff_succ_mul_X, range_add_one] : coeff n (mk a - mk a * X) = A299272 n))
  use by grind, fun | n + 7, _ => ?_
  have t := congr(coeff (n + 9) ($h * X ^ 2))
  ring_nf at t
  simp [← map_ofNat C, coeff_mul_X_pow'] at t
  grind
