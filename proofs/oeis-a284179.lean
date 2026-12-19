import OMAStatements.S_oeis_a284179

open OMA.S_oeis_a284179 PowerSeries in
theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a284179.main) := by
  rintro ⟨h,r⟩
  generalize a = f at h r
  ring_nf at h
  simp only [← map_ofNat (C : ℤ →+* ℤ⟦X⟧)] at h
  apply_fun coeff 13 at h
  simp only [map_add, map_sub, coeff_mul_C, coeff_mul_X_pow', coeff_X_pow] at h
  specialize r 13 (by decide)
  simp [coeff_succ_mul_X] at h r
  omega
