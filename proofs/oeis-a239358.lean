import OMAStatements.S_oeis_a239358

open OMA.S_oeis_a239358 PowerSeries in
theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a239358.main) := by
  rintro ⟨h,r⟩
  generalize a = f at h r
  have c := congrArg (coeff 6) h
  simp [mul_sub, mul_add, ← map_ofNat C, ← mul_assoc, mul_comm _ (C _),
    coeff_X, pow_succ] at c
  have d := r 6 (by decide)
  qify at d
  norm_num at d
  linarith
