import OMAStatements.S_oeis_a287191
open OMA.S_oeis_a287191 PowerSeries

theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a287191.main) := by
  intro h
  let f := PowerSeries.mk a
  have hp : (1 : ℤ) • (f * X ^ 0) + (-101 : ℤ) • (f * X ^ 2) + (100 : ℤ) • (f * X ^ 4) =
      (1 : ℤ) • X ^ 0 + (1 : ℤ) • X ^ 1 + (-101 : ℤ) • X ^ 2 + (10 : ℤ) • X ^ 3 +
      (11100 : ℤ) • X ^ 4 + (-11000 : ℤ) • X ^ 6 := by
    convert h.1 using 1 <;> simp only [f, zsmul_eq_mul] <;> push_cast <;> ring
  have hc := congrArg (coeff 6) hp
  simp only [f, map_add, map_zsmul, coeff_mul_X_pow', coeff_X_pow, coeff_mk] at hc
  have hr := h.2.2
  grind
