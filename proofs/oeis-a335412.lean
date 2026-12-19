import OMAStatements.S_oeis_a335412

open OMA.S_oeis_a335412
open PowerSeries

theorem oeis_a335412_rhs :
    (3 * X * (1 + 3 * X + 8 * X ^ 2 + 2 * X ^ 3 + 14 * X ^ 4 + 2 * X ^ 5 + 14 * X ^ 6 + 2 * X ^ 7 + 14 * X ^ 8 - 10 * X ^ 9 + 25 * X ^ 10 + 11 * X ^ 11 - 6 * X ^ 12) : PowerSeries ℤ)
    = C (3:ℤ) * X ^ 1 + C 9 * X ^ 2 + C 24 * X ^ 3 + C 6 * X ^ 4 + C 42 * X ^ 5 + C 6 * X ^ 6 + C 42 * X ^ 7 + C 6 * X ^ 8
      + C 42 * X ^ 9 - C 30 * X ^ 10 + C 75 * X ^ 11 + C 33 * X ^ 12 - C 18 * X ^ 13 := by
  simp only [map_ofNat]
  ring

theorem oeis_a335412_den :
    ((1 - X) ^ 3 * (1 + X) ^ 2 * (1 - X + X ^ 2 - X ^ 3 + X ^ 4) * (1 + X + X ^ 2 + X ^ 3 + X ^ 4) : PowerSeries ℤ)
    = 1 - X ^ 1 - X ^ 2 + X ^ 3 - X ^ 10 + X ^ 11 + X ^ 12 - X ^ 13 := by
  ring

theorem OMA.solution : type_of% @OMA.S_oeis_a335412.main := by
  rw [oeis_a335412_rhs, oeis_a335412_den]
  ext n
  simp only [mul_sub, mul_add, mul_one, map_sub, map_add, coeff_mul_X_pow', coeff_mk,
    coeff_C]
  rcases lt_or_ge n 14 with h | h
  · interval_cases n <;> simp [a]
  · obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le h
    have e0 : 14 + m = m + 14 := by omega
    simp [e0, a]
    ring
