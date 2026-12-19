import OMAStatements.S_oeis_a335411
import Mathlib

open PowerSeries in
theorem OMA.solution : type_of% @OMA.S_oeis_a335411.main := by
  rw [show ((1 - X) ^ 3 * (1 + X) ^ 2 * (1 - X + X ^ 2 - X ^ 3 + X ^ 4) *
      (1 + X + X ^ 2 + X ^ 3 + X ^ 4) : PowerSeries ℤ) =
      1 - X ^ 1 - X ^ 2 + X ^ 3 - X ^ 10 + X ^ 11 + X ^ 12 - X ^ 13 by ring]
  rw [show (X * (3 + 4 * X + 11 * X ^ 2 + 24 * X ^ 4 + 24 * X ^ 6 + 24 * X ^ 8 - 24 * X ^ 9 +
      45 * X ^ 10 + 20 * X ^ 11 - 11 * X ^ 12) : PowerSeries ℤ) =
      C 3 * X ^ 1 + C 4 * X ^ 2 + C 11 * X ^ 3 + C 24 * X ^ 5 + C 24 * X ^ 7 + C 24 * X ^ 9 -
      C 24 * X ^ 10 + C 45 * X ^ 11 + C 20 * X ^ 12 - C 11 * X ^ 13 by
    simp only [map_ofNat]; ring]
  ext n
  simp only [mul_sub, mul_add, mul_one, map_sub, map_add, coeff_mul_X_pow', coeff_mk,
    coeff_C_mul_X_pow, coeff_C]
  obtain h | ⟨m, rfl⟩ : n < 14 ∨ ∃ m, n = m + 14 :=
    if h : n < 14 then Or.inl h else Or.inr ⟨n - 14, by omega⟩
  · interval_cases n <;> simp [OMA.S_oeis_a335411.a]
  · simp only [OMA.S_oeis_a335411.a]
    have h1 : ¬ (m + 14 = 1) := by omega
    simp [show ¬ m + 14 = 2 by omega, show ¬ m + 14 = 3 by omega, show ¬ m + 14 = 5 by omega,
      show ¬ m + 14 = 7 by omega, show ¬ m + 14 = 9 by omega, show ¬ m + 14 = 10 by omega,
      show ¬ m + 14 = 11 by omega, show ¬ m + 14 = 12 by omega, show ¬ m + 14 = 13 by omega, h1,
      show m + 14 - 1 = m + 13 by omega, show m + 14 - 2 = m + 12 by omega,
      show m + 14 - 3 = m + 11 by omega, show m + 14 - 10 = m + 4 by omega,
      show m + 14 - 11 = m + 3 by omega, show m + 14 - 12 = m + 2 by omega,
      show m + 14 - 13 = m + 1 by omega]
    ring
