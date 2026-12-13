import OMAStatements.S_oeis_a356837
import Mathlib
namespace OMA.S_oeis_a356837
open PowerSeries
theorem key (c : ℤ) (k n : ℕ) : coeff n (PowerSeries.mk a * (C c * X^k)) = if k ≤ n then c * a (n-k) else 0 := by
  have : PowerSeries.mk a * (C c * X^k) = C c * (PowerSeries.mk a * X^k) := by ring
  rw [this, coeff_C_mul, coeff_mul_X_pow']
  by_cases h : k ≤ n <;> simp [h, coeff_mk]
theorem sol_aux : PowerSeries.mk a * ((X - 1) * (-X ^ 6 + 12 * X ^ 5 + X ^ 4 + 30 * X ^ 3 + X ^ 2 + 12 * X - 1)) = ((X + 1) * (X ^ 6 + 6 * X ^ 5 + 5 * X ^ 4 + 18 * X ^ 3 + 5 * X ^ 2 + 6 * X + 1) : PowerSeries ℤ) := by
  have hD : ((X - 1) * (-X ^ 6 + 12 * X ^ 5 + X ^ 4 + 30 * X ^ 3 + X ^ 2 + 12 * X - 1) : PowerSeries ℤ) = C 1 * X^0 + C (-13) * X^1 + C 11 * X^2 + C (-29) * X^3 + C 29 * X^4 + C (-11) * X^5 + C 13 * X^6 + C (-1) * X^7 := by
    simp only [map_ofNat, map_neg, map_one]; ring
  have hN : ((X + 1) * (X ^ 6 + 6 * X ^ 5 + 5 * X ^ 4 + 18 * X ^ 3 + 5 * X ^ 2 + 6 * X + 1) : PowerSeries ℤ) = C 1 * X^0 + C 7 * X^1 + C 11 * X^2 + C 23 * X^3 + C 23 * X^4 + C 11 * X^5 + C 7 * X^6 + C 1 * X^7 := by
    simp only [map_ofNat, map_one]; ring
  rw [hD, hN]
  ext n
  simp only [mul_add, map_add, key, coeff_C_mul, coeff_X_pow]
  rcases n with _|_|_|_|_|_|_|_|n
  rotate_left 8
  · have h : a (n+8) = 13 * a (n + 7) - 11 * a (n + 6) + 29 * a (n + 5) - 29 * a (n + 4) + 11 * a (n + 3) - 13 * a (n + 2) + a (n + 1) := by rw [a]
    simp only [Nat.add_assoc, Nat.reduceAdd] at h ⊢
    simp [Nat.add_sub_cancel_left]
    omega
  all_goals simp [a, coeff_C_mul, coeff_X_pow]
  all_goals omega
end OMA.S_oeis_a356837
theorem OMA.solution : type_of% @OMA.S_oeis_a356837.main := OMA.S_oeis_a356837.sol_aux
