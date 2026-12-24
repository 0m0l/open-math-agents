import OMAStatements.S_oeis_a101348
import Mathlib

open OMA.S_oeis_a101348 PowerSeries

theorem OMA.solution : type_of% @OMA.S_oeis_a101348.main := by
  have hD : ((1 - X) ^ 2 * (1 + X ^ 2) ^ 2 * (1 + X + X ^ 2) * (1 - X ^ 2 + X ^ 4) ^ 2 :
      PowerSeries ℤ) = 1 - X ^ 1 - X ^ 3 + X ^ 4 + X ^ 6 + X ^ 6 - X ^ 7 - X ^ 7 - X ^ 9 - X ^ 9
        + X ^ 10 + X ^ 10 + X ^ 12 - X ^ 13 - X ^ 15 + X ^ 16 := by ring
  have hN : (X * (1 + X ^ 2 - X ^ 3 - 2 * X ^ 4 + 2 * X ^ 5 - X ^ 6 + 2 * X ^ 7 - X ^ 8 + X ^ 9) :
      PowerSeries ℤ) = X ^ 1 + X ^ 3 - X ^ 4 - X ^ 5 - X ^ 5 + X ^ 6 + X ^ 6 - X ^ 7 + X ^ 8 + X ^ 8
        - X ^ 9 + X ^ 10 := by ring
  rw [hD, hN]
  ext n
  simp only [mul_add, mul_sub, mul_one, map_add, map_sub, coeff_mul_X_pow', coeff_mk,
    coeff_X_pow]
  rcases Nat.lt_or_ge n 16 with h | h
  · interval_cases n <;> simp [a]
  · obtain ⟨m, rfl⟩ : ∃ m, n = m + 16 := ⟨n - 16, by omega⟩
    simp only [show ∀ k, k ≤ 16 → k ≤ m + 16 from fun k hk => by omega, if_true, le_refl,
      show (1:ℕ) ≤ m + 16 by omega, show (3:ℕ) ≤ m + 16 by omega, show (4:ℕ) ≤ m + 16 by omega,
      show (6:ℕ) ≤ m + 16 by omega, show (7:ℕ) ≤ m + 16 by omega, show (9:ℕ) ≤ m + 16 by omega,
      show (10:ℕ) ≤ m + 16 by omega, show (12:ℕ) ≤ m + 16 by omega,
      show (13:ℕ) ≤ m + 16 by omega, show (15:ℕ) ≤ m + 16 by omega]
    simp only [show m + 16 - 1 = m + 15 by omega, show m + 16 - 3 = m + 13 by omega,
      show m + 16 - 4 = m + 12 by omega, show m + 16 - 6 = m + 10 by omega,
      show m + 16 - 7 = m + 9 by omega, show m + 16 - 9 = m + 7 by omega,
      show m + 16 - 10 = m + 6 by omega, show m + 16 - 12 = m + 4 by omega,
      show m + 16 - 13 = m + 3 by omega, show m + 16 - 15 = m + 1 by omega,
      show m + 16 - 16 = m by omega]
    simp only [show m + 16 ≠ 1 by omega, show m + 16 ≠ 3 by omega, show m + 16 ≠ 4 by omega,
      show m + 16 ≠ 5 by omega, show m + 16 ≠ 6 by omega, show m + 16 ≠ 7 by omega,
      show m + 16 ≠ 8 by omega, show m + 16 ≠ 9 by omega, show m + 16 ≠ 10 by omega, if_false]
    rw [a, Nat.add_zero]
    ring_nf
