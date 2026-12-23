import OMAStatements.S_oeis_a298024
import Mathlib

/-!
# A298024: the recurrence of the expansion of `(x⁴+3x³+6x²+3x+1) / ((1-x)(1-x³))`

Multiplying `G` by `(1 - X)(1 - X³) = 1 - X - X³ + X⁴` gives back the numerator, a polynomial of
degree `4`.  Comparing the coefficients of `Xⁿ` for `n > 4` gives
`a n - a (n-1) - a (n-3) + a (n-4) = 0`.
-/

open OMA.S_oeis_a298024 PowerSeries in
theorem OMA.solution : type_of% @OMA.S_oeis_a298024.main := by
  intro n hn
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 5 := ⟨n - 5, by omega⟩
  have h : G * ((1 - X) * (1 - X ^ 3)) = 1 + 3 * X + 6 * X ^ 2 + 3 * X ^ 3 + X ^ 4 := by
    unfold G
    rw [mul_assoc, PowerSeries.inv_mul_cancel _ (by simp), mul_one]
  have h := congrArg (coeff (k + 5)) h
  simp [show ((1 - X) * (1 - X ^ 3) : ℚ⟦X⟧) = 1 - X ^ 1 - X ^ 3 + X ^ 4 by ring,
    mul_add, mul_sub, coeff_mul_X_pow', ← map_ofNat (C : ℚ →+* _)] at h
  show a (k + 5) = a (k + 4) + a (k + 2) - a (k + 1)
  unfold a
  linarith
