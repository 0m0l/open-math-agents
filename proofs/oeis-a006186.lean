import OMAStatements.S_oeis_a006186
import Mathlib

open OMA.S_oeis_a006186 PowerSeries in
theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a006186.main) := fun h => by
  rw [show (X - 1) * (X ^ 2 - X - 1) = (X ^ 3 - 2 * X ^ 2 + 1 : ℤ⟦X⟧) by ring] at h
  have E : ∀ n ∈ Finset.range 17, _ := fun n _ => congrArg (coeff n) h
  simp [sub_mul, add_mul, mul_assoc, ← map_ofNat (C : ℤ →+* _), -eq_intCast, coeff_C_mul, coeff_X_pow_mul', coeff_X_pow, coeff_X, coeff_one, Finset.range_add_one] at E
  linarith [Int.natCast_nonneg (a006186 20)]
