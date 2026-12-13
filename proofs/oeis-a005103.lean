import OMAStatements.S_oeis_a005103
import Mathlib

open OMA.S_oeis_a005103 PowerSeries in
theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a005103.main) := fun h => by
  have c (k) := congrArg (coeff (k + 1)) h
  simp [sub_mul, add_mul, mul_assoc, coeff_X_pow_mul', coeff_X_pow, coeff_X, ← map_ofNat (C : ℤ →+* _), -eq_intCast, coeff_C_mul] at c
  have := c 0
  have := c 1
  have := c 2
  have := c 3
  have := c 4
  have := c 5
  have := c 6
  have := c 7
  have := c 8
  have := c 9
  simp at *
  omega
