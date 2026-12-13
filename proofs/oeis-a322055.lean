import OMAStatements.S_oeis_a322055
import Mathlib

open OMA.S_oeis_a322055 PowerSeries in
theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a322055.main) := by
  rintro ⟨r, h⟩
  generalize a = f at h r
  rw [show ((1 - X) ^ 3 * (1 + X) ^ 2 * (1 + X ^ 2) ^ 2 : ℤ⟦X⟧) = 1 - X ^ 1 - 2 * X ^ 4 + 2 * X ^ 5 + X ^ 8 - X ^ 9 by ring] at h
  have h := congrArg (coeff 10) h
  simp [mul_add, mul_sub, ← mul_assoc, coeff_mul_X_pow', coeff_X, ← map_ofNat (C : ℤ →+* _), -eq_intCast] at h
  have := r 10 (by norm_num)
  norm_num at this
  linarith
