import OMAStatements.S_oeis_a285646
import Mathlib

open OMA.S_oeis_a285646 PowerSeries in
theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a285646.main) := by
  rintro ⟨h, -, -, r⟩
  generalize a = f at h r
  rw [show ((1 - X) * (1 + X) * (1 - 2 * X) * (1 + 2 * X) : ℤ⟦X⟧) = 1 - 5 * X ^ 2 + 4 * X ^ 4 by ring] at h
  have h := congrArg (coeff 5) h
  simp [mul_add, mul_sub, ← mul_assoc, coeff_mul_X_pow', coeff_X, ← map_ofNat (C : ℤ →+* _), -eq_intCast] at h
  have := r 5 (by norm_num)
  norm_num at this
  linarith
