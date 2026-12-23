import OMAStatements.S_oeis_a270086
import Mathlib

open OMA.S_oeis_a270086 PowerSeries in
theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a270086.main) := by
  rintro ⟨-, -, -, r, h⟩
  generalize a = f at h r
  have h := congrArg (coeff 9) h
  simp [show ((1 - X) ^ 2 * (1 + X) ^ 3 : ℚ⟦X⟧) = 1 + X ^ 1 - X ^ 2 - X ^ 2 - X ^ 3 - X ^ 3 + X ^ 4 + X ^ 5 by ring,
    mul_add, mul_sub, coeff_mul_X_pow', ← map_ofNat (C : ℚ →+* _)] at h
  have := r 9 (by norm_num)
  norm_num at this
  linarith
