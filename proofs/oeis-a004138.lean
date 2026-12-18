import OMAStatements.S_oeis_a004138
import Mathlib

open OMA.S_oeis_a004138 PowerSeries in
theorem OMA.solution : type_of% @OMA.S_oeis_a004138.main := by
  rw [show ((X - 1) * (2 * X ^ 4 - X ^ 3 + X ^ 2 + X - 1) : ℚ⟦X⟧) = 1 - 2 * X + 2 * X ^ 3 - 3 * X ^ 4 + 2 * X ^ 5 by ring]
  ext (_ | _ | _ | _ | _ | n) <;>
  simp [pow_succ, mul_sub, mul_add, ← mul_assoc, coeff_succ_mul_X, coeff_X, coeff_mul_C,
    ← map_ofNat (C : ℚ →+* _), a] <;> ring
