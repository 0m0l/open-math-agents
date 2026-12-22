import OMAStatements.S_oeis_a383456
import Mathlib

open OMA.S_oeis_a383456 in
theorem OMA.solution : type_of% @OMA.S_oeis_a383456.main := fun n => by
  simp [geodeColumn, hyperCoeff, Nat.cast_choose ℚ (by omega : n ≤ 2 * n + 4), show 2 * n + 4 - n = n + 4 by omega, Nat.factorial, mul_add, add_comm 1]
  field_simp
  ring
