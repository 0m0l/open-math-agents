import OMAStatements.S_mo_128108
import Mathlib

/-!
Expand both products bilinearly, pull the scalars out with `smul_mul_smul_comm`,
and the remaining identity is linear in the four products x*x, x*y, y*x, y*y.
-/

theorem OMA.solution : type_of% @OMA.S_mo_128108.main := by
  intro K A _ _ _ a b c d x y
  simp only [add_mul, mul_add, smul_mul_smul_comm]
  module
