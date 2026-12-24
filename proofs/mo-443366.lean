import OMAStatements.S_mo_443366
import Mathlib.FieldTheory.KummerPolynomial

open OMA.S_mo_443366

theorem OMA.solution : type_of% @OMA.S_mo_443366.main := by
  intro p hp k _ _ t ht
  exact X_pow_sub_C_irreducible_of_prime hp.out ht
