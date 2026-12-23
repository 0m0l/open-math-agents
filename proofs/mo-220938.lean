import OMAStatements.S_mo_220938
import Mathlib
theorem OMA.solution : type_of% @OMA.S_mo_220938.main := by
  intro n
  have := succ_mul_catalan_eq_centralBinom n
  rw [Nat.centralBinom_eq_two_mul_choose] at this
  exact_mod_cast this
