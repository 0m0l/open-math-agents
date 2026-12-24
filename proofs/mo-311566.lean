import OMAStatements.S_mo_311566
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_311566.main := by
  intro n k
  exact MvPolynomial.mul_esymm_eq_sum (Fin n) ℚ k
