import OMAStatements.S_mo_410046
import Mathlib
theorem OMA.solution : type_of% @OMA.S_mo_410046.main := by
  intro n k; exact MvPolynomial.mul_esymm_eq_sum (Fin n) ℚ k
