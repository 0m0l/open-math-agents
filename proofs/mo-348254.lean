import OMAStatements.S_mo_348254
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_348254.main := by
  intro n A hA
  exact hA.det_eq_prod_eigenvalues
