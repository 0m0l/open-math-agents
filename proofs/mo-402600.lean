import OMAStatements.S_mo_402600
import Mathlib

/-!
This is the law of quadratic reciprocity for the Jacobi symbol, already in Mathlib.
-/

theorem OMA.solution : type_of% @OMA.S_mo_402600.main := by
  intro a b ha hb
  exact jacobiSym.quadratic_reciprocity ha hb
