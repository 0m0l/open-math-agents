import OMAStatements.S_mo_414431
import Mathlib

/-!
This is the Mason-Stothers theorem, the polynomial analogue of the abc conjecture, proved in
Mathlib with the Wronskian of two of the three polynomials.
-/

theorem OMA.solution : type_of% @OMA.S_mo_414431.main := by
  intro k _ _ a b c ha hb hc hab hsum
  exact Polynomial.abc ha hb hc hab hsum
