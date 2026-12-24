import OMAStatements.S_mo_463784
import Mathlib

/-!
Expanding the product, the coefficients of t, t^2 and t^3 cancel and the remaining terms
are -t^4/144 - t^5/288; `ring` checks this identity.
-/

theorem OMA.solution : type_of% @OMA.S_mo_463784.main := by
  intro t
  ring
