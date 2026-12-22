import OMAStatements.S_mo_215584
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_215584.main := by
  intro n K hK hc
  exact closure_convexHull_extremePoints hK hc
