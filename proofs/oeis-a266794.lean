import OMAStatements.S_oeis_a266794
import Mathlib

/-! The recurrence fails at `n = 8`: `a 8 = 12` but `2 * a 6 - a 4 = 11`. -/

open OMA.S_oeis_a266794 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a266794.main) := fun h =>
  absurd (h.2.1 8 (by norm_num)) (by decide +kernel)
