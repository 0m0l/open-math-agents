import OMAStatements.S_mo_284929
import Mathlib

/-- At `d = 4` (the quartic case of the question) the product is `24` and the expansion is
`28`; the expansion is `(1/2) d (d-2) (d-3) (d+3)`. -/
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_284929.main) := by
  intro h
  have := h 4 (by norm_num)
  norm_num at this
