import OMAStatements.S_mo_368321
import Mathlib
theorem OMA.solution : type_of% @OMA.S_mo_368321.main := by
  intro f g T x t b hf hg hT hTd
  constructor
  · have := hTd.exp
    rw [hT] at this
    exact this
  · exact (((hf x).exp).mul hg).congr_deriv (by ring)
