import OMAStatements.S_mo_260813
import Mathlib

set_option maxRecDepth 100000 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_260813.main) := by
  rintro ⟨m, h1, h2, h3, h4⟩
  revert h1 h3 h4
  revert m
  decide
