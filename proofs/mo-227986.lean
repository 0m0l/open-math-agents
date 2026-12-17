import OMAStatements.S_mo_227986
import Mathlib
theorem OMA.solution : type_of% @OMA.S_mo_227986.main := by
  intro C
  refine ⟨|C| + 1, by positivity, ?_⟩
  rw [div_lt_one (by positivity)]
  linarith [le_abs_self C]
