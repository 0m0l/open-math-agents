import OMAStatements.S_oeis_a254835
import Mathlib

theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a254835.main) := by
  intro h
  have h23 := h.1 23 (by norm_num)
  revert h23
  decide
