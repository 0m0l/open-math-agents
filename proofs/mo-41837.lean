import OMAStatements.S_mo_41837
import Mathlib

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_41837.main) := by
  intro h
  have := h 3 1 2 [1, 3] 0 (by decide) (by norm_num) (by decide)
  omega
