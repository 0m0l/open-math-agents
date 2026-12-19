import OMAStatements.S_mo_336539
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_336539.main := by
  intro C D _ _ F _ X h n
  exact (h n).map F
