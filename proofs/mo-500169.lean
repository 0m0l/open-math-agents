import OMAStatements.S_mo_500169
import Mathlib
theorem OMA.solution : type_of% @OMA.S_mo_500169.main := by
  intro p hp hprime hp2
  interval_cases p <;> (try norm_num at hprime) <;> (try norm_num at hp2) <;> decide +kernel
