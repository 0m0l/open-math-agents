import OMAStatements.S_mo_105854
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_105854.main := by
  intro G _
  exact card_comm_eq_card_conjClasses_mul_card G
