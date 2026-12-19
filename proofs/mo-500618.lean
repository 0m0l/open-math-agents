import OMAStatements.S_mo_500618
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_500618.main := by
  intro f U hU hf C hC z hz
  exact Complex.norm_le_of_forall_mem_frontier_norm_le hU hf hC hz
