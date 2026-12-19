import OMAStatements.S_mo_265780
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_265780.main := by
  intro n _
  rw [← Nat.map_div_right_divisors, Finset.card_map]
