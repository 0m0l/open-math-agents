import OMAStatements.S_mo_309838
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_309838.main := by
  intro G X _ _ _ _ _
  exact MulAction.sum_card_fixedBy_eq_card_orbits_mul_card_group G X
