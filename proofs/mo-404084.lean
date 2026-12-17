import OMAStatements.S_mo_404084
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_404084.main := by
  intro R _ _ _
  exact Ideal.iInf_pow_eq_bot_of_isLocalRing _ (IsLocalRing.maximalIdeal.isMaximal R).ne_top
