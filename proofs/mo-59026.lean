import OMAStatements.S_mo_59026
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_59026.main := by
  intro f c R hR hc hd
  exact Complex.circleIntegral_eq_zero_of_differentiable_on_off_countable hR Set.countable_empty hc
    (fun z hz => hd z hz.1)
