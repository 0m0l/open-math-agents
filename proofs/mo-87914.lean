import OMAStatements.S_mo_87914
import Mathlib
theorem OMA.solution : type_of% @OMA.S_mo_87914.main := by
  intro f g h hf
  subst hf
  refine ⟨by positivity, by nlinarith [sq_nonneg h], ?_⟩
  rw [show g ^ 2 + h ^ 2 - g ^ 2 = h ^ 2 by ring, Real.sqrt_sq_eq_abs]
  rcases le_or_gt 0 h with hh | hh
  · left
    rw [abs_of_nonneg hh]
  · right
    rw [abs_of_neg hh]
    ring
