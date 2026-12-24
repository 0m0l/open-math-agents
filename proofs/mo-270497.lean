import OMAStatements.S_mo_270497
import Mathlib

/-- Lagrange for the exponent, and Mathlib's `IsCyclic.iff_exponent_eq_card` -/
theorem OMA.solution : type_of% @OMA.S_mo_270497.main := by
  refine ⟨fun G _ _ => Group.exponent_dvd_card, fun G _ _ => ?_⟩
  rw [← Nat.card_eq_fintype_card]
  exact IsCyclic.iff_exponent_eq_card
