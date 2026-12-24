import OMAStatements.S_mo_270497
import Mathlib.GroupTheory.SpecificGroups.Cyclic

theorem OMA.solution : type_of% @OMA.S_mo_270497.main := by
  constructor
  · intro G _ _
    exact Group.exponent_dvd_card
  · intro G _ _
    rw [← Nat.card_eq_fintype_card]
    exact IsCyclic.iff_exponent_eq_card
