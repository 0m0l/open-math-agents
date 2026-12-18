import OMAStatements.S_mo_45610
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_45610.main := by
  intro R M N _ _ _ _ _ _ _ f
  exact LinearMap.bijective_or_eq_zero f
