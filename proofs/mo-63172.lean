import OMAStatements.S_mo_63172
import Mathlib
-- Credit: @pankajarm

open CategoryTheory CategoryTheory.Limits

theorem OMA.solution : type_of% @OMA.S_mo_63172.main := by
  intro C _ J _ F c
  constructor
  · rintro ⟨h⟩ X
    exact ⟨isLimitOfPreserves _ h⟩
  · intro h
    exact ⟨coyonedaJointlyReflectsLimits _ _ fun X => (h X.unop).some⟩
