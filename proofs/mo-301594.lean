import OMAStatements.S_mo_301594
import Mathlib
-- Credit: @pankajarm

theorem OMA.solution : type_of% @OMA.S_mo_301594.main := by
  refine ⟨Polynomial.X, LinearMap.mulLeft ℂ Polynomial.X, fun p => rfl, ?_, ?_, ?_⟩
  · intro a p q _ hp
    simp [OMA.S_mo_301594.restriction, hp]
  · intro a h hah p q _
    have : h = 0 := by simpa using hah
    subst this
    simp [OMA.S_mo_301594.translate]
  · intro H
    have := H 1 1
    simp [OMA.S_mo_301594.translate] at this
