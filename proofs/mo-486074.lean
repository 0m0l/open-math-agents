import OMAStatements.S_mo_486074
import Mathlib

-- Problem: mo-486074
-- Upstream: https://mathoverflow.net/questions/486074
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)

open CategoryTheory MonoidalCategory BraidedCategory


theorem OMA.solution : type_of% @OMA.S_mo_486074.main := by
  intro C _ _
  constructor
  · intro s t e
    cases s
    cases t
    cases e
    rfl
  · intro b
    constructor
    · rintro ⟨s, rfl⟩
      exact s.symmetry
    · intro h
      exact ⟨{ toBraidedCategory := b, symmetry := h }, rfl⟩
