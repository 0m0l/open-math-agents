import OMAStatements.S_mo_244732
import Mathlib

-- Problem: mo-244732
-- Upstream: https://mathoverflow.net/questions/244732
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



open CategoryTheory

theorem OMA.solution : type_of% @OMA.S_mo_244732.main := by
  intro C inst
  constructor
  · intro gaunt
    constructor
    · rintro X Y ⟨e⟩
      exact (gaunt X Y e).choose
    · intro X e
      obtain ⟨h, he⟩ := gaunt X X e
      apply Iso.ext
      exact he
  · rintro ⟨skeletal, trivialAut⟩ X Y e
    obtain rfl := skeletal X Y ⟨e⟩
    exact ⟨rfl, congrArg Iso.hom (trivialAut X e)⟩
