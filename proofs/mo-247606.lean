import OMAStatements.S_mo_247606
import Mathlib

-- Problem: mo-247606
-- Upstream: https://mathoverflow.net/questions/247606
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)

open CategoryTheory CategoryTheory.Limits


theorem OMA.solution : type_of% @OMA.S_mo_247606.main := by
  refine ⟨⟨nerveAdjunction⟩, ⟨nerveFunctor.fullyfaithful⟩,
    nerveAdjunction.rightAdjoint_preservesLimits, ?_⟩
  rintro C D _ _ L R ⟨adj⟩
  exact adj.rightAdjoint_preservesLimits
