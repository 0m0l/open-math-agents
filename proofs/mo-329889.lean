import OMAStatements.S_mo_329889
import Mathlib

-- Problem: mo-329889
-- Upstream: https://mathoverflow.net/questions/329889
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



open CategoryTheory

theorem OMA.solution : type_of% @OMA.S_mo_329889.main := by
  intro C D _ _ F G adj hG
  constructor
  · intro h M
    infer_instance
  · intro h
    have hc : ∀ Y, IsIso (adj.counit.app Y) := by
      intro Y
      have hm : IsIso (G.map (adj.counit.app Y)) :=
        isIso_of_hom_comp_eq_id _ (adj.right_triangle_components Y)
      exact isIso_of_reflects_iso _ G
    exact adj.toEquivalence.isEquivalence_inverse
