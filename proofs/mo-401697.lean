import OMAStatements.S_mo_401697
import Mathlib.AlgebraicTopology.SimplicialSet.NerveAdjunction

open CategoryTheory CategoryTheory.Limits

theorem OMA.solution : type_of% @OMA.S_mo_401697.main := by
  have hlim : PreservesLimits nerveFunctor.{0, 0} :=
    nerveAdjunction.{0}.rightAdjoint_preservesLimits
  refine ⟨hlim, ?_⟩
  intro _
  let : BraidedCategory Cat.{0, 0} := .ofCartesianMonoidalCategory
  let : BraidedCategory SSet.{0} := .ofCartesianMonoidalCategory
  exact ⟨.ofChosenFiniteProducts _⟩
