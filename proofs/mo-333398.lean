import OMAStatements.S_mo_333398
import Mathlib.AlgebraicTopology.SimplicialSet.NerveAdjunction
import Mathlib.CategoryTheory.Adjunction.Limits

open OMA.S_mo_333398 CategoryTheory CategoryTheory.Limits

theorem OMA.solution : type_of% @OMA.S_mo_333398.main :=
  Adjunction.rightAdjoint_preservesLimits nerveAdjunction
