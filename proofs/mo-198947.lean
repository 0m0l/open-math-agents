import OMAStatements.S_mo_198947
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_198947.main := by
  intro F _
  refine ⟨PowerSeries.X_prime, fun p hp => ?_⟩
  exact IsDiscreteValuationRing.associated_of_irreducible _ hp.irreducible PowerSeries.X_irreducible
