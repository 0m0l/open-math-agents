import OMAStatements.S_mo_395114
import Mathlib.Topology.Baire.BaireMeasurable

open OMA.S_mo_395114
open Set Filter Topology

namespace OMA.P_mo_395114

theorem hasBaireProperty_iff {X : Type} [TopologicalSpace X] (A : Set X) :
    HasBaireProperty A ↔ BaireMeasurableSet A := by
  rw [HasBaireProperty, BaireMeasurableSet.iff_residualEq_isOpen]
  apply exists_congr
  intro U
  apply and_congr_right
  intro _
  rw [Filter.eventuallyEq_set]
  change (∀ᶠ x in residual X, x ∈ (symmDiff A U)ᶜ) ↔ _
  apply Filter.eventually_congr
  apply Filter.Eventually.of_forall
  intro x
  simp only [Set.mem_compl_iff, Set.mem_symmDiff]
  tauto

end OMA.P_mo_395114

theorem OMA.solution : type_of% @OMA.S_mo_395114.main := by
  intro X _
  simp only [OMA.P_mo_395114.hasBaireProperty_iff]
  exact ⟨fun _ h => h.baireMeasurableSet, fun _ h => h.compl,
    fun _ h => BaireMeasurableSet.iUnion h⟩
