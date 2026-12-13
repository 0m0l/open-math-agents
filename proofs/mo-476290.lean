import OMAStatements.S_mo_476290
import Mathlib

open CategoryTheory

theorem OMA.solution : type_of% @OMA.S_mo_476290.main := by
  intro C _ D _ F
  refine ⟨⟨fun ⟨G, ⟨adj⟩⟩ => ?_, fun h => ⟨F.inv, ⟨F.asEquivalence.symm.toAdjunction⟩⟩⟩,
          ⟨fun ⟨G, ⟨adj⟩⟩ => ?_, fun h => ⟨F.inv, ⟨F.asEquivalence.toAdjunction⟩⟩⟩⟩
  · exact (adj.toEquivalence.symm).isEquivalence_functor
  · exact adj.toEquivalence.isEquivalence_functor
