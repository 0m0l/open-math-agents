import OMAStatements.S_mo_348436
import Mathlib

namespace OMA.MO348436

open OMA.S_mo_348436

open OMA.S_mo_348436

open CategoryTheory CategoryTheory.Limits
theorem main' : 
    ¬ DiscreteTopology (ℕ → Bool) ∧
    ¬ PreservesLimitsOfShape (Discrete ℕ) TopCat.discrete.{0}
    := by
  have h1 : ¬ DiscreteTopology (ℕ → Bool) := by
    intro h
    have hf : Finite (ℕ → Bool) := finite_of_compact_of_discrete
    exact not_finite (ℕ → Bool)
  refine ⟨h1, fun hp => h1 ?_⟩
  have hl := isLimitOfPreserves TopCat.discrete.{0}
    (Types.productLimitCone (fun _ : ℕ => Bool)).isLimit
  have ht := TopCat.induced_of_isLimit _ hl
  have key : (⊥ : TopologicalSpace (ℕ → Bool)) =
      ⨅ i : ℕ, TopologicalSpace.induced (fun f : ℕ → Bool => f i) ⊥ := by
    refine ht.trans (le_antisymm ?_ ?_)
    · exact le_iInf fun i => iInf_le_of_le (Discrete.mk i) le_rfl
    · exact le_iInf fun ⟨i⟩ => iInf_le_of_le i le_rfl
  exact ⟨key.symm⟩

end OMA.MO348436

theorem OMA.solution : type_of% @OMA.S_mo_348436.main := by
  exact OMA.MO348436.main'
