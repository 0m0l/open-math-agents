import Mathlib

namespace OMA.S_mo_215388

theorem main :
    ∃ (X : Type) (_ : TopologicalSpace X),
      (∀ x : X, ∃ U : Set X, IsOpen U ∧ x ∈ U ∧ Nonempty (U ≃ₜ ℝ)) ∧
      ¬ T2Space X := by
  sorry

end OMA.S_mo_215388
