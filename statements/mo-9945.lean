import Mathlib

namespace OMA.S_mo_9945

theorem main :
    ∀ (X Y : Type*) [TopologicalSpace X] [TopologicalSpace Y]
      [CompactSpace X] [CompactSpace Y] [T2Space X] [T2Space Y]
      [Nonempty X] [Nonempty Y]
      (Φ : ContinuousMap X ℝ ≃+* ContinuousMap Y ℝ),
    ∃! h : Y ≃ₜ X,
      ∀ (f : ContinuousMap X ℝ) (y : Y), (Φ f) y = f (h y) := by
  sorry

end OMA.S_mo_9945
