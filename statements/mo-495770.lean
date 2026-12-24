import Mathlib

namespace OMA.S_mo_495770

theorem main :
    ∃ (f : Circle ⊕ Circle → ℝ × ℝ),
      Continuous f ∧
      (∀ s : Circle ⊕ Circle, ∃ U ∈ nhds s, Set.InjOn f U) ∧
      (∀ t : ℝ, HasDerivAt (fun θ : ℝ => f (Sum.inl (Circle.exp θ))) (-Real.sin t, Real.cos t) t ∧
                HasDerivAt (fun θ : ℝ => f (Sum.inr (Circle.exp θ))) (-Real.sin t, Real.cos t) t ∧
                (-Real.sin t, Real.cos t) ≠ (0, 0)) ∧
      Nat.card (ConnectedComponents (Set.range f)) < Nat.card (ConnectedComponents (Circle ⊕ Circle)) := by
  sorry

end OMA.S_mo_495770
