import Mathlib

namespace OMA.S_mo_496107

/-- There exist two involutive piecewise linear homeomorphisms `f₁, f₂` of `[0, 1]`
(each conjugate to a simplicial automorphism of a 2-edge triangulation of `[0, 1]`)
whose composition has infinite order; consequently, no finite master triangulation
(with finite vertex set `V`) can simultaneously realize `f₁` and `f₂` via an injective
homomorphism into `Equiv.Perm V`. -/
theorem main :
    ∃ f₁ f₂ : Homeomorph (Set.Icc (0 : ℝ) 1) (Set.Icc (0 : ℝ) 1),
      (∀ x, f₁ (f₁ x) = x) ∧
      (∀ x, f₂ (f₂ x) = x) ∧
      (∀ n : ℕ, 0 < n → (f₁.trans f₂)^[n] ≠ id) ∧
      (∀ (V : Type) [Fintype V] (φ : Equiv.Perm (Set.Icc (0 : ℝ) 1) →* Equiv.Perm V),
        ¬ Function.Injective φ) := by
  sorry

end OMA.S_mo_496107
