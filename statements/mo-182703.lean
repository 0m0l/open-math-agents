import Mathlib

namespace OMA.S_mo_182703

/-- On the open 1-manifold `ℝ`, the Laplacian `Δ f = f''` is surjective on `C^∞(ℝ)`:
for every smooth function `g : ℝ → ℝ`, there exists a smooth function `f : ℝ → ℝ`
such that `deriv (deriv f) = g`. -/
theorem main :
    ∀ g : ℝ → ℝ, ContDiff ℝ (⊤ : ℕ∞) g →
      ∃ f : ℝ → ℝ, ContDiff ℝ (⊤ : ℕ∞) f ∧ deriv (deriv f) = g := by
  sorry

end OMA.S_mo_182703
