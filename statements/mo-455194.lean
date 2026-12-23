import Mathlib

/-!
# The Peano phenomenon fails in higher dimensions
Source: https://mathoverflow.net/questions/455194

In dimension one, for continuous `f`, the ODE `x' = f x` with `x 0 = x₀` can have several solutions
only when `f x₀ = 0`. The asker wants to know whether this survives in higher dimensions and, if not,
an example with continuous right-hand side, non-unique solutions, and all components of `f x₀` nonzero.

Claim: in every dimension `n ≥ 2` there is a continuous vector field `f` on `ℝⁿ` all of whose
components are nonzero at every point, together with two different global `C¹` solutions of `x' = f x`
starting at the origin.  (Explicitly `f₀ = 1`, `fᵢ = 1 + 3 |xᵢ - x₀|^(2/3)`.)
-/

namespace OMA.S_mo_455194

theorem main : ∀ (ι : Type) [Fintype ι] [DecidableEq ι], 2 ≤ Fintype.card ι →
    ∃ f : (ι → ℝ) → (ι → ℝ), Continuous f ∧ (∀ p i, f p i ≠ 0) ∧
      ∃ γ₁ γ₂ : ℝ → (ι → ℝ), γ₁ 0 = 0 ∧ γ₂ 0 = 0 ∧
        (∀ t, HasDerivAt γ₁ (f (γ₁ t)) t) ∧ (∀ t, HasDerivAt γ₂ (f (γ₂ t)) t) ∧ γ₁ ≠ γ₂ := by
  sorry

end OMA.S_mo_455194
