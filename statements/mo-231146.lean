import Mathlib

/-!
https://mathoverflow.net/questions/231146 asks whether the region below a
bounded smooth graph with every derivative bounded admits a Riemann map to
the lower half-plane whose displacement is bounded. Kostya_I answered no on
MathOverflow, identifying a smoothed step as an obstruction.

We give a Riemann map and its inverse by two functions holomorphic on the
respective open sets. The mapping and inverse identities are imposed only
there. Order zero in the derivative bound includes the bound on the graph
itself. The final norm inequality is uniform on the whole region.

Credit: @mjkang-estrella
-/

namespace OMA.S_mo_231146

def below (f : ℝ → ℝ) : Set ℂ := {z | z.im < f z.re}

def lower : Set ℂ := {z | z.im < 0}

theorem main : ∀ f : ℝ → ℝ, ContDiff ℝ (⊤ : ℕ∞) f → (∀ n : ℕ, ∃ B : ℝ, ∀ x, |iteratedDeriv n f x| ≤ B) →
    ∃ (φ ψ : ℂ → ℂ), DifferentiableOn ℂ φ (below f) ∧ DifferentiableOn ℂ ψ lower ∧
      Set.MapsTo φ (below f) lower ∧ Set.MapsTo ψ lower (below f) ∧
      Set.LeftInvOn ψ φ (below f) ∧ Set.LeftInvOn φ ψ lower ∧
      ∃ C : ℝ, ∀ z ∈ below f, ‖φ z - z‖ ≤ C := by
  sorry

end OMA.S_mo_231146
