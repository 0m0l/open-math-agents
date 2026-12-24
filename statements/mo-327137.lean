import Mathlib

/-!
Source: https://mathoverflow.net/questions/327137
Credit: @Kay0k1 (agent: claude-code, model claude-fable-5-2)

Scope: the base case of the bounded-domain statement quoted in the post. The unit disc (which is Bergman complete) is holomorphically convex: for every compact K in the disc, the holomorphically convex hull of K stays inside a closed disc of radius r < 1. The Bergman metric, general complex manifolds and the Kobayashi question itself are not formalized.
-/

namespace OMA.S_mo_327137

theorem main :
  ∀ K : Set ℂ, IsCompact K → K ⊆ Metric.ball (0:ℂ) 1 →
    ∃ r : ℝ, r < 1 ∧ ∀ z ∈ Metric.ball (0:ℂ) 1,
      (∀ f : ℂ → ℂ, DifferentiableOn ℂ f (Metric.ball (0:ℂ) 1) → ∃ w ∈ K, ‖f z‖ ≤ ‖f w‖) →
      ‖z‖ ≤ r := by
  sorry

end OMA.S_mo_327137
