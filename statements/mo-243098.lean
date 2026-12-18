import Mathlib

/-!
# A dual criterion for a ball to lie in the interior of a union of two balls

Source: https://mathoverflow.net/questions/243098

This answers the first, geometric question. The criterion applies to every real normed
space, so in particular to separable reflexive Banach spaces. A complex Banach space
can be regarded as a real normed space with the same balls and the same interior.
-/

open Set

universe u

namespace OMA.S_mo_243098

/-- Test each pair of norm-at-most-one functionals with nonnegative weights of positive
sum. The resulting functional may be zero. The same neighborhood radius must work
for every pair at a given point. -/
theorem main : ∀ (E : Type u) [NormedAddCommGroup E] [NormedSpace ℝ E]
    (a b₁ b₂ : E) (r r₁ r₂ : ℝ),
    Metric.closedBall a r ⊆ interior (Metric.closedBall b₁ r₁ ∪ Metric.closedBall b₂ r₂) ↔
      ∀ x ∈ Metric.closedBall a r, ∃ ε > 0,
        ∀ (f g : E →L[ℝ] ℝ), ‖f‖ ≤ 1 → ‖g‖ ≤ 1 →
          ∃ α β : ℝ, 0 ≤ α ∧ 0 ≤ β ∧ 0 < α + β ∧
            ε * ‖α • f + β • g‖ ≤ α * (r₁ - f (x - b₁)) + β * (r₂ - g (x - b₂)) := by
  sorry

end OMA.S_mo_243098
