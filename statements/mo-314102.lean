import Mathlib

/-!
# When is the Gaussian distance integral constant?  (volume-homogeneity of balls)
Source: https://mathoverflow.net/questions/314102

For a closed connected Riemannian manifold `M` the asker looks at
`f_t (x) = ∫_M exp (-d(x,y)^2 / t) dvol(y)` and asks when `f_t` is constant, beyond the obvious
symmetric spaces, and for a "more rich characterization".

Claim formalised, for any compact metric space `X` with a finite Borel measure `μ` (a closed
Riemannian manifold with its geodesic distance and Riemannian volume is a special case):
`f_t` is constant in `x` for every `t > 0` if and only if the volume of the closed ball
`μ (closedBall x r)` does not depend on the centre `x`, for every radius `r`.
So the exact characterization is: volumes of all geodesic balls are independent of the centre.
(The proof uses the Weierstrass approximation theorem; the distribution of `exp (-d^2)` is determined by
its moments.)
-/

namespace OMA.S_mo_314102

open MeasureTheory Metric

theorem main : ∀ (X : Type) [MetricSpace X] [CompactSpace X] [MeasurableSpace X] [BorelSpace X]
    (μ : Measure X) [IsFiniteMeasure μ],
    (∀ t : ℝ, 0 < t → ∀ x y : X,
      ∫ z, Real.exp (-(dist x z) ^ 2 / t) ∂μ = ∫ z, Real.exp (-(dist y z) ^ 2 / t) ∂μ) ↔
    (∀ (r : ℝ) (x y : X), μ (closedBall x r) = μ (closedBall y r)) := by
  sorry

end OMA.S_mo_314102
