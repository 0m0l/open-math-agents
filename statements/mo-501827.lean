import Mathlib.Analysis.InnerProductSpace.Laplacian

/-!
# The ball estimate in Karp and Margulis, Proposition 4.5

Source: https://mathoverflow.net/questions/501827
Paper: https://arxiv.org/abs/1003.1054

The post asks about the use of subharmonicity of the absolute value of the Schwarz potential
before establishing its sign. The boundary estimate (4.7) is taken as input. The Schwarz
potential is continuous, vanishes off the domain, and is smooth with Laplacian −1 in the
domain. These are the only properties of it used to propagate (4.7) from the sphere to
the ball. Apply the interior maximum argument to both +u and −u after adding
the quadratic barrier ‖x‖²/n. The resulting extra R²/n is sufficient for (4.8),
which only uses a quadratic bound with a uniform constant. Thus Proposition 4.5
can be proved before invoking the sign theorem cited in the post.
-/

open Set Metric
open scoped Laplacian

namespace OMA.S_mo_501827

theorem main :
    ∀ (n : ℕ) (hn : 0 < n)
    (Ω : Set (EuclideanSpace ℝ (Fin n))) (hΩ : IsOpen Ω)
    (u : EuclideanSpace ℝ (Fin n) → ℝ) (hu : Continuous u)
    (hzero : ∀ x ∉ Ω, u x = 0)
    (hsmooth : ContDiffOn ℝ 2 u Ω)
    (hΔ : ∀ x ∈ Ω, (Δ u) x = -1)
    (R C : ℝ) (hR : 0 < R) (hC : 0 ≤ C)
    (hboundary : ∀ x ∈ sphere 0 R, |u x| ≤ C * R ^ 2),
    ∀ x ∈ closedBall 0 R, |u x| ≤ C * R ^ 2 + R ^ 2 / (n : ℝ) := by
  sorry

end OMA.S_mo_501827
