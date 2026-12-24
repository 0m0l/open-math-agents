import Mathlib.Analysis.Normed.Module.Basic
import Mathlib.Topology.MetricSpace.Contracting
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.GCongr

/-!
# Short-time contraction for the proposed frozen-coefficient iteration
Source: https://mathoverflow.net/questions/416865
Use linear parabolic Schauder estimates as in the sources cited there.

For bounded C^(2+α) nonnegative initial data on Euclidean space use X,
the complete affine slice of the parabolic C^(2+α,1+α/2) space with
those data, centered at the stationary extension a. Use the closed
radius R ball. E is parabolic C^α, W its vector version, P the value,
G gradient, A Laplacian, D = ∂t - Δ, B multiplication and Q dot product
(with equivalent norms so their bounds are one). Thus the equation for
F below is exactly the iteration in the question.

The analytic inputs are linear solvability, the zero-initial-data
Schauder estimate, and small lower-order norms on a short strip. Indeed
differences and their spatial gradients vanish at time zero. Their sup
norms gain a positive power of time and interpolation with the bounded
higher Hölder norms gives the factor ε for the C^α norms. First fix M
with slack for the stationary data, use a coefficient neighborhood with
1+2u ≥ 1/2 and bounded C^α norm, and fix its uniform linear constant C.
Next take R ≥ C(M+4M²) and a bound L for the Laplacian on that ball.
Finally shorten time so εR keeps coefficients in the neighborhood and
the explicit contraction condition below holds.

The proof derives invariance and contraction, hence convergence from
every start in the ball. This local argument requires bounds at infinity
and does not assert global contraction or existence for arbitrary
unbounded smooth data.
-/

open Filter Metric Set
open scoped Topology

namespace OMA.S_mo_416865

variable {X E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

def frozen (P A D : X → E) (B : E →ₗ[ℝ] E →ₗ[ℝ] E) (u v : X) : E :=
  D v - (2 : ℝ) • B (P u) (A v)

theorem main : ∀ {X E W : Type} [MetricSpace X] [CompleteSpace X]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup W] [NormedSpace ℝ W]
    (a : X) (F : X → X) (P A D : X → E) (G : X → W)
    (B : E →ₗ[ℝ] E →ₗ[ℝ] E) (Q : W →ₗ[ℝ] W →ₗ[ℝ] E)
    (C M L R ε : ℝ), 0 ≤ C → 0 ≤ M → 0 ≤ L → 0 ≤ R → 0 ≤ ε →
    C * (M + 4*M^2) ≤ R → C * (4*M + 2*L) * ε ≤ 1/2 →
    (∀ x y, ‖B x y‖ ≤ ‖x‖ * ‖y‖) → (∀ x y, ‖Q x y‖ ≤ ‖x‖ * ‖y‖) →
    ‖D a‖ ≤ M → ‖A a‖ ≤ M →
    (∀ u ∈ closedBall a R, ‖P u‖ ≤ M ∧ ‖G u‖ ≤ M ∧ ‖A u‖ ≤ L) →
    (∀ u ∈ closedBall a R, ∀ v ∈ closedBall a R,
      ‖P u - P v‖ ≤ ε * dist u v ∧ ‖G u - G v‖ ≤ ε * dist u v) →
    (∀ u ∈ closedBall a R, ∀ v w, dist v w ≤
      C * ‖frozen P A D B u v - frozen P A D B u w‖) →
    (∀ u ∈ closedBall a R, frozen P A D B u (F u) = (2 : ℝ) • Q (G u) (G u)) →
    MapsTo F (closedBall a R) (closedBall a R) ∧
    (∀ u ∈ closedBall a R, ∀ v ∈ closedBall a R, dist (F u) (F v) ≤ dist u v / 2) ∧
    ∃ z ∈ closedBall a R, F z = z ∧ frozen P A D B z z = (2 : ℝ) • Q (G z) (G z) ∧
      ∀ u ∈ closedBall a R, Tendsto (fun n : ℕ => F^[n] u) atTop (𝓝 z) := by
  sorry

end OMA.S_mo_416865
