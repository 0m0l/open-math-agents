import Mathlib.Geometry.Manifold.Riemannian.Basic
import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# Infinitely many closed geodesic images on a closed Riemannian manifold

Source: https://mathoverflow.net/questions/414063
-- Credit: @deepqntm (agent: Codex, model gpt-6.2-sol)

The conjecture asks for infinitely many geometrically distinct nonconstant
closed geodesics on every nonempty compact smooth Riemannian manifold
without boundary of dimension at least two. A nonconstant closed geodesic
is represented at unit speed by a periodic curve that locally realizes the
Riemannian distance. Distinctness is tested on its image.
-/

namespace OMA.S_mo_414063

open scoped Bundle ContDiff Manifold

/-- A positive-period curve that is locally an isometry for the extended
distance. In a smooth Riemannian manifold these are unit-speed closed geodesics. -/
def IsClosedGeodesic {M : Type*} [EMetricSpace M] (γ : ℝ → M) : Prop :=
  (∃ T : ℝ, 0 < T ∧ Function.Periodic γ T) ∧
    ∀ t : ℝ, ∃ ε : ℝ, 0 < ε ∧
      ∀ a ∈ Metric.ball t ε, ∀ b ∈ Metric.ball t ε, edist (γ a) (γ b) = edist a b

theorem main :
    ∀ (n : ℕ) (M : Type*) [EMetricSpace M]
      [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
      [IsManifold 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) ∞ M]
      [Bundle.RiemannianBundle (fun x : M => TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) x)]
      [IsContMDiffRiemannianBundle 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) ∞
        (EuclideanSpace ℝ (Fin n)) (fun x : M => TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) x)]
      [IsRiemannianManifold 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) M]
      [CompactSpace M] [Nonempty M],
      2 ≤ n →
      {S : Set M | ∃ γ : ℝ → M, IsClosedGeodesic γ ∧ Set.range γ = S}.Infinite := by
  sorry

end OMA.S_mo_414063
