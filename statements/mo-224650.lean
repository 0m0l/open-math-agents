import Mathlib

/-!
# Banach manifold topology on the space of finite-regularity Riemannian metrics

Source: https://mathoverflow.net/questions/224650

Let `M` be a smooth manifold and let `k` be a finite nonnegative integer.
Does the space of `C^k` Riemannian metrics on `M` admit a Banach manifold
structure, both when `M` is compact and when it is noncompact?

The author's follow-up specifies that the topology is existentially quantified
and that a Banach manifold is Hausdorff and locally homeomorphic to one Banach
model space. The question under this definition permits the zero Banach space.
Here the metric type is Mathlib's type of symmetric positive definite
`C^k` bilinear forms on the tangent bundle.
-/

open scoped ContDiff

namespace OMA.S_mo_224650

/-- A topology and an atlas with a fixed real Banach model space. -/
def HasBanachManifoldTopology (X : Type*) : Prop :=
  ∃ t : TopologicalSpace X,
    letI : TopologicalSpace X := t
    ∃ (E : Type) (g : NormedAddCommGroup E),
      letI : NormedAddCommGroup E := g
      Nonempty (NormedSpace ℝ E) ∧ CompleteSpace E ∧ T2Space X ∧ Nonempty (ChartedSpace E X)

theorem main :
    ∀ (d k : ℕ) {H : Type*} [TopologicalSpace H]
    (I : ModelWithCorners ℝ (EuclideanSpace ℝ (Fin d)) H)
    (M : Type*) [TopologicalSpace M] [T2Space M] [SecondCountableTopology M]
    [ChartedSpace H M] [IsManifold I ∞ M],
    HasBanachManifoldTopology
      (Bundle.ContMDiffRiemannianMetric I (k : ℕ∞ω) (EuclideanSpace ℝ (Fin d))
        (TangentSpace I (M := M))) := by
  sorry

end OMA.S_mo_224650
