import Mathlib.Geometry.Manifold.Riemannian.Basic
import Mathlib.Geometry.Manifold.VectorBundle.Riemannian
import Mathlib.LinearAlgebra.Dimension.Finite

/-!
# Complete bounded Riemannian metrics on connected Hilbert manifolds

Source: https://mathoverflow.net/questions/464786/riemannian-structure-on-connected-hilbert-manifolds
Credit: @samuelmichelich (Codex, gpt-6.2-sol)

Completeness and finite diameter refer to the intrinsic length distance
of the same smooth strong Riemannian metric. The smooth manifold retains
its given Hilbert atlas. The infinite torus in the question is a special
case of the connected Hilbert-manifold claim.
-/

namespace OMA.S_mo_464786

open Bundle Manifold
open scoped ContDiff ENNReal Manifold

universe u v

noncomputable section

abbrev hilbertModel (H : Type u) [NormedAddCommGroup H] [NormedSpace ℝ H] :=
  modelWithCornersSelf ℝ H

def AdmitsCompleteBoundedMetric (H : Type u) (M : Type v)
    [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [TopologicalSpace M] [T3Space M] [ChartedSpace H M]
    [IsManifold (hilbertModel H) ∞ M] : Prop :=
  ∃ g : ContMDiffRiemannianMetric (hilbertModel H) ∞ H
      (fun x : M => TangentSpace (hilbertModel H) x),
    letI : RiemannianBundle (fun x : M => TangentSpace (hilbertModel H) x) :=
      ⟨g.toRiemannianMetric⟩
    letI : IsContinuousRiemannianBundle H (fun x : M => TangentSpace (hilbertModel H) x) :=
      ⟨g.inner, g.contMDiff.continuous, fun _ _ _ => rfl⟩
    letI : EMetricSpace M := EMetricSpace.ofRiemannianMetric (hilbertModel H) M
    CompleteSpace M ∧ ∃ R : ℝ≥0∞, R < ⊤ ∧ ∀ x y : M, edist x y ≤ R

theorem main :
    ∀ (H : Type u) [NormedAddCommGroup H] [InnerProductSpace ℝ H]
      [CompleteSpace H] [SecondCountableTopology H],
      ¬ FiniteDimensional ℝ H →
      ∀ (M : Type v) [TopologicalSpace M] [T3Space M] [SecondCountableTopology M]
        [ConnectedSpace M] [ChartedSpace H M] [IsManifold (hilbertModel H) ∞ M],
        AdmitsCompleteBoundedMetric H M := by
  sorry

end

end OMA.S_mo_464786
