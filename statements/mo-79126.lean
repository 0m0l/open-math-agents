import Mathlib

/-!
# Homotoping an L-Lipschitz map to an embedding

Source: https://mathoverflow.net/questions/79126
Credit: @qadmium
Conventions: The edit and the last author comment remove the immersion hypothesis. Use connected closed Riemannian surfaces. By surface classification, orientability is equivalent here to torsion-free integral H₁. The area factor π/4 normalizes diameter-squared Hausdorff measure. On a complete surface, unit speed geodesics extend to ℝ and minimize up to the cut time. The length of a track is its metric total variation.
-/

namespace OMA.S_mo_79126

open Manifold Bundle MeasureTheory
open scoped ContDiff NNReal Topology unitInterval

abbrev Plane := EuclideanSpace ℝ (Fin 2)

def ClosedOrientableSurface (S : Type) [MetricSpace S] : Prop :=
  CompactSpace S ∧ ConnectedSpace S ∧
  (∀ p : S, IsMulTorsionFree (Abelianization (FundamentalGroup S p))) ∧
  ∃ (_ : ChartedSpace Plane S) (_ : IsManifold 𝓘(ℝ, Plane) ∞ S)
    (_ : RiemannianBundle (fun p : S => TangentSpace 𝓘(ℝ, Plane) p)),
    IsContMDiffRiemannianBundle 𝓘(ℝ, Plane) ∞ Plane
      (fun p : S => TangentSpace 𝓘(ℝ, Plane) p) ∧
    IsRiemannianManifold 𝓘(ℝ, Plane) S

def InjectivityRadiusAtLeast (S : Type) [MetricSpace S] (ε : ℝ) : Prop :=
  ∀ γ : ℝ → S, (∀ t : ℝ, ∃ U ∈ 𝓝 t, Isometry (U.domRestrict γ)) →
    ∀ r : ℝ, 0 < r → r < ε → dist (γ 0) (γ r) = r

def BoundedSurface (S : Type) [MetricSpace S] (D ε : ℝ) : Prop :=
  letI := borel S
  letI : BorelSpace S := ⟨rfl⟩
  ClosedOrientableSurface S ∧ Metric.diam (Set.univ : Set S) ≤ D ∧
  ENNReal.ofReal (Real.pi / 4) * Measure.hausdorffMeasure 2 (Set.univ : Set S) ≤
    ENNReal.ofReal D ∧
  InjectivityRadiusAtLeast S ε

theorem main :
    ∀ D ε : ℝ, 0 < D → 0 < ε → ∀ L : ℝ≥0, ∃ B : ℝ≥0,
      ∀ (S T : Type) [MetricSpace S] [MetricSpace T],
        BoundedSurface S D ε → BoundedSurface T D ε →
        ∀ f : C(S, T), LipschitzWith L f →
          (∃ g : C(S, T), Topology.IsEmbedding g ∧ f.Homotopic g) →
          ∃ g : C(S, T), Topology.IsEmbedding g ∧ ∃ H : f.Homotopy g,
            ∀ p : S, eVariationOn (fun t : I => H (t, p)) Set.univ ≤ B := by
  sorry

end OMA.S_mo_79126
