import Mathlib

/-!
# Regularity of Alexandrov isometric embedding

Source: https://mathoverflow.net/questions/495278
Credit: @ryouiki

Mohammad Ghomi asks about a smooth Riemannian three-manifold. Local Euclidean
upper triangle comparison is the metric characterization of nonpositive
sectional curvature. No global CAT(0), ambient completeness, or simple
connectivity hypothesis is imposed. Convexity in the ambient manifold means
that at least one minimizing segment between each pair of body points stays
in the body. The conclusion concerns a given intrinsic Euclidean realization.
For the metric comparison formulation see Alexander, Kapovitch and Petrunin,
https://arxiv.org/abs/1903.08539, and Kapovich, Leeb and Millson,
https://www.math.ucdavis.edu/~kapovich/EPR/klm2.pdf, section 2.1.
-/

noncomputable section

open Set Manifold Bundle
open scoped Bundle ContDiff ENNReal Manifold

namespace OMA.S_mo_495278

abbrev Plane := EuclideanSpace ℝ (Fin 2)
abbrev Space := EuclideanSpace ℝ (Fin 3)

/-- A constant-speed minimizing segment parametrized on the unit interval. -/
def IsSegment {X : Type*} (d : X → X → ℝ) (x y : X) (γ : unitInterval → X) : Prop :=
  γ 0 = x ∧ γ 1 = y ∧
    ∀ s t : unitInterval, d (γ s) (γ t) = |(s : ℝ) - (t : ℝ)| * d x y

/-- Existence of ambient minimizing geodesics lying in the subset. -/
def GeodesicallyConvex {X : Type*} (d : X → X → ℝ) (K : Set X) : Prop :=
  ∀ x ∈ K, ∀ y ∈ K, ∃ γ : unitInterval → X,
    IsSegment d x y γ ∧ ∀ t, γ t ∈ K

/-- Squared Euclidean comparison distance from a vertex to the point at
    fraction t of the opposite side, by the Euclidean cosine law. -/
def comparisonSq {X : Type*} (d : X → X → ℝ) (p x y : X) (t : unitInterval) : ℝ :=
  (1 - (t : ℝ)) * (d p x)^2 + t * (d p y)^2 - t * (1 - (t : ℝ)) * (d x y)^2

/-- Every point has a geodesic ball whose restricted distances satisfy
    the CAT(0) vertex-to-opposite-side inequality. -/
def LocallyCATZero (M : Type*) [MetricSpace M] : Prop :=
  ∀ o : M, ∃ r : ℝ, 0 < r ∧ GeodesicallyConvex dist (Metric.ball o r) ∧
    ∀ p ∈ Metric.ball o r, ∀ x ∈ Metric.ball o r, ∀ y ∈ Metric.ball o r,
      ∀ γ : unitInterval → M, IsSegment dist x y γ →
        (∀ u, γ u ∈ Metric.ball o r) →
        ∀ t, (dist p (γ t))^2 ≤ comparisonSq dist p x y t

/-- Intrinsic length metric of a subset. The variation is computed in the
    ambient metric, and each path stays in the subset throughout. -/
def surfaceEDist {M : Type*} [MetricSpace M] (S : Set M) (x y : S) : ℝ≥0∞ :=
  ⨅ γ : Path x y, eVariationOn (fun t : unitInterval => (γ t : M)) univ

def surfaceDist {M : Type*} [MetricSpace M] (S : Set M) (x y : S) : ℝ :=
  (surfaceEDist S x y).toReal

/-- Intrinsic CBB(0) comparison for every minimizing segment. Finiteness
    and existence of segments are explicit, including on small or empty spaces. -/
def IntrinsicCBBZero {M : Type*} [MetricSpace M] (S : Set M) : Prop :=
  (∀ x y : S, surfaceEDist S x y ≠ ⊤) ∧
  (∀ x y : S, ∃ γ : unitInterval → S, IsSegment (surfaceDist S) x y γ) ∧
  ∀ p x y : S, ∀ γ : unitInterval → S, IsSegment (surfaceDist S) x y γ →
    ∀ t, comparisonSq (surfaceDist S) p x y t ≤ (surfaceDist S p (γ t))^2

/-- A subset admitting a C¹ manifold structure without boundary for which
    its inclusion into the three-manifold is a C¹ embedding. -/
def IsCOneSurface {M : Type*} [TopologicalSpace M] [ChartedSpace Space M]
    (S : Set M) : Prop :=
  ∃ h : ChartedSpace Plane S, letI := h
    IsManifold (𝓘(ℝ, Plane)) 1 S ∧
      Manifold.IsSmoothEmbedding (𝓘(ℝ, Plane)) (𝓘(ℝ, Space)) 1 (Subtype.val : S → M)

/-- The regularity question for a given isometry of the intrinsic surfaces.
    The source calls the Euclidean realization a convex surface in R³. Here
    it is the boundary of a compact convex body with nonempty interior. -/
theorem main :
    ∀ (M : Type*) [MetricSpace M] [ChartedSpace Space M]
      [IsManifold (𝓘(ℝ, Space)) ∞ M]
      [RiemannianBundle (fun p : M => TangentSpace (𝓘(ℝ, Space)) p)]
      [IsContMDiffRiemannianBundle (𝓘(ℝ, Space)) ∞ Space
        (fun p : M => TangentSpace (𝓘(ℝ, Space)) p)]
      [IsRiemannianManifold (𝓘(ℝ, Space)) M],
      LocallyCATZero M →
      ∀ K : Set M, IsCompact K → (interior K).Nonempty →
        GeodesicallyConvex dist K → IsCOneSurface (frontier K) →
        IntrinsicCBBZero (frontier K) →
      ∀ K' : Set Space, IsCompact K' → (interior K').Nonempty → Convex ℝ K' →
      ∀ e : ↥(frontier K) ≃ ↥(frontier K'),
        (∀ x y, surfaceEDist (frontier K') (e x) (e y) = surfaceEDist (frontier K) x y) →
        IsCOneSurface (frontier K') := by
  sorry

end OMA.S_mo_495278
