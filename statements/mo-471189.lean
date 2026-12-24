import Mathlib

/-!
# Involution of 3-sphere

Source: https://mathoverflow.net/questions/471189
Author: Anton Petrunin

Suppose that a closed geodesic `γ` is the fixed-point set of an isometric involution on `(S³, g)`.
Assume that the sectional curvature of `g` is at least `1`. Is it true that `length(γ) ≤ 2π`?

Formalization notes:
* We model the underlying smooth manifold `S³` as `Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1`,
  endowed with a smooth Riemannian metric `g` (`ContMDiffRiemannianMetric` of class `∞`) whose
  induced distance (`riemannianEDist`) defines the metric structure on `S³`.
* Sectional curvature `≥ 1` is expressed via the equivalent Toponogov/Alexandrov `CBB(1)` local
  comparison inequality: every point has a neighborhood `U` such that for all `p, x, y, z ∈ U`
  with `dist x z + dist z y = dist x y` (`z` on a minimizing geodesic from `x` to `y`),
  `0 < dist x y < π`, and `dist p x + dist p y + dist x y < 2π`, we have
  `sin c * cos m ≤ sin t * cos a + sin s * cos b` (where `a = dist p x`, `b = dist p y`,
  `c = dist x y`, `s = dist x z`, `t = dist z y`, `m = dist p z`).
* A simple closed geodesic `γ` of length `L > 0` is parameterized at unit speed by a periodic curve
  `γ : ℝ → S³` with `γ (t + L) = γ t`, injective on `[0, L)`, that is locally minimizing
  (every `t` has `δ > 0` such that `dist (γ u) (γ v) = |u - v|` for `u, v ∈ (t - δ, t + δ)`).
* `τ : S³ → S³` is a nontrivial isometric involution (`τ ∘ τ = id`, `τ ≠ id`, preserves
  `riemannianEDist`) whose fixed-point set is `Set.range γ`.
-/

namespace OMA.S_mo_471189

open Bundle Manifold MeasureTheory Set
open scoped Manifold ContDiff ENNReal

noncomputable section

abbrev E4 := EuclideanSpace ℝ (Fin 4)
abbrev S3 := Metric.sphere (0 : E4) 1
noncomputable abbrev I3 := 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))

/-- Local Alexandrov `CBB(1)` triangle comparison inequality (equivalent to sectional curvature
`≥ 1` for smooth complete Riemannian manifolds). -/
def CurvatureGEOne (d : S3 → S3 → ℝ) : Prop :=
  ∀ u : S3, ∃ U ∈ nhds u, ∀ p ∈ U, ∀ x ∈ U, ∀ y ∈ U, ∀ z ∈ U,
    let a := d p x
    let b := d p y
    let c := d x y
    let s := d x z
    let t := d z y
    let m := d p z
    s + t = c → 0 < c → c < Real.pi → a + b + c < 2 * Real.pi →
      Real.sin c * Real.cos m ≤ Real.sin t * Real.cos a + Real.sin s * Real.cos b

/-- Unit-speed parameterization of a simple closed geodesic of length `L > 0` with respect to
a distance function `d`. -/
def IsSimpleClosedGeodesic (d : S3 → S3 → ℝ) (γ : ℝ → S3) (L : ℝ) : Prop :=
  0 < L ∧
  (∀ t : ℝ, γ (t + L) = γ t) ∧
  (∀ u ∈ Set.Ico 0 L, ∀ v ∈ Set.Ico 0 L, γ u = γ v → u = v) ∧
  (∀ t : ℝ, ∃ δ : ℝ, 0 < δ ∧
    ∀ u ∈ Set.Ioo (t - δ) (t + δ), ∀ v ∈ Set.Ioo (t - δ) (t + δ),
      d (γ u) (γ v) = |u - v|)

/-- For every smooth Riemannian metric `g` on `S³` with sectional curvature `≥ 1`, if a simple
closed geodesic `γ` of length `L` is the fixed-point set of a nontrivial isometric involution `τ`,
then `L ≤ 2π`. -/
theorem main :
    ∀ (g : ContMDiffRiemannianMetric I3 ∞ (EuclideanSpace ℝ (Fin 3))
        (fun x : S3 => TangentSpace I3 x)),
      letI : RiemannianBundle (fun x : S3 => TangentSpace I3 x) := ⟨g.toRiemannianMetric⟩
      let d : S3 → S3 → ℝ := fun x y => (riemannianEDist I3 x y).toReal
      CurvatureGEOne d →
      ∀ (τ : S3 → S3) (γ : ℝ → S3) (L : ℝ),
        (∀ x, τ (τ x) = x) →
        τ ≠ id →
        (∀ x y, riemannianEDist I3 (τ x) (τ y) = riemannianEDist I3 x y) →
        IsSimpleClosedGeodesic d γ L →
        {x : S3 | τ x = x} = Set.range γ →
        L ≤ 2 * Real.pi := by
  sorry

end

end OMA.S_mo_471189
