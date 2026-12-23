import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Normed.Group.AddCircle
import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
import Mathlib.Probability.Distributions.Gaussian.Real
import Mathlib.Topology.MetricSpace.GromovHausdorff

/-!
# Gromov–Hausdorff distance between the leaves of a foliation

Source: https://mathoverflow.net/questions/492189

The proposed estimate fails for every exponent already on the smooth cylinder
with circle leaves. Its metrics below are written intrinsically in periodic
coordinates: the angular coordinate has period one, and changes of angular
lift are translations. A positive coefficient `r(t)` gives the leaf metric
`r(t)^2 dx^2`, with arc-length coordinate `r(t)x` of period `r(t)`.
The ambient metric `a(t)^2 dt^2 + r(t)^2 dx^2` has volume density `a(t)r(t)`
and the tensor `∂ₜ gₜ` has pointwise norm `|(r²)'| / r²`.

There is a general upper bound using only the two intrinsic distance functions.
For slices on a common manifold, the bijection in that bound is the canonical
identification of their underlying points.
-/

namespace OMA.S_mo_492189

noncomputable section

open MeasureTheory GromovHausdorff
open scoped ENNReal

universe u v

/-- The smooth positive coefficients of a diagonal Riemannian metric on the cylinder. -/
structure CylinderMetric where
  lapse : ℝ → ℝ
  radius : ℝ → ℝ
  lapse_pos : ∀ t, 0 < lapse t
  radius_pos : ∀ t, 0 < radius t
  lapse_smooth : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) lapse
  radius_smooth : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) radius

/-- Change from the period-one angular coordinate to the leaf's arc-length coordinate. -/
def CylinderMetric.arcCoordinate (g : CylinderMetric) (t : ℝ) :
    UnitAddCircle ≃+ AddCircle (g.radius t) :=
  AddCircle.equivAddCircle 1 (g.radius t) one_ne_zero (g.radius_pos t).ne'

/-- The intrinsic Gromov–Hausdorff distance between two leaves. -/
def CylinderMetric.leafDist (g : CylinderMetric) (s t : ℝ) : ℝ :=
  letI : Fact (0 < g.radius s) := ⟨g.radius_pos s⟩
  letI : Fact (0 < g.radius t) := ⟨g.radius_pos t⟩
  ghDist (AddCircle (g.radius s)) (AddCircle (g.radius t))

/-- Riemannian volume from the determinant of the diagonal tensor in angular coordinates. -/
def CylinderMetric.volumeMeasure (g : CylinderMetric) : Measure (ℝ × UnitAddCircle) :=
  ((volume : Measure ℝ).withDensity (fun t ↦ ENNReal.ofReal (g.lapse t * g.radius t))).prod volume

/-- The tensor norm of the time derivative of the induced leaf metric. -/
def CylinderMetric.variation (g : CylinderMetric) (z : ℝ × UnitAddCircle) : ℝ :=
  |deriv (fun t ↦ g.radius t ^ 2) z.1| / g.radius z.1 ^ 2

theorem main :
    (∀ (g : CylinderMetric) (t : ℝ) (x y : UnitAddCircle),
      dist (g.arcCoordinate t x) (g.arcCoordinate t y) = g.radius t * dist x y) ∧
    (∀ (p : ℝ≥0∞) (C : ℝ), 1 ≤ p → 0 < C →
      ∃ (g : CylinderMetric) (s t : ℝ), s < t ∧
        MemLp g.variation p g.volumeMeasure ∧
        C * lpNorm g.variation p g.volumeMeasure < g.leafDist s t) ∧
    (∀ (X : Type u) (Y : Type v) [MetricSpace X] [CompactSpace X] [Nonempty X]
      [MetricSpace Y] [CompactSpace Y] [Nonempty Y] (e : X ≃ Y) (δ : ℝ),
        (∀ x y, |dist x y - dist (e x) (e y)| ≤ δ) → ghDist X Y ≤ δ / 2) := by
  sorry

end

end OMA.S_mo_492189
