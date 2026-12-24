import Mathlib

/-!
# The fixed-volume coffee cup that minimizes average surface area

Michael McLaughlin asks for a radius profile minimizing equation (2) at fixed
positive volume and conjectures that its average area equals the total area of
a sphere of the same maximum radius. The profile he proposed is a global
minimizer, and every minimizer has strictly greater average area than that
sphere. The posted calculation establishes stationarity and leaves the global
comparison open. See https://mathoverflow.net/questions/447083 and
https://math.stackexchange.com/questions/4692831/#4703322.
-/

namespace OMA.S_mo_447083

open MeasureTheory Set

/-- The side ribbon integrand in equation (2), before the factor 2π²/V.
The inner integral is the volume remaining above the ribbon divided by π. -/
noncomputable def side (h : ℝ) (r : ℝ → ℝ) (z : ℝ) : ℝ :=
  r z * (∫ t in z..h, r t ^ 2) * Real.sqrt (1 + deriv r z ^ 2)

/-- The radius is continuous up to the endpoints and differentiable wherever
the side formula uses its derivative in the interior. The weighted side area
is finite. The height and both endpoint radii are free. -/
def Admissible (V h : ℝ) (r : ℝ → ℝ) : Prop :=
  0 < h ∧ ContinuousOn r (Icc 0 h) ∧ (∀ z ∈ Icc 0 h, 0 ≤ r z) ∧
    DifferentiableOn ℝ r (Ioo 0 h) ∧ IntervalIntegrable (side h r) volume 0 h ∧
    Real.pi * (∫ z in 0..h, r z ^ 2) = V

/-- Equation (2), in its original units. The bottom disk contributes πr(0)².
The liquid surface disk contributes π²/V times the integral of r⁴, because its
area and the drain-time weight both contain r². The side contributes 2π²/V
times the integral of the side ribbon weighted by the volume above it. -/
noncomputable def averageArea (V h : ℝ) (r : ℝ → ℝ) : ℝ :=
  Real.pi * r 0 ^ 2 + Real.pi ^ 2 / V * (∫ z in 0..h, r z ^ 4) +
    2 * Real.pi ^ 2 / V * (∫ z in 0..h, side h r z)

/-- McLaughlin's proposed profile dilated in height and radius by s. -/
noncomputable def profile (s z : ℝ) : ℝ :=
  s * (9 - 2 * (z / s)) * Real.sqrt ((z / s) / 54)

/-- A global minimizer at each positive volume, its area and maximum radius,
and the strict sphere comparison at the maximum radius of any minimizer. -/
theorem main : ∀ (V : ℝ), 0 < V →
    let s := (V / (81 * Real.pi / 32)) ^ (1 / 3 : ℝ)
    let h := (9 / 2 : ℝ) * s
    let r := profile s
    Admissible V h r ∧
      (∀ H f, Admissible V H f → averageArea V h r ≤ averageArea V H f) ∧
      IsGreatest (r '' Icc 0 h) s ∧
      averageArea V h r = (81 / 20 : ℝ) * Real.pi * s ^ 2 ∧
      (∀ H f R, Admissible V H f → averageArea V H f = averageArea V h r →
        IsGreatest (f '' Icc 0 H) R →
        R = s ∧ 4 * Real.pi * R ^ 2 < averageArea V H f) := by
  sorry

end OMA.S_mo_447083
