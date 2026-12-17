import Mathlib

/-!
# Degree of the tangent field on a regular planar level circle

Source: https://mathoverflow.net/questions/513891
Context: R. Lutz, §3.3, https://www.numdam.org/item/?id=AIF_1977__27_3_1_0

Let `Σ` be the regular zero level of `φ` in an open disk, and suppose it is
diffeomorphic to a circle. The map `(∂ₓ₃ φ, -∂ₓ₂ φ)` on `Σ`, followed by
radial projection to the unit circle, has degree of absolute value one.
It has degree one for counterclockwise traversal in the `(x₂,x₃)` plane.
At a point of minimum `x₂`, this traversal has negative `x₃` velocity.

We use a period-one regular parametrization of the level circle, injective
on `[0,1)`. Continuous first derivatives suffice. The imaginary part of a
continuous logarithm lifts the angle of the radial projection.
-/

namespace OMA.S_mo_513891

/-- The quarter-turned gradient, with complex coordinates `x₂ + I x₃`. -/
noncomputable def tangentField (φ : ℂ → ℝ) (z : ℂ) : ℂ :=
  (fderiv ℝ φ z Complex.I : ℂ) - (fderiv ℝ φ z 1 : ℂ) * Complex.I

/-- The degree is the angle change, measured in turns, in one period. -/
def HasDegree (g : ℝ → ℂ) (n : ℤ) : Prop :=
  ∃ L : ℝ → ℂ, Continuous L ∧ (∀ t, Complex.exp (L t) = g t) ∧
    ∀ t, (L (t + 1)).im - (L t).im = 2 * Real.pi * (n : ℝ)

theorem main : ∀ (c : ℂ) (r : ℝ) (hr : 0 < r) (φ : ℂ → ℝ)
    (hφ : ContDiffOn ℝ 1 φ (Metric.ball c r))
    (hregular : ∀ z ∈ Metric.ball c r, φ z = 0 → fderiv ℝ φ z ≠ 0)
    (γ : ℝ → ℂ) (hγ : ContDiff ℝ 1 γ) (hperiod : Function.Periodic γ 1)
    (hinj : Set.InjOn γ (Set.Ico 0 1))
    (hvelocity : ∀ t, deriv γ t ≠ 0)
    (hlevel : Set.range γ = {z ∈ Metric.ball c r | φ z = 0}),
    ∃ n : ℤ, HasDegree (fun t => tangentField φ (γ t)) n ∧
      (n = 1 ∨ n = -1) ∧
      ∀ s : ℝ, (∀ t : ℝ, (γ s).re ≤ (γ t).re) →
        n = if (deriv γ s).im < 0 then 1 else -1 := by
  sorry

end OMA.S_mo_513891
