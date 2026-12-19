import Mathlib

/-!
# Codifferential relative to a continuous metric

Can a continuous Riemannian metric define an L² codifferential on every smooth
form? The circle ℝ/ℤ is a smooth compact oriented manifold without boundary.
For the metric `g = w⁻² dx²`, where `w(x) = 1 + √dist(x, ℤ)`, the smooth
one-form `dx` has no L² codifferential.

The norm of the class of `x` in `AddCircle 1` gives its distance to ℤ. The
statement checks continuity, periodicity, and positivity of the metric
coefficient. Its positive square root `w⁻¹` is the volume density, so the L²
condition uses Lebesgue measure on one period with density `w⁻¹`. Endpoints
have measure zero. Smooth functions on the circle lift precisely to smooth
one-periodic functions `test` on ℝ. Since `d test = test' dx`, the inverse
metric coefficient `w²` gives the pointwise pairing `w² * test'` with
`dx`. Multiplying by `w⁻¹` gives the integrand `w * test'`. For functions,
the pointwise pairing is ordinary multiplication, giving the other integrand
`test * (codifferential / w)` after multiplication by the volume density.
Thus the displayed identity for every smooth periodic test is exactly the
adjoint identity for an L² value of the codifferential of `dx`.

The failure is specifically one of square integrability, as in the Hilbert-space
adjoint framework of the asker's own answer. A weak codifferential of `dx` does exist
as a function, behaving like `-1/(2√x)` near the integers. It lies in `L^p` for every
`p < 2` but not in `L²`. Weakly or distributionally, as Deane Yang's comments suggest,
it is defined.

Slobodan Simić's posted answer explains the domain restriction for the
unbounded L² adjoint. The explicit circle counterexample is ours.
Source: https://mathoverflow.net/questions/259537/codifferential-relative-to-a-continuous-metric
-/

open MeasureTheory Set
open scoped ContDiff

namespace OMA.S_mo_259537

theorem main :
    let w : ℝ → ℝ := fun x => 1 + Real.sqrt ‖(x : AddCircle (1 : ℝ))‖
    let coefficient : ℝ → ℝ := fun x => (w x ^ 2)⁻¹
    let periodMeasure : Measure ℝ := volume.restrict (Ioo (0 : ℝ) 1)
    let metricVolume := periodMeasure.withDensity (fun x => ENNReal.ofReal ((w x)⁻¹))
    Continuous coefficient ∧ Function.Periodic coefficient 1 ∧ (∀ x, 0 < coefficient x) ∧
    ¬ ∃ codifferential : ℝ → ℝ, MemLp codifferential 2 metricVolume ∧
      ∀ test : ℝ → ℝ, ContDiff ℝ ∞ test → Function.Periodic test 1 →
        (∫ x, w x * deriv test x ∂periodMeasure) =
          ∫ x, test x * (codifferential x / w x) ∂periodMeasure := by
  sorry

end OMA.S_mo_259537
