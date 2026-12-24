import Mathlib

/-!
Source: https://mathoverflow.net/questions/414562

The question asks whether the one-sided Fourier equation
`∫₀^∞ f(t) exp(-i t x) dt = λ f(1/x)/x` for every real `x > 0`
has a continuous solution on the positive real axis other than the power functions.
We assert existence for some nonzero complex constant `λ`, excluding all scalar
multiples of a single complex power. The integral is improper at infinity, with
an integrable integrand on each bounded interval from zero.
-/

namespace OMA.S_mo_414562

open Set Filter MeasureTheory
open scoped Topology Interval

/-- The truncated one-sided Fourier integrand. -/
noncomputable def kernel (f : ℝ → ℂ) (x t : ℝ) : ℂ :=
  f t * Complex.exp (-(t : ℂ) * (x : ℂ) * Complex.I)

theorem main :
    ∃ (f : ℝ → ℂ) (lam : ℂ), lam ≠ 0 ∧ ContinuousOn f (Ioi 0) ∧
      (∀ x : ℝ, 0 < x →
        (∀ R : ℝ, 0 < R → IntervalIntegrable (kernel f x) volume 0 R) ∧
        Tendsto (fun R : ℝ => ∫ t in (0 : ℝ)..R, kernel f x t) atTop
          (𝓝 (lam * ((x⁻¹ : ℝ) : ℂ) * f x⁻¹))) ∧
      (∀ c a : ℂ, ∃ x : ℝ, 0 < x ∧ f x ≠ c * (x : ℂ) ^ a) := by
  sorry

end OMA.S_mo_414562
