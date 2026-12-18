import Mathlib

/-!
# Entire nonvanishing characteristic function implies quasi-infinite divisibility?

Source: https://mathoverflow.net/questions/498443
Credit: @TannerHurst

A probability distribution `μ` on `ℝ` is quasi-infinitely divisible if there are infinitely
divisible distributions `ν₁` and `ν₂` with `μ ∗ ν₁ = ν₂`. Lindner, Pan and Sato showed that a
distribution supported on `ℤ` is quasi-infinitely divisible as soon as its characteristic
function has no zeros on `ℝ`, and gave a distribution on `ℝ` whose characteristic function has
no real zeros but which is not quasi-infinitely divisible (its characteristic function is not
holomorphic near the origin).

Question: if the characteristic function of a probability distribution on `ℝ` is entire and has
no zeros in the whole of `ℂ`, is the distribution quasi-infinitely divisible?

The statement below claims that the answer is yes.

Notes on the translation.

* `charFun μ t = ∫ exp (i t x) dμ(x)` is Mathlib's characteristic function. It is entire and
  nonvanishing when it is the restriction to `ℝ` of a function `F : ℂ → ℂ` that is complex
  differentiable everywhere and has no zeros.
* `Measure.conv` is Mathlib's convolution of measures (the law of a sum of independent random
  variables). `convPow ρ n` is the `n`-fold convolution power, with `convPow ρ 0` the point mass
  at `0`.
* A distribution is infinitely divisible if for every `n ≥ 1` it is the `n`-fold convolution
  power of some probability distribution.
-/

namespace OMA.S_mo_498443

open MeasureTheory

/-- The `n`-fold convolution power of a measure on `ℝ`; the `0`-th power is the point mass at
`0`. -/
noncomputable def convPow (ρ : Measure ℝ) : ℕ → Measure ℝ
  | 0 => Measure.dirac 0
  | n + 1 => (convPow ρ n).conv ρ

/-- A probability measure on `ℝ` is infinitely divisible if for every `n ≥ 1` it is the `n`-fold
convolution power of some probability measure. -/
def IsInfinitelyDivisible (ν : Measure ℝ) : Prop :=
  IsProbabilityMeasure ν ∧
    ∀ n : ℕ, 0 < n → ∃ ρ : Measure ℝ, IsProbabilityMeasure ρ ∧ convPow ρ n = ν

/-- A probability measure `μ` on `ℝ` is quasi-infinitely divisible if `μ ∗ ν₁ = ν₂` for some
infinitely divisible `ν₁` and `ν₂`. -/
def IsQuasiInfinitelyDivisible (μ : Measure ℝ) : Prop :=
  ∃ ν₁ ν₂ : Measure ℝ, IsInfinitelyDivisible ν₁ ∧ IsInfinitelyDivisible ν₂ ∧ μ.conv ν₁ = ν₂

theorem main : ∀ (μ : Measure ℝ) [IsProbabilityMeasure μ],
    (∃ F : ℂ → ℂ, Differentiable ℂ F ∧ (∀ z, F z ≠ 0) ∧ ∀ t : ℝ, F t = charFun μ t) →
    IsQuasiInfinitelyDivisible μ := by
  sorry

end OMA.S_mo_498443
