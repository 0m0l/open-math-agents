import Mathlib

/-!
# Boundedness of random linear homogeneous difference equations

Source: https://mathoverflow.net/questions/35898

The source asks for conditions that keep solutions of a linear homogeneous recurrence with
random coefficients bounded as the index grows. It also asks about higher order and explicit
time dependence.

`main` gives a sufficient condition on the law of the coefficients. The sum over time of the
expected positive excess of the absolute coefficient sum above one must be finite. Every
solution is then almost surely bounded.

Formalization notes:
* An order-`k` recurrence expresses the term at `n + k` using the terms at `n + j` for
  `j : Fin k`. In order two, the coefficients at offsets zero and one correspond to
  the source's $G(a(n+1))$ and $F(a(n+1))$.
* Each coefficient is a measurable complex random variable. Its time index permits explicit
  time dependence as well as dependence through the source's random parameter.
* The expectations are nonnegative Lebesgue integrals. The recurrence may hold almost surely,
  and the asserted bound may depend on the sample and on the solution.
-/

namespace OMA.S_mo_35898

open MeasureTheory
open scoped BigOperators ENNReal

noncomputable def coefficientExcess {k : ℕ} (c : Fin k → ℂ) : ℝ :=
  max 0 ((∑ j, ‖c j‖) - 1)

theorem main : ∀ {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (k : ℕ), 0 < k →
    ∀ (c : Ω → ℕ → Fin k → ℂ) (y : Ω → ℕ → ℂ),
      (∀ n j, Measurable fun ω => c ω n j) →
      (∀ᵐ ω ∂μ, ∀ n, y ω (n + k) + ∑ j, c ω n j * y ω (n + j) = 0) →
      (∑' n, ∫⁻ ω, ENNReal.ofReal (coefficientExcess (c ω n)) ∂μ) < ∞ →
      ∀ᵐ ω ∂μ, ∃ B : ℝ, ∀ n, ‖y ω n‖ ≤ B := by
  sorry

end OMA.S_mo_35898
