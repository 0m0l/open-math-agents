import Mathlib

/-!
# The kernel constant for Delta + (-Delta)^(1/2): it is not bounded uniformly in r
Source: https://mathoverflow.net/questions/474293

The asker (following the proof of the Schauder-type smoothing estimate for the heat semigroup)
reduces the estimate `||P_r f||_{alpha+delta} <= c r^{-delta/2} ||f||_alpha` to the finiteness of the
constant
`c(r) = int_{R^d} | int_{R^d} e^{2 pi i <x,y>} e^{-|y|^2 + r^{1/2} |y|} dy | dx`
and asks whether it can be bounded uniformly in `r`.

Claim proved here, in every dimension `d >= 1`: for every `r >= 0`, `c(r) >= e^{r/4}` (as an element
of `[0, infinity]`, the integral being a Lebesgue integral of the absolute value of the inner
Fourier integral), hence no bound `c(r) <= C` holds for all `r >= 0`.  (A bound on a bounded interval
`[0, U]` is not addressed by this statement.)
-/

namespace OMA.S_mo_474293

/-- The constant `c(r)` of the question in dimension `d`, as an extended nonnegative real. -/
noncomputable def cConst (d : ℕ) (r : ℝ) : ENNReal :=
  ∫⁻ x : EuclideanSpace ℝ (Fin d),
    ‖∫ y : EuclideanSpace ℝ (Fin d),
        Complex.exp (2 * ((Real.pi : ℝ) : ℂ) * Complex.I * ((inner ℝ x y : ℝ) : ℂ)) *
          ((Real.exp (-‖y‖ ^ 2 + Real.sqrt r * ‖y‖) : ℝ) : ℂ)‖ₑ

theorem main : ∀ d : ℕ, 0 < d →
    (∀ r : ℝ, 0 ≤ r → ENNReal.ofReal (Real.exp (r / 4)) ≤ cConst d r) ∧
    ¬ ∃ C : NNReal, ∀ r : ℝ, 0 ≤ r → cConst d r ≤ C := by
  sorry

end OMA.S_mo_474293
