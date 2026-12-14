import Mathlib.Data.Real.Basic
import Mathlib.RingTheory.Polynomial.Chebyshev

/-!
# Coefficient norm of a shifted Chebyshev polynomial

Source: MathOverflow question 389979, https://mathoverflow.net/questions/389979.
Credit: @francescog91

We read decreasing as nonincreasing. The stated interval for the shift is
the closed interval from zero to the right endpoint.
-/

namespace OMA.S_mo_389979

open Polynomial
open scoped BigOperators

/-- The first-kind Chebyshev polynomial shifted to the interval
from the negative of the shift to the right endpoint, and normalized at one. -/
noncomputable def shifted (k : ℕ) (ρ ε : ℝ) : ℝ[X] :=
  let T := Chebyshev.T ℝ (k : ℤ)
  let affine := C (2 / (ρ + ε)) * X + C (2 * ε / (ρ + ε) - 1)
  C (|T.eval (2 * (1 + ε) / (ρ + ε) - 1)|⁻¹) * T.comp affine

/-- The sum of absolute values of the coefficients of a polynomial. -/
noncomputable def coefficientNorm (p : ℝ[X]) : ℝ :=
  ∑ j ∈ p.support, |p.coeff j|

theorem main :
    ∀ (ρ : ℝ), 0 < ρ → ρ < 1 → ∀ (k : ℕ), 0 < k →
      AntitoneOn (fun ε => coefficientNorm (shifted k ρ ε)) (Set.Icc 0 ρ) := by
  sorry

end OMA.S_mo_389979
