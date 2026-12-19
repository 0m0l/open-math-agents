import Mathlib

/-!
# Laplace transform of power of zeta function
Source: https://mathoverflow.net/questions/414365

The question asks for the region of absolute convergence of the given gamma and zeta
integral on the line with real part one half. A complex power of the base is evaluated
using a logarithm of that base. The theorem gives the exact criterion for every such
logarithm: its imaginary part must be strictly between minus and plus kπ/2. Taking the
principal logarithm gives this condition on the principal argument of the base. Taking
the analytic lift k(log(2π) + iπ/2) − is gives the strip 0 < Re s < kπ.

Integration over real t parametrizes the entire vertical line. The factor from dz has
unit modulus, and Integrable tests absolute convergence. The exponent k is a positive
integer. The supplied page contains no answer.
-/

namespace OMA.S_mo_414365

noncomputable def verticalPoint (t : ℝ) : ℂ := 1 / 2 + t * Complex.I

noncomputable def verticalIntegrand (k : ℕ) (s L : ℂ) (t : ℝ) : ℂ :=
  Complex.exp (Complex.I * s / 2) *
    Complex.Gamma (verticalPoint t) ^ k *
    riemannZeta (verticalPoint t) ^ (2 * k) *
    Complex.exp (-(verticalPoint t) * L)

theorem main : ∀ (k : ℕ) (s L : ℂ), 0 < k →
    Complex.exp L = (2 * (Real.pi : ℂ) * Complex.I) ^ k * Complex.exp (-Complex.I * s) →
    (MeasureTheory.Integrable (verticalIntegrand k s L) ↔
      |L.im| < (k : ℝ) * Real.pi / 2) := by
  sorry

end OMA.S_mo_414365
