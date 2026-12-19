import Mathlib

/-!
Source: https://mathoverflow.net/questions/69641/recursive-sum-of-products-of-bessel-functions

The question asks to evaluate the bilateral series
`S₀(x,y) = ∑_{n ∈ ℤ} (-1)^n I_{2n}(x) I_n(y)`.
The author's edit identifies a generalized Bessel function as a solution.
Its integral representation is the average of `exp(x cos t - y cos (2t))`
over one full period. This is the order-zero, frequency-(1,2) case of the
modified generating function, with second argument negated.
See https://arxiv.org/abs/quant-ph/0608216v1, equations (38)–(40).

The integer-order modified Bessel function of the first kind is the Fourier
coefficient of `t ↦ exp(z cos t)` on the circle of period `2π`.
The cosine integral in https://dlmf.nist.gov/10.32.E3 is its even-integrand form.
-/

namespace OMA.S_mo_69641


open scoped Real

/-- The exponential generating function on the circle of period `2π`. -/
noncomputable def wave (z : ℂ) (t : AddCircle (2 * π)) : ℂ :=
  Complex.exp (z / 2 * (fourier 1 t + fourier (-1) t))

/-- The integer-order modified Bessel function of the first kind. -/
noncomputable def besselI (n : ℤ) (z : ℂ) : ℂ :=
  letI : Fact (0 < (2 : ℝ) * π) := ⟨by positivity⟩
  fourierCoeff (wave z) n

theorem main : ∀ x y : ℂ,
    HasSum (fun n : ℤ => (-1 : ℂ) ^ n * besselI (2 * n) x * besselI n y)
      ((1 / (2 * π) : ℝ) • ∫ t in (0 : ℝ)..2 * π,
        Complex.exp (x * (Real.cos t : ℂ) - y * (Real.cos (2 * t) : ℂ))) := by
  sorry

end OMA.S_mo_69641
