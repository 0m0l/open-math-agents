import Mathlib

/-!
# MathOverflow 314144: a Cauchy-weighted integral of the zeta function

Source: https://mathoverflow.net/questions/314144
The question asks for a closed form for the integral of the Riemann zeta function on
the critical line against the weight one over the sum of the squares of t minus a and b.
The parameters are real, with b nonzero so the weight has no pole on the integration line.
The integral is the complex-valued Lebesgue integral in the real variable t.
Mathlib's riemannZeta₀ is zeta with its pole term removed, with the value at 1 supplied by
continuous extension. This notation gives a single formula even when the two poles coincide.
Already answered on MathOverflow: yes, by Paul Garrett in answer 314187.
Credit: @mjkang-estrella
-/

namespace OMA.S_mo_314144

theorem main : ∀ (a b : ℝ), b ≠ 0 →
    (∫ t : ℝ, riemannZeta (1 / 2 + (t : ℂ) * Complex.I) /
      (↑((t - a) ^ 2 + b ^ 2) : ℂ)) =
    (↑(Real.pi / |b|) : ℂ) *
      (riemannZeta₀ (1 / 2 + ((|b| : ℝ) : ℂ) + (a : ℂ) * Complex.I) -
        (1 / 2 + ((|b| : ℝ) : ℂ) - (a : ℂ) * Complex.I)⁻¹) := by
  sorry

end OMA.S_mo_314144
