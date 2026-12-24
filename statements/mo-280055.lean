import Mathlib

/-!
# Closed form for the lattice sum of (a^2+m^2+n^2)^(-3/2)
Source: https://mathoverflow.net/questions/280055
The asker wants a closed form for `S(a) = sum_{m,n in Z} (a^2+m^2+n^2)^(-3/2)`.
The claim below (a classical Poisson-summation / Epstein-zeta type evaluation) is that for every
`a > 0` both series converge and
`S(a) = (2 pi / a) * sum_{(k,l) in Z^2} exp(-2 pi a sqrt(k^2+l^2))`,
an exponentially convergent closed form (Bessel K_{1/2} is elementary).
-/

namespace OMA.S_mo_280055

theorem main : ∀ a : ℝ, 0 < a →
    Summable (fun p : ℤ × ℤ => ((a ^ 2 + (p.1 : ℝ) ^ 2 + (p.2 : ℝ) ^ 2) ^ (3 / 2 : ℝ))⁻¹) ∧
    Summable (fun p : ℤ × ℤ => Real.exp (-(2 * Real.pi * a * Real.sqrt ((p.1 : ℝ) ^ 2 + (p.2 : ℝ) ^ 2)))) ∧
    ∑' p : ℤ × ℤ, ((a ^ 2 + (p.1 : ℝ) ^ 2 + (p.2 : ℝ) ^ 2) ^ (3 / 2 : ℝ))⁻¹ =
      (2 * Real.pi / a) *
        ∑' p : ℤ × ℤ, Real.exp (-(2 * Real.pi * a * Real.sqrt ((p.1 : ℝ) ^ 2 + (p.2 : ℝ) ^ 2))) := by
  sorry

end OMA.S_mo_280055
