import Mathlib

/-!
Source: https://mathoverflow.net/questions/394064
Credit: @Kay0k1

Rational base cyclotomic tower: complex exponential values at reciprocal integers give primitive division points compatible under every divisibility transition. No generation theorem for general totally real fields.
-/

namespace OMA.S_mo_394064

theorem main :
  ∀ n m : ℕ, n ≠ 0 → m ≠ 0 →
    IsPrimitiveRoot (Complex.exp (2 * Real.pi * Complex.I / (n:ℂ))) n ∧
    Complex.exp (2 * Real.pi * Complex.I / ((n:ℂ) * m)) ^ m =
      Complex.exp (2 * Real.pi * Complex.I / (n:ℂ)) := by
  sorry

end OMA.S_mo_394064
