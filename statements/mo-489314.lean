import Mathlib

namespace OMA.S_mo_489314

/-- For every positive integer `d`, the candidate Bernstein-Sato polynomial
`b(s) = ∏_{j=1}^d (s + j/d)` vanishes at `-1`, has only negative rational roots,
and satisfies the Bernstein-Sato functional equation for `f(x) = x^d` with
differential operator `(1 / d^d) * (d/dx)^d` for all natural exponents `s`. -/
theorem main :
    ∀ d : ℕ, 1 ≤ d →
      ∃ b : Polynomial ℚ,
        b.Monic ∧
        b.eval (-1) = 0 ∧
        (∀ r : ℚ, b.eval r = 0 → r < 0) ∧
        (∀ s : ℕ,
          (Polynomial.derivative^[d]) ((Polynomial.X : Polynomial ℚ) ^ (d * (s + 1))) =
            Polynomial.C ((d : ℚ) ^ d * b.eval (s : ℚ)) *
              (Polynomial.X : Polynomial ℚ) ^ (d * s)) := by
  sorry

end OMA.S_mo_489314
