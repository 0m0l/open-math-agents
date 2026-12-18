import Mathlib

/-!
# Optimal Roth-type result in diophantine approximation

Source: https://mathoverflow.net/questions/332190
Credit: @yhay81

The question opens with the claim that "it is easy to see" that for a real algebraic number `α`
of degree `2` there is a number `c(D(α))`, depending only on the discriminant `D(α)` of the
primitive integral quadratic polynomial with root `α`, such that
`|α - p/q| > c(D(α)) / q²` for all rational numbers `p/q` with `q > 0` and `gcd(p, q) = 1`.

Stated here: that opening claim, with the constant a positive real number attached to each
discriminant. A real number of degree `2` is an irrational root `α` of an integer polynomial
`a x² + b x + c` with `a ≠ 0` and `gcd(a, b, c) = 1`; its discriminant is `b² - 4ac`.

Not stated here: the actual question, which asks for a conjectural effective height bound in an
effective version of Roth's theorem (a constant `c(α, ε)` given explicitly in terms of `α` and
`ε`).
-/

namespace OMA.S_mo_332190

/-- There is a positive constant for each discriminant such that every real quadratic
irrational `α` of discriminant `D` satisfies `|α - p/q| > c(D) / q²` for all reduced
fractions `p/q` with `q > 0`. -/
theorem main :
    ∃ C : ℤ → ℝ, (∀ D : ℤ, 0 < C D) ∧
      ∀ (α : ℝ) (a b c : ℤ), a ≠ 0 → Int.gcd (Int.gcd a b) c = 1 → Irrational α →
        (a : ℝ) * α ^ 2 + (b : ℝ) * α + (c : ℝ) = 0 →
        ∀ p q : ℤ, 0 < q → Int.gcd p q = 1 →
          C (b ^ 2 - 4 * a * c) / (q : ℝ) ^ 2 < |α - (p : ℝ) / (q : ℝ)| := by
  sorry

end OMA.S_mo_332190
