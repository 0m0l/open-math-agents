import Mathlib

/-!
# Every integer greater than 308 is an odd prime plus two positive cubes

Source: https://arxiv.org/abs/2609.20505 (Conjecture 1.5 in K. Applegate and K. Pratt,
Computational results on sums of a prime with squares or cubes, v1, September 2026)

Conjecture 1.5 of the source: if n > 308 is a positive integer, then n = p + x^3 + y^3,
where p is an odd prime and x, y are positive integers.

The paper verifies this for all 308 < n < 10^16 (Corollary 3.5). The bound is sharp:
308 itself has no such representation (it is the largest entry of the exception list
{1, 2, 3, 4, 6, 8, 10, 11, 17, 18, 24, 30, 34, 36, 37, 44, 60, 74, 86, 90, 93, 100, 130,
210, 252, 308} in Theorem 3.2).

Conventions:
- The statement is the conjecture itself, in its affirmative form: every n > 308 has a
  representation.
- n, p, x, y range over ℕ. The hypothesis 308 < n makes n exactly an integer greater
  than 308, as in the source (such an integer is automatically positive).
- Positive integers x, y: ℕ includes 0, so 0 < x and 0 < y are imposed explicitly.
  As in the source, x = y is allowed and the order of x and y does not matter.
- Odd prime: Nat.Prime p together with Odd p (equivalently, a prime other than 2).
- The identity n = p + x ^ 3 + y ^ 3 is taken in ℕ; it uses only addition, so no
  truncated subtraction occurs.

Credit: @cenyejinxi
-/

namespace OMA.S_prime_plus_two_positive_cubes

/-- Applegate–Pratt Conjecture 1.5: every integer `n > 308` can be written as
`n = p + x ^ 3 + y ^ 3` with `p` an odd prime and `x`, `y` positive integers. -/
theorem main :
    ∀ n : ℕ, 308 < n →
      ∃ p x y : ℕ, p.Prime ∧ Odd p ∧ 0 < x ∧ 0 < y ∧ n = p + x ^ 3 + y ^ 3 := by
  sorry

end OMA.S_prime_plus_two_positive_cubes
