import Mathlib

/-!
# A248597: every even number is a prime minus a product of two primes

Source: https://oeis.org/A248597
Credit: @eltociear

A248597 is a(n) = A248595(n) - prime(n)*A248596(n), the gap left when the construction of
A248595 subtracts from prime(n) the product of two primes sitting below it.

The source states, in its COMMENTS section:

  Conjecture: all even numbers are present many times in A248597(n) and any even number may
  be written in many ways as the difference between a prime Q and a product of two primes
  P*R.

The statement below is the existence half of that conjecture: every even number 2*n with
n >= 1 is Q - P*R for primes P, R and Q, written additively as P*R + 2*n = Q. The source's
DATA begins with 1, 1, 1, 2, 1, ..., so the differences 2, 4, 6, ... are attained (for
instance 11 - 3*3 = 2 and 13 - 3*3 = 4), and the smallest even number is the case n = 1 that
the statement covers. The words many ways count representations and are not an existence
claim, so only existence is stated; requiring more than one representation for every even
number would be a stronger reading than the source's sentence about the computed range.

Check that the statement is not trivially false: a search over primes P, R and Q here
confirms it for every n with 1 <= n <= 3000.
-/

namespace OMA.S_oeis_a248597

theorem main :
    ∀ n : ℕ, 1 ≤ n → ∃ p r q : ℕ, Nat.Prime p ∧ Nat.Prime r ∧ Nat.Prime q ∧ p * r + 2 * n = q := by
  sorry

end OMA.S_oeis_a248597
