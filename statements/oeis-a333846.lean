import Mathlib

/-!
# A333846: Legendre's conjecture, a prime between consecutive squares

Source: https://oeis.org/A333846
Credit: @eltociear

A333846 records the n at which the number of primes between n^2 and (n+1)^2, which is
A014085(n), reaches a new record.

The source states, in its COMMENTS section:

  Legendre's conjecture (still open) states that for n > 0 there is always a prime between
  n^2 and (n+1)^2.

The statement below is that conjecture: for every n >= 1 there is a prime p with
n^2 < p < (n+1)^2. The source counts, for each n, the primes that fall between the two
squares, and its record list 0, 2, 3, 4, ... begins with the count 2 for n = 1, where the
primes are 2 and 3; neither endpoint 1 or 4 is prime there, and for n >= 2 both squares are
composite, so the strict inequalities below state the same thing as the source's between.

Check that the statement is not trivially false: a sieve run here finds a prime in
(n^2, (n+1)^2) for every n from 1 to 200000.
-/

namespace OMA.S_oeis_a333846

theorem main :
    ∀ n : ℕ, 0 < n → ∃ p : ℕ, Nat.Prime p ∧ n ^ 2 < p ∧ p < (n + 1) ^ 2 := by
  sorry

end OMA.S_oeis_a333846
