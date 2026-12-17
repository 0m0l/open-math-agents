import Mathlib

/-!
# A293979: Start with 83; if even, divide by 2; if odd, add next three primes: Orbit of 83 under iterations of A174221, the PrimeLatz map.

Source: https://oeis.org/A293979
Credit: @moopmopper

Comment in the entry: Angelini conjectures that the trajectory under A174221 becomes periodic
for any initial value. He called this the PrimeLatz conjecture.

Conventions:
* The PrimeLatz map A174221: n -> n/2 if n is even; otherwise n -> n + p1 + p2 + p3, where
  p1 < p2 < p3 are the next three primes > n (so 1 -> 1 + 2 + 3 + 5 = 11 and
  83 -> 83 + 89 + 97 + 101 = 370). `nextPrime x` is the least prime > x.
* Initial values are all n >= 0 (A174221 states the conjecture starting at any n >= 0).
* The trajectory becomes periodic: there are i and a period p >= 1 with
  f^[i + p](n) = f^[i](n), i.e. the orbit eventually enters a loop.
-/

namespace OMA.S_oeis_a293979

/-- The least prime strictly greater than `x`. -/
def nextPrime (x : ℕ) : ℕ := Nat.find (Nat.exists_infinite_primes (x + 1))

/-- The PrimeLatz map A174221: halve even numbers; add the next three primes to odd numbers. -/
def primeLatz (n : ℕ) : ℕ :=
  if n % 2 = 0 then n / 2
  else n + nextPrime n + nextPrime (nextPrime n) + nextPrime (nextPrime (nextPrime n))

theorem main : ∀ n : ℕ, ∃ i p : ℕ, 0 < p ∧ primeLatz^[i + p] n = primeLatz^[i] n := by
  sorry

end OMA.S_oeis_a293979
