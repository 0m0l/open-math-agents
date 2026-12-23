import Mathlib

/-!
# A198469: least prime(m) with exactly seven primes in (prime(m)*n, prime(m+1)*n)

Source: https://oeis.org/A198469 (Vladimir Shevelev and Peter J. C. Moses, Jan 07 2013)

A198469(n), n ≥ 2, is "the smallest prime(m) such that the interval (prime(m)*n, prime(m+1)*n)
contains exactly seven primes". The entry states: "Conjecture. In the supposition that there are
infinitely many twin primes, every term beginning with the 15th is 2 or in A001359 (lesser of
twin primes)."

Conventions:
* The offset is 2 (data 1129, 113, 139, ... for n = 2, 3, 4, ...), so the 15th term is a(16).
* `Nat.nth Nat.Prime m` is the m-th prime counted from 0; the minimality of m is unaffected.
* The interval is open at both ends.
* The statement does not assume that a(n) exists: it constrains the least m with the property
  whenever there is one.
* A001359 is the set of primes p with p + 2 prime.
* Checked numerically: the first terms are reproduced, and the conclusion holds for every
  16 ≤ n < 3000 for which a(n) was found below 4·10^6.
-/

namespace OMA.S_oeis_a198469

/-- The interval `(prime(m)*n, prime(m+1)*n)` contains exactly seven primes. -/
def Good (n m : ℕ) : Prop :=
  ((Finset.Ioo (Nat.nth Nat.Prime m * n) (Nat.nth Nat.Prime (m + 1) * n)).filter Nat.Prime).card = 7

/-- If there are infinitely many twin primes, then for `n ≥ 16` the least `prime(m)` with
exactly seven primes in `(prime(m)*n, prime(m+1)*n)` is `2` or a lesser twin prime. -/
theorem main : {p : ℕ | p.Prime ∧ (p + 2).Prime}.Infinite →
    ∀ n : ℕ, 16 ≤ n → ∀ m : ℕ, Good n m → (∀ k : ℕ, k < m → ¬ Good n k) →
      Nat.nth Nat.Prime m = 2 ∨ (Nat.nth Nat.Prime m + 2).Prime := by
  sorry

end OMA.S_oeis_a198469
