import Mathlib

/-!
# A182590: Number of distinct prime factors of 2^n - 1 of the form k*n + 1.

Source: https://oeis.org/A182590

Formalizes the conjecture recorded in the comments of OEIS A182590 (2017):
if a(n) = A046800(n), then n is prime.

Here a(n) is the number of distinct prime factors of 2^n - 1 of the form
k*n + 1, and A046800(n) is the number of distinct prime factors of 2^n - 1.
The sequence a(n) has offset 2, so the implication is stated for n > 1.

The same comment proves the converse when n is prime, and asks whether
a(n) < A046800(n) for every composite n. That question is equivalent to the
conjecture, because a(n) counts a subset of the distinct prime factors of
2^n - 1, hence a(n) ≤ A046800(n) always.

Conventions:
* Factors are counted distinctly, as in the sequence name, the n = 10 example,
  and the PARI program on the entry. (The Mathematica snippet adds
  multiplicities, which disagrees with those and with the listed terms
  whenever a prime power p^e with e > 1 and n ∣ p-1 divides 2^n - 1.)
* `p` has the form `k*n + 1` iff `n ∣ p - 1`.
* A046800(n) is written directly as `(2 ^ n - 1).primeFactors.card`.
-/

namespace OMA.S_oeis_a182590

/-- The number of distinct prime factors of `2^n - 1` of the form `k*n + 1`. -/
def a (n : ℕ) : ℕ :=
  ((2 ^ n - 1).primeFactors.filter (fun p => n ∣ p - 1)).card

/-- If every distinct prime factor of `2^n - 1` is congruent to 1 modulo n
(n > 1), then n is prime. -/
theorem main : ∀ n : ℕ, 1 < n → a n = (2 ^ n - 1).primeFactors.card → n.Prime := by
  sorry

end OMA.S_oeis_a182590
