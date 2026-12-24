import Mathlib

/-!
# A307124: a(n) is twice the square of the product of the first n primes each decreased by one.

Source: https://oeis.org/A307124
Credit: @jagraj28

Source comment (OEIS A307124, unsigned comment in the entry authored by Sally Myers Moite, Mar 26 2019):
  a(n) is also the number of pairs (c, d) for which d !== c (mod p) and d !== -c (mod p) for
  every prime p up to and including the n-th prime, where 1 <= c, d <= the product of the first
  n primes.
  In some cases, c - d and c + d are prime with (c - d) + (c + d) = 2c, as in Goldbach's
  conjecture.

The second sentence is an informal remark (no precise claim); the statement formalizes the
counting claim of the first sentence, which is what the remark refers to.

Interpretation choices:
- Offset 1, as in the entry: n >= 1.
- The k-th prime (k >= 1) is `Nat.nth Nat.Prime (k - 1)` (Mathlib's `Nat.nth` is 0-indexed),
  so the first n primes are `Nat.nth Nat.Prime j` for `j < n`.
- a(n) is the name definition: 2 * (Product_{j=1..n} (prime(j) - 1))^2.
- Pairs (c, d) are ordered pairs of natural numbers with 1 <= c, d <= prime(1) * ... * prime(n).
- The congruences d !== c and d !== -c (mod p) are read in the integers (`Int.ModEq`).
-/

namespace OMA.S_oeis_a307124

/-- The product of the first `n` primes. -/
noncomputable def primorialFirst (n : ℕ) : ℕ := ∏ j ∈ Finset.range n, Nat.nth Nat.Prime j

/-- A307124 by its name: twice the square of the product of the first `n` primes each
decreased by one. -/
noncomputable def a (n : ℕ) : ℕ := 2 * (∏ j ∈ Finset.range n, (Nat.nth Nat.Prime j - 1)) ^ 2

/-- The pair `(c, d)` satisfies `d ≢ c` and `d ≢ -c` modulo every prime `p` up to and including
the `n`-th prime. -/
def GoodPair (n c d : ℕ) : Prop :=
  ∀ p : ℕ, p.Prime → p ≤ Nat.nth Nat.Prime (n - 1) →
    ¬ (d : ℤ) ≡ (c : ℤ) [ZMOD (p : ℤ)] ∧ ¬ (d : ℤ) ≡ -(c : ℤ) [ZMOD (p : ℤ)]

open Classical in
/-- For every n >= 1, a(n) equals the number of pairs (c, d) with
1 <= c, d <= prime(1) * ... * prime(n) such that d is congruent neither to c nor to -c modulo
any prime p <= prime(n). -/
theorem main :
    ∀ n : ℕ, 1 ≤ n →
      a n = ((Finset.Icc 1 (primorialFirst n) ×ˢ Finset.Icc 1 (primorialFirst n)).filter
        (fun cd : ℕ × ℕ => GoodPair n cd.1 cd.2)).card := by
  sorry

end OMA.S_oeis_a307124
