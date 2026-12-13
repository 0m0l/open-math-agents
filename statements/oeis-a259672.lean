import Mathlib

/-!
# Consecutive pairs in OEIS A259672

A number belongs to A259672 when the greatest prime factor of its successor
is the next prime after its own greatest prime factor. The OEIS entry asks
whether infinitely many consecutive pairs occur in this sequence. It gives
(8, 9), (20, 21), and (114, 115) as its first examples.

Source: https://oeis.org/A259672
-/

namespace OMA.S_oeis_a259672

/-- The prime p is the greatest prime divisor of n. -/
def IsGreatestPrimeFactor (n p : ℕ) : Prop :=
  p.Prime ∧ p ∣ n ∧ ∀ q : ℕ, q.Prime → q ∣ n → q ≤ p

/-- Membership in A259672, with consecutiveness in the ordering of primes. -/
def InSequence (k : ℕ) : Prop :=
  ∃ p q : ℕ, IsGreatestPrimeFactor k p ∧ IsGreatestPrimeFactor (k + 1) q ∧
    p < q ∧ ∀ r : ℕ, r.Prime → p < r → q ≤ r

/-- Infinitely many k start a pair of consecutive integers in A259672. -/
theorem main : {k : ℕ | InSequence k ∧ InSequence (k + 1)}.Infinite := by
  sorry

end OMA.S_oeis_a259672
