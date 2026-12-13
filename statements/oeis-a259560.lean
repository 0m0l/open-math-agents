import Mathlib

namespace OMA.S_oeis_a259560

def IsPrimePartition (n : ℕ) (left right : Set ℕ) : Prop :=
  left.Nonempty ∧ right.Nonempty ∧ Disjoint left right ∧
    left ∪ right = {r | r.Prime ∧ r < n} ∧
    ∀ a b : ℕ, 0 < a → 0 < b → a + b = n →
      (∃ r ∈ left, r ∣ a) ∨ (∃ r ∈ right, r ∣ b)

/--
The comment on OEIS A259560 refers to Christopher Hunt Gribble's conjecture in A245664.
If (q,p) are odd primes, (p=2kq+1), (k>0), and (2kle q-3), then
(p+q) is prime-partitionable and belongs to A245664.

This establishes the requisite prime partition with first class exactly ({q,p}).
Gerhard Paseman describes the prime factorization argument in his answer to
MathOverflow question 212745. The companion thread's other questions about
distinctness and the existence of suitable large primes are outside this theorem.
-/
theorem main :
    ∀ p q k : ℕ, p.Prime → q.Prime → Odd p → Odd q →
      0 < k → p = 2 * k * q + 1 → 2 * k ≤ q - 3 →
      ∃ right : Set ℕ, IsPrimePartition (p + q) {q, p} right := by
  sorry

end OMA.S_oeis_a259560
