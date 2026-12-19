import Mathlib

/-!
# Ballantine–Merca conjecture on the parity of sums of partition numbers (A328538)

Source: https://oeis.org/A328538
Credit: @astrosumit-051

A328538 lists the second members `8, 12, 24, 40, 48, 120, 168` of seven pairs
`[6,8], [8,12], [12,24], [15,40], [16,48], [20,120], [21,168]`. The entry records the
conjecture of C. Ballantine and M. Merca ("Parity of sums of partition numbers and squares in
arithmetic progressions", Ramanujan J. 44 (2017), 617–630): the statement

  `∑_{a k + 1 square} p(n - k) ≡ 1 (mod 2)` if and only if `b n + 1` is a square

holds if and only if `[a, b]` is one of these seven pairs. Here `p` is the partition function
(A000041). L. Hong and S. Zhang proved it (arXiv:2101.09846, Corollary 1.2).

Conventions:
* `a` and `b` are positive integers, as in Ballantine–Merca and Hong–Zhang.
* `partitionCount n = p(n)` counts `Nat.Partition n`, so `p(0) = 1`.
* The sum runs over the `k ≥ 0` with `a k + 1` a perfect square. A term with `k > n` is
  `p` of a negative number, which is `0`, so the sum is over `0 ≤ k ≤ n`.
* "holds" means: for every `n ≥ 0`.
-/

namespace OMA.S_oeis_a328538

/-- The partition function `p(n)` (A000041). -/
def partitionCount (n : ℕ) : ℕ := Fintype.card (Nat.Partition n)

/-- `∑_{0 ≤ k ≤ n, a k + 1 a perfect square} p(n - k)`. -/
def squareSum (a n : ℕ) : ℕ :=
  ∑ k ∈ (Finset.range (n + 1)).filter (fun k => IsSquare (a * k + 1)), partitionCount (n - k)

/-- The parity identity of Ballantine and Merca for the pair `(a, b)`: for every `n ≥ 0`,
`∑_{a k + 1 square} p(n - k)` is odd if and only if `b n + 1` is a square. -/
def ParityIdentity (a b : ℕ) : Prop :=
  ∀ n : ℕ, (squareSum a n % 2 = 1 ↔ IsSquare (b * n + 1))

theorem main :
    ∀ a b : ℕ, 0 < a → 0 < b →
      (ParityIdentity a b ↔
        (a, b) ∈ ({(6, 8), (8, 12), (12, 24), (15, 40), (16, 48), (20, 120), (21, 168)} :
          Finset (ℕ × ℕ))) := by
  sorry

end OMA.S_oeis_a328538
