import Mathlib

/-!
# OEIS A336897

[Source](https://oeis.org/A336897). See also [A038550](https://oeis.org/A038550).

Partition the positive integers, in their usual order, into adjacent blocks of length at
least two. A block is eligible if its sum has exactly one representation as a sum of
two or more consecutive positive integers. At each step use the shortest eligible block
beginning at the first positive integer that has not been used. The conjecture is that
this process produces infinitely many blocks.
-/

namespace OMA.S_oeis_a336897

/-- The sum of the block of length `len` starting at `start`. -/
def blockSum (start len : ℕ) : ℕ :=
  (Finset.range len).sum fun j => start + j

/-- Membership in A038550, using pairs of starting values and lengths. -/
def HasUniqueBlockSum (m : ℕ) : Prop :=
  ∃! block : ℕ × ℕ, 0 < block.1 ∧ 2 ≤ block.2 ∧ blockSum block.1 block.2 = m

/-- The greedy decomposition continues indefinitely. -/
theorem main :
    ∃ start : ℕ → ℕ, start 0 = 1 ∧
      ∀ n : ℕ, ∃ len : ℕ,
        IsLeast {l : ℕ | 2 ≤ l ∧ HasUniqueBlockSum (blockSum (start n) l)} len ∧
        start (n + 1) = start n + len := by
  sorry

end OMA.S_oeis_a336897
