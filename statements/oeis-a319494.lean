import Mathlib

/-!
# A319494: Gilbreath's conjecture for the triangle of iterated absolute differences of the primes

Source: https://oeis.org/A319494
Credit: @Jakeybakeypants

A319494 is the triangle whose first row is the sequence of primes 2, 3, 5, 7, ...
(A000040) and in which every later row lists the absolute differences between
consecutive elements of the previous row:

    2   3   5   7  11  13  17 ...
      1   2   2   4   2   4 ...
        1   0   2   2   2 ...
          1   2   0   0 ...

Comments section of the entry:
  Gilbreath's conjecture says that the first element of each row except the
  first row equals 1.

Formalization.
* `row k n` is the `n`-th element (counted from 0) of the `k`-th row (counted
  from 0), so `row 0 n` is the `(n+1)`-st prime and
  `row (k+1) n = |row k (n+1) - row k n|`.
* `main`: for every `k ≥ 1`, the first element `row k 0` of row `k` equals 1.
-/

namespace OMA.S_oeis_a319494

/-- The triangle A319494: row 0 is the primes, and each later row consists of the
absolute differences of consecutive elements of the previous row. -/
noncomputable def row : ℕ → ℕ → ℕ
  | 0, n => Nat.nth Nat.Prime n
  | k + 1, n => Int.natAbs ((row k (n + 1) : ℤ) - (row k n : ℤ))

/-- Gilbreath's conjecture: the first element of every row after the first is 1. -/
theorem main : ∀ k : ℕ, 1 ≤ k → row k 0 = 1 := by
  sorry

end OMA.S_oeis_a319494
