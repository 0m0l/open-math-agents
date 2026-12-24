import Mathlib

/-!
# A338060: a(n) = m such that A338059(m) = n, or -1 if n does not appear in A338059.

Source: https://oeis.org/A338060
Credit: @GodGMN

The entry states: "It is conjectured that A338059 is a permutation of the positive numbers. This
is (conjecturally) the inverse permutation." We state the conjecture: A338059 is a permutation of
the positive integers (so no term of A338060 is `-1`, and A338060 is its inverse).

A338059 is the Enots Wolley sequence A336957 with the missing prime powers interpolated. Let
`W(1), W(2), ...` be A336957: the lexicographically earliest infinite sequence of distinct
positive numbers such that, for `n > 2`, `W(n)` has a common factor with `W(n-1)` but not with
`W(n-2)`. Between `W(i)` and `W(i+1)` one inserts, in increasing order, the prime powers
`q < W(i+1)` which are not yet in the new sequence and satisfy `gcd(q, W(i)) > 1` and
`gcd(q, W(i-1)) = 1`.

Conventions (the definition of A338059 is the one used in `statements/oeis-a338059.lean`): we use
Theorem 1 of A336957 (proved there), which characterizes the Enots Wolley sequence greedily:
`W(1) = 1`, `W(2) = 2`, and for `n > 2`, `W(n)` is the smallest positive `m` not yet in the
sequence such that `m` has a prime factor in common with `W(n-1)`, none in common with `W(n-2)`,
and a prime factor not dividing `W(n-1)`. `wtab n` is the list `[W(1), ..., W(n)]`. `blocks i`
is the list of the terms of A338059 up to and including the insertions after `W(i)`; for `i = 1`
no insertion is possible since `W(1) = 1`. Prime powers are `IsPrimePow` (`p^k` with `k ≥ 1`).
`a n = A338059(n)` for `n ≥ 1` is read off `blocks n`, which has at least `n` entries.
Simulating this definition reproduces the first 70 terms 1, 2, 5, 3, 8, 4, 11, 13, 6, 19, ...
of A338060 as the positions of 1, 2, 3, ... in A338059.
-/

namespace OMA.S_oeis_a338060

/-- `wtab n = [W(1), ..., W(n)]`, the first `n` terms of the Enots Wolley sequence A336957,
built by the greedy rule of Theorem 1 of A336957. -/
noncomputable def wtab : ℕ → List ℕ
  | 0 => []
  | 1 => [1]
  | 2 => [1, 2]
  | n + 3 =>
    wtab (n + 2) ++
      [sInf {m : ℕ | 1 ≤ m ∧ m ∉ wtab (n + 2) ∧
        1 < Nat.gcd m ((wtab (n + 2)).getD (n + 1) 0) ∧
        Nat.gcd m ((wtab (n + 2)).getD n 0) = 1 ∧
        ¬ m.primeFactors ⊆ ((wtab (n + 2)).getD (n + 1) 0).primeFactors}]

/-- `W i = A336957(i)` for `i ≥ 1` (and `W 0 = 0`, never used in an essential way). -/
noncomputable def W (i : ℕ) : ℕ := (wtab i).getD (i - 1) 0

/-- `blocks i`: the terms of A338059 consisting of `W(1), ..., W(i)` together with all prime
powers inserted after each of them, in order. -/
noncomputable def blocks : ℕ → List ℕ
  | 0 => []
  | i + 1 =>
    blocks i ++ [W (i + 1)] ++
      (List.range (W (i + 2))).filter fun q =>
        decide (IsPrimePow q ∧ q ∉ blocks i ∧ q ≠ W (i + 1) ∧
          1 < Nat.gcd q (W (i + 1)) ∧ Nat.gcd q (W i) = 1)

/-- A338059(n) for `n ≥ 1`. -/
noncomputable def a (n : ℕ) : ℕ := (blocks n).getD (n - 1) 0

theorem main :
    (∀ n m : ℕ, 1 ≤ n → 1 ≤ m → a n = a m → n = m) ∧
      (∀ v : ℕ, 1 ≤ v → ∃ n : ℕ, 1 ≤ n ∧ a n = v) := by
  sorry

end OMA.S_oeis_a338060
