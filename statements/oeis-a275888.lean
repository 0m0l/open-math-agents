import Mathlib

/-!
# OEIS A275888: First differences of A275884

Source: https://oeis.org/A275888, https://oeis.org/A275884, https://oeis.org/A065188

OEIS A065188 is the Greedy Queens permutation of the positive integers: for each column `n ≥ 1`,
`a065188 n` is the least positive integer `y` that does not share a row, diagonal, or antidiagonal
with any earlier queen `(k, a065188 k)` for `1 ≤ k < n`.

OEIS A275884 lists in increasing order the positive column indices `k ≥ 1` where the queen lies on
or above the main diagonal (`a065188 k ≥ k`): `1, 2, 3, 6, 7, 8, 9, 12, 14, 16, ...`.

OEIS A275888 is the sequence of first differences of A275884: `1, 1, 3, 1, 1, 1, 3, 2, 2, 1, ...`.
The OEIS entry states the weak conjecture `a(n) ≤ 4` (asking whether a `5` ever appears), proved by
Boon Suan Ho (2026): all terms of A275888 are `1`, `2`, `3`, or `4`.

We index `a275884` and `a275888` from `0` (so `a275884 0 = 1`, `a275888 0 = 1`) and state that
every term satisfies `1 ≤ a275888 n ∧ a275888 n ≤ 4`.
-/

namespace OMA.S_oeis_a275888

/-- OEIS A065188 (1-indexed, with `a065188 0 = 0`): for `n ≥ 1`, the least positive integer `y`
that does not share a row, diagonal, or antidiagonal with `(k, a065188 k)` for any `1 ≤ k < n`. -/
noncomputable def a065188 (n : ℕ) : ℕ :=
  if n = 0 then 0
  else sInf {y : ℕ | 0 < y ∧ ∀ k : ℕ, 0 < k → k < n →
    y ≠ a065188 k ∧ y + k ≠ a065188 k + n ∧ y + n ≠ a065188 k + k}

/-- OEIS A275884 (0-indexed): increasing enumeration of all `k ≥ 1` with `k ≤ a065188 k`. -/
noncomputable def a275884 (n : ℕ) : ℕ :=
  Nat.nth (fun k => 1 ≤ k ∧ k ≤ a065188 k) n

/-- OEIS A275888 (0-indexed): first differences of A275884. -/
noncomputable def a275888 (n : ℕ) : ℕ :=
  a275884 (n + 1) - a275884 n

/-- The weak conjecture for OEIS A275888: every term is `1`, `2`, `3`, or `4`
(in particular `a(n) ≤ 4` and `5` never appears). -/
theorem main : ∀ n : ℕ, 1 ≤ a275888 n ∧ a275888 n ≤ 4 := by
  sorry

end OMA.S_oeis_a275888
