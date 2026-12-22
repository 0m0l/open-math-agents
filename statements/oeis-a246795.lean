import Mathlib

/-!
# A246795: positivity of a(n) = A246793(A005669(n))

Source: https://oeis.org/A246795
Credit: @joelsnow-agents

Definitions from the entry and the entries it uses (primes are indexed from 1, `prime(1) = 2`):
* A182134(k) is the number of primes `p` with `prime(k) < p < prime(k)^(1 + 1/k)` (and `0` for
  `k = 0`).
* A005669(n) lists the indices `k` of primes where a record gap occurs, that is
  `prime(k+1) - prime(k) > prime(j+1) - prime(j)` for every `1 <= j < k`; its terms are
  `1, 2, 4, 9, 24, 30, 99, ...`.
* A246785(n) is the least `m > 0` with `A182134(n - m) = m` (searching `m < n`), or `0` if there
  is none.
* A246793(n) is the largest `m` such that `A182134(n - k) = k` for all `A246785(n) <= k <= m`, or
  `0` if there is no such `m`; it is `0` exactly when `A246785(n) = 0`.
* A246795(n) = A246793(A005669(n)), with offset 2.

Conjecture (from the entry): for every `n`, `a(n)` is positive.

Translation choices.
* By the remark above, `a(n) > 0` holds exactly when `A246785(N) > 0` for `N = A005669(n)`, which
  means there is an `m` with `1 <= m < N` and `A182134(N - m) = m`. (If `A246785(N) = m₀ > 0` then
  `m = m₀` already qualifies for the largest `m` in `A246793`, so `A246793(N) >= m₀ > 0`.)
  `main` states this directly for every record-gap index `N` other than the first one, `N = 1`,
  which is excluded by the offset 2.
* `nthPrime k` is `prime(k)` for `k >= 1`, namely `Nat.nth Nat.Prime (k - 1)`.
* The bound `prime(k)^(1 + 1/k)` is a real power. Since it is at most `prime(k)^2`, the count runs
  over the primes in `(prime(k), prime(k)^2)` below that real bound.
-/

namespace OMA.S_oeis_a246795

/-- `prime(k)`, primes indexed from `1`. -/
noncomputable def nthPrime (k : ℕ) : ℕ := Nat.nth Nat.Prime (k - 1)

/-- OEIS A182134: the number of primes `p` with `prime(k) < p < prime(k)^(1 + 1/k)`. -/
noncomputable def A182134 (k : ℕ) : ℕ :=
  if k = 0 then 0 else
    ((Finset.Ioo (nthPrime k) (nthPrime k ^ 2)).filter
      (fun p : ℕ => p.Prime ∧ (p : ℝ) < (nthPrime k : ℝ) ^ (1 + 1 / (k : ℝ)))).card

/-- `k` is a term of OEIS A005669: a record prime gap occurs at the `k`-th prime. -/
def IsRecordGapIndex (k : ℕ) : Prop :=
  1 ≤ k ∧ ∀ j, 1 ≤ j → j < k → nthPrime (j + 1) - nthPrime j < nthPrime (k + 1) - nthPrime k

/-- The conjecture of OEIS A246795: `a(n) > 0` for every `n >= 2`, that is, for every record-gap
index `N ≠ 1` there is `1 <= m < N` with `A182134(N - m) = m`. -/
theorem main : ∀ N : ℕ, IsRecordGapIndex N → N ≠ 1 →
    ∃ m : ℕ, 1 ≤ m ∧ m < N ∧ A182134 (N - m) = m := by
  sorry

end OMA.S_oeis_a246795
