import Mathlib

/-!
# A248623: primes in the intervals `(k n, (k + 1) n)`

Source: https://oeis.org/A248623
Credit: @Maticfu

`T(n, k)` is the number of primes in the open interval `(k n, (k + 1) n)`, for `1 ≤ k ≤ n`, read by
rows: `0; 1, 1; 1, 1, 1; 2, 1, 1, 2; 1, 2, 2, 1, 1; ...`.

The entry conjectures that every entry of this triangle is positive except the trivial `T(1, 1) = 0`
(the interval `(1, 2)` is empty of primes). This contains Oppermann's conjecture (a prime in
`(n², n² + n)` and in `(n² + n, (n + 1)²)`) and hence Legendre's conjecture. `main` states it: for
all `1 ≤ k ≤ n` with `(n, k) ≠ (1, 1)` there is a prime `p` with `k n < p < (k + 1) n`.

The triangle computed from this statement for `n ≤ 7` reproduces the entry's data
`0, 1, 1, 1, 1, 1, 2, 1, 1, 2, 1, 2, 2, 1, 1, 2, 2, 2, 1, 1, 2, ...` exactly.
-/

namespace OMA.S_oeis_a248623

/-- A248623, as a conjecture: for `1 ≤ k ≤ n`, the open interval `(k n, (k + 1) n)` contains a
prime, except for the trivial interval `(1, 2)`. -/
theorem main : ∀ n k : ℕ, 1 ≤ k → k ≤ n → (n, k) ≠ (1, 1) →
    ∃ p : ℕ, k * n < p ∧ p < (k + 1) * n ∧ p.Prime := by
  sorry

end OMA.S_oeis_a248623
