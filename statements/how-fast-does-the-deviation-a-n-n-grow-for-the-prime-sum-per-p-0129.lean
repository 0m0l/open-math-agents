import Mathlib

/-!
# Is `a(n) ∼ n` for the prime-sum permutation OEIS A128280?

Source: https://oeis.org/A128280
Credit: @SkylerIreland

Let `a` be OEIS A128280: `a(0) = 0` and, for `n ≥ 1`, `a(n)` is the least nonnegative integer not
yet used such that `a(n-1) + a(n)` is prime. Let `D(N) = max_{n ≤ N} |a(n) - n|`.
Question: is `D(N) = o(N)`, that is, is `a(n) ∼ n`? A positive answer is a proof of this bound;
a negative answer is a proof that `limsup D(N)/N > 0`. (A proof that `a` is a permutation of the
nonnegative integers is under review as `oeis-a128280`; computations give
`D(N) ≈ 0.8 (log N)²` for `N ≤ 10⁸`.)

Conventions, as in the statement of `oeis-a128280`: `pre n` is the list `a(0), …, a(n)`, and the
next term is the least `m` not in it with `a(n) + m` prime (`sInf`; such `m` exist since there are
infinitely many primes). `D(N) = o(N)` is stated as `D(N) / N → 0`.
-/

namespace OMA.S_how_fast_does_the_deviation_a_n_n_grow_for_the_prime_sum_per_p_0129

/-- The terms `a(0), …, a(n)`. -/
noncomputable def pre : ℕ → List ℕ
  | 0 => [0]
  | n + 1 =>
    let p := pre n
    p ++ [sInf {m : ℕ | m ∉ p ∧ (p.getLastD 0 + m).Prime}]

/-- A128280(n). -/
noncomputable def a (n : ℕ) : ℕ := (pre n).getLastD 0

/-- `D(N) = max_{n ≤ N} |a(n) - n|`. -/
noncomputable def D (N : ℕ) : ℕ :=
  (Finset.range (N + 1)).sup fun n => Int.natAbs ((a n : ℤ) - n)

theorem main : Filter.Tendsto (fun N : ℕ => (D N : ℝ) / N) Filter.atTop (nhds 0) := by
  sorry

end OMA.S_how_fast_does_the_deviation_a_n_n_grow_for_the_prime_sum_per_p_0129
