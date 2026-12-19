import Mathlib

/-!
# OEIS A181311: Highly abundant numbers `k` whose largest prime factor is less than `log(k)`

Source: https://oeis.org/A181311 (lefttosolve: https://lefttosolve.com/p/oeis-a181311)

A positive integer `n` is highly abundant (OEIS A002093) if `σ(m) < σ(n)` for every `1 ≤ m < n`,
where `σ(n) = ArithmeticFunction.sigma 1 n` is the sum of the positive divisors of `n`.
OEIS A181311 consists of the highly abundant numbers `k` whose largest prime factor is strictly
less than `log(k)` (note `k = 1` is excluded since `1 < log 1 = 0` is false; for `k > 1`, every
prime factor `p` of `k` satisfies `(p : ℝ) < Real.log (k : ℝ)`).

The entry records: "Although it appears that for every n there is at least one prime p such that
n*p is another highly abundant number, this conjecture fails for 46846800, the 227th term."

`main` formalizes the failure of this conjecture: there exists `n` in A181311 (hence a highly
abundant number) such that `n * p` is not highly abundant for any prime `p`.
-/

namespace OMA.S_oeis_a181311

/-- `n` is a highly abundant number (OEIS A002093): a positive integer whose sum of divisors
strictly exceeds that of every smaller positive integer. -/
def IsHighlyAbundant (n : ℕ) : Prop :=
  1 ≤ n ∧ ∀ m : ℕ, 1 ≤ m → m < n →
    ArithmeticFunction.sigma 1 m < ArithmeticFunction.sigma 1 n

/-- `k` belongs to OEIS A181311: a highly abundant number `k > 1` whose largest prime factor is
strictly less than `log k`. -/
def IsA181311 (k : ℕ) : Prop :=
  IsHighlyAbundant k ∧ 1 < k ∧ ∀ p : ℕ, p ∈ k.primeFactors → (p : ℝ) < Real.log (k : ℝ)

/-- There exists a term `n` of A181311 (in particular, a highly abundant number) such that `n * p`
is not highly abundant for any prime `p`. -/
theorem main :
    ∃ n : ℕ, IsA181311 n ∧ ∀ p : ℕ, Nat.Prime p → ¬ IsHighlyAbundant (n * p) := by
  sorry

end OMA.S_oeis_a181311
