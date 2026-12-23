import Mathlib

/-!
# A023199: a(n) is the least k with sigma(k) >= n*k

Source: https://oeis.org/A023199

For each positive integer `n`, let `a(n)` be the least positive integer `k` such that
`σ(k) ≥ n * k`, where `σ(k) = ∑ d ∈ k.divisors, d` is the sum of the positive divisors of `k`.

The OEIS entry records Devin Kilminster's observation (Mar 10 2003) that the conjecture
`a(n) ∣ a(n + 1)` holds up to `n = 10`, followed by T. D. Noe's result that the conjecture
`a(n) ∣ a(n + 1)` fails for `n = 15`.

`main` states that `a 15` does not divide `a 16`, which directly formalizes the failure at
`n = 15` and refutes the divisibility conjecture `∀ n ≥ 1, a n ∣ a (n + 1)`.
-/

namespace OMA.S_oeis_a023199

/-- The sum of positive divisors of `k`: `σ(k) = ∑ d ∈ k.divisors, d`. -/
def sigma (k : ℕ) : ℕ :=
  ∑ d ∈ k.divisors, d

/-- `a n` (OEIS A023199): the least positive integer `k` with `σ(k) ≥ n * k`. -/
noncomputable def a (n : ℕ) : ℕ :=
  sInf {k : ℕ | 0 < k ∧ n * k ≤ sigma k}

/-- The divisibility conjecture `a(n) ∣ a(n + 1)` fails at `n = 15`. -/
theorem main : ¬ (a 15 ∣ a 16) := by
  sorry

end OMA.S_oeis_a023199
