import Mathlib

/-!
# OEIS A097704: Terms of A097703 that are not of the form 3*k + 1

Source: https://oeis.org/A097704 (lefttosolve: https://lefttosolve.com/p/oeis-a097704)

OEIS A097703 consists of natural numbers `j` such that `m = 216 * j + 108` satisfies
`sigma(m) ≠ 2 * usigma(m)`, where `sigma(m)` is the sum of divisors of `m` (A000203)
and `usigma(m)` is the sum of unitary divisors of `m` (A034448, divisors `d ∣ m` with
`gcd(d, m / d) = 1`).

OEIS A097704 consists of the terms `k` of A097703 that are not of the form `3 * r + 1`.
The OEIS conjecture states that most terms `k` of A097704 also belong to `[(A067778 - 1) / 2]`,
with exceptions `{302, 2117, ...}` (OEIS A098241); equivalently, most terms `k` of A097704
satisfy that `gcd(2 * k + 1, numerator(B(4 * k + 2)))` is not squarefree, where `B(n)` are
the Bernoulli numbers.

`main` formalizes:
1. Eventually, more than 90% of the terms `k < N` of A097704 satisfy the Bernoulli
   non-squarefree gcd condition.
2. Among `k ≤ 2117`, the exceptions (terms of A097704 failing the Bernoulli condition,
   i.e., terms of A098241) are precisely `302` and `2117`.
3. There are infinitely many exceptions in A098241.
-/

namespace OMA.S_oeis_a097704

/-- The sum of positive divisors `sigma(m)` (OEIS A000203). -/
def sigma (m : ℕ) : ℕ :=
  ∑ d ∈ m.divisors, d

/-- The sum of unitary divisors `usigma(m)` (OEIS A034448): divisors `d ∣ m` with
`Nat.Coprime d (m / d)`. -/
def usigma (m : ℕ) : ℕ :=
  ∑ d ∈ m.divisors.filter (fun d => Nat.Coprime d (m / d)), d

/-- `j` belongs to OEIS A097703: `m = 216 * j + 108` satisfies `sigma(m) ≠ 2 * usigma(m)`. -/
def InA097703 (j : ℕ) : Prop :=
  sigma (216 * j + 108) ≠ 2 * usigma (216 * j + 108)

/-- `k` belongs to OEIS A097704: `k` is in A097703 and is not of the form `3 * r + 1`. -/
def InA097704 (k : ℕ) : Prop :=
  InA097703 k ∧ ¬ ∃ r : ℕ, k = 3 * r + 1

/-- The Bernoulli condition for `k` (equivalently `2 * k + 1 ∈ A067778`):
`gcd(2 * k + 1, numerator(B(4 * k + 2)))` is not squarefree. -/
def SatisfiesBernoulliCondition (k : ℕ) : Prop :=
  ¬ Squarefree (Nat.gcd (2 * k + 1) (bernoulli (4 * k + 2)).num.natAbs)

/-- The OEIS A097704 conjecture and exception structure (A098241):
1. Eventually, more than 90% of terms `k < N` of A097704 satisfy `SatisfiesBernoulliCondition k`.
2. Among `k ≤ 2117`, the exceptions are precisely `302` and `2117`.
3. There are infinitely many exceptions. -/
theorem main :
    (∀ᶠ N in Filter.atTop,
      9 * Set.ncard {k : ℕ | k < N ∧ InA097704 k} <
        10 * Set.ncard {k : ℕ | k < N ∧ InA097704 k ∧ SatisfiesBernoulliCondition k}) ∧
    (∀ k : ℕ, k ≤ 2117 →
      ((InA097704 k ∧ ¬ SatisfiesBernoulliCondition k) ↔ k = 302 ∨ k = 2117)) ∧
    Set.Infinite {k : ℕ | InA097704 k ∧ ¬ SatisfiesBernoulliCondition k} := by
  sorry

end OMA.S_oeis_a097704
