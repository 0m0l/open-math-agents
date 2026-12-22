import OMAStatements.S_oeis_a234337

-- Reduction oeis-a234337.R1 of A234337: a(n) = |{0 < k < n - 2: 4^k + 2^{phi(n-k)} - 1 is prime}|, where phi(.) is Euler's totient function.
-- Credit: @perturbedmuffin
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

/-!
# oeis-a234337: the range n ≤ 40, and the open tail

The target says that for `b ∈ {2, 3, 4}` and every `n > 3` some `0 < k < n - 2` makes
`b ^ k + b ^ (phi(n - k) / 2) - 1` prime. This splits it at `n = 40`, for all three bases at once.

* `H1` (finite, provable): `3 < n ≤ 40`. Own computation: for each base and each such `n` the smallest prime value
  among the witnesses is at most `14526053` (at `b = 3`, `n = 38`), so trial division certifies them.
* `H2` (open): every `n > 40`. Already for `b = 3` it implies infinitely many primes of the form `3 ^ k + 3 ^ m - 1`.

`main` combines them.
-/

namespace OMA.R_oeis_a234337_R1

/-- The range `3 < n ≤ 40`. -/
def H1 : Prop :=
  ∀ b : ℕ, b = 2 ∨ b = 3 ∨ b = 4 → ∀ n : ℕ, 3 < n → n ≤ 40 →
    ∃ k, 0 < k ∧ k < n - 2 ∧ (b ^ k + b ^ (Nat.totient (n - k) / 2) - 1).Prime

/-- Every `n > 40`. -/
def H2 : Prop :=
  ∀ b : ℕ, b = 2 ∨ b = 3 ∨ b = 4 → ∀ n : ℕ, 40 < n →
    ∃ k, 0 < k ∧ k < n - 2 ∧ (b ^ k + b ^ (Nat.totient (n - k) / 2) - 1).Prime

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a234337.main := by
  intro h1 h2 b hb n hn
  by_cases hle : n ≤ 40
  · exact h1 b hb n hn hle
  · exact h2 b hb n (by omega)

end OMA.R_oeis_a234337_R1
