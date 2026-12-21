import OMAStatements.S_oeis_a237253

-- Reduction oeis-a237253.R1 of A237253: Number of ordered ways to write n = k + m with k > 0 and m > 0 such that phi(k) - 1, phi(k) + 1 and prime(prime(prime(m))) - 2 are
-- Credit: @perturbedmuffin
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

/-!
# oeis-a237253: the range n ≤ 80, and the open tail

The target says `a n > 0` for every `n > 7`, i.e. some `k < n` has `phi(k) ± 1` both prime and
`prime(prime(prime(n - k))) - 2` prime. This splits it at `n = 80`.

* `H1` (finite, provable): `0 < a n` for `7 < n ≤ 80`. Each such `n` has a witness `k = n - m` with
  `m ∈ {1, 3, 13, 14, 23, 24, 28, 30, 33, 35}`, so only the first `859` primes (up to `6661`) are involved.
* `H2` (open): `0 < a n` for every `n > 80`. It implies the twin prime conjecture (the values `phi(k) ± 1` are twin
  primes and `k < n`).

`main` combines them.
-/

namespace OMA.R_oeis_a237253_R1

/-- The range `7 < n ≤ 80`. -/
def H1 : Prop := ∀ n : ℕ, 7 < n → n ≤ 80 → 0 < OMA.S_oeis_a237253.a n

/-- Every `n > 80`. -/
def H2 : Prop := ∀ n : ℕ, 80 < n → 0 < OMA.S_oeis_a237253.a n

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a237253.main := by
  intro h1 h2 n hn
  by_cases hle : n ≤ 80
  · exact h1 n hn hle
  · exact h2 n (by omega)

end OMA.R_oeis_a237253_R1
