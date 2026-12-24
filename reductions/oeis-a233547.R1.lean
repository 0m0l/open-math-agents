import OMAStatements.S_oeis_a233547

-- Credit: @eltociear
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

/-!
# Reduction oeis-a233547.R1: positivity and the two sigma/phi variants of A233547

A233547 counts the `0 < k < n/2` for which `phi(k)*phi(n-k) - 1` and `phi(k)*phi(n-k) + 1` are both
prime.  The entry states:

* `H1`: the count is positive for every `n > 5`.
* `H2`: for every `n > 3` some `0 < k < n` makes `sigma(k)*phi(n-k) -+ 1` both prime.
* `H3`: for every `n > 5` other than `35` some `0 < k < n` makes `phi(k)*phi(n-k) - 1` a Sophie
  Germain prime.

These are the three conjuncts of `main`.  `H2` and `H3` use `σ`, so `ArithmeticFunction` is opened.
-/

namespace OMA.R_oeis_a233547_R1

open ArithmeticFunction

open OMA.S_oeis_a233547

/-- Step H1. -/
def H1 : Prop :=
  (∀ n : ℕ, 5 < n → 0 < a n)

/-- Step H2. -/
def H2 : Prop :=
  (∀ n : ℕ, 3 < n → ∃ k, 0 < k ∧ k < n ∧ (sigma 1 k * Nat.totient (n - k) - 1).Prime ∧
            (sigma 1 k * Nat.totient (n - k) + 1).Prime)

/-- Step H3. -/
def H3 : Prop :=
  ∀ n : ℕ, 5 < n → n ≠ 35 → ∃ k, 0 < k ∧ k < n ∧
            (Nat.totient k * Nat.totient (n - k) - 1).Prime ∧
            (2 * (Nat.totient k * Nat.totient (n - k) - 1) + 1).Prime

theorem main : H1 → H2 → H3 → type_of% @OMA.S_oeis_a233547.main := by
  intro h1 h2 h3
  exact ⟨h1, h2, h3⟩

end OMA.R_oeis_a233547_R1
