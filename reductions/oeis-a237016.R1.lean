import OMAStatements.S_oeis_a237016

-- Credit: @eltociear
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

/-!
# Reduction oeis-a237016.R1: the zero set, the plus-one variant and the sigma variant of A237016

A237016 counts the `0 < k < n` for which `phi(k)*sigma(n-k)` is a square.  The entry states:

* `H1`: the count is `0` exactly for `n = 1, 7, 17`.
* `H2`: for `n > 5` some `0 < k < n` makes `phi(k)*sigma(n-k) + 1` a square.
* `H3`: for `n > 309` some `0 < k < n/2` makes `sigma(k)*sigma(n-k)` a square.

These are the three conjuncts of `main`.
-/

namespace OMA.R_oeis_a237016_R1

open ArithmeticFunction

open OMA.S_oeis_a237016

/-- Step H1. -/
def H1 : Prop :=
  (∀ n : ℕ, 1 ≤ n → (a n = 0 ↔ n = 1 ∨ n = 7 ∨ n = 17))

/-- Step H2. -/
def H2 : Prop :=
  (∀ n : ℕ, 5 < n → ∃ k, 0 < k ∧ k < n ∧ IsSquare (Nat.totient k * sigma 1 (n - k) + 1))

/-- Step H3. -/
def H3 : Prop :=
  ∀ n : ℕ, 309 < n → ∃ k, 0 < k ∧ 2 * k < n ∧ IsSquare (sigma 1 k * sigma 1 (n - k))

theorem main : H1 → H2 → H3 → type_of% @OMA.S_oeis_a237016.main := by
  intro h1 h2 h3
  exact ⟨h1, h2, h3⟩

end OMA.R_oeis_a237016_R1
