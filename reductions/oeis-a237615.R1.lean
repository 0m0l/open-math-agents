import OMAStatements.S_oeis_a237615

-- Credit: @eltociear
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

/-!
# Reduction oeis-a237615.R1: positivity and the three shifted pi(k*n) variants of A237615

A237615 counts the `0 < k < n` for which `k^2 + k - 1` and `pi(k*n)` are both prime.  The entry
states:

* `H1`: the count is positive for every `n > 5`.
* `H2`: for `n >= 4` some `0 < k < n` makes `k^2 + k - 1` and `pi(k*n) + 1` both prime.
* `H3`: for `n > 6` some `0 < k < n` makes `k^2 + k - 1` and `pi(k*n) - 1` both prime.
* `H4`: for `n > 15` some `0 < k < n` makes `pi(k) - 1` and `pi(k*n)` both prime.

These are the four conjuncts of `main`.
-/

namespace OMA.R_oeis_a237615_R1

open OMA.S_oeis_a237615

/-- Step H1. -/
def H1 : Prop :=
  (∀ n : ℕ, 5 < n → 0 < a n)

/-- Step H2. -/
def H2 : Prop :=
  (∀ n : ℕ, 4 ≤ n → ∃ k, 0 < k ∧ k < n ∧ (k ^ 2 + k - 1).Prime ∧
            (Nat.primeCounting (k * n) + 1).Prime)

/-- Step H3. -/
def H3 : Prop :=
  (∀ n : ℕ, 6 < n → ∃ k, 0 < k ∧ k < n ∧ (k ^ 2 + k - 1).Prime ∧
            (Nat.primeCounting (k * n) - 1).Prime)

/-- Step H4. -/
def H4 : Prop :=
  ∀ n : ℕ, 15 < n → ∃ k, 0 < k ∧ k < n ∧ (Nat.primeCounting k - 1).Prime ∧
            (Nat.primeCounting (k * n)).Prime

theorem main : H1 → H2 → H3 → H4 → type_of% @OMA.S_oeis_a237615.main := by
  intro h1 h2 h3 h4
  exact ⟨h1, h2, h3, h4⟩

end OMA.R_oeis_a237615_R1
