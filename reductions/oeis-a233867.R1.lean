import OMAStatements.S_oeis_a233867

-- Credit: @eltociear
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

/-!
# Reduction oeis-a233867.R1: positivity and the symmetric phi variant of A233867

A233867 counts the squares `m` with `0 < m < 2*n` and `2*n - 1 - phi(m)` prime.  The entry states:

* `H1`: the count is positive for every `n > 1`.
* `H2`: for every `n >= 3` some `0 < k < 2*n` makes `2*n - 1 - phi(k)` and `2*n - 1 + phi(k)` both
  prime.

These are the two conjuncts of `main`.
-/

namespace OMA.R_oeis_a233867_R1

open OMA.S_oeis_a233867

/-- Step H1. -/
def H1 : Prop :=
  (∀ n : ℕ, 1 < n → 0 < a n)

/-- Step H2. -/
def H2 : Prop :=
  ∀ n : ℕ, 3 ≤ n → ∃ k, 0 < k ∧ k < 2 * n ∧ (2 * n - 1 - Nat.totient k).Prime ∧ (2 * n - 1 + Nat.totient k).Prime

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a233867.main := by
  intro h1 h2
  exact ⟨h1, h2⟩

end OMA.R_oeis_a233867_R1
