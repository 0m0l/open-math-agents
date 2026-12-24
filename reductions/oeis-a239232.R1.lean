import OMAStatements.S_oeis_a239232

-- Credit: @eltociear
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

/-!
# Reduction oeis-a239232.R1: positivity and the two shifted partition variants of A239232

A239232 counts the `0 < k <= n` for which `p(n+k) + 1` is prime, `p` being the partition function.
The entry states:

* `H1`: the count is positive for every `n > 3`.
* `H2`: for `n > 15` some `0 < k <= n` makes `p(n+k) - 1` prime.
* `H3`: for `n > 38` some `0 < k <= n` makes `p(n+k)` prime.

These are the three conjuncts of `main`.
-/

namespace OMA.R_oeis_a239232_R1

open OMA.S_oeis_a239232

/-- Step H1. -/
def H1 : Prop :=
  (∀ n : ℕ, 3 < n → 0 < a n)

/-- Step H2. -/
def H2 : Prop :=
  (∀ n : ℕ, 15 < n → ∃ k, 1 ≤ k ∧ k ≤ n ∧ (p (n + k) - 1).Prime)

/-- Step H3. -/
def H3 : Prop :=
  ∀ n : ℕ, 38 < n → ∃ k, 1 ≤ k ∧ k ≤ n ∧ (p (n + k)).Prime

theorem main : H1 → H2 → H3 → type_of% @OMA.S_oeis_a239232.main := by
  intro h1 h2 h3
  exact ⟨h1, h2, h3⟩

end OMA.R_oeis_a239232_R1
