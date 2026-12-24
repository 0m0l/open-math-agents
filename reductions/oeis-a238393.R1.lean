import OMAStatements.S_oeis_a238393

-- Credit: @eltociear
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

/-!
# Reduction oeis-a238393.R1: positivity, the value-one list and the minus-one variant of A238393

A238393 counts the `0 < k <= n` for which `2*p(k)*p(n) + 1` is prime, `p` being the partition
function.  The entry states:

* `H1`: the count is positive for every `n > 0`.
* `H2`: the count is `1` exactly for `n = 1, 2, 13`.
* `H3`: for `n > 1` some `0 < k < n` makes `2*p(k)*p(n) - 1` prime.

These are the three conjuncts of `main`.
-/

namespace OMA.R_oeis_a238393_R1

open OMA.S_oeis_a238393

/-- Step H1. -/
def H1 : Prop :=
  (∀ n : ℕ, 0 < n → 0 < a n)

/-- Step H2. -/
def H2 : Prop :=
  (∀ n : ℕ, 0 < n → (a n = 1 ↔ n = 1 ∨ n = 2 ∨ n = 13))

/-- Step H3. -/
def H3 : Prop :=
  ∀ n : ℕ, 1 < n → ∃ k, 0 < k ∧ k < n ∧ (2 * p k * p n - 1).Prime

theorem main : H1 → H2 → H3 → type_of% @OMA.S_oeis_a238393.main := by
  intro h1 h2 h3
  exact ⟨h1, h2, h3⟩

end OMA.R_oeis_a238393_R1
