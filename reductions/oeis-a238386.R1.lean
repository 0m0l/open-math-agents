import OMAStatements.S_oeis_a238386

-- Credit: @eltociear
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

/-!
# Reduction oeis-a238386.R1: positivity and the square variant of A238386

A238386 counts the `0 < k < n-1` for which `prime(k) + pi(n-k)` and its successor by two are both
prime.  The entry states:

* `H1`: the count is positive for every `n > 10`.
* `H2`: for `n > 4` some `0 < k < n` makes `prime(k)^2 + pi(n-k)^2` prime.

These are the two conjuncts of `main`.
-/

namespace OMA.R_oeis_a238386_R1

open OMA.S_oeis_a238386

/-- Step H1. -/
def H1 : Prop :=
  (∀ n : ℕ, 10 < n → 0 < a n)

/-- Step H2. -/
def H2 : Prop :=
  ∀ n : ℕ, 4 < n → ∃ k, 0 < k ∧ k < n ∧ (prime k ^ 2 + Nat.primeCounting (n - k) ^ 2).Prime

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a238386.main := by
  intro h1 h2
  exact ⟨h1, h2⟩

end OMA.R_oeis_a238386_R1
