import OMAStatements.S_oeis_a237840

-- Credit: @eltociear
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

/-!
# Reduction oeis-a237840.R1: positivity, the value-one bound and the Sophie-Germain variant of A237840

A237840 counts the `0 < k <= n` for which the number of twin prime pairs not exceeding `k*n` is a
square.  The entry states:

* `H1`: the count is positive for every `n > 0`.
* `H2`: the count is never `1` for `n > 159`.
* `H3`: for every `n > 0` some `0 < k <= n` makes the number of pairs `{p, 2p+1}` of primes not
  exceeding `k*n` a square.

These are the three conjuncts of `main`.
-/

namespace OMA.R_oeis_a237840_R1

open OMA.S_oeis_a237840

/-- Step H1. -/
def H1 : Prop :=
  (∀ n : ℕ, 0 < n → 0 < a n)

/-- Step H2. -/
def H2 : Prop :=
  (∀ n : ℕ, 159 < n → a n ≠ 1)

/-- Step H3. -/
def H3 : Prop :=
  ∀ n : ℕ, 0 < n → ∃ k, 1 ≤ k ∧ k ≤ n ∧ IsSquare (sgCount (k * n))

theorem main : H1 → H2 → H3 → type_of% @OMA.S_oeis_a237840.main := by
  intro h1 h2 h3
  exact ⟨h1, h2, h3⟩

end OMA.R_oeis_a237840_R1
