import OMAStatements.S_oeis_a237497

-- Credit: @eltociear
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

/-!
# Reduction oeis-a237497.R1: positivity, the value-one bound and the odd-partner variant of A237497

A237497 counts the `0 < k <= n/2` for which `pi(k*(n-k))` is prime.  The entry states:

* `H1`: the count is positive for every `n > 10`.
* `H2`: the count is never `1` for `n > 51`.
* `H3`: for `n > 10` some `0 < k < n` makes `2*k + 1` and `pi(k*(n-k))` both prime.

These are the three conjuncts of `main`.
-/

namespace OMA.R_oeis_a237497_R1

open OMA.S_oeis_a237497

/-- Step H1. -/
def H1 : Prop :=
  (∀ n : ℕ, 10 < n → 0 < a n)

/-- Step H2. -/
def H2 : Prop :=
  (∀ n : ℕ, 51 < n → a n ≠ 1)

/-- Step H3. -/
def H3 : Prop :=
  ∀ n : ℕ, 10 < n → ∃ k, 0 < k ∧ k < n ∧ (2 * k + 1).Prime ∧
          (Nat.primeCounting (k * (n - k))).Prime

theorem main : H1 → H2 → H3 → type_of% @OMA.S_oeis_a237497.main := by
  intro h1 h2 h3
  exact ⟨h1, h2, h3⟩

end OMA.R_oeis_a237497_R1
