import OMAStatements.S_oeis_a234200

-- Credit: @eltociear
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

/-!
# Reduction oeis-a234200.R1: positivity and the sigma variant of A234200

A234200 counts the `0 < k < n/2` for which `k*phi(n-k) - 1` and `k*phi(n-k) + 1` are both prime.
The entry states:

* `H1`: the count is positive for every `n > 4`.
* `H2`: for `n > 3` other than `9` and `29`, some `0 < k < n` makes `k*sigma(n-k) -+ 1` both prime.

These are the two conjuncts of `main`.
-/

namespace OMA.R_oeis_a234200_R1

open ArithmeticFunction

open OMA.S_oeis_a234200

/-- Step H1. -/
def H1 : Prop :=
  (∀ n : ℕ, 4 < n → 0 < a n)

/-- Step H2. -/
def H2 : Prop :=
  ∀ n : ℕ, 3 < n → n ≠ 9 → n ≠ 29 →
          ∃ k, 0 < k ∧ k < n ∧ (k * sigma 1 (n - k) - 1).Prime ∧ (k * sigma 1 (n - k) + 1).Prime

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a234200.main := by
  intro h1 h2
  exact ⟨h1, h2⟩

end OMA.R_oeis_a234200_R1
