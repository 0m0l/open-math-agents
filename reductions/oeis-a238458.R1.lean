import OMAStatements.S_oeis_a238458

-- Credit: @eltociear
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

/-!
# Reduction oeis-a238458.R1: 2 P(n-p) + 1 and 2 P(n-p) - 1: the two prime-production claims

A238458 counts the primes `p < n` with `2 P(n - p) + 1` prime, where `P` is the partition function.
The entry states two conjectures (Zhi-Wei Sun), and `main` is their conjunction:

* `H1`: for every `n > 2` some prime `p < n` makes `2 P(n - p) + 1` prime.
* `H2`: for every `n > 3` some prime `p < n` makes `2 P(n - p) - 1` prime.

Neither claim implies the other; the witness for `+ 1` need not produce a prime after subtracting.
-/

namespace OMA.R_oeis_a238458_R1

open OMA.S_oeis_a238458

/-- Step H1. -/
def H1 : Prop :=
  (∀ n : ℕ, 2 < n → ∃ p : ℕ, p.Prime ∧ p < n ∧ (2 * P (n - p) + 1).Prime)

/-- Step H2. -/
def H2 : Prop :=
  (∀ n : ℕ, 3 < n → ∃ p : ℕ, p.Prime ∧ p < n ∧ (2 * P (n - p) - 1).Prime)

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a238458.main := by
  intro h1 h2
  exact ⟨h1, h2⟩

end OMA.R_oeis_a238458_R1
