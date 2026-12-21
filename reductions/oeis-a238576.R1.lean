import OMAStatements.S_oeis_a238576

-- Credit: @eltociear
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

/-!
# Reduction oeis-a238576.R1: positivity, the value-one list, and the (p+1)/2 witness claim of A238576

A238576 counts the odd primes `p < 2n` with `prime(n(p-1)/2)^2 - 2` prime.  The entry states two
claims, and `main` is their conjunction:

* `H1`: the count is positive for every `n > 1`.
* `H2`: the count is `1` exactly for `n = 2, 7, 23, 61, 73`.
* `H3`: for every `n > 1` there is an odd prime `p < 2n` with `prime(n(p+1)/2)^2 - 2` prime.

`H3` uses the other half `(p+1)/2`, so it is a different witness claim.
-/

namespace OMA.R_oeis_a238576_R1

open OMA.S_oeis_a238576

/-- Step H1. -/
def H1 : Prop :=
  (∀ n : ℕ, 1 < n → 0 < a n)

/-- Step H2. -/
def H2 : Prop :=
  (∀ n : ℕ, 1 ≤ n → (a n = 1 ↔ n ∈ ({2, 7, 23, 61, 73} : Finset ℕ)))

/-- Step H3. -/
def H3 : Prop :=
  (∀ n : ℕ, 1 < n → ∃ p : ℕ, p.Prime ∧ Odd p ∧ p < 2 * n ∧
        (prime (n * ((p + 1) / 2)) ^ 2 - 2).Prime)

theorem main : H1 → H2 → H3 → type_of% @OMA.S_oeis_a238576.main := by
  intro h1 h2 h3
  exact ⟨h1, h2, h3⟩

end OMA.R_oeis_a238576_R1
