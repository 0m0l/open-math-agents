import OMAStatements.S_oeis_a238278

-- Credit: @eltociear
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

/-!
# Reduction oeis-a238278.R1: positivity and the interval variant of A238278

A238278 counts the `0 < k < n` for which the numbers of primes in `((k-1)*n, k*n]` and in
`(k*n, (k+1)*n]` are both prime.  The entry states:

* `H1`: the count is positive for every `n > 3`.
* `H2`: for `n > 3` some prime `p < n` makes the number of primes in `((p-1)*n, p*n)` prime.

These are the two conjuncts of `main`.
-/

namespace OMA.R_oeis_a238278_R1

open OMA.S_oeis_a238278

/-- Step H1. -/
def H1 : Prop :=
  (∀ n : ℕ, 3 < n → 0 < a n)

/-- Step H2. -/
def H2 : Prop :=
  ∀ n : ℕ, 3 < n → ∃ p, p.Prime ∧ p < n ∧
          (Nat.primeCounting (p * n - 1) - Nat.primeCounting ((p - 1) * n)).Prime

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a238278.main := by
  intro h1 h2
  exact ⟨h1, h2⟩

end OMA.R_oeis_a238278_R1
