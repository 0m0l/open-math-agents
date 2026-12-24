import OMAStatements.S_oeis_a238766

-- Credit: @eltociear
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

/-!
# Reduction oeis-a238766.R1: the chained prime-prime walk: positivity and the complete value-one list

A238766 counts the `k` in `1, ..., n-1` with `f(k)`, `f(2k + 1)` and `f(n - k)` all prime, where
`f(j) = prime(prime(j)) - prime(j) + 1`.  The entry states two conjectures (Zhi-Wei Sun), and `main`
is their conjunction:

* `H1`: the count is positive for every `n > 1`.
* `H2`: the count is `1` only for the seven listed values of `n`.

`H2` is the completeness of the observed list of unique representations, `H1` the existence of at
least one representation everywhere.
-/

namespace OMA.R_oeis_a238766_R1

open OMA.S_oeis_a238766

/-- Step H1. -/
def H1 : Prop :=
  (∀ n : ℕ, 1 < n → 0 < a n)

/-- Step H2. -/
def H2 : Prop :=
  (∀ n : ℕ, 1 < n → a n = 1 → n ∈ ({2, 3, 11, 44, 55, 149, 371} : Finset ℕ))

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a238766.main := by
  intro h1 h2
  exact ⟨h1, h2⟩

end OMA.R_oeis_a238766_R1
