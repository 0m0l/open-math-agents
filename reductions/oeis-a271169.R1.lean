import OMAStatements.S_oeis_a271169

-- Credit: @eltociear
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

/-!
# Reduction oeis-a271169.R1: eighth-power mixed form: positivity and the complete value-one list

A271169 counts the representations `n = s^5 + t^5 + 2u^5 + 3v^5 + 4w^5 + 5x^5 + 7y^5 + 14z^5` with
`s ≤ t`.  The target is `∀ n, 0 < a(n) ∧ (a(n) = 1 → n ∈ {0, 1, 2602})`, and the split lifts the
two conjuncts out of the quantifier:

* `H1`: `a(n) > 0` for every `n`.
* `H2`: `a(n) = 1` only for `n = 0, 1, 2602`.

`(∀ n, P n) ∧ (∀ n, Q n)` is equivalent to `∀ n, P n ∧ Q n`, so `main` repacks them pointwise.
`H2` is the completeness of the observed list of unique representations.
-/

namespace OMA.R_oeis_a271169_R1

open OMA.S_oeis_a271169

/-- Step H1. -/
def H1 : Prop :=
  ∀ n : ℕ, 0 < a n

/-- Step H2. -/
def H2 : Prop :=
  ∀ n : ℕ, a n = 1 → n ∈ ({0, 1, 2602} : Finset ℕ)

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a271169.main := by
  intro h1 h2 n
  exact ⟨h1 n, h2 n⟩

end OMA.R_oeis_a271169_R1
