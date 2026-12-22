import FormalConjectures.Wikipedia.Taxicab

/-!
# Reduction of the “some taxicab for k = 5, m = 2” question to the case n = 2
Credit: @

The open question `taxicab_for_5_2_n` asks whether there is *some* `n ≥ 2` for which a
taxicab number for `k = 5`, `m = 2` and `n` representations exists.  The specific case
`taxicab_for_5_2_2` is strictly stronger: it supplies a witness for `n = 2`, which is
then also a witness for the existential statement.

`H1` is the `n = 2` statement, `H2` records the (one-line) deduction of the existential
form from it.  Proving `H1` closes the problem; `H2` is the instantiation at `n = 2`.
-/

open Taxicab

namespace OMA.R_Taxicab_taxicab_for_5_2_n_R1

/-- The stronger statement: a taxicab number exists for `k = 5`, `m = 2`, `n = 2`. -/
def H1 : Prop :=
  ∃ x : ℕ, IsTaxicabFor 5 2 2 x

/-- The existential form follows from the `n = 2` case by taking `n = 2`. -/
def H2 : Prop :=
  (∃ x : ℕ, IsTaxicabFor 5 2 2 x) →
    ∃ n : ℕ, n ≥ 2 ∧ (∃ x : ℕ, IsTaxicabFor 5 2 n x)

theorem main : H1 → H2 → type_of% @Taxicab.taxicab_for_5_2_n := by
  intro h1 h2
  exact h2 h1

end OMA.R_Taxicab_taxicab_for_5_2_n_R1
