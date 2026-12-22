import FormalConjectures.ErdosProblems.«654»

/-!
# Reduction of the Erdős–Pach general-position form to the unrestricted `1 - ε` form
Credit: @

`erdos_654.variants.erdos_pach` asks for the `(1 - ε) n` distinct-distance bound under the extra
hypothesis `AtMostTwoPerCircle`.  The unrestricted variant
`erdos_654.variants.general_position_one_sub_eps` proves the same bound without that extra
hypothesis, so it is strictly stronger and implies the Erdős–Pach form.

`H1` is the unrestricted `1 - ε` statement, `H2` the deduction of the Erdős–Pach form from it.
-/

open Filter Finset EuclideanGeometry
open Erdos654

namespace OMA.R_Erdos654_erdos_654_variants_erdos_pach_R2

/-- The stronger, unrestricted `1 - ε` statement. -/
def H1 : Prop :=
  ∀ ε > (0 : ℝ), ∀ᶠ n : ℕ in atTop, ∀ A : Finset ℝ², #A = n → InGeneralPosition A →
    ∃ x ∈ A, (1 - ε) * (n : ℝ) < (distinctDistancesFrom A x : ℝ)

/-- The Erdős–Pach form follows by ignoring `AtMostTwoPerCircle`. -/
def H2 : Prop :=
  (∀ ε > (0 : ℝ), ∀ᶠ n : ℕ in atTop, ∀ A : Finset ℝ², #A = n → InGeneralPosition A →
    ∃ x ∈ A, (1 - ε) * (n : ℝ) < (distinctDistancesFrom A x : ℝ)) →
  ∀ ε > (0 : ℝ), ∀ᶠ n : ℕ in atTop, ∀ A : Finset ℝ², #A = n → InGeneralPosition A →
    AtMostTwoPerCircle A → ∃ x ∈ A, (1 - ε) * (n : ℝ) < (distinctDistancesFrom A x : ℝ)

theorem main : H1 → H2 → type_of% @Erdos654.erdos_654.variants.erdos_pach := by
  intro h1 h2
  exact h2 h1

end OMA.R_Erdos654_erdos_654_variants_erdos_pach_R2
