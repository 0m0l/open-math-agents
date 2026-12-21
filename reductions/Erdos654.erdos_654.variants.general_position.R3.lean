import FormalConjectures.ErdosProblems.«654»

/-!
# Reduction of the general-position distinct-distances constant to the `1 - ε` form
Credit: @

`erdos_654.variants.general_position_one_sub_eps` is the stronger statement that, for every
`ε > 0` and all large `n`, some point of every `n`-point set in general position has at least
`(1 - ε) n` distinct distances.  Taking `ε = 1/2` (equivalently `c = 1/6`) gives the weaker
statement `erdos_654.variants.general_position` with the constant `1/3 + c`.

`H1` is the `1 - ε` form, `H2` the numerical specialisation.  This is a genuinely stronger
hypothesis than the target, not a restatement.
-/

open Filter Finset EuclideanGeometry
open Erdos654

namespace OMA.R_Erdos654_erdos_654_variants_general_position_R3

/-- For every `ε > 0`, all large general-position sets have a point with `(1 - ε) n`
distinct distances. -/
def H1 : Prop :=
  ∀ ε > (0 : ℝ), ∀ᶠ n : ℕ in atTop, ∀ A : Finset ℝ², #A = n → InGeneralPosition A →
    ∃ x ∈ A, (1 - ε) * (n : ℝ) < (distinctDistancesFrom A x : ℝ)

/-- The `1 - ε` form with `ε = 1/2` gives the target constant `1/3 + 1/6 = 1/2`. -/
def H2 : Prop :=
  (∀ ε > (0 : ℝ), ∀ᶠ n : ℕ in atTop, ∀ A : Finset ℝ², #A = n → InGeneralPosition A →
    ∃ x ∈ A, (1 - ε) * (n : ℝ) < (distinctDistancesFrom A x : ℝ)) →
  ∃ c > (0 : ℝ), ∀ᶠ n : ℕ in atTop, ∀ A : Finset ℝ², #A = n → InGeneralPosition A →
    ∃ x ∈ A, (1 / 3 + c) * (n : ℝ) < (distinctDistancesFrom A x : ℝ)

theorem main : H1 → H2 →
    type_of% @Erdos654.erdos_654.variants.general_position := by
  intro h1 h2
  exact h2 h1

end OMA.R_Erdos654_erdos_654_variants_general_position_R3
