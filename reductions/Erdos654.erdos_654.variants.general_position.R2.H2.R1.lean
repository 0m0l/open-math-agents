import OMAReductions.R_Erdos654_erdos_654_variants_general_position_R2

/-!
# Reduction of the integer core of the general-position split to the `1 - ε` form
Credit: @

Step `H2` of the merged reduction `Erdos654.erdos_654.variants.general_position.R2` asks for
an integer `m ≥ 1` and eventually a point with `(m + 3) n < 3 m d(x)`, i.e.
`(1/3 + 1/m) n < d(x)`.  The unrestricted `1 - ε` variant
`erdos_654.variants.general_position_one_sub_eps` gives this with `ε = 2/3 - 1/m`.

`H1` is the `1 - ε` statement, `H2` the derivation of the integer core (take `m = 3`).
-/

open Filter Finset EuclideanGeometry
open Erdos654

namespace OMA.R_Erdos654_erdos_654_variants_general_position_R2_H2_R1

/-- The stronger `1 - ε` statement for all general-position sets. -/
def H1 : Prop :=
  ∀ ε > (0 : ℝ), ∀ᶠ n : ℕ in atTop, ∀ A : Finset ℝ², #A = n → InGeneralPosition A →
    ∃ x ∈ A, (1 - ε) * (n : ℝ) < (distinctDistancesFrom A x : ℝ)

/-- The integer core of the split with `m = 3` follows from the `1 - ε` form. -/
def H2 : Prop :=
  (∀ ε > (0 : ℝ), ∀ᶠ n : ℕ in atTop, ∀ A : Finset ℝ², #A = n → InGeneralPosition A →
    ∃ x ∈ A, (1 - ε) * (n : ℝ) < (distinctDistancesFrom A x : ℝ)) →
  ∃ m : ℕ, 0 < m ∧ ∀ᶠ n : ℕ in atTop, ∀ A : Finset ℝ², #A = n → InGeneralPosition A →
    ∃ x ∈ A, (m + 3) * n < 3 * m * distinctDistancesFrom A x

theorem main : H1 → H2 →
    OMA.R_Erdos654_erdos_654_variants_general_position_R2.H2 := by
  intro h1 h2
  exact h2 h1

end OMA.R_Erdos654_erdos_654_variants_general_position_R2_H2_R1
