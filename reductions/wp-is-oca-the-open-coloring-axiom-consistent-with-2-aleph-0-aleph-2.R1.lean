import OMAStatements.S_wp_is_oca_the_open_coloring_axiom_consistent_with_2_aleph_0_aleph_2

/-!
# Relative Consistency Reduction for OCA with `2^{ℵ₀} > ℵ₂`

We decouple the consistency of ZFC + OCA + `2^{ℵ₀} > ℵ₂` into two independent set-theoretic
subgoals:

- `H1`: Existence of a countable ground model `E₀` of `ZFC + 2^{ℵ₀} > ℵ₂` (Cohen's model,
  independent of the Open Coloring Principle).
- `H2`: Relative consistency / forcing extension: given any countable model `E₀` of
  `ZFC + 2^{ℵ₀} > ℵ₂`, there exists a countable model `E` of `ZFC + OCA + 2^{ℵ₀} > ℵ₂`.
-/

namespace OMA.R_wp_is_oca_the_open_coloring_axiom_consistent_with_2_aleph_0_aleph_2_R1

open OMA.S_wp_is_oca_the_open_coloring_axiom_consistent_with_2_aleph_0_aleph_2

/-- Subgoal 1: Existence of a countable model `E₀` of ZFC in which the continuum is strictly
larger than `ℵ₂` (`¬ HasInjection E₀ reals alephTwo`). -/
def H1 : Prop :=
  ∃ E₀ : Membership, ModelsZFC E₀ ∧
    ∃ omega alephOne alephTwo reals : ℕ, IsOmega E₀ omega ∧
      IsNextCardinal E₀ omega alephOne ∧ IsNextCardinal E₀ alephOne alephTwo ∧
      (∀ a, E₀ a reals ↔ IsSubset E₀ a omega) ∧
      ¬ HasInjection E₀ reals alephTwo

/-- Subgoal 2: Relative consistency of the Open Coloring Principle with `2^{ℵ₀} > ℵ₂` over
any countable model `E₀` of `ZFC + 2^{ℵ₀} > ℵ₂`. -/
def H2 : Prop :=
  ∀ E₀ : Membership, ModelsZFC E₀ →
    (∃ omega alephOne alephTwo reals : ℕ, IsOmega E₀ omega ∧
      IsNextCardinal E₀ omega alephOne ∧ IsNextCardinal E₀ alephOne alephTwo ∧
      (∀ a, E₀ a reals ↔ IsSubset E₀ a omega) ∧
      ¬ HasInjection E₀ reals alephTwo) →
    ∃ E : Membership, ModelsZFC E ∧ ModelsLargeContinuumOpenColoring E

theorem main :
    H1 → H2 →
      type_of% @OMA.S_wp_is_oca_the_open_coloring_axiom_consistent_with_2_aleph_0_aleph_2.main := by
  intro h1 h2
  rcases h1 with ⟨E₀, hzfc, hcard⟩
  exact h2 E₀ hzfc hcard

end OMA.R_wp_is_oca_the_open_coloring_axiom_consistent_with_2_aleph_0_aleph_2_R1
