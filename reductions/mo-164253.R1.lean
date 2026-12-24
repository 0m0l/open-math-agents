import OMAStatements.S_mo_164253

/-!
# Conjunction split of `mo-164253`

The target `main` is a conjunction of 2 separate claims. Each claim is one hypothesis below, and
`main` reassembles them with the anonymous constructor.
-/

namespace OMA.R_mo_164253_R1

open scoped BigOperators
open OMA.S_mo_164253

/-- The first conjunct of `main`. -/
def H1 : Prop :=
  (∀ (α β : ℝ), 0 < α → 0 < β → ∀ f : ℕ → ℝ,
    (∃ C : ℝ, 0 ≤ C ∧ ∀ n, ‖f n‖ ≤ C * ((n : ℝ) + 1) ^ α) →
    (∃ D : ℝ, 0 ≤ D ∧ ∀ i n, ‖∑ j ∈ Finset.Icc i n, f j‖ ≤ D * ((n : ℝ) + 1) ^ β) →
    ∃ K : ℝ, 0 ≤ K ∧ ∀ n : ℕ, 2 ≤ n →
      ‖secondDifference f n‖ ≤ K * ((n : ℝ) + 1) ^ (2 * min α β + 1))

/-- The second conjunct of `main`. -/
def H2 : Prop :=
  (∃ f : ℕ → ℝ,
    (∀ n, ‖f n‖ ≤ ((n : ℝ) + 1) ^ (1 / 4 : ℝ)) ∧
    (∀ i n, ‖∑ j ∈ Finset.Icc i n, f j‖ ≤ ((n : ℝ) + 1) ^ (1 / 4 : ℝ)) ∧
    ¬ ∃ K : ℝ, ∀ n : ℕ, 2 ≤ n →
      ‖secondDifference f n‖ ≤ K * ((n : ℝ) + 1) ^ (1 / 2 : ℝ))

theorem main : H1 → H2 → type_of% @OMA.S_mo_164253.main := by
  intro h1 h2
  exact ⟨h1, h2⟩

end OMA.R_mo_164253_R1
