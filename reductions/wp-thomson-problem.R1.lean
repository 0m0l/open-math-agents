import OMAStatements.S_wp_thomson_problem

/-!
# Conjunction split of `wp-thomson-problem`

The target `main` is a conjunction of 3 separate claims. Each claim is one hypothesis below, and
`main` reassembles them with the anonymous constructor.
-/

namespace OMA.R_wp_thomson_problem_R1

open OMA.S_wp_thomson_problem

/-- The first conjunct of `main`. -/
def H1 : Prop :=
  IsMinEnergy 2 (1 / 2)

/-- The second conjunct of `main`. -/
def H2 : Prop :=
  IsMinEnergy 3 (Real.sqrt 3)

/-- The third conjunct of `main`. -/
def H3 : Prop :=
  IsMinEnergy 4 (3 * Real.sqrt 6 / 2)

theorem main : H1 → H2 → H3 → type_of% @OMA.S_wp_thomson_problem.main := by
  intro h1 h2 h3
  exact ⟨h1, h2, h3⟩

end OMA.R_wp_thomson_problem_R1
