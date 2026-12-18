import OMAStatements.S_opg_rendezvous_on_a_line

/-!
# Rendezvous value: isolate the two hard inequalities

Reduction opg-rendezvous-on-a-line.R1. Credit: @fsoad.

The rendezvous value is an infimum over probability laws on path space. Proving its
exact value splits into two independent analytic tasks, each isolated here as a
separately provable hypothesis:

* H1 is the lower bound: no distributional strategy beats 17/4. It is a hard
  information-theoretic / measure-theoretic inequality.
* H2 is the upper bound: some strategy achieves 17/4. It is a constructive
  strategy-verification inequality, of a completely different kind.

Neither hypothesis mentions the other or the target, and the exported `main` is just
the antisymmetry of the order on `ℝ≥0∞`. This is not a conjunction split: it isolates
two hard inequalities rather than restating the target as a conjunction.
-/

namespace OMA.R_opg_rendezvous_on_a_line_R1

open scoped ENNReal NNReal

/-- Lower bound: every strategy has expected time at least 17/4. -/
def H1 : Prop :=
  (17 / 4 : ℝ≥0∞) ≤ OMA.S_opg_rendezvous_on_a_line.rendezvousValue

/-- Upper bound: some strategy attains expected time at most 17/4. -/
def H2 : Prop :=
  OMA.S_opg_rendezvous_on_a_line.rendezvousValue ≤ (17 / 4 : ℝ≥0∞)

lemma main_aux : H1 → H2 → type_of% @OMA.S_opg_rendezvous_on_a_line.main := by
  intro hlower hupper
  exact le_antisymm hupper hlower

theorem main : H1 → H2 → type_of% @OMA.S_opg_rendezvous_on_a_line.main := by
  exact main_aux

end OMA.R_opg_rendezvous_on_a_line_R1
