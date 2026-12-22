import OMAStatements.S_wp_rendezvous_problem

-- Reduction wp-rendezvous-problem.R1 of Alpern's (1995) Continuous Symmetric Rendezvous Problem on the Unit Circle
-- Splits main (rendezvousValue = cohatoExpectedTime) into:
--   H1: Alpern's exact closed-form COHATO expected meeting time (3 / 4) and Borel mixed-strategy upper bound (rendezvousValue <= 3 / 4)
--   H2: Alpern's open 1995 optimality lower bound (3 / 4 <= rendezvousValue)

open scoped ENNReal
open OMA.S_wp_rendezvous_problem

namespace OMA.R_wp_rendezvous_problem_R1

-- Alpern (1995): exact expected meeting time 3 / 4 of the COHATO (coin half tour) strategy
-- on the unit-circumference circle UnitAddCircle, together with Borel mixed-strategy
-- admissibility yielding the upper bound rendezvousValue <= 3 / 4.
def H1 : Prop :=
  cohatoExpectedTime = (3 : ℝ≥0∞) / 4 ∧ rendezvousValue ≤ (3 : ℝ≥0∞) / 4

-- Alpern's (1995) open optimality lower bound on the unit circle: no symmetric Borel mixed
-- strategy achieves expected meeting time strictly below 3 / 4.
def H2 : Prop :=
  (3 : ℝ≥0∞) / 4 ≤ rendezvousValue

theorem main : H1 → H2 → type_of% @OMA.S_wp_rendezvous_problem.main := by
  rintro ⟨h_eq, h_ub⟩ h_lb
  exact le_antisymm (h_ub.trans_eq h_eq.symm) ((le_of_eq h_eq).trans h_lb)

end OMA.R_wp_rendezvous_problem_R1
