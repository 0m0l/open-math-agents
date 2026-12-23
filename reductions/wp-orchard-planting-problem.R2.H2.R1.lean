import OMAReductions.R_wp_orchard_planting_problem_R2

/-!
Splits `wp-orchard-planting-problem.R2.H2` (`8 ≤ P.card`, `P.card ∉ {11, 16, 19}`) into the
medium finite non-exceptional cardinalities (`8 ≤ P.card ≤ 18`, `P.card ∉ {11, 16}`) and the
asymptotic regime (`20 ≤ P.card`).
-/

open OMA.S_wp_orchard_planting_problem

namespace OMA.R_wp_orchard_planting_problem_R2_H2_R1

/-- Orchard-planting upper bound for medium non-exceptional sizes (`8 ≤ P.card ≤ 18`, `≠ 11, 16`). -/
def H1 : Prop :=
  ∀ P : Finset Plane, 8 ≤ P.card → P.card ≤ 18 → P.card ≠ 11 → P.card ≠ 16 →
    ¬ Collinear ℝ (P : Set Plane) →
    threePointLines P ≤ P.card * (P.card - 3) / 6 + 1

/-- Orchard-planting upper bound in the asymptotic regime (`20 ≤ P.card`). -/
def H2 : Prop :=
  ∀ P : Finset Plane, 20 ≤ P.card →
    ¬ Collinear ℝ (P : Set Plane) →
    threePointLines P ≤ P.card * (P.card - 3) / 6 + 1

theorem main : H1 → H2 → OMA.R_wp_orchard_planting_problem_R2.H2 := by
  intro h1 h2 P hge8 hne11 hne16 hne19 hnc
  by_cases hle18 : P.card ≤ 18
  · exact h1 P hge8 hle18 hne11 hne16 hnc
  · exact h2 P (by omega) hnc

end OMA.R_wp_orchard_planting_problem_R2_H2_R1
