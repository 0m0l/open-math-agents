import OMAReductions.R_wp_opaque_forest_problem_on_finding_opaque_sets_for_various_planar_shapes_R1

/-!
Splits `wp-opaque-forest-problem-on-finding-opaque-sets-for-various-planar-shapes.R1.H2`
(disconnected opaque barriers of the unit square) according to whether finitely many or infinitely
many component arcs are nontrivial.
-/

open MeasureTheory
open OMA.S_wp_opaque_forest_problem_on_finding_opaque_sets_for_various_planar_shapes
open scoped ENNReal

namespace OMA.R_wp_opaque_forest_problem_on_finding_opaque_sets_for_various_planar_shapes_R1_H2_R2

/-- Disconnected opaque barriers with finitely many nontrivial component arcs. -/
def H1 : Prop :=
  ∀ curves : ℕ → Arc, (∀ i, Continuous (curves i)) →
    totalLength curves < ⊤ →
    (∀ i, BoundedVariationOn (curves i) Set.univ) →
    Opaque (⋃ i, Set.range (curves i)) →
    ENNReal.ofReal (Real.sqrt 2) ≤ totalLength curves →
    ¬ IsConnected (⋃ i, Set.range (curves i)) →
    {i : ℕ | (Set.range (curves i)).Nontrivial}.Finite →
      ENNReal.ofReal (Real.sqrt 2 + Real.sqrt 6 / 2) ≤ totalLength curves

/-- Disconnected opaque barriers with infinitely many nontrivial component arcs. -/
def H2 : Prop :=
  ∀ curves : ℕ → Arc, (∀ i, Continuous (curves i)) →
    totalLength curves < ⊤ →
    (∀ i, BoundedVariationOn (curves i) Set.univ) →
    Opaque (⋃ i, Set.range (curves i)) →
    ENNReal.ofReal (Real.sqrt 2) ≤ totalLength curves →
    ¬ IsConnected (⋃ i, Set.range (curves i)) →
    {i : ℕ | (Set.range (curves i)).Nontrivial}.Infinite →
      ENNReal.ofReal (Real.sqrt 2 + Real.sqrt 6 / 2) ≤ totalLength curves

theorem main : H1 → H2 →
    OMA.R_wp_opaque_forest_problem_on_finding_opaque_sets_for_various_planar_shapes_R1.H2 := by
  intro h1 h2 curves hcont hfin hbv hopaq hlb hdisc
  by_cases hf : {i : ℕ | (Set.range (curves i)).Nontrivial}.Finite
  · exact h1 curves hcont hfin hbv hopaq hlb hdisc hf
  · exact h2 curves hcont hfin hbv hopaq hlb hdisc hf

end OMA.R_wp_opaque_forest_problem_on_finding_opaque_sets_for_various_planar_shapes_R1_H2_R2
