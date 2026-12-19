import OMAReductions.R_opg_minimal_graphs_with_a_prescribed_number_of_spanning_trees_R1
import Mathlib

open OMA.S_opg_minimal_graphs_with_a_prescribed_number_of_spanning_trees
open Filter Asymptotics

/-! Split at the least admissible value. -/

namespace OMA.R_opg_minimal_graphs_with_a_prescribed_number_of_spanning_trees_R1_H2_R1

def H1 : Prop := ∀ k : ℕ, 3 ≤ k → k = 3 → numSpanningTrees (⊤ : SimpleGraph (Fin k)) = k ^ (k - 2)
def H2 : Prop := ∀ k : ℕ, 3 ≤ k → k ≠ 3 → numSpanningTrees (⊤ : SimpleGraph (Fin k)) = k ^ (k - 2)
theorem main : H1 → H2 → OMA.R_opg_minimal_graphs_with_a_prescribed_number_of_spanning_trees_R1.H2 := by
  intro hA hB k
  intro h1
  by_cases h : k = 3
  · exact hA k h1 h
  · exact hB k h1 h
end OMA.R_opg_minimal_graphs_with_a_prescribed_number_of_spanning_trees_R1_H2_R1
