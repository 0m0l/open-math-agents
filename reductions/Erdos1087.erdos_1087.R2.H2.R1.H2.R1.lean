import OMAReductions.R_Erdos1087_erdos_1087_R2_H2_R1

/-!
Split tail 1 ≤ m at m = 10.
-/

namespace OMA.R_Erdos1087_erdos_1087_R2_H2_R1_H2_R1

open Filter Asymptotics Finset Erdos1087
open scoped EuclideanGeometry Classical

def H1 : Prop :=
  ∀ m : ℕ, 1 ≤ m → m ≤ 10 → ∃ C : ℕ, 1 ≤ C ∧ ∀ P : Finset ℝ², 3 ≤ P.card → ((P.powersetCard 3).filter HasRepeatedDistance).card ^ m ≤ C * P.card ^ (2 * m + 1)

def H2 : Prop :=
  ∀ m : ℕ, 10 < m → ∃ C : ℕ, 1 ≤ C ∧ ∀ P : Finset ℝ², 3 ≤ P.card → ((P.powersetCard 3).filter HasRepeatedDistance).card ^ m ≤ C * P.card ^ (2 * m + 1)

theorem main : H1 → H2 → OMA.R_Erdos1087_erdos_1087_R2_H2_R1.H2 := by
  intro h1 h2 m hm
  by_cases hle : m ≤ 10
  · exact h1 m hm hle
  · exact h2 m (by omega)

end OMA.R_Erdos1087_erdos_1087_R2_H2_R1_H2_R1
