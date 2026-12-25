import OMAReductions.R_Erdos17_erdos_17_R1_H1_R1_H2_R1_H4_R1
import Mathlib

/-!
Split tail 12150 < i at i = 12450.
-/

namespace OMA.R_Erdos17_erdos_17_R1_H1_R1_H2_R1_H4_R1_H2_R1

def H1 : Prop :=
  ∀ i : ℕ, 12150 < i → i ≤ 12450 → ∃ r : ℕ, r.Prime ∧ (2 * i + r).Prime

def H2 : Prop :=
  ∀ i : ℕ, 12450 < i → ∃ r : ℕ, r.Prime ∧ (2 * i + r).Prime

theorem main : H1 → H2 → OMA.R_Erdos17_erdos_17_R1_H1_R1_H2_R1_H4_R1.H2 := by
  intro h1 h2 i hi
  by_cases hle : i ≤ 12450
  · exact h1 i hi hle
  · exact h2 i (by omega)

end OMA.R_Erdos17_erdos_17_R1_H1_R1_H2_R1_H4_R1_H2_R1
