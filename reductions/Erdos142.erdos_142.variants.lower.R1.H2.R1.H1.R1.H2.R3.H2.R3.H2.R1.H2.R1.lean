import OMAReductions.R_Erdos142_erdos_142_variants_lower_R1_H2_R1_H1_R1_H2_R3_H2_R3_H2_R1

/-!
Split tail 6 ≤ k at k = 15.
-/

namespace OMA.R_Erdos142_erdos_142_variants_lower_R1_H2_R1_H1_R1_H2_R3_H2_R3_H2_R1_H2_R1

open Filter Real

def H1 : Prop :=
  ∀ k : ℕ, 6 ≤ k → k ≤ 15 → ∃ A c : ℝ, 1 < A ∧ 0 < c ∧ ∀ᶠ j : ℕ in atTop, (Erdos142.r k (2 ^ j) : ℝ) ≤ (2 : ℝ) ^ j * Real.exp (-c * Real.log (j : ℝ) ^ A)

def H2 : Prop :=
  ∀ k : ℕ, 15 < k → ∃ A c : ℝ, 1 < A ∧ 0 < c ∧ ∀ᶠ j : ℕ in atTop, (Erdos142.r k (2 ^ j) : ℝ) ≤ (2 : ℝ) ^ j * Real.exp (-c * Real.log (j : ℝ) ^ A)

theorem main : H1 → H2 → OMA.R_Erdos142_erdos_142_variants_lower_R1_H2_R1_H1_R1_H2_R3_H2_R3_H2_R1.H2 := by
  intro h1 h2 k hk
  by_cases hle : k ≤ 15
  · exact h1 k hk hle
  · exact h2 k (by omega)

end OMA.R_Erdos142_erdos_142_variants_lower_R1_H2_R1_H1_R1_H2_R3_H2_R3_H2_R1_H2_R1
