import OMAReductions.R_Erdos142_erdos_142_variants_lower_R1_H2_R3_H1_R1_H1_R1_H1_R2_H2_R3

/-!
Split tail 5 ≤ k at k = 15.
-/

namespace OMA.R_Erdos142_erdos_142_variants_lower_R1_H2_R3_H1_R1_H1_R1_H1_R2_H2_R3_H2_R1

open Filter

def H1 : Prop :=
  ∀ k : ℕ, 5 ≤ k → k ≤ 15 → ∃ C c ε : ℝ, 0 < C ∧ 0 < c ∧ 0 < ε ∧ ∀ᶠ M : ℕ in atTop, (Erdos142.r k M : ℝ) ≤ C * (M : ℝ) * Real.exp (-c * Real.log (M : ℝ) ^ ε)

def H2 : Prop :=
  ∀ k : ℕ, 15 < k → ∃ C c ε : ℝ, 0 < C ∧ 0 < c ∧ 0 < ε ∧ ∀ᶠ M : ℕ in atTop, (Erdos142.r k M : ℝ) ≤ C * (M : ℝ) * Real.exp (-c * Real.log (M : ℝ) ^ ε)

theorem main : H1 → H2 → OMA.R_Erdos142_erdos_142_variants_lower_R1_H2_R3_H1_R1_H1_R1_H1_R2_H2_R3.H2 := by
  intro h1 h2 k hk
  by_cases hle : k ≤ 15
  · exact h1 k hk hle
  · exact h2 k (by omega)

end OMA.R_Erdos142_erdos_142_variants_lower_R1_H2_R3_H1_R1_H1_R1_H1_R2_H2_R3_H2_R1
