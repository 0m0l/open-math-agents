import OMAReductions.R_Erdos142_erdos_142_variants_lower_R4_H1_R6_H2_R3_H2_R1_H2_R1

/-!
Split tail 4 ≤ k at k = 15.
-/

namespace OMA.R_Erdos142_erdos_142_variants_lower_R4_H1_R6_H2_R3_H2_R1_H2_R1_H2_R1

open Erdos142 Filter

def H1 : Prop :=
  ∀ k : ℕ, 4 ≤ k → k ≤ 15 → ∃ δ C : ℝ, 0 < δ ∧ ∀ᶠ p : ℕ in atTop, p.Prime → (r k p : ℝ) ≤ C * (p : ℝ) / Real.log (p : ℝ) ^ (1 + 2 * δ)

def H2 : Prop :=
  ∀ k : ℕ, 15 < k → ∃ δ C : ℝ, 0 < δ ∧ ∀ᶠ p : ℕ in atTop, p.Prime → (r k p : ℝ) ≤ C * (p : ℝ) / Real.log (p : ℝ) ^ (1 + 2 * δ)

theorem main : H1 → H2 → OMA.R_Erdos142_erdos_142_variants_lower_R4_H1_R6_H2_R3_H2_R1_H2_R1.H2 := by
  intro h1 h2 k hk
  by_cases hle : k ≤ 15
  · exact h1 k hk hle
  · exact h2 k (by omega)

end OMA.R_Erdos142_erdos_142_variants_lower_R4_H1_R6_H2_R3_H2_R1_H2_R1_H2_R1
