import OMAReductions.R_Erdos142_erdos_142_variants_lower_R4_H1_R13_H3_R3_H2_R1

/-!
Split tail 3 ≤ k at k = 15.
-/

namespace OMA.R_Erdos142_erdos_142_variants_lower_R4_H1_R13_H3_R3_H2_R1_H2_R1

open Erdos142 Filter Real Finset

def H1 : Prop :=
  ∀ k : ℕ, 3 ≤ k → k ≤ 15 → ∃ ε C : ℝ, 0 < ε ∧ ∀ᶠ m : ℕ in atTop, (r k (2 ^ (2 ^ m)) : ℝ) / (2 : ℝ) ^ (2 ^ m) ≤ C * (2 : ℝ) ^ (-((1 + 2 * ε) * (m : ℝ)))

def H2 : Prop :=
  ∀ k : ℕ, 15 < k → ∃ ε C : ℝ, 0 < ε ∧ ∀ᶠ m : ℕ in atTop, (r k (2 ^ (2 ^ m)) : ℝ) / (2 : ℝ) ^ (2 ^ m) ≤ C * (2 : ℝ) ^ (-((1 + 2 * ε) * (m : ℝ)))

theorem main : H1 → H2 → OMA.R_Erdos142_erdos_142_variants_lower_R4_H1_R13_H3_R3_H2_R1.H2 := by
  intro h1 h2 k hk
  by_cases hle : k ≤ 15
  · exact h1 k hk hle
  · exact h2 k (by omega)

end OMA.R_Erdos142_erdos_142_variants_lower_R4_H1_R13_H3_R3_H2_R1_H2_R1
