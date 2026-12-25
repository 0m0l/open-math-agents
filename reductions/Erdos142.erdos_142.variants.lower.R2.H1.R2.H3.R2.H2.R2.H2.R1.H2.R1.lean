import OMAReductions.R_Erdos142_erdos_142_variants_lower_R2_H1_R2_H3_R2_H2_R2_H2_R1

/-!
Split tail 5 ≤ k at k = 305.
-/

namespace OMA.R_Erdos142_erdos_142_variants_lower_R2_H1_R2_H3_R2_H2_R2_H2_R1_H2_R1

open Erdos142 Filter Real

def H1 : Prop :=
  ∀ k : ℕ, 5 ≤ k → k ≤ 305 → ∃ C : ℝ, ∀ᶠ p : ℕ in atTop, p.Prime →
    (r k p : ℝ) ≤ C * (p : ℝ) / Real.log (p : ℝ) ^ 6

def H2 : Prop :=
  ∀ k : ℕ, 305 < k → ∃ C : ℝ, ∀ᶠ p : ℕ in atTop, p.Prime →
    (r k p : ℝ) ≤ C * (p : ℝ) / Real.log (p : ℝ) ^ 6

theorem main : H1 → H2 → OMA.R_Erdos142_erdos_142_variants_lower_R2_H1_R2_H3_R2_H2_R2_H2_R1.H2 := by
  intro h1 h2 k hlo
  by_cases hle : k ≤ 305
  · exact h1 k hlo hle
  · exact h2 k (by omega)

end OMA.R_Erdos142_erdos_142_variants_lower_R2_H1_R2_H3_R2_H2_R2_H2_R1_H2_R1
