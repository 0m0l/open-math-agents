import OMAReductions.R_Erdos142_erdos_142_variants_lower_R1_H2_R1_H1_R1_H2_R3_H2_R1_H2_R2

/-!
Split tail 7 ≤ k at k = 15.
-/

namespace OMA.R_Erdos142_erdos_142_variants_lower_R1_H2_R1_H1_R1_H2_R3_H2_R1_H2_R2_H2_R1

open Erdos142 Filter Real

def H1 : Prop :=
  ∀ k : ℕ, 7 ≤ k → k ≤ 15 → ∃ A c : ℝ, 1 < A ∧ 0 < c ∧ ∀ᶠ N : ℕ in atTop, r k N ≤ ⌊(N : ℝ) * Real.exp (-c * Real.log (Real.log (N : ℝ)) ^ A)⌋₊

def H2 : Prop :=
  ∀ k : ℕ, 15 < k → ∃ A c : ℝ, 1 < A ∧ 0 < c ∧ ∀ᶠ N : ℕ in atTop, r k N ≤ ⌊(N : ℝ) * Real.exp (-c * Real.log (Real.log (N : ℝ)) ^ A)⌋₊

theorem main : H1 → H2 → OMA.R_Erdos142_erdos_142_variants_lower_R1_H2_R1_H1_R1_H2_R3_H2_R1_H2_R2.H2 := by
  intro h1 h2 k hk
  by_cases hle : k ≤ 15
  · exact h1 k hk hle
  · exact h2 k (by omega)

end OMA.R_Erdos142_erdos_142_variants_lower_R1_H2_R1_H1_R1_H2_R3_H2_R1_H2_R2_H2_R1
