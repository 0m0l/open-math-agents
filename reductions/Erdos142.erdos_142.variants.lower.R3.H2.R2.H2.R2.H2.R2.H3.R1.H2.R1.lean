import OMAReductions.R_Erdos142_erdos_142_variants_lower_R3_H2_R2_H2_R2_H2_R2_H3_R1

/-!
Split tail 6 ≤ k at k = 15.
-/

namespace OMA.R_Erdos142_erdos_142_variants_lower_R3_H2_R2_H2_R2_H2_R2_H3_R1_H2_R1

open Real Filter
open scoped BigOperators

def H1 : Prop :=
  ∀ k : ℕ, 6 ≤ k → k ≤ 15 → ∀ p : ℕ, 3 ≤ p → p.Prime → ∀ E : Finset (ZMod p), (¬ ∃ a d : ZMod p, d ≠ 0 ∧ ∀ i : ℕ, i < k → a + (i : ZMod p) * d ∈ E) → (E.card : ℝ) ≤ (p : ℝ) * exp (-(1 / 2 : ℝ) * log (log (p : ℝ)) ^ ((1 : ℝ) + 1))

def H2 : Prop :=
  ∀ k : ℕ, 15 < k → ∀ p : ℕ, 3 ≤ p → p.Prime → ∀ E : Finset (ZMod p), (¬ ∃ a d : ZMod p, d ≠ 0 ∧ ∀ i : ℕ, i < k → a + (i : ZMod p) * d ∈ E) → (E.card : ℝ) ≤ (p : ℝ) * exp (-(1 / 2 : ℝ) * log (log (p : ℝ)) ^ ((1 : ℝ) + 1))

theorem main : H1 → H2 → OMA.R_Erdos142_erdos_142_variants_lower_R3_H2_R2_H2_R2_H2_R2_H3_R1.H2 := by
  intro h1 h2 k hk
  by_cases hle : k ≤ 15
  · exact h1 k hk hle
  · exact h2 k (by omega)

end OMA.R_Erdos142_erdos_142_variants_lower_R3_H2_R2_H2_R2_H2_R2_H3_R1_H2_R1
