import OMAReductions.R_Erdos142_erdos_142_variants_lower_R50_H1_R3_H1_R1_H1_R1

/-!
Split tail 3 ≤ k at k = 15.
-/

namespace OMA.R_Erdos142_erdos_142_variants_lower_R50_H1_R3_H1_R1_H1_R1_H2_R1

def H1 : Prop :=
  ∀ k : ℕ, 3 ≤ k → k ≤ 15 → ∃ C : ℝ, 0 ≤ C ∧ ∀ j r : ℕ, ∀ f : ℕ → Fin r, (∀ c, ({x : ℕ | x < 2 ^ j ∧ f x = c} : Set ℕ).IsAPOfLengthFree k) → (j + 1 : ℝ) ^ 6 ≤ C * r

def H2 : Prop :=
  ∀ k : ℕ, 15 < k → ∃ C : ℝ, 0 ≤ C ∧ ∀ j r : ℕ, ∀ f : ℕ → Fin r, (∀ c, ({x : ℕ | x < 2 ^ j ∧ f x = c} : Set ℕ).IsAPOfLengthFree k) → (j + 1 : ℝ) ^ 6 ≤ C * r

theorem main : H1 → H2 → OMA.R_Erdos142_erdos_142_variants_lower_R50_H1_R3_H1_R1_H1_R1.H2 := by
  intro h1 h2 k hk
  by_cases hle : k ≤ 15
  · exact h1 k hk hle
  · exact h2 k (by omega)

end OMA.R_Erdos142_erdos_142_variants_lower_R50_H1_R3_H1_R1_H1_R1_H2_R1
