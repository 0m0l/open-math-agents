import OMAReductions.R_Erdos142_erdos_142_variants_lower_R32_H2_R1_H2_R1

/-!
Split tail 3 ≤ k at k = 15.
-/

namespace OMA.R_Erdos142_erdos_142_variants_lower_R32_H2_R1_H2_R1_H2_R1

open Erdos142 Filter Real

def H1 : Prop :=
  ∀ k : ℕ, 3 ≤ k → k ≤ 15 → ¬ 5 ∣ k → ∃ L : ℕ, ∀ᶠ j : ℕ in atTop, ∀ N : ℕ, L ≤ N → 2 ^ (3 * j) * r k N ≤ N → ∃ M : ℕ, N ≤ M ∧ M ≤ N ^ 2 ∧ 2 ^ (3 * (j + 1)) * r k M ≤ M

def H2 : Prop :=
  ∀ k : ℕ, 15 < k → ¬ 5 ∣ k → ∃ L : ℕ, ∀ᶠ j : ℕ in atTop, ∀ N : ℕ, L ≤ N → 2 ^ (3 * j) * r k N ≤ N → ∃ M : ℕ, N ≤ M ∧ M ≤ N ^ 2 ∧ 2 ^ (3 * (j + 1)) * r k M ≤ M

theorem main : H1 → H2 → OMA.R_Erdos142_erdos_142_variants_lower_R32_H2_R1_H2_R1.H2 := by
  intro h1 h2 k hk h5
  by_cases hle : k ≤ 15
  · exact h1 k hk hle h5
  · exact h2 k (by omega) h5

end OMA.R_Erdos142_erdos_142_variants_lower_R32_H2_R1_H2_R1_H2_R1
