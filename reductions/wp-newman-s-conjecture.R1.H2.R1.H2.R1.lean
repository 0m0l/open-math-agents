import OMAReductions.R_wp_newman_s_conjecture_R1_H2_R1

/-!
Split tail 1 < M at M = 301.
-/

namespace OMA.R_wp_newman_s_conjecture_R1_H2_R1_H2_R1

def H1 : Prop :=
  ∀ M : ℕ, 1 < M → M ≤ 301 → Odd M → ¬ IsPrimePow M →
    ∀ r : ℕ, r < M → ∃ n : ℕ, Fintype.card (Nat.Partition n) % M = r

def H2 : Prop :=
  ∀ M : ℕ, 301 < M → Odd M → ¬ IsPrimePow M →
    ∀ r : ℕ, r < M → ∃ n : ℕ, Fintype.card (Nat.Partition n) % M = r

theorem main : H1 → H2 → OMA.R_wp_newman_s_conjecture_R1_H2_R1.H2 := by
  intro h1 h2 M hlo
  by_cases hle : M ≤ 301
  · exact h1 M hlo hle
  · exact h2 M (by omega)

end OMA.R_wp_newman_s_conjecture_R1_H2_R1_H2_R1
