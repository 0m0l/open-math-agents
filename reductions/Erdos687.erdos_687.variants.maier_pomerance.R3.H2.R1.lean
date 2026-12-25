import OMAReductions.R_Erdos687_erdos_687_variants_maier_pomerance_R3

/-!
Split tail 0 < k at k = 300.
-/

namespace OMA.R_Erdos687_erdos_687_variants_maier_pomerance_R3_H2_R1

open Filter Asymptotics

def H1 : Prop :=
  ∀ k : ℕ, 0 < k → k ≤ 300 → ∃ C N : ℕ, ∀ x : ℕ, N ≤ x →
    Erdos687.Y x ^ k ≤ C ^ k * x ^ k * Nat.log 2 x ^ (2 * k + 1)

def H2 : Prop :=
  ∀ k : ℕ, 300 < k → ∃ C N : ℕ, ∀ x : ℕ, N ≤ x →
    Erdos687.Y x ^ k ≤ C ^ k * x ^ k * Nat.log 2 x ^ (2 * k + 1)

theorem main : H1 → H2 → OMA.R_Erdos687_erdos_687_variants_maier_pomerance_R3.H2 := by
  intro h1 h2 k hlo
  by_cases hle : k ≤ 300
  · exact h1 k hlo hle
  · exact h2 k (by omega)

end OMA.R_Erdos687_erdos_687_variants_maier_pomerance_R3_H2_R1
