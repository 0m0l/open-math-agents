import OMAReductions.R_Erdos1109_erdos_1109_R2

/-!
Split tail 0 < k at k = 10.
-/

namespace OMA.R_Erdos1109_erdos_1109_R2_H2_R1

open Filter Asymptotics
open scoped Pointwise

def H1 : Prop :=
  ∀ k : ℕ, 0 < k → k ≤ 10 → ∃ C N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → Erdos1109.f N ^ k ≤ C ^ k * N

def H2 : Prop :=
  ∀ k : ℕ, 10 < k → ∃ C N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → Erdos1109.f N ^ k ≤ C ^ k * N

theorem main : H1 → H2 → OMA.R_Erdos1109_erdos_1109_R2.H2 := by
  intro h1 h2 k hk
  by_cases hle : k ≤ 10
  · exact h1 k hk hle
  · exact h2 k (by omega)

end OMA.R_Erdos1109_erdos_1109_R2_H2_R1
