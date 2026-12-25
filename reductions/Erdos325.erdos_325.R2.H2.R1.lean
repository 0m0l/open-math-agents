import OMAReductions.R_Erdos325_erdos_325_R2

/-!
Split tail 3 ≤ k at k = 303.
-/

namespace OMA.R_Erdos325_erdos_325_R2_H2_R1

open Asymptotics Filter

def H1 : Prop :=
  ∀ k : ℕ, 3 ≤ k → k ≤ 303 → ∃ C N : ℕ, ∀ x : ℕ, N ≤ x →
    x ^ 3 ≤ C ^ k * Erdos325.cardIsSumThreePowerBelow k x ^ k

def H2 : Prop :=
  ∀ k : ℕ, 303 < k → ∃ C N : ℕ, ∀ x : ℕ, N ≤ x →
    x ^ 3 ≤ C ^ k * Erdos325.cardIsSumThreePowerBelow k x ^ k

theorem main : H1 → H2 → OMA.R_Erdos325_erdos_325_R2.H2 := by
  intro h1 h2 k hlo
  by_cases hle : k ≤ 303
  · exact h1 k hlo hle
  · exact h2 k (by omega)

end OMA.R_Erdos325_erdos_325_R2_H2_R1
