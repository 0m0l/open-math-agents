import OMAReductions.R_mse_5097283_R2

/-!
Split tail 10000 < n at n = 11000.
-/

namespace OMA.R_mse_5097283_R2_H2_R1

def H1 : Prop :=
  ∀ n : ℕ, 10000 < n → n ≤ 11000 → 3 ^ n ≤ (2 ^ n - (3 ^ (n + 1) % 2 ^ n)) * 2 ^ n

def H2 : Prop :=
  ∀ n : ℕ, 11000 < n → 3 ^ n ≤ (2 ^ n - (3 ^ (n + 1) % 2 ^ n)) * 2 ^ n

theorem main : H1 → H2 → OMA.R_mse_5097283_R2.H2 := by
  intro h1 h2 n hlo
  by_cases hle : n ≤ 11000
  · exact h1 n hlo hle
  · exact h2 n (by omega)

end OMA.R_mse_5097283_R2_H2_R1
