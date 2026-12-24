import OMAReductions.R_mse_5135958_R1

/-!
Split tail 2 ≤ k at k = 300.
-/

namespace OMA.R_mse_5135958_R1_H2_R1

open OMA.S_mse_5135958

def H1 : Prop :=
  ∀ k : ℕ, 2 ≤ k → k ≤ 300 → (k % 5 = 2 ∨ k % 5 = 3) → (6 * k - 1).Prime → (6 * k + 1).Prime → ∃ n : ℕ, InT n ∧ 6 * k ^ 2 - 2 * k < n ∧ n < 6 * k ^ 2 + 2 * k

def H2 : Prop :=
  ∀ k : ℕ, 300 < k → (k % 5 = 2 ∨ k % 5 = 3) → (6 * k - 1).Prime → (6 * k + 1).Prime → ∃ n : ℕ, InT n ∧ 6 * k ^ 2 - 2 * k < n ∧ n < 6 * k ^ 2 + 2 * k

theorem main : H1 → H2 → OMA.R_mse_5135958_R1.H2 := by
  intro h1 h2 k hk hm h1p h2p
  by_cases hle : k ≤ 300
  · exact h1 k hk hle hm h1p h2p
  · exact h2 k (by omega) hm h1p h2p

end OMA.R_mse_5135958_R1_H2_R1
