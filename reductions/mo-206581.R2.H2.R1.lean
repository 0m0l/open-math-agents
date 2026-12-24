import OMAReductions.R_mo_206581_R2

/-!
Split tail 11 ≤ k at k = 100.
-/

namespace OMA.R_mo_206581_R2_H2_R1

open OMA.S_mo_206581 (p s)

def H1 : Prop :=
  ∀ k : ℕ, 11 ≤ k → k ≤ 100 → ∃ n : ℕ, s n = 2 * k

def H2 : Prop :=
  ∀ k : ℕ, 100 < k → ∃ n : ℕ, s n = 2 * k

theorem main : H1 → H2 → OMA.R_mo_206581_R2.H2 := by
  intro h1 h2 k hk
  by_cases hle : k ≤ 100
  · exact h1 k hk hle
  · exact h2 k (by omega)

end OMA.R_mo_206581_R2_H2_R1
