import OMAReductions.R_oeis_a070247_R1_H2_R1_H1_R1

/-!
Split tail 90 ≤ k at k = 200.
-/

namespace OMA.R_oeis_a070247_R1_H2_R1_H1_R1_H2_R1

def H1 : Prop :=
  ∀ k : ℕ, 90 ≤ k → k ≤ 200 → Even k → ¬ (10 ^ (2 ^ k) + 1).Prime

def H2 : Prop :=
  ∀ k : ℕ, 200 < k → Even k → ¬ (10 ^ (2 ^ k) + 1).Prime

theorem main : H1 → H2 → OMA.R_oeis_a070247_R1_H2_R1_H1_R1.H2 := by
  intro h1 h2 k hk hev
  by_cases hle : k ≤ 200
  · exact h1 k hk hle hev
  · exact h2 k (by omega) hev

end OMA.R_oeis_a070247_R1_H2_R1_H1_R1_H2_R1
