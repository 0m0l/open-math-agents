import OMAReductions.R_oeis_a099154_R1_H1_R1

/-!
Split tail 122 < k at k = 400.
-/

namespace OMA.R_oeis_a099154_R1_H1_R1_H2_R1

open OMA.S_oeis_a099154

def H1 : Prop :=
  ∀ k : ℕ, 122 < k → k ≤ 400 → k ≠ 123 → 1 ≤ twinPrimesInSquareInterval k

def H2 : Prop :=
  ∀ k : ℕ, 400 < k → k ≠ 123 → 1 ≤ twinPrimesInSquareInterval k

theorem main : H1 → H2 → OMA.R_oeis_a099154_R1_H1_R1.H2 := by
  intro h1 h2 k hk hne
  by_cases hle : k ≤ 400
  · exact h1 k hk hle hne
  · exact h2 k (by omega) hne

end OMA.R_oeis_a099154_R1_H1_R1_H2_R1
