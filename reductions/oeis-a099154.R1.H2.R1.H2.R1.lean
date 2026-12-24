import OMAReductions.R_oeis_a099154_R1_H2_R1

/-!
Split tail 213 < k at k = 500.
-/

namespace OMA.R_oeis_a099154_R1_H2_R1_H2_R1

open OMA.S_oeis_a099154

def H1 : Prop :=
  ∀ k : ℕ, 213 < k → k ≤ 500 → k ≠ 214 → 2 ≤ twinPrimesInSquareInterval k

def H2 : Prop :=
  ∀ k : ℕ, 500 < k → k ≠ 214 → 2 ≤ twinPrimesInSquareInterval k

theorem main : H1 → H2 → OMA.R_oeis_a099154_R1_H2_R1.H2 := by
  intro h1 h2 k hk hne
  by_cases hle : k ≤ 500
  · exact h1 k hk hle hne
  · exact h2 k (by omega) hne

end OMA.R_oeis_a099154_R1_H2_R1_H2_R1
