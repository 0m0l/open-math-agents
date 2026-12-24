import OMAReductions.R_oeis_a249949_R1_H1_R1

/-!
Split tail 1 ≤ k at k = 300.
-/

namespace OMA.R_oeis_a249949_R1_H1_R1_H2_R1

def H1 : Prop :=
  ∀ k : ℕ, 1 ≤ k → k ≤ 300 → k ≠ 1 → ∃ n : ℕ, 1 ≤ n ∧ OMA.S_oeis_a249949.a n = k

def H2 : Prop :=
  ∀ k : ℕ, 300 < k → k ≠ 1 → ∃ n : ℕ, 1 ≤ n ∧ OMA.S_oeis_a249949.a n = k

theorem main : H1 → H2 → OMA.R_oeis_a249949_R1_H1_R1.H2 := by
  intro h1 h2 k hk hne
  by_cases hle : k ≤ 300
  · exact h1 k hk hle hne
  · exact h2 k (by omega) hne

end OMA.R_oeis_a249949_R1_H1_R1_H2_R1
