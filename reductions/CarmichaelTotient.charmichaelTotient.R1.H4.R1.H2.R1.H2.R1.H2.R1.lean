import OMAReductions.R_CarmichaelTotient_charmichaelTotient_R1_H4_R1_H2_R1_H2_R1

/-!
Split tail 1 ≤ k at k = 300.
-/

namespace OMA.R_CarmichaelTotient_charmichaelTotient_R1_H4_R1_H2_R1_H2_R1_H2_R1

open CarmichaelTotient Nat

def H1 : Prop :=
  ∀ k : ℕ, 1 ≤ k → k ≤ 300 → k ≠ 1 → ∃ m : ℕ, m ≠ 56973301988652 * k ∧ m.totient = (56973301988652 * k).totient

def H2 : Prop :=
  ∀ k : ℕ, 300 < k → k ≠ 1 → ∃ m : ℕ, m ≠ 56973301988652 * k ∧ m.totient = (56973301988652 * k).totient

theorem main : H1 → H2 → OMA.R_CarmichaelTotient_charmichaelTotient_R1_H4_R1_H2_R1_H2_R1.H2 := by
  intro h1 h2 k hk hne
  by_cases hle : k ≤ 300
  · exact h1 k hk hle hne
  · exact h2 k (by omega) hne

end OMA.R_CarmichaelTotient_charmichaelTotient_R1_H4_R1_H2_R1_H2_R1_H2_R1
