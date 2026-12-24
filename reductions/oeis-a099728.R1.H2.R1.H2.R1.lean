import OMAReductions.R_oeis_a099728_R1_H2_R1

/-!
Split tail 300 < n at n = 600.
-/

namespace OMA.R_oeis_a099728_R1_H2_R1_H2_R1

open OMA.S_oeis_a099728

def H1 : Prop :=
  ∀ n : ℕ, 300 < n → n ≤ 600 → n ≠ 301 → ∃ b : ℕ, isGoodB n b

def H2 : Prop :=
  ∀ n : ℕ, 600 < n → n ≠ 301 → ∃ b : ℕ, isGoodB n b

theorem main : H1 → H2 → OMA.R_oeis_a099728_R1_H2_R1.H2 := by
  intro h1 h2 n hn hne
  by_cases hle : n ≤ 600
  · exact h1 n hn hle hne
  · exact h2 n (by omega) hne

end OMA.R_oeis_a099728_R1_H2_R1_H2_R1
