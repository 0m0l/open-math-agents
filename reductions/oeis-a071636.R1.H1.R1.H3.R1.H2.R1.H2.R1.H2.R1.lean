import OMAReductions.R_oeis_a071636_R1_H1_R1_H3_R1_H2_R1_H2_R1
import Mathlib

/-!
Split tail 750 < n at n = 1050.
-/

namespace OMA.R_oeis_a071636_R1_H1_R1_H3_R1_H2_R1_H2_R1_H2_R1

def H1 : Prop :=
  ∀ n : ℕ, 750 < n → n ≤ 1050 → n % 24 = 18 → ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p % 24 = 5 ∧ q % 24 = 13 ∧ p + q = n

def H2 : Prop :=
  ∀ n : ℕ, 1050 < n → n % 24 = 18 → ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p % 24 = 5 ∧ q % 24 = 13 ∧ p + q = n

theorem main : H1 → H2 → OMA.R_oeis_a071636_R1_H1_R1_H3_R1_H2_R1_H2_R1.H2 := by
  intro h1 h2 n hn hm
  by_cases hle : n ≤ 1050
  · exact h1 n hn hle hm
  · exact h2 n (by omega) hm

end OMA.R_oeis_a071636_R1_H1_R1_H3_R1_H2_R1_H2_R1_H2_R1
