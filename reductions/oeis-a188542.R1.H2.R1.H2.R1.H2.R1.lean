import OMAReductions.R_oeis_a188542_R1_H2_R1_H2_R1
import Mathlib

/-!
Split tail 650 < n at n = 950.
-/

namespace OMA.R_oeis_a188542_R1_H2_R1_H2_R1_H2_R1

def H1 : Prop :=
  ∀ n : ℕ, 650 < n → n ≤ 950 → 1 ≤ n → ∃ p : ℕ, p.Prime ∧ n ^ 3 - n ≤ p ∧ p ≤ n ^ 3 + n

def H2 : Prop :=
  ∀ n : ℕ, 950 < n → 1 ≤ n → ∃ p : ℕ, p.Prime ∧ n ^ 3 - n ≤ p ∧ p ≤ n ^ 3 + n

theorem main : H1 → H2 → OMA.R_oeis_a188542_R1_H2_R1_H2_R1.H2 := by
  intro h1 h2 n hn h1n
  by_cases hle : n ≤ 950
  · exact h1 n hn hle h1n
  · exact h2 n (by omega) h1n

end OMA.R_oeis_a188542_R1_H2_R1_H2_R1_H2_R1
