import OMAReductions.R_oeis_a220091_R1_H2_R1
import Mathlib

/-!
Split tail 8570 < n at n = 8870.
-/

namespace OMA.R_oeis_a220091_R1_H2_R1_H2_R1

def H1 : Prop :=
  ∀ n : ℕ, 8570 < n → n ≤ 8870 → ((Even n ∧ 8070 ≤ n) ∨ (Odd n ∧ 18680 ≤ n)) → ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ q < p ∧ (6 * q - 1).Prime ∧ (6 * q + 1).Prime ∧ n = p + q + (n % 2) * q

def H2 : Prop :=
  ∀ n : ℕ, 8870 < n → ((Even n ∧ 8070 ≤ n) ∨ (Odd n ∧ 18680 ≤ n)) → ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ q < p ∧ (6 * q - 1).Prime ∧ (6 * q + 1).Prime ∧ n = p + q + (n % 2) * q

theorem main : H1 → H2 → OMA.R_oeis_a220091_R1_H2_R1.H2 := by
  intro h1 h2 n hn hc
  by_cases hle : n ≤ 8870
  · exact h1 n hn hle hc
  · exact h2 n (by omega) hc

end OMA.R_oeis_a220091_R1_H2_R1_H2_R1
