import OMAReductions.R_oeis_a185091_R2_H2_R1_H2_R1_H4_R1
import Mathlib

/-!
Split tail 40150 < N at N = 40450.
-/

namespace OMA.R_oeis_a185091_R2_H2_R1_H2_R1_H4_R1_H2_R1

def H1 : Prop :=
  ∀ N : ℕ, 40150 < N → N ≤ 40450 → Odd N → 3 ∣ N → ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ N = p + 2 * q

def H2 : Prop :=
  ∀ N : ℕ, 40450 < N → Odd N → 3 ∣ N → ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ N = p + 2 * q

theorem main : H1 → H2 → OMA.R_oeis_a185091_R2_H2_R1_H2_R1_H4_R1.H2 := by
  intro h1 h2 N hN ho h3
  by_cases hle : N ≤ 40450
  · exact h1 N hN hle ho h3
  · exact h2 N (by omega) ho h3

end OMA.R_oeis_a185091_R2_H2_R1_H2_R1_H4_R1_H2_R1
