import OMAReductions.R_oeis_a219252_R1_H1_R1_H2_R1
import Mathlib

/-!
Split tail 550 < m at m = 850.
-/

namespace OMA.R_oeis_a219252_R1_H1_R1_H2_R1_H2_R1

def H1 : Prop :=
  ∀ m : ℕ, 550 < m → m ≤ 850 → Odd m → ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ m = p + 4 * q

def H2 : Prop :=
  ∀ m : ℕ, 850 < m → Odd m → ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ m = p + 4 * q

theorem main : H1 → H2 → OMA.R_oeis_a219252_R1_H1_R1_H2_R1.H2 := by
  intro h1 h2 m hm ho
  by_cases hle : m ≤ 850
  · exact h1 m hm hle ho
  · exact h2 m (by omega) ho

end OMA.R_oeis_a219252_R1_H1_R1_H2_R1_H2_R1
