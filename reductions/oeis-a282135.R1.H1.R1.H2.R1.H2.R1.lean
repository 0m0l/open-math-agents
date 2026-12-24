import OMAReductions.R_oeis_a282135_R1_H1_R1_H2_R1
import Mathlib

/-!
Split tail 456 < m at m = 756.
-/

namespace OMA.R_oeis_a282135_R1_H1_R1_H2_R1_H2_R1

def H1 : Prop :=
  ∀ m : ℕ, 456 < m → m ≤ 756 → Odd m → ∃ a b c : ℕ, a.Prime ∧ b.Prime ∧ c.Prime ∧ a + b + c = m

def H2 : Prop :=
  ∀ m : ℕ, 756 < m → Odd m → ∃ a b c : ℕ, a.Prime ∧ b.Prime ∧ c.Prime ∧ a + b + c = m

theorem main : H1 → H2 → OMA.R_oeis_a282135_R1_H1_R1_H2_R1.H2 := by
  intro h1 h2 m hm ho
  by_cases hle : m ≤ 756
  · exact h1 m hm hle ho
  · exact h2 m (by omega) ho

end OMA.R_oeis_a282135_R1_H1_R1_H2_R1_H2_R1
