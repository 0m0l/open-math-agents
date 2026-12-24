import OMAReductions.R_oeis_a087942_R2_H1_R1
import Mathlib

/-!
Split tail 156 < m at m = 456.
-/

namespace OMA.R_oeis_a087942_R2_H1_R1_H2_R1

def H1 : Prop :=
  ∀ m : ℕ, 156 < m → m ≤ 456 → Odd m → ∃ a b c : ℕ, a.Prime ∧ b.Prime ∧ c.Prime ∧ a + b + c = m

def H2 : Prop :=
  ∀ m : ℕ, 456 < m → Odd m → ∃ a b c : ℕ, a.Prime ∧ b.Prime ∧ c.Prime ∧ a + b + c = m

theorem main : H1 → H2 → OMA.R_oeis_a087942_R2_H1_R1.H2 := by
  intro h1 h2 m hm ho
  by_cases hle : m ≤ 456
  · exact h1 m hm hle ho
  · exact h2 m (by omega) ho

end OMA.R_oeis_a087942_R2_H1_R1_H2_R1
