import OMAReductions.R_oeis_a124868_R1_H2_R1_H1_R1
import Mathlib

/-!
Split tail 10150 < m at m = 10450.
-/

namespace OMA.R_oeis_a124868_R1_H2_R1_H1_R1_H2_R1

def H1 : Prop :=
  ∀ m : ℕ, 10150 < m → m ≤ 10450 → Even m → ∃ a b : ℕ, a.Prime ∧ b.Prime ∧ a ≤ b ∧ a + b = m

def H2 : Prop :=
  ∀ m : ℕ, 10450 < m → Even m → ∃ a b : ℕ, a.Prime ∧ b.Prime ∧ a ≤ b ∧ a + b = m

theorem main : H1 → H2 → OMA.R_oeis_a124868_R1_H2_R1_H1_R1.H2 := by
  intro h1 h2 m hm he
  by_cases hle : m ≤ 10450
  · exact h1 m hm hle he
  · exact h2 m (by omega) he

end OMA.R_oeis_a124868_R1_H2_R1_H1_R1_H2_R1
