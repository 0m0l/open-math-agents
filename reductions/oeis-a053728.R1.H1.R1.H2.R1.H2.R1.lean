import OMAReductions.R_oeis_a053728_R1_H1_R1_H2_R1
import Mathlib

/-!
Split tail 457 < m at m = 757.
-/

namespace OMA.R_oeis_a053728_R1_H1_R1_H2_R1_H2_R1

def H1 : Prop :=
  ∀ m : ℕ, 457 < m → m ≤ 757 → Even m → ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q + r = m

def H2 : Prop :=
  ∀ m : ℕ, 757 < m → Even m → ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q + r = m

theorem main : H1 → H2 → OMA.R_oeis_a053728_R1_H1_R1_H2_R1.H2 := by
  intro h1 h2 m hm he
  by_cases hle : m ≤ 757
  · exact h1 m hm hle he
  · exact h2 m (by omega) he

end OMA.R_oeis_a053728_R1_H1_R1_H2_R1_H2_R1
