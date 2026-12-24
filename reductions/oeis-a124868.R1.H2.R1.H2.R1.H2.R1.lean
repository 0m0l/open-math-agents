import OMAReductions.R_oeis_a124868_R1_H2_R1_H2_R1
import Mathlib

/-!
Split tail 10147 < r at r = 10447.
-/

namespace OMA.R_oeis_a124868_R1_H2_R1_H2_R1_H2_R1

def H1 : Prop :=
  ∀ r : ℕ, 10147 < r → r ≤ 10447 → r.Prime → ∃ a b : ℕ, a.Prime ∧ b.Prime ∧ a ≤ b ∧ a ≠ 3 ∧ a + b = 3 + r

def H2 : Prop :=
  ∀ r : ℕ, 10447 < r → r.Prime → ∃ a b : ℕ, a.Prime ∧ b.Prime ∧ a ≤ b ∧ a ≠ 3 ∧ a + b = 3 + r

theorem main : H1 → H2 → OMA.R_oeis_a124868_R1_H2_R1_H2_R1.H2 := by
  intro h1 h2 r hr hp
  by_cases hle : r ≤ 10447
  · exact h1 r hr hle hp
  · exact h2 r (by omega) hp

end OMA.R_oeis_a124868_R1_H2_R1_H2_R1_H2_R1
