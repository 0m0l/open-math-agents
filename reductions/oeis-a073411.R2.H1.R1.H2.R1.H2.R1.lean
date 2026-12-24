import OMAReductions.R_oeis_a073411_R2_H1_R1_H2_R1
import Mathlib

/-!
Split tail 455 < r at r = 755.
-/

namespace OMA.R_oeis_a073411_R2_H1_R1_H2_R1_H2_R1

def H1 : Prop :=
  ∀ r : ℕ, 455 < r → r ≤ 755 → r.Prime → r % 3 = 1 → ¬ (2 * r - 1).Prime → ¬ (2 * r - 3).Prime → ∃ a b : ℕ, a.Prime ∧ b.Prime ∧ Odd a ∧ Odd b ∧ a ≠ b ∧ a + b = 2 * r

def H2 : Prop :=
  ∀ r : ℕ, 755 < r → r.Prime → r % 3 = 1 → ¬ (2 * r - 1).Prime → ¬ (2 * r - 3).Prime → ∃ a b : ℕ, a.Prime ∧ b.Prime ∧ Odd a ∧ Odd b ∧ a ≠ b ∧ a + b = 2 * r

theorem main : H1 → H2 → OMA.R_oeis_a073411_R2_H1_R1_H2_R1.H2 := by
  intro h1 h2 r hr hp hm hnp1 hnp2
  by_cases hle : r ≤ 755
  · exact h1 r hr hle hp hm hnp1 hnp2
  · exact h2 r (by omega) hp hm hnp1 hnp2

end OMA.R_oeis_a073411_R2_H1_R1_H2_R1_H2_R1
