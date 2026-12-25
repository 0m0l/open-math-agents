import OMAReductions.R_oeis_a387959_R1_H2_R1_H1_R1
import Mathlib

/-!
Split tail 152 < r at r = 452.
-/

namespace OMA.R_oeis_a387959_R1_H2_R1_H1_R1_H2_R1

def H1 : Prop :=
  ∀ r : ℕ, 152 < r → r ≤ 452 → r.Prime → ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < q ∧ q < 2 * r ∧ p + q = 2 * r + 2

def H2 : Prop :=
  ∀ r : ℕ, 452 < r → r.Prime → ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < q ∧ q < 2 * r ∧ p + q = 2 * r + 2

theorem main : H1 → H2 → OMA.R_oeis_a387959_R1_H2_R1_H1_R1.H2 := by
  intro h1 h2 r hr hp
  by_cases hle : r ≤ 452
  · exact h1 r hr hle hp
  · exact h2 r (by omega) hp

end OMA.R_oeis_a387959_R1_H2_R1_H1_R1_H2_R1
