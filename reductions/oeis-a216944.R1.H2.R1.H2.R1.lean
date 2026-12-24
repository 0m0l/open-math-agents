import OMAReductions.R_oeis_a216944_R1_H2_R1
import Mathlib

/-!
Split tail 25150 < r at r = 25450.
-/

namespace OMA.R_oeis_a216944_R1_H2_R1_H2_R1

def H1 : Prop :=
  ∀ r : ℕ, 25150 < r → r ≤ 25450 → r.Prime → ∃ p q : ℕ, p.Prime ∧ p ≠ 2 ∧ q.Prime ∧ q ≠ 2 ∧ 3 * p + q - 3 = r

def H2 : Prop :=
  ∀ r : ℕ, 25450 < r → r.Prime → ∃ p q : ℕ, p.Prime ∧ p ≠ 2 ∧ q.Prime ∧ q ≠ 2 ∧ 3 * p + q - 3 = r

theorem main : H1 → H2 → OMA.R_oeis_a216944_R1_H2_R1.H2 := by
  intro h1 h2 r hr hp
  by_cases hle : r ≤ 25450
  · exact h1 r hr hle hp
  · exact h2 r (by omega) hp

end OMA.R_oeis_a216944_R1_H2_R1_H2_R1
