import OMAReductions.R_oeis_a392479_R1_H2_R1
import Mathlib

/-!
Split tail 650 < r at r = 950.
-/

namespace OMA.R_oeis_a392479_R1_H2_R1_H2_R1

def H1 : Prop :=
  ∀ r : ℕ, 650 < r → r ≤ 950 → r.Prime → ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ (r : ℤ) = (p : ℤ) ^ 3 - 2 * q

def H2 : Prop :=
  ∀ r : ℕ, 950 < r → r.Prime → ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ (r : ℤ) = (p : ℤ) ^ 3 - 2 * q

theorem main : H1 → H2 → OMA.R_oeis_a392479_R1_H2_R1.H2 := by
  intro h1 h2 r hr hp
  by_cases hle : r ≤ 950
  · exact h1 r hr hle hp
  · exact h2 r (by omega) hp

end OMA.R_oeis_a392479_R1_H2_R1_H2_R1
