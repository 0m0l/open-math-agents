import OMAReductions.R_oeis_a361930_R1_H2_R1
import Mathlib

/-!
Split tail 150 < P at P = 450.
-/

namespace OMA.R_oeis_a361930_R1_H2_R1_H2_R1

def H1 : Prop :=
  ∀ P : ℕ, 150 < P → P ≤ 450 → P.Prime → 5 ≤ P → ∃ p q r : ℕ, p.Prime ∧ q.Prime ∧ r.Prime ∧ p + q ^ 2 + r ^ 3 = P ^ 4

def H2 : Prop :=
  ∀ P : ℕ, 450 < P → P.Prime → 5 ≤ P → ∃ p q r : ℕ, p.Prime ∧ q.Prime ∧ r.Prime ∧ p + q ^ 2 + r ^ 3 = P ^ 4

theorem main : H1 → H2 → OMA.R_oeis_a361930_R1_H2_R1.H2 := by
  intro h1 h2 P hP hp h5
  by_cases hle : P ≤ 450
  · exact h1 P hP hle hp h5
  · exact h2 P (by omega) hp h5

end OMA.R_oeis_a361930_R1_H2_R1_H2_R1
