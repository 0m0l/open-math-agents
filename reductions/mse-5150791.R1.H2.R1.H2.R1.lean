import OMAReductions.R_mse_5150791_R1_H2_R1
import Mathlib

/-!
Split tail 23150 < P at P = 23450.
-/

namespace OMA.R_mse_5150791_R1_H2_R1_H2_R1

def H1 : Prop :=
  ∀ P : ℕ, 23150 < P → P ≤ 23450 → P.Prime → ∃ a b c : ℕ, a.Prime ∧ b.Prime ∧ c.Prime ∧ P = a * b + c - 1

def H2 : Prop :=
  ∀ P : ℕ, 23450 < P → P.Prime → ∃ a b c : ℕ, a.Prime ∧ b.Prime ∧ c.Prime ∧ P = a * b + c - 1

theorem main : H1 → H2 → OMA.R_mse_5150791_R1_H2_R1.H2 := by
  intro h1 h2 P hP hp
  by_cases hle : P ≤ 23450
  · exact h1 P hP hle hp
  · exact h2 P (by omega) hp

end OMA.R_mse_5150791_R1_H2_R1_H2_R1
