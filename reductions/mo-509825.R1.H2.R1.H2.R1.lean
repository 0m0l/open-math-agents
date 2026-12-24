import OMAReductions.R_mo_509825_R1_H2_R1
import Mathlib

/-!
Split tail 1150 < n at n = 1450.
-/

namespace OMA.R_mo_509825_R1_H2_R1_H2_R1

def H1 : Prop :=
  ∀ n : ℕ, 1150 < n → n ≤ 1450 → ∃ a b : ℕ, 0 < a ∧ a < n ∧ 0 < b ∧ b < n ∧ (a, b) ≠ (1, 1) ∧ (a * n + b).Prime ∧ (b * n + a).Prime

def H2 : Prop :=
  ∀ n : ℕ, 1450 < n → ∃ a b : ℕ, 0 < a ∧ a < n ∧ 0 < b ∧ b < n ∧ (a, b) ≠ (1, 1) ∧ (a * n + b).Prime ∧ (b * n + a).Prime

theorem main : H1 → H2 → OMA.R_mo_509825_R1_H2_R1.H2 := by
  intro h1 h2 n hn
  by_cases hle : n ≤ 1450
  · exact h1 n hn hle
  · exact h2 n (by omega)

end OMA.R_mo_509825_R1_H2_R1_H2_R1
