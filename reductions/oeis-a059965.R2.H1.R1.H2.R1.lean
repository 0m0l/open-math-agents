import OMAReductions.R_oeis_a059965_R2_H1_R1
import Mathlib

/-!
Split tail 155 < n at n = 455.
-/

namespace OMA.R_oeis_a059965_R2_H1_R1_H2_R1

def H1 : Prop :=
  ∀ n : ℕ, 155 < n → n ≤ 455 → n % 2 = 1 → ∃ p q r : ℕ, p.Prime ∧ q.Prime ∧ r.Prime ∧ p + q + r = n

def H2 : Prop :=
  ∀ n : ℕ, 455 < n → n % 2 = 1 → ∃ p q r : ℕ, p.Prime ∧ q.Prime ∧ r.Prime ∧ p + q + r = n

theorem main : H1 → H2 → OMA.R_oeis_a059965_R2_H1_R1.H2 := by
  intro h1 h2 n hn hm
  by_cases hle : n ≤ 455
  · exact h1 n hn hle hm
  · exact h2 n (by omega) hm

end OMA.R_oeis_a059965_R2_H1_R1_H2_R1
