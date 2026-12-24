import OMAReductions.R_oeis_a059965_R2_H1_R1_H2_R1
import Mathlib

/-!
Split tail 455 < n at n = 755.
-/

namespace OMA.R_oeis_a059965_R2_H1_R1_H2_R1_H2_R1

def H1 : Prop :=
  ∀ n : ℕ, 455 < n → n ≤ 755 → n % 2 = 1 → ∃ p q r : ℕ, p.Prime ∧ q.Prime ∧ r.Prime ∧ p + q + r = n

def H2 : Prop :=
  ∀ n : ℕ, 755 < n → n % 2 = 1 → ∃ p q r : ℕ, p.Prime ∧ q.Prime ∧ r.Prime ∧ p + q + r = n

theorem main : H1 → H2 → OMA.R_oeis_a059965_R2_H1_R1_H2_R1.H2 := by
  intro h1 h2 n hn hm
  by_cases hle : n ≤ 755
  · exact h1 n hn hle hm
  · exact h2 n (by omega) hm

end OMA.R_oeis_a059965_R2_H1_R1_H2_R1_H2_R1
