import OMAReductions.R_oeis_a059965_R2_H2_R1_H2_R1
import Mathlib

/-!
Split tail 120 < n at n = 420.
-/

namespace OMA.R_oeis_a059965_R2_H2_R1_H2_R1_H2_R1

def H1 : Prop :=
  ∀ n : ℕ, n % 2 = 0 → 120 < n → n ≤ 420 → ∃ p q r : ℕ, p.Prime ∧ q.Prime ∧ r.Prime ∧ p + q + r = n

def H2 : Prop :=
  ∀ n : ℕ, n % 2 = 0 → 420 < n → ∃ p q r : ℕ, p.Prime ∧ q.Prime ∧ r.Prime ∧ p + q + r = n

theorem main : H1 → H2 → OMA.R_oeis_a059965_R2_H2_R1_H2_R1.H2 := by
  intro h1 h2 n hm hn
  by_cases hle : n ≤ 420
  · exact h1 n hm hn hle
  · exact h2 n hm (by omega)

end OMA.R_oeis_a059965_R2_H2_R1_H2_R1_H2_R1
