import OMAReductions.R_oeis_a282192_R1_H2_R1_H2_R1
import Mathlib

/-!
Split tail 750 < n at n = 1050.
-/

namespace OMA.R_oeis_a282192_R1_H2_R1_H2_R1_H2_R1

open OMA.S_oeis_a282192

def H1 : Prop :=
  ∀ n : ℕ, 750 < n → n ≤ 1050 → (30 < n → ∃ p m : ℕ, p.Prime ∧ IsSquarefreeSemiprime m ∧ n = p + m)

def H2 : Prop :=
  ∀ n : ℕ, 1050 < n → (30 < n → ∃ p m : ℕ, p.Prime ∧ IsSquarefreeSemiprime m ∧ n = p + m)

theorem main : H1 → H2 → OMA.R_oeis_a282192_R1_H2_R1_H2_R1.H2 := by
  intro h1 h2 n hn
  by_cases hle : n ≤ 1050
  · exact h1 n hn hle
  · exact h2 n (by omega)

end OMA.R_oeis_a282192_R1_H2_R1_H2_R1_H2_R1
