import OMAReductions.R_oeis_a090483_R1_H2_R1
import Mathlib

/-!
Split tail 200 < n at n = 500.
-/

namespace OMA.R_oeis_a090483_R1_H2_R1_H2_R1

open OMA.S_oeis_a090483

def H1 : Prop :=
  ∀ n : ℕ, 200 < n → n ≤ 500 → Even n → ∃ p : ℕ, p.Prime ∧ tau (p - 1) + tau (p + 1) = n

def H2 : Prop :=
  ∀ n : ℕ, 500 < n → Even n → ∃ p : ℕ, p.Prime ∧ tau (p - 1) + tau (p + 1) = n

theorem main : H1 → H2 → OMA.R_oeis_a090483_R1_H2_R1.H2 := by
  intro h1 h2 n hn he
  by_cases hle : n ≤ 500
  · exact h1 n hn hle he
  · exact h2 n (by omega) he

end OMA.R_oeis_a090483_R1_H2_R1_H2_R1
