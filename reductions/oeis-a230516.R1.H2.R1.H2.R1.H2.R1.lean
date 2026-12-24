import OMAReductions.R_oeis_a230516_R1_H2_R1_H2_R1
import Mathlib

/-!
Split tail 1500 < n at n = 1800.
-/

namespace OMA.R_oeis_a230516_R1_H2_R1_H2_R1_H2_R1

open OMA.S_oeis_a230516

def H1 : Prop :=
  ∀ n : ℕ, 1500 < n → n ≤ 1800 → ∃ a b c : ℕ, 0 < a ∧ a ≤ b ∧ b ≤ c ∧ a + b + c = n ∧ IsTwinPair a ∧ IsTwinPair b ∧ IsTwinPair c

def H2 : Prop :=
  ∀ n : ℕ, 1800 < n → ∃ a b c : ℕ, 0 < a ∧ a ≤ b ∧ b ≤ c ∧ a + b + c = n ∧ IsTwinPair a ∧ IsTwinPair b ∧ IsTwinPair c

theorem main : H1 → H2 → OMA.R_oeis_a230516_R1_H2_R1_H2_R1.H2 := by
  intro h1 h2 n hn
  by_cases hle : n ≤ 1800
  · exact h1 n hn hle
  · exact h2 n (by omega)

end OMA.R_oeis_a230516_R1_H2_R1_H2_R1_H2_R1
