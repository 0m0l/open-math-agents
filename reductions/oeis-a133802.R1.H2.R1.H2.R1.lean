import OMAReductions.R_oeis_a133802_R1_H2_R1
import Mathlib

/-!
Split tail 10400 < n at n = 10700.
-/

namespace OMA.R_oeis_a133802_R1_H2_R1_H2_R1

open OMA.S_oeis_a133802

def H1 : Prop :=
  ∀ n : ℕ, 10400 < n → n ≤ 10700 → Even n → ∃ p q : ℕ, IsCousinPrime p ∧ IsCousinPrime q ∧ n = p + q

def H2 : Prop :=
  ∀ n : ℕ, 10700 < n → Even n → ∃ p q : ℕ, IsCousinPrime p ∧ IsCousinPrime q ∧ n = p + q

theorem main : H1 → H2 → OMA.R_oeis_a133802_R1_H2_R1.H2 := by
  intro h1 h2 n hn he
  by_cases hle : n ≤ 10700
  · exact h1 n hn hle he
  · exact h2 n (by omega) he

end OMA.R_oeis_a133802_R1_H2_R1_H2_R1
