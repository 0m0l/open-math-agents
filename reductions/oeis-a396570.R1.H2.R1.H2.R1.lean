import OMAReductions.R_oeis_a396570_R1_H2_R1
import Mathlib

/-!
Split tail 5900 < n at n = 6200.
-/

namespace OMA.R_oeis_a396570_R1_H2_R1_H2_R1

open OMA.S_oeis_a396570

def H1 : Prop :=
  ∀ n : ℕ, 5900 < n → n ≤ 6200 → n % 6 = 2 → ∃ a b : ℕ, IsUpperTwinPrime a ∧ IsUpperTwinPrime b ∧ a ≠ b ∧ n = a + b

def H2 : Prop :=
  ∀ n : ℕ, 6200 < n → n % 6 = 2 → ∃ a b : ℕ, IsUpperTwinPrime a ∧ IsUpperTwinPrime b ∧ a ≠ b ∧ n = a + b

theorem main : H1 → H2 → OMA.R_oeis_a396570_R1_H2_R1.H2 := by
  intro h1 h2 n hn hm
  by_cases hle : n ≤ 6200
  · exact h1 n hn hle hm
  · exact h2 n (by omega) hm

end OMA.R_oeis_a396570_R1_H2_R1_H2_R1
