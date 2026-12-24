import OMAReductions.R_oeis_a352627_R1_H3_R1_H1_R1_H2_R1
import Mathlib

/-!
Split tail 2449 < n at n = 2749.
-/

namespace OMA.R_oeis_a352627_R1_H3_R1_H1_R1_H2_R1_H2_R1

def H1 : Prop :=
  ∀ n : ℕ, 2449 < n → n ≤ 2749 → n % 8 = 3 → ∃ a b c d : ℕ, a^2 + 2*b^2 + c^4 + 4*d^4 + c^2*d^2 = n

def H2 : Prop :=
  ∀ n : ℕ, 2749 < n → n % 8 = 3 → ∃ a b c d : ℕ, a^2 + 2*b^2 + c^4 + 4*d^4 + c^2*d^2 = n

theorem main : H1 → H2 → OMA.R_oeis_a352627_R1_H3_R1_H1_R1_H2_R1.H2 := by
  intro h1 h2 n hn hm
  by_cases hle : n ≤ 2749
  · exact h1 n hn hle hm
  · exact h2 n (by omega) hm

end OMA.R_oeis_a352627_R1_H3_R1_H1_R1_H2_R1_H2_R1
