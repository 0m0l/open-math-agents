import OMAReductions.R_oeis_a389517_R1
import Mathlib

/-!
Split tail 5000 < n at n = 5300.
-/

namespace OMA.R_oeis_a389517_R1_H2_R1

open OMA.S_oeis_a389517

def H1 : Prop :=
  ∀ n : ℕ, 5000 < n → n ≤ 5300 → ∃ a b c d : ℕ, 1 ≤ a ∧ 1 ≤ b ∧ 1 ≤ c ∧ 1 ≤ d ∧ 2 * n = prime (a ^ 2) + prime (b ^ 2) + prime (c ^ 2) + prime (d ^ 2)

def H2 : Prop :=
  ∀ n : ℕ, 5300 < n → ∃ a b c d : ℕ, 1 ≤ a ∧ 1 ≤ b ∧ 1 ≤ c ∧ 1 ≤ d ∧ 2 * n = prime (a ^ 2) + prime (b ^ 2) + prime (c ^ 2) + prime (d ^ 2)

theorem main : H1 → H2 → OMA.R_oeis_a389517_R1.H2 := by
  intro h1 h2 n hn
  by_cases hle : n ≤ 5300
  · exact h1 n hn hle
  · exact h2 n (by omega)

end OMA.R_oeis_a389517_R1_H2_R1
