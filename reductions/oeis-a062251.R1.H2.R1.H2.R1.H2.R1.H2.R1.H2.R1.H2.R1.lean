import OMAReductions.R_oeis_a062251_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1
import Mathlib

/-!
Split tail 870 < n at n = 1170.
-/

namespace OMA.R_oeis_a062251_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1

def H1 : Prop :=
  ∀ n : ℕ, 870 < n → n ≤ 1170 → 1 ≤ n → ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + 1 = n * (q + 1)

def H2 : Prop :=
  ∀ n : ℕ, 1170 < n → 1 ≤ n → ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + 1 = n * (q + 1)

theorem main : H1 → H2 → OMA.R_oeis_a062251_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.H2 := by
  intro h1 h2 n hn h1n
  by_cases hle : n ≤ 1170
  · exact h1 n hn hle h1n
  · exact h2 n (by omega) h1n

end OMA.R_oeis_a062251_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1
