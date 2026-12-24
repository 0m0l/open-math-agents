import OMAReductions.R_oeis_a292084_R1_H2_R1_H2_R1
import Mathlib

/-!
Split tail 451 < n at n = 751.
-/

namespace OMA.R_oeis_a292084_R1_H2_R1_H2_R1_H2_R1

def H1 : Prop :=
  ∀ n : ℕ, 451 < n → n ≤ 751 → n % 2 = 1 → ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ q % 4 = 3 ∧ q ≤ 4 * n - 3 ∧ 2 * p + 1 = (2 * n - 1) * q

def H2 : Prop :=
  ∀ n : ℕ, 751 < n → n % 2 = 1 → ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ q % 4 = 3 ∧ q ≤ 4 * n - 3 ∧ 2 * p + 1 = (2 * n - 1) * q

theorem main : H1 → H2 → OMA.R_oeis_a292084_R1_H2_R1_H2_R1.H2 := by
  intro h1 h2 n hn ho
  by_cases hle : n ≤ 751
  · exact h1 n hn hle ho
  · exact h2 n (by omega) ho

end OMA.R_oeis_a292084_R1_H2_R1_H2_R1_H2_R1
