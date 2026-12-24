import OMAReductions.R_oeis_a233793_R1_H2_R1_H2_R1
import Mathlib

/-!
Split tail 3450 < n at n = 3750.
-/

namespace OMA.R_oeis_a233793_R1_H2_R1_H2_R1_H2_R1

def H1 : Prop :=
  ∀ n : ℕ, 3450 < n → n ≤ 3750 → ∃ p k : ℕ, p.Prime ∧ p ≠ 2 ∧ 0 < k ∧ p + ArithmeticFunction.sigma 1 k = 2 * n

def H2 : Prop :=
  ∀ n : ℕ, 3750 < n → ∃ p k : ℕ, p.Prime ∧ p ≠ 2 ∧ 0 < k ∧ p + ArithmeticFunction.sigma 1 k = 2 * n

theorem main : H1 → H2 → OMA.R_oeis_a233793_R1_H2_R1_H2_R1.H2 := by
  intro h1 h2 n hn
  by_cases hle : n ≤ 3750
  · exact h1 n hn hle
  · exact h2 n (by omega)

end OMA.R_oeis_a233793_R1_H2_R1_H2_R1_H2_R1
