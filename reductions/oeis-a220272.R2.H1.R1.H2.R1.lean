import OMAReductions.R_oeis_a220272_R2_H1_R1
import Mathlib

/-!
Split tail 153 < n at n = 453.
-/

namespace OMA.R_oeis_a220272_R2_H1_R1_H2_R1

def H1 : Prop :=
  ∀ n : ℕ, 153 < n → n ≤ 453 → n % 3 = 0 → ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ n = x ^ 2 + y ∧ (2 * x * y - 1).Prime

def H2 : Prop :=
  ∀ n : ℕ, 453 < n → n % 3 = 0 → ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ n = x ^ 2 + y ∧ (2 * x * y - 1).Prime

theorem main : H1 → H2 → OMA.R_oeis_a220272_R2_H1_R1.H2 := by
  intro h1 h2 n hn hm
  by_cases hle : n ≤ 453
  · exact h1 n hn hle hm
  · exact h2 n (by omega) hm

end OMA.R_oeis_a220272_R2_H1_R1_H2_R1
