import OMAReductions.R_oeis_a220272_R2_H2_R1
import Mathlib

/-!
Split tail 152 < n at n = 452.
-/

namespace OMA.R_oeis_a220272_R2_H2_R1_H2_R1

def H1 : Prop :=
  ∀ n : ℕ, 152 < n → n ≤ 452 → n % 3 ≠ 0 → ¬ (2 * n - 3).Prime → ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ n = x ^ 2 + y ∧ (2 * x * y - 1).Prime

def H2 : Prop :=
  ∀ n : ℕ, 452 < n → n % 3 ≠ 0 → ¬ (2 * n - 3).Prime → ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ n = x ^ 2 + y ∧ (2 * x * y - 1).Prime

theorem main : H1 → H2 → OMA.R_oeis_a220272_R2_H2_R1.H2 := by
  intro h1 h2 n hn hm hnp
  by_cases hle : n ≤ 452
  · exact h1 n hn hle hm hnp
  · exact h2 n (by omega) hm hnp

end OMA.R_oeis_a220272_R2_H2_R1_H2_R1
