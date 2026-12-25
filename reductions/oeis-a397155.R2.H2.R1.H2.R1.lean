import OMAReductions.R_oeis_a397155_R2_H2_R1
import Mathlib

/-!
Split tail 151 < n at n = 451.
-/

namespace OMA.R_oeis_a397155_R2_H2_R1_H2_R1

def H1 : Prop :=
  ∀ n : ℕ, 151 < n → n ≤ 451 → Even n → ¬ (n ^ 3 / 2 - 1).Prime → ∃ p q r : ℕ, p.Prime ∧ q.Prime ∧ r.Prime ∧ n ^ 3 = p * q + r

def H2 : Prop :=
  ∀ n : ℕ, 451 < n → Even n → ¬ (n ^ 3 / 2 - 1).Prime → ∃ p q r : ℕ, p.Prime ∧ q.Prime ∧ r.Prime ∧ n ^ 3 = p * q + r

theorem main : H1 → H2 → OMA.R_oeis_a397155_R2_H2_R1.H2 := by
  intro h1 h2 n hn he hnp
  by_cases hle : n ≤ 451
  · exact h1 n hn hle he hnp
  · exact h2 n (by omega) he hnp

end OMA.R_oeis_a397155_R2_H2_R1_H2_R1
