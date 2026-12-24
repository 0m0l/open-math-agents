import OMAReductions.R_oeis_a037020_R1_H2_R1_H2_R1
import Mathlib

/-!
Split tail 1300 < n at n = 1600.
-/

namespace OMA.R_oeis_a037020_R1_H2_R1_H2_R1_H2_R1

def H1 : Prop :=
  ∀ n : ℕ, 1300 < n → n ≤ 1600 → Even n → ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q ≠ r ∧ n = q + r

def H2 : Prop :=
  ∀ n : ℕ, 1600 < n → Even n → ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q ≠ r ∧ n = q + r

theorem main : H1 → H2 → OMA.R_oeis_a037020_R1_H2_R1_H2_R1.H2 := by
  intro h1 h2 n hn he
  by_cases hle : n ≤ 1600
  · exact h1 n hn hle he
  · exact h2 n (by omega) he

end OMA.R_oeis_a037020_R1_H2_R1_H2_R1_H2_R1
