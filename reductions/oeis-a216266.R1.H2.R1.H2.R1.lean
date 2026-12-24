import OMAReductions.R_oeis_a216266_R1_H2_R1
import Mathlib

/-!
Split tail 1000 < n at n = 1300.
-/

namespace OMA.R_oeis_a216266_R1_H2_R1_H2_R1

def H1 : Prop :=
  ∀ n : ℕ, 1000 < n → n ≤ 1300 → 300 < n → ∃ p : ℕ, p.Prime ∧ n ^ 3 ≤ p ∧ p ≤ n ^ 3 + n

def H2 : Prop :=
  ∀ n : ℕ, 1300 < n → 300 < n → ∃ p : ℕ, p.Prime ∧ n ^ 3 ≤ p ∧ p ≤ n ^ 3 + n

theorem main : H1 → H2 → OMA.R_oeis_a216266_R1_H2_R1.H2 := by
  intro h1 h2 n hn h300
  by_cases hle : n ≤ 1300
  · exact h1 n hn hle h300
  · exact h2 n (by omega) h300

end OMA.R_oeis_a216266_R1_H2_R1_H2_R1
