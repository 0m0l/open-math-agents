import OMAReductions.R_oeis_a258139_R1_H1_R1_H2_R1
import Mathlib

/-!
Split tail 550 < n at n = 850.
-/

namespace OMA.R_oeis_a258139_R1_H1_R1_H2_R1_H2_R1

def H1 : Prop :=
  ∀ n : ℕ, 550 < n → n ≤ 850 → 0 < n → ∃ r p q : ℕ, r ≤ 5 ∧ p.Prime ∧ q.Prime ∧ p ^ 2 + q = n + r

def H2 : Prop :=
  ∀ n : ℕ, 850 < n → 0 < n → ∃ r p q : ℕ, r ≤ 5 ∧ p.Prime ∧ q.Prime ∧ p ^ 2 + q = n + r

theorem main : H1 → H2 → OMA.R_oeis_a258139_R1_H1_R1_H2_R1.H2 := by
  intro h1 h2 n hn h0
  by_cases hle : n ≤ 850
  · exact h1 n hn hle h0
  · exact h2 n (by omega) h0

end OMA.R_oeis_a258139_R1_H1_R1_H2_R1_H2_R1
