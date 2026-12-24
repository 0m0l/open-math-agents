import OMAReductions.R_oeis_a258811_R1_H1_R1
import Mathlib

/-!
Split tail 150 < n at n = 450.
-/

namespace OMA.R_oeis_a258811_R1_H1_R1_H2_R1

def H1 : Prop :=
  ∀ n : ℕ, 150 < n → n ≤ 450 → ∃ p q : ℕ, p.Prime ∧ (p + 2).Prime ∧ q.Prime ∧ (q + 2).Prime ∧ q + 1 = n * (p + 1) ∧ p + n ≤ n ^ 2 + 5

def H2 : Prop :=
  ∀ n : ℕ, 450 < n → ∃ p q : ℕ, p.Prime ∧ (p + 2).Prime ∧ q.Prime ∧ (q + 2).Prime ∧ q + 1 = n * (p + 1) ∧ p + n ≤ n ^ 2 + 5

theorem main : H1 → H2 → OMA.R_oeis_a258811_R1_H1_R1.H2 := by
  intro h1 h2 n hn
  by_cases hle : n ≤ 450
  · exact h1 n hn hle
  · exact h2 n (by omega)

end OMA.R_oeis_a258811_R1_H1_R1_H2_R1
