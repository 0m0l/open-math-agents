import OMAReductions.R_oeis_a283929_R1_H2_R1_H2_R1_H2_R1
import Mathlib

/-!
Split tail 900 < n at n = 1200.
-/

namespace OMA.R_oeis_a283929_R1_H2_R1_H2_R1_H2_R1_H2_R1

def H1 : Prop :=
  ∀ n : ℕ, 900 < n → n ≤ 1200 → (30 < n → ∃ t p q : ℕ, t.Prime ∧ ((t - 2).Prime ∨ (t + 2).Prime) ∧ p.Prime ∧ q.Prime ∧ p < q ∧ t + p * q = n)

def H2 : Prop :=
  ∀ n : ℕ, 1200 < n → (30 < n → ∃ t p q : ℕ, t.Prime ∧ ((t - 2).Prime ∨ (t + 2).Prime) ∧ p.Prime ∧ q.Prime ∧ p < q ∧ t + p * q = n)

theorem main : H1 → H2 → OMA.R_oeis_a283929_R1_H2_R1_H2_R1_H2_R1.H2 := by
  intro h1 h2 n hn
  by_cases hle : n ≤ 1200
  · exact h1 n hn hle
  · exact h2 n (by omega)

end OMA.R_oeis_a283929_R1_H2_R1_H2_R1_H2_R1_H2_R1
