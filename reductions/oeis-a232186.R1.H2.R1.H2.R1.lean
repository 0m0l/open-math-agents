import OMAReductions.R_oeis_a232186_R1_H2_R1
import Mathlib

/-!
Split tail 250 < n at n = 550.
-/

namespace OMA.R_oeis_a232186_R1_H2_R1_H2_R1

def H1 : Prop :=
  ∀ n : ℕ, 250 < n → n ≤ 550 → ∃ p q : ℕ, 0 < q ∧ n = p + q ∧ p.Prime ∧ (p ^ 3 + n * q ^ 2).Prime

def H2 : Prop :=
  ∀ n : ℕ, 550 < n → ∃ p q : ℕ, 0 < q ∧ n = p + q ∧ p.Prime ∧ (p ^ 3 + n * q ^ 2).Prime

theorem main : H1 → H2 → OMA.R_oeis_a232186_R1_H2_R1.H2 := by
  intro h1 h2 n hn
  by_cases hle : n ≤ 550
  · exact h1 n hn hle
  · exact h2 n (by omega)

end OMA.R_oeis_a232186_R1_H2_R1_H2_R1
