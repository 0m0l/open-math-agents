import OMAReductions.R_oeis_a087811_R2_H1_R1
import Mathlib

/-!
Split tail 1150 < n at n = 1450.
-/

namespace OMA.R_oeis_a087811_R2_H1_R1_H2_R1

def H1 : Prop :=
  ∀ n : ℕ, 1150 < n → n ≤ 1450 → ∃ p : ℕ, p.Prime ∧ n * (n - 1) < p ∧ p < n ^ 2

def H2 : Prop :=
  ∀ n : ℕ, 1450 < n → ∃ p : ℕ, p.Prime ∧ n * (n - 1) < p ∧ p < n ^ 2

theorem main : H1 → H2 → OMA.R_oeis_a087811_R2_H1_R1.H2 := by
  intro h1 h2 n hn
  by_cases hle : n ≤ 1450
  · exact h1 n hn hle
  · exact h2 n (by omega)

end OMA.R_oeis_a087811_R2_H1_R1_H2_R1
