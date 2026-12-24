import OMAReductions.R_oeis_a154727_R1_H2_R1_H2_R1_H2_R1
import Mathlib

/-!
Split tail 2050 < n at n = 2350.
-/

namespace OMA.R_oeis_a154727_R1_H2_R1_H2_R1_H2_R1_H2_R1

def H1 : Prop :=
  ∀ n : ℕ, 2050 < n → n ≤ 2350 → ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < n ∧ n < q ∧ p + q = 2 * n

def H2 : Prop :=
  ∀ n : ℕ, 2350 < n → ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < n ∧ n < q ∧ p + q = 2 * n

theorem main : H1 → H2 → OMA.R_oeis_a154727_R1_H2_R1_H2_R1_H2_R1.H2 := by
  intro h1 h2 n hn
  by_cases hle : n ≤ 2350
  · exact h1 n hn hle
  · exact h2 n (by omega)

end OMA.R_oeis_a154727_R1_H2_R1_H2_R1_H2_R1_H2_R1
