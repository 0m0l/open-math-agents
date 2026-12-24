import OMAReductions.R_oeis_a078496_R1_H2_R1_H4_R1
import Mathlib

/-!
Split tail 18600 < n at n = 18900.
-/

namespace OMA.R_oeis_a078496_R1_H2_R1_H4_R1_H2_R1

def H1 : Prop :=
  ∀ n : ℕ, 18600 < n → n ≤ 18900 → n.Prime → ∃ p : ℕ, p < n ∧ p.Prime ∧ (2 * n - p).Prime

def H2 : Prop :=
  ∀ n : ℕ, 18900 < n → n.Prime → ∃ p : ℕ, p < n ∧ p.Prime ∧ (2 * n - p).Prime

theorem main : H1 → H2 → OMA.R_oeis_a078496_R1_H2_R1_H4_R1.H2 := by
  intro h1 h2 n hn hp
  by_cases hle : n ≤ 18900
  · exact h1 n hn hle hp
  · exact h2 n (by omega) hp

end OMA.R_oeis_a078496_R1_H2_R1_H4_R1_H2_R1
