import OMAReductions.R_oeis_a269329_R1_H2_R1_H2_R1_H4_R1
import Mathlib

/-!
Split tail 9150 < n at n = 9450.
-/

namespace OMA.R_oeis_a269329_R1_H2_R1_H2_R1_H4_R1_H2_R1

def H1 : Prop :=
  ∀ n : ℕ, 9150 < n → n ≤ 9450 → Odd n → ∃ p : ℕ, 2*p<n ∧ 3*p≠n ∧ p.Prime ∧ (n-2*p).Prime

def H2 : Prop :=
  ∀ n : ℕ, 9450 < n → Odd n → ∃ p : ℕ, 2*p<n ∧ 3*p≠n ∧ p.Prime ∧ (n-2*p).Prime

theorem main : H1 → H2 → OMA.R_oeis_a269329_R1_H2_R1_H2_R1_H4_R1.H2 := by
  intro h1 h2 n hn ho
  by_cases hle : n ≤ 9450
  · exact h1 n hn hle ho
  · exact h2 n (by omega) ho

end OMA.R_oeis_a269329_R1_H2_R1_H2_R1_H4_R1_H2_R1
