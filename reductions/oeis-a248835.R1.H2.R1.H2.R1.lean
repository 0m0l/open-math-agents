import OMAReductions.R_oeis_a248835_R1_H2_R1

/-!
Split tail 500 < n at n = 800.
-/

namespace OMA.R_oeis_a248835_R1_H2_R1_H2_R1

open OMA.S_oeis_a248835

def H1 : Prop :=
  ∀ n : ℕ, 1 < n → 500 < n → n ≤ 800 → n ≠ 501 → ∃ p : ℕ, p.Prime ∧ n < p ∧ p < a n

def H2 : Prop :=
  ∀ n : ℕ, 1 < n → 800 < n → n ≠ 501 → ∃ p : ℕ, p.Prime ∧ n < p ∧ p < a n

theorem main : H1 → H2 → OMA.R_oeis_a248835_R1_H2_R1.H2 := by
  intro h1 h2 n h1n hn hne
  by_cases hle : n ≤ 800
  · exact h1 n h1n hn hle hne
  · exact h2 n h1n (by omega) hne

end OMA.R_oeis_a248835_R1_H2_R1_H2_R1
