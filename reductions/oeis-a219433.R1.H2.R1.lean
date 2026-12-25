import OMAReductions.R_oeis_a219433_R1

/-!
Split tail 3000 < n at n = 3300.
-/

namespace OMA.R_oeis_a219433_R1_H2_R1

open OMA.S_oeis_a219433

def H1 : Prop :=
  ∀ n : ℕ, 3000 < n → n ≤ 3300 → n ≠ 522720 → ∃ i j : ℕ, 2 ^ i * 3 ^ j < prime n ∧ (prime n * (2 ^ i * 3 ^ j) + 1).Prime

def H2 : Prop :=
  ∀ n : ℕ, 3300 < n → n ≠ 522720 → ∃ i j : ℕ, 2 ^ i * 3 ^ j < prime n ∧ (prime n * (2 ^ i * 3 ^ j) + 1).Prime

theorem main : H1 → H2 → OMA.R_oeis_a219433_R1.H2 := by
  intro h1 h2 n hn hne
  by_cases hle : n ≤ 3300
  · exact h1 n hn hle hne
  · exact h2 n (by omega) hne

end OMA.R_oeis_a219433_R1_H2_R1
