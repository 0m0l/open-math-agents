import OMAReductions.R_oeis_a391037_R1

/-!
Split tail 512 < n at n = 800.
-/

namespace OMA.R_oeis_a391037_R1_H2_R1

open OMA.S_oeis_a391037

def H1 : Prop :=
  ∀ c : ℕ, c ∈ ({1, 5, 7} : Set ℕ) → ∀ n : ℕ, 512 < n → n ≤ 800 → ∃ p q r s : ℕ, OneOrOddPrime p ∧ OneOrOddPrime q ∧ OneOrOddPrime r ∧ OneOrOddPrime s ∧ n = c * ((p - 1) / 2) ^ 4 + (q - 1) ^ 2 / 2 + (r - 1) ^ 2 / 4 + (s + 1) ^ 2 / 4

def H2 : Prop :=
  ∀ c : ℕ, c ∈ ({1, 5, 7} : Set ℕ) → ∀ n : ℕ, 800 < n → ∃ p q r s : ℕ, OneOrOddPrime p ∧ OneOrOddPrime q ∧ OneOrOddPrime r ∧ OneOrOddPrime s ∧ n = c * ((p - 1) / 2) ^ 4 + (q - 1) ^ 2 / 2 + (r - 1) ^ 2 / 4 + (s + 1) ^ 2 / 4

theorem main : H1 → H2 → OMA.R_oeis_a391037_R1.H2 := by
  intro h1 h2 c hc n hn
  by_cases hle : n ≤ 800
  · exact h1 c hc n hn hle
  · exact h2 c hc n (by omega)

end OMA.R_oeis_a391037_R1_H2_R1
