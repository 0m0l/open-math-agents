import OMAReductions.R_oeis_a259916_R1_H2_R1
import Mathlib

/-!
Split tail 1000 < n at n = 1300.
-/

namespace OMA.R_oeis_a259916_R1_H2_R1_H2_R1

def H1 : Prop :=
  ∀ n : ℕ, 1000 < n → n ≤ 1300 → (∀ p : ℕ, p.Prime → ¬ p ^ 3 ∣ n) → ∃ k : ℕ, 0 < k ∧ IsSquare (∑ d ∈ k.divisors, d) ∧ IsSquare (Nat.totient (k * n))

def H2 : Prop :=
  ∀ n : ℕ, 1300 < n → (∀ p : ℕ, p.Prime → ¬ p ^ 3 ∣ n) → ∃ k : ℕ, 0 < k ∧ IsSquare (∑ d ∈ k.divisors, d) ∧ IsSquare (Nat.totient (k * n))

theorem main : H1 → H2 → OMA.R_oeis_a259916_R1_H2_R1.H2 := by
  intro h1 h2 n hn hcf
  by_cases hle : n ≤ 1300
  · exact h1 n hn hle hcf
  · exact h2 n (by omega) hcf

end OMA.R_oeis_a259916_R1_H2_R1_H2_R1
