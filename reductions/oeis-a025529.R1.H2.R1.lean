import OMAReductions.R_oeis_a025529_R1

/-!
Split tail 3 < n at n = 300.
-/

namespace OMA.R_oeis_a025529_R1_H2_R1

open OMA.S_oeis_a025529

def H1 : Prop :=
  ∀ n : ℕ, 3 < n → n ≤ 300 → ¬ 2 ∣ n → ¬ 9 ∣ n → ¬ IsPrimePow n → ∃ p ∈ n.primeFactors, padicValRat p (harmonic (n - 1)) + (Nat.log p (n - 1) : ℤ) < 2 * (n.factorization p : ℤ)

def H2 : Prop :=
  ∀ n : ℕ, 300 < n → ¬ 2 ∣ n → ¬ 9 ∣ n → ¬ IsPrimePow n → ∃ p ∈ n.primeFactors, padicValRat p (harmonic (n - 1)) + (Nat.log p (n - 1) : ℤ) < 2 * (n.factorization p : ℤ)

theorem main : H1 → H2 → OMA.R_oeis_a025529_R1.H2 := by
  intro h1 h2 n hn h2n h9n hpp
  by_cases hle : n ≤ 300
  · exact h1 n hn hle h2n h9n hpp
  · exact h2 n (by omega) h2n h9n hpp

end OMA.R_oeis_a025529_R1_H2_R1
