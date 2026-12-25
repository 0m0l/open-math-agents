import OMAReductions.R_oeis_a321137_R1_H2_R1

/-!
Split tail 2 ≤ k at k = 302.
-/

namespace OMA.R_oeis_a321137_R1_H2_R1_H2_R1

open OMA.S_oeis_a321137

def H1 : Prop :=
  ∀ k : ℕ, 2 ≤ k → k ≤ 302 → ∃ B : ℕ, ∀ m : ℕ, 0 < m → Persistence m k →
    (∀ p : ℕ, p.Prime → p ∣ m → p ≤ 13) → m.factorization 13 ≤ B

/-- The only primes strictly between 7 and 13 are 11 and 13, so the two
individual exponent bounds give a common bound for the original assertion. -/

def H2 : Prop :=
  ∀ k : ℕ, 302 < k → ∃ B : ℕ, ∀ m : ℕ, 0 < m → Persistence m k →
    (∀ p : ℕ, p.Prime → p ∣ m → p ≤ 13) → m.factorization 13 ≤ B

/-- The only primes strictly between 7 and 13 are 11 and 13, so the two
individual exponent bounds give a common bound for the original assertion. -/

theorem main : H1 → H2 → OMA.R_oeis_a321137_R1_H2_R1.H2 := by
  intro h1 h2 k hlo
  by_cases hle : k ≤ 302
  · exact h1 k hlo hle
  · exact h2 k (by omega)

end OMA.R_oeis_a321137_R1_H2_R1_H2_R1
