import OMAReductions.R_oeis_a263647_R3
import Mathlib

/-!
  Threshold split for H1 of oeis-a263647.R3 at threshold = 12.
  For every threshold ≤ 12, power = 13 is prime and 2^13 - 1 = 8191 is prime,
  so no prime divisor ≤ 13^2 = 169 can divide 2^13 - 1.
  The leftover is every threshold > 12.
-/

namespace OMA.R_oeis_a263647_R3_H1_R1

def H1 : Prop :=
  ∀ threshold : ℕ, threshold ≤ 12 → ∃ power : ℕ, power.Prime ∧ threshold < power ∧
    ∀ divisor : ℕ, divisor.Prime → divisor ≤ power ^ 2 →
      ¬ (divisor ∣ 2 ^ power - 1 ∧ divisor ∣ 3 ^ power - 1)

def H2 : Prop :=
  ∀ threshold : ℕ, 12 < threshold → ∃ power : ℕ, power.Prime ∧ threshold < power ∧
    ∀ divisor : ℕ, divisor.Prime → divisor ≤ power ^ 2 →
      ¬ (divisor ∣ 2 ^ power - 1 ∧ divisor ∣ 3 ^ power - 1)

theorem H1_holds : H1 := by
  intro threshold ht
  refine ⟨13, by norm_num, by omega, ?_⟩
  intro divisor hdp hle hboth
  have h8191 : (8191 : ℕ).Prime := by norm_num
  have hdvd : divisor ∣ 8191 := by simpa using hboth.1
  have heq : divisor = 8191 := (Nat.prime_dvd_prime_iff_eq hdp h8191).mp hdvd
  omega

theorem main : H1 → H2 → OMA.R_oeis_a263647_R3.H1 := by
  intro h1 h2 threshold
  rcases Nat.lt_or_ge 12 threshold with h | h
  · exact h2 threshold h
  · exact h1 threshold h

end OMA.R_oeis_a263647_R3_H1_R1
