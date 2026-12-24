import OMAReductions.R_oeis_a338790_R1_H2_R2
import Mathlib

-- Reduction oeis-a338790.R1.H2.R2.H2.R1 of step oeis-a338790.R1.H2.R2.H2
-- Credit: @AaronChapman
--
-- Split the ω(n) ≥ 5 tail of the 4 | n mixed-exponent equation at fourth powers.
-- The fourth-power-free half is already formalized as
-- `OMA.R_oeis_a338790_R1_H2_R1.fourthfree_case` (Broughan–De Koninck–Kátai–Luca).

namespace OMA.R_oeis_a338790_R1_H2_R2_H2_R1

open OMA.S_oeis_a338790
open ArithmeticFunction

/-- No solutions with 4 | n, a first-power prime, ω(n) ≥ 5, and no fourth-power prime divisor. -/
def H1 : Prop :=
  ∀ n : ℕ, 0 < n → 4 ∣ n → (∃ p : ℕ, p.Prime ∧ p ∣ n ∧ ¬ p ^ 2 ∣ n) →
    5 ≤ n.primeFactors.card → (∀ q : ℕ, q.Prime → ¬ q ^ 4 ∣ n) →
    rad n ^ 2 ≠ sigma 1 n

/-- No solutions with 4 | n, a first-power prime, ω(n) ≥ 5, and some fourth-power prime divisor. -/
def H2 : Prop :=
  ∀ n : ℕ, 0 < n → 4 ∣ n → (∃ p : ℕ, p.Prime ∧ p ∣ n ∧ ¬ p ^ 2 ∣ n) →
    5 ≤ n.primeFactors.card → (∃ q : ℕ, q.Prime ∧ q ^ 4 ∣ n) →
    rad n ^ 2 ≠ sigma 1 n

theorem main : H1 → H2 → OMA.R_oeis_a338790_R1_H2_R2.H2 := by
  intro hfree hpow n hn h4 hp hω
  by_cases hq : ∃ q : ℕ, q.Prime ∧ q ^ 4 ∣ n
  · exact hpow n hn h4 hp hω hq
  · push_neg at hq
    exact hfree n hn h4 hp hω hq

end OMA.R_oeis_a338790_R1_H2_R2_H2_R1

-- retrigger check-proof
