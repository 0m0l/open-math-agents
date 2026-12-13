import OMAReductions.R_oeis_a338790_R1
import Mathlib

-- Reduction oeis-a338790.R1.H2.R2 of step oeis-a338790.R1.H2
-- Credit: @josephabickel

/-!
# The 4 | n equation, split at ω(n) = 4

The assigned step asks that rad n ^ 2 ≠ sigma 1 n whenever 4 divides n and
some prime divides n to the first power only. Broughan–De Koninck–Kátai–Luca
(JIS 15 (2012) Art. 12.7.5, Theorem 2) already settle the case of at most
four distinct prime factors. What remains is the complementary tail ω(n) ≥ 5.

This is a sibling reduction of the same step, not the fourth-power-free split
already proposed as R1.
-/

namespace OMA.R_oeis_a338790_R1_H2_R2

open OMA.S_oeis_a338790
open ArithmeticFunction

/-- No solutions with 4 | n, a first-power prime, and at most four distinct prime factors. -/
def H1 : Prop :=
  ∀ n : ℕ, 0 < n → 4 ∣ n → (∃ p : ℕ, p.Prime ∧ p ∣ n ∧ ¬ p ^ 2 ∣ n) →
    n.primeFactors.card ≤ 4 → rad n ^ 2 ≠ sigma 1 n

/-- No solutions with 4 | n, a first-power prime, and at least five distinct prime factors. -/
def H2 : Prop :=
  ∀ n : ℕ, 0 < n → 4 ∣ n → (∃ p : ℕ, p.Prime ∧ p ∣ n ∧ ¬ p ^ 2 ∣ n) →
    5 ≤ n.primeFactors.card → rad n ^ 2 ≠ sigma 1 n

theorem main : H1 → H2 → OMA.R_oeis_a338790_R1.H2 := by
  intro hsmall hlarge n hn h4 hp
  by_cases hω : n.primeFactors.card ≤ 4
  · exact hsmall n hn h4 hp hω
  · exact hlarge n hn h4 hp (by omega)

end OMA.R_oeis_a338790_R1_H2_R2
