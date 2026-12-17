import OMAReductions.R_oeis_a353960_R2
import Mathlib

/-!
Split the remaining composite visitation claim according to the shape of m:
prime powers have a linear divisor lattice and a single first-visit recurrence,
while integers with at least two distinct prime factors have a genuinely richer
set of complementary-divisor predecessors.
Credit: @josephabickel
-/

namespace OMA.R_oeis_a353960_R2_H2_R1

open OMA.S_oeis_a353960

/-- Remaining composite prime powers are visited. -/
def H1 : Prop :=
  ∀ m : ℕ, 1 < m → ¬m.Prime → 10 < m / m.divisors.card →
    (∃ p e : ℕ, p.Prime ∧ 1 < e ∧ m = p ^ e) →
    (∀ d : ℕ, d ∣ m → 1 < d → C (m / d) < d) →
    ∃ i : ℕ, a (i + 1) = m

/-- Remaining composites with at least two distinct prime factors are visited. -/
def H2 : Prop :=
  ∀ m : ℕ, 1 < m → ¬m.Prime → 10 < m / m.divisors.card →
    ¬(∃ p e : ℕ, p.Prime ∧ 1 < e ∧ m = p ^ e) →
    (∀ d : ℕ, d ∣ m → 1 < d → C (m / d) < d) →
    ∃ i : ℕ, a (i + 1) = m

theorem main : H1 → H2 → OMA.R_oeis_a353960_R2.H2 := by
  intro hpow hcomp m hm hnp hquot hdiv
  by_cases hp : ∃ p e : ℕ, p.Prime ∧ 1 < e ∧ m = p ^ e
  · exact hpow m hm hnp hquot hp hdiv
  · exact hcomp m hm hnp hquot hp hdiv

end OMA.R_oeis_a353960_R2_H2_R1
