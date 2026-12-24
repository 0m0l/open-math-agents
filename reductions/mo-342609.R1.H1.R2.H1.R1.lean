import OMAReductions.R_mo_342609_R1_H1_R2
import Mathlib

-- Reduction mo-342609.R1.H1.R2.H1.R1 of step mo-342609.R1.H1.R2.H1
-- Credit: @bigdegenenergy
-- H1 of mo-342609.R1.H1.R2 asks that no odd square u with at least three distinct prime
-- factors satisfies sigma(u) = u + phi(u).
-- Proved here: the cases where 3 and 5 divide u, and where 3 and 7 divide u
-- (by the size bounds case15 and case21, which do not need the prime factor count).
-- Left: 3 divides u but neither 5 nor 7 does (H1); 3 does not divide u (H2).
-- Bounded search: no odd square u = m^2 with m up to 2 * 10^7 satisfies the equation.

namespace OMA.R_mo_342609_R1_H1_R2_H1_R1

open ArithmeticFunction Finset

/-- Odd squares with at least three distinct prime factors, divisible by 3 but not by 5 or 7. -/
def H1 : Prop := ∀ u : ℕ, Odd u → IsSquare u → 3 ≤ u.primeFactors.card → 3 ∣ u → ¬ 5 ∣ u →
  ¬ 7 ∣ u → sigma 1 u ≠ u + u.totient

/-- Odd squares with at least three distinct prime factors, not divisible by 3. -/
def H2 : Prop := ∀ u : ℕ, Odd u → IsSquare u → 3 ≤ u.primeFactors.card → ¬ 3 ∣ u →
  sigma 1 u ≠ u + u.totient

theorem main : H1 → H2 → OMA.R_mo_342609_R1_H1_R2.H1 := by
  intro h1 h2 u hodd hsq hc3
  have hu0 : u ≠ 0 := by
    rintro rfl
    simp at hodd
  by_cases h3 : 3 ∣ u
  · by_cases h5 : 5 ∣ u
    · exact OMA.R_mo_342609_R1_H1_R2.case15 hu0 h3 h5
    by_cases h7 : 7 ∣ u
    · exact OMA.R_mo_342609_R1_H1_R2.case21 hu0 hsq h3 h7
    exact h1 u hodd hsq hc3 h3 h5 h7
  · exact h2 u hodd hsq hc3 h3

end OMA.R_mo_342609_R1_H1_R2_H1_R1
