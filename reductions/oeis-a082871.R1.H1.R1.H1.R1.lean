import OMAReductions.R_oeis_a082871_R1_H1_R1
import Mathlib

-- Reduction oeis-a082871.R1.H1.R1.H1.R1 of step oeis-a082871.R1.H1.R1.H1
-- Credit: @josephabickel

/-!
# Brocard quotients at Wilson primes, after the 11- and 13-cases

The assigned step says: if p > 7 is prime and p^2 divides 1+(p-1)!, then
the Wilson quotient (1+(p-1)!)/p^2 is not a square.

The only primes in the interval (7, 13) and the first Wilson prime above 7
are settled here: 11 is not a Wilson prime (10!+1 ≡ 11 (mod 121)), and at
13 the quotient is 2834329, which lies strictly between 1683^2 and 1684^2.
What remains is the finite 563-scale range 13 < p ≤ 563, and the open tail
p > 563.
-/

namespace OMA.R_oeis_a082871_R1_H1_R1_H1_R1

/-- Wilson primes in the finite window (13, 563]. -/
def H1 : Prop :=
  ∀ p : ℕ, 13 < p → p ≤ 563 → p.Prime → p ^ 2 ∣ 1 + Nat.factorial (p - 1) →
    ¬ IsSquare ((1 + Nat.factorial (p - 1)) / p ^ 2)

/-- Wilson primes larger than 563. -/
def H2 : Prop :=
  ∀ p : ℕ, 563 < p → p.Prime → p ^ 2 ∣ 1 + Nat.factorial (p - 1) →
    ¬ IsSquare ((1 + Nat.factorial (p - 1)) / p ^ 2)

lemma fact_10 : Nat.factorial 10 = 3628800 := by norm_num

lemma fact_12 : Nat.factorial 12 = 479001600 := by norm_num

lemma not_wilson_11 : ¬ (11 : ℕ) ^ 2 ∣ 1 + Nat.factorial (11 - 1) := by
  rw [fact_10]
  norm_num

lemma quot_13 : (1 + Nat.factorial (13 - 1)) / 13 ^ 2 = 2834329 := by
  rw [fact_12]
  norm_num

lemma sq_1683 : (1683 : ℕ) ^ 2 = 2832489 := by norm_num

lemma sq_1684 : (1684 : ℕ) ^ 2 = 2835856 := by norm_num

lemma not_sq_13 : ¬ IsSquare ((1 + Nat.factorial (13 - 1)) / 13 ^ 2) := by
  rw [quot_13]
  intro h
  obtain ⟨k, hk⟩ := h
  have hk' : k ^ 2 = 2834329 := by
    rw [pow_two]
    exact hk.symm
  have hlo : k ≤ 1683 ∨ 1684 ≤ k := by omega
  rcases hlo with hle | hge
  · have : k ^ 2 ≤ 1683 ^ 2 := Nat.pow_le_pow_left hle 2
    rw [hk', sq_1683] at this
    omega
  · have : 1684 ^ 2 ≤ k ^ 2 := Nat.pow_le_pow_left hge 2
    rw [sq_1684, hk'] at this
    omega

theorem main : H1 → H2 → OMA.R_oeis_a082871_R1_H1_R1.H1 := by
  intro hmid htail p hp7 hp hdvd
  rcases lt_trichotomy p 13 with hlt | heq | hgt
  · have hp8 : 8 ≤ p := by omega
    have hp12 : p ≤ 12 := by omega
    interval_cases p
    · exact ((by decide : ¬ (8 : ℕ).Prime) hp).elim
    · exact ((by decide : ¬ (9 : ℕ).Prime) hp).elim
    · exact ((by decide : ¬ (10 : ℕ).Prime) hp).elim
    · exact (not_wilson_11 hdvd).elim
    · exact ((by decide : ¬ (12 : ℕ).Prime) hp).elim
  · subst heq
    exact not_sq_13
  · rcases le_or_gt p 563 with hle | hgt'
    · exact hmid p hgt hle hp hdvd
    · exact htail p hgt' hp hdvd

end OMA.R_oeis_a082871_R1_H1_R1_H1_R1
