import OMAReductions.R_mo_516513_R2_H1_R3_H1_R1
import Mathlib

-- Credit: @bigdegenenergy

/-!
Split the six-or-more prime branch of odd perfect cofactors divisible by three by the number of
distinct prime factors. Every prime factor congruent to three modulo four of an odd perfect number
occurs with exponent at least two, so three divides such a cofactor to the second power. The
six-prime cases are split by divisibility by five; since 105 does not divide the cofactor, five
excludes seven. Seven to nine prime factors form one finite-range branch (Nielsen-type bounds), and
ten or more prime factors form the remaining open core.
-/

namespace OMA.R_mo_516513_R2_H1_R3_H1_R1_H4_R1

open Finset

private lemma sq_dvd_of_three_mod_four (m p : ℕ) (hp : p.Prime) (hp4 : p % 4 = 3)
    (hm : Nat.Perfect m) (hodd : Odd m) (hpm : p ∣ m) : p ^ 2 ∣ m := by
  by_contra h
  have h2m : ∑ d ∈ m.divisors, d = 2 * m := (Nat.perfect_iff_sum_divisors_eq_two_mul hm.2).1 hm
  obtain ⟨k, rfl⟩ := hpm
  have hpk : ¬ p ∣ k := fun hd => h (by obtain ⟨t, rfl⟩ := hd; exact ⟨t, by ring⟩)
  have hcop : Nat.Coprime p k := (Nat.Prime.coprime_iff_not_dvd hp).2 hpk
  have hS := Nat.Coprime.sum_divisors_mul hcop
  have hSp : ∑ d ∈ p.divisors, d = p + 1 := by
    rw [Nat.Prime.divisors hp, Finset.sum_pair hp.one_lt.ne]
    ring
  have h4 : 4 ∣ p + 1 := by omega
  have h4' : 4 ∣ 2 * (p * k) := by
    rw [← h2m, hS, hSp]
    exact Dvd.dvd.mul_right h4 _
  have h2 : 2 ∣ p * k := by omega
  exact (Nat.not_even_iff_odd.2 hodd) (even_iff_two_dvd.2 h2)

/-- Six distinct prime factors, divisible by 45, avoiding seven. -/
def H1 : Prop :=
  ∀ m : ℕ, Odd m → 9 ∣ m → 5 ∣ m → ¬ 7 ∣ m → m.primeFactors.card = 6 → ¬ Nat.Perfect m

/-- Six distinct prime factors, divisible by nine, avoiding five. -/
def H2 : Prop :=
  ∀ m : ℕ, Odd m → 9 ∣ m → ¬ 5 ∣ m → m.primeFactors.card = 6 → ¬ Nat.Perfect m

/-- Seven to nine distinct prime factors, divisible by nine and avoiding 105. -/
def H3 : Prop :=
  ∀ m : ℕ, Odd m → 9 ∣ m → ¬ 105 ∣ m → 7 ≤ m.primeFactors.card → m.primeFactors.card ≤ 9 →
    ¬ Nat.Perfect m

/-- At least ten distinct prime factors, divisible by nine and avoiding 105. -/
def H4 : Prop :=
  ∀ m : ℕ, Odd m → 9 ∣ m → ¬ 105 ∣ m → 10 ≤ m.primeFactors.card → ¬ Nat.Perfect m

theorem main : H1 → H2 → H3 → H4 → OMA.R_mo_516513_R2_H1_R3_H1_R1.H4 := by
  intro h1 h2 h3 h4 m hodd hthree hno105 hcard hperf
  have h9 : 9 ∣ m := by
    have := sq_dvd_of_three_mod_four m 3 Nat.prime_three (by norm_num) hperf hodd hthree
    simpa using this
  by_cases hc6 : m.primeFactors.card = 6
  · by_cases h5 : 5 ∣ m
    · have hno7 : ¬ 7 ∣ m := by
        intro h7
        have h15 : 15 ∣ m := Nat.Coprime.mul_dvd_of_dvd_of_dvd (by norm_num) hthree h5
        exact hno105 (Nat.Coprime.mul_dvd_of_dvd_of_dvd (by norm_num) h15 h7)
      exact h1 m hodd h9 h5 hno7 hc6 hperf
    · exact h2 m hodd h9 h5 hc6 hperf
  · by_cases hc9 : m.primeFactors.card ≤ 9
    · exact h3 m hodd h9 hno105 (by omega) hc9 hperf
    · exact h4 m hodd h9 hno105 (by omega) hperf

end OMA.R_mo_516513_R2_H1_R3_H1_R1_H4_R1
