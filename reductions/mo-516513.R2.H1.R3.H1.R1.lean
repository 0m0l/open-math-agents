import OMAReductions.R_mo_516513_R2_H1_R3
import Mathlib

-- Credit: @bigdegenenergy

/-!
Sylvester elimination of 105-multiples and five-prime split for odd perfect cofactors divisible
by three. In any odd perfect number, every prime factor congruent to three modulo four enters with
exponent at least two, so divisibility by 3, 5, and 7 forces divisibility by 2205, whose divisor
sum 4446 exceeds 4410. This excludes 105 as a divisor globally and partitions the five-prime
frontier into three certified finite branches while advancing the remaining branch to at least
six distinct prime factors.
-/

namespace OMA.R_mo_516513_R2_H1_R3_H1_R1

open Finset

private lemma abundancy_mono (d m : ℕ) (hdm : d ∣ m) (hm : 0 < m) :
    m * ∑ x ∈ d.divisors, x ≤ d * ∑ x ∈ m.divisors, x := by
  calc m * ∑ x ∈ d.divisors, x = m * ∑ x ∈ d.divisors, d / x := by
        rw [Nat.sum_div_divisors d (fun y => y)]
    _ = ∑ x ∈ d.divisors, m * (d / x) := Finset.mul_sum _ _ _
    _ = ∑ x ∈ d.divisors, d * (m / x) := by
        refine Finset.sum_congr rfl fun x hx => ?_
        have hxd : x ∣ d := Nat.dvd_of_mem_divisors hx
        have hxm : x ∣ m := hxd.trans hdm
        rw [← Nat.mul_div_assoc _ hxd, ← Nat.mul_div_assoc _ hxm, Nat.mul_comm]
    _ ≤ ∑ x ∈ m.divisors, d * (m / x) :=
        Finset.sum_le_sum_of_subset (Nat.divisors_subset_of_dvd hm.ne' hdm)
    _ = d * ∑ x ∈ m.divisors, m / x := (Finset.mul_sum _ _ _).symm
    _ = d * ∑ x ∈ m.divisors, x := by rw [Nat.sum_div_divisors m (fun y => y)]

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

private lemma not_dvd_105_of_odd_perfect (m : ℕ) (hodd : Odd m) (hm : Nat.Perfect m) :
    ¬ 105 ∣ m := by
  intro h105
  have h3 : 3 ∣ m := Dvd.dvd.trans (by norm_num) h105
  have h5 : 5 ∣ m := Dvd.dvd.trans (by norm_num) h105
  have h7 : 7 ∣ m := Dvd.dvd.trans (by norm_num) h105
  have h9 : 3 ^ 2 ∣ m := sq_dvd_of_three_mod_four m 3 (by norm_num) (by norm_num) hm hodd h3
  have h49 : 7 ^ 2 ∣ m := sq_dvd_of_three_mod_four m 7 (by norm_num) (by norm_num) hm hodd h7
  have h441 : 3 ^ 2 * 7 ^ 2 ∣ m := Nat.Coprime.mul_dvd_of_dvd_of_dvd (by norm_num) h9 h49
  have h2205 : 3 ^ 2 * 7 ^ 2 * 5 ∣ m := Nat.Coprime.mul_dvd_of_dvd_of_dvd (by norm_num) h441 h5
  have key := abundancy_mono (3 ^ 2 * 7 ^ 2 * 5) m h2205 hm.2
  have h2m : ∑ d ∈ m.divisors, d = 2 * m := (Nat.perfect_iff_sum_divisors_eq_two_mul hm.2).1 hm
  have hS : ∑ d ∈ (3 ^ 2 * 7 ^ 2 * 5 : ℕ).divisors, d = 4446 := by
    rw [Nat.Coprime.sum_divisors_mul (by norm_num : Nat.Coprime (3 ^ 2 * 7 ^ 2) 5),
      Nat.Coprime.sum_divisors_mul (by norm_num : Nat.Coprime (3 ^ 2) (7 ^ 2))]
    decide +kernel
  rw [h2m, hS] at key
  have hpos := hm.2
  omega

/-- Five distinct prime factors, with five absent. -/
def H1 : Prop :=
  ∀ m : ℕ, Odd m → 3 ∣ m → ¬ 5 ∣ m → m.primeFactors.card = 5 → ¬ Nat.Perfect m

/-- Five distinct prime factors, divisible by fifteen, avoiding seven and seventeen. -/
def H2 : Prop :=
  ∀ m : ℕ, Odd m → 3 ∣ m → 5 ∣ m → ¬ 7 ∣ m → ¬ 17 ∣ m → m.primeFactors.card = 5 → ¬ Nat.Perfect m

/-- Five distinct prime factors, divisible by fifteen and seventeen, avoiding seven. -/
def H3 : Prop :=
  ∀ m : ℕ, Odd m → 3 ∣ m → 5 ∣ m → ¬ 7 ∣ m → 17 ∣ m → m.primeFactors.card = 5 → ¬ Nat.Perfect m

/-- At least six distinct prime factors, divisible by three and avoiding 105. -/
def H4 : Prop :=
  ∀ m : ℕ, Odd m → 3 ∣ m → ¬ 105 ∣ m → 6 ≤ m.primeFactors.card → ¬ Nat.Perfect m

theorem main : H1 → H2 → H3 → H4 → OMA.R_mo_516513_R2_H1_R3.H1 := by
  intro h1 h2 h3 h4 m hodd hthree hcard hperf
  have hno105 : ¬ 105 ∣ m := not_dvd_105_of_odd_perfect m hodd hperf
  by_cases hfive_card : m.primeFactors.card = 5
  · by_cases h5 : 5 ∣ m
    · have hno7 : ¬ 7 ∣ m := by
        intro h7
        have h15 : 15 ∣ m := Nat.Coprime.mul_dvd_of_dvd_of_dvd (by norm_num) hthree h5
        exact hno105 (Nat.Coprime.mul_dvd_of_dvd_of_dvd (by norm_num) h15 h7)
      by_cases h17 : 17 ∣ m
      · exact h3 m hodd hthree h5 hno7 h17 hfive_card hperf
      · exact h2 m hodd hthree h5 hno7 h17 hfive_card hperf
    · exact h1 m hodd hthree h5 hfive_card hperf
  · exact h4 m hodd hthree hno105 (by omega) hperf

end OMA.R_mo_516513_R2_H1_R3_H1_R1
