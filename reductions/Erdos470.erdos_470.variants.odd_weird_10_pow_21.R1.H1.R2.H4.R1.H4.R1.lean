import OMAReductions.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H4_R1
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
import Mathlib.NumberTheory.ArithmeticFunction.Misc
import Mathlib.Tactic.NormNum.Prime

/-!
# Reduction of step H4 (`3 ∣ n`, `ω(n) = 13`) of `odd_weird_10_pow_21`

Proves proper-divisor exclusions (`945`, `3465`, `15015`, `4455 * q` for `13 ≤ q ≤ 43`,
and `729729`) and establishes the sharp 3-adic valuation bound `1 ≤ n.factorization 3 ≤ 8`
for odd primitive abundant numbers `n < 10 ^ 21` divisible by `3` with `13` distinct prime
factors, splitting the remaining search into four disjoint `v_3(n)` regimes.
-/

-- Credit: @dereksix

namespace OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H4_R1_H4_R1

open Finset ArithmeticFunction
open scoped BigOperators

private lemma prod_ge_of_cap {S T : Finset ℕ} {B : ℕ}
    (hc : T.card = S.card) (hT : ∀ p ∈ T, p ≤ B) (hS : ∀ p ∈ S \ T, B ≤ p) :
    (∏ p ∈ T, p) ≤ ∏ p ∈ S, p := by
  have hcard : (T \ S).card = (S \ T).card :=
    card_sdiff_eq_card_sdiff_iff.mpr hc
  have hsmall : (∏ p ∈ T \ S, p) ≤ B ^ (T \ S).card := by
    rw [← Finset.prod_const]
    exact Finset.prod_le_prod (fun _ _ => Nat.zero_le _) (fun p hm => hT p (mem_sdiff.mp hm).1)
  have hlarge : B ^ (S \ T).card ≤ ∏ p ∈ S \ T, p := by
    rw [← Finset.prod_const]
    exact Finset.prod_le_prod (fun _ _ => Nat.zero_le _) hS
  calc
    (∏ p ∈ T, p) = (∏ p ∈ T \ S, p) * ∏ p ∈ T ∩ S, p := by
      simpa using (Finset.prod_sdiff (f := id) (inter_subset_left : T ∩ S ⊆ T)).symm
    _ ≤ (∏ p ∈ S \ T, p) * ∏ p ∈ T ∩ S, p := by
      rw [hcard] at hsmall
      exact Nat.mul_le_mul_right _ (hsmall.trans hlarge)
    _ = ∏ p ∈ S, p := by
      rw [inter_comm]
      simpa using Finset.prod_sdiff (f := id) (inter_subset_left : S ∩ T ⊆ S)

private lemma sigma_prime {p : ℕ} (hp : p.Prime) : sigma 1 p = p + 1 := by
  rw [sigma_one_apply, hp.sum_divisors]

private lemma sigma_three_pow (k : ℕ) (hk : k ≠ 0) :
    sigma 1 (3 ^ k) = ∑ i ∈ range (k + 1), 3 ^ i ∧ (3 ^ k).primeFactors.card = 1 := by
  refine ⟨sigma_one_apply_prime_pow Nat.prime_three, ?_⟩
  rw [Nat.primeFactors_prime_pow hk Nat.prime_three, card_singleton]

private lemma reject_abundant_of_sigma {n d : ℕ} (ha : n.Abundant)
    (hp : ∀ x ∈ n.properDivisors, x.Deficient) (hc : n.primeFactors.card = 13)
    (hd0 : d ≠ 0) (hd : d ∣ n) (hsig : 2 * d < sigma 1 d) (hcard : d.primeFactors.card < 13) :
    False := by
  have hda : d.Abundant := by
    unfold Nat.Abundant
    have hsum : ∑ i ∈ d.divisors, i = ∑ i ∈ d.properDivisors, i + d :=
      Nat.sum_divisors_eq_sum_properDivisors_add_self
    rw [sigma_one_apply] at hsig
    omega
  have hne : d ≠ n := fun h => (ne_of_lt hcard) (h ▸ hc)
  have hlt : d < n := lt_of_le_of_ne (Nat.le_of_dvd ha.pos hd) hne
  have hdef := hp d (Nat.mem_properDivisors.mpr ⟨hd, hlt⟩)
  exact ((Nat.deficient_iff_not_abundant_and_not_perfect hd0).mp hdef).1 hda

private lemma sigma_and_card_mul_prime {a p : ℕ} (ha0 : a ≠ 0) (hp : p.Prime) (hcop : a.Coprime p) :
    sigma 1 (a * p) = sigma 1 a * (p + 1) ∧
      (a * p).primeFactors.card ≤ a.primeFactors.card + 1 := by
  refine ⟨?_, ?_⟩
  · rw [isMultiplicative_sigma.map_mul_of_coprime hcop, sigma_prime hp]
  · rw [Nat.primeFactors_mul ha0 hp.ne_zero, hp.primeFactors]
    exact (card_union_le _ _).trans (by simp)

private lemma prod_subset_mul_three_pow_le {n : ℕ} (hn0 : n ≠ 0) (h3mem : 3 ∈ n.primeFactors)
    (S : Finset ℕ) (hS : S ⊆ n.primeFactors.erase 3) :
    (∏ p ∈ S, p) * 3 ^ n.factorization 3 ≤ n := by
  have hrest : (∏ p ∈ S, p) ≤ ∏ p ∈ n.primeFactors.erase 3, p ^ n.factorization p := by
    calc
      (∏ p ∈ S, p) ≤ ∏ p ∈ S, p ^ n.factorization p := by
        refine Finset.prod_le_prod (fun _ _ => Nat.zero_le _) fun p hp => ?_
        have hmem := (mem_erase.mp (hS hp)).2
        have hpr := Nat.prime_of_mem_primeFactors hmem
        have hpos : 0 < n.factorization p := by
          rw [← Nat.support_factorization, Finsupp.mem_support_iff] at hmem
          omega
        simpa using (Nat.pow_le_pow_right hpr.pos hpos : p ^ 1 ≤ p ^ n.factorization p)
      _ ≤ ∏ p ∈ n.primeFactors.erase 3, p ^ n.factorization p := by
        refine Finset.prod_le_prod_of_subset_of_one_le' hS fun p hp _ => ?_
        exact Nat.one_le_pow _ _ (Nat.prime_of_mem_primeFactors (mem_erase.mp hp).2).pos
  have hprod : (∏ p ∈ n.primeFactors.erase 3, p ^ n.factorization p) * 3 ^ n.factorization 3 = n := by
    rw [Finset.prod_erase_mul _ _ h3mem]
    simpa [Finsupp.prod, Nat.support_factorization] using Nat.prod_factorization_pow_eq_self hn0
  have := Nat.mul_le_mul_right (3 ^ n.factorization 3) hrest
  rwa [hprod] at this

private lemma not_5_7_11_13 {n : ℕ} (ha : n.Abundant)
    (hp : ∀ d ∈ n.properDivisors, d.Deficient) (hc : n.primeFactors.card = 13)
    (h3 : 3 ∣ n) : ¬ (5 ∣ n ∧ 7 ∣ n ∧ 11 ∣ n ∧ 13 ∣ n) := by
  rintro ⟨h5, h7, h11, h13⟩
  have d1 : 15 ∣ n := (by norm_num : Nat.Coprime 3 5).mul_dvd_of_dvd_of_dvd h3 h5
  have d2 : 105 ∣ n := (by norm_num : Nat.Coprime 15 7).mul_dvd_of_dvd_of_dvd d1 h7
  have d3 : 1155 ∣ n := (by norm_num : Nat.Coprime 105 11).mul_dvd_of_dvd_of_dvd d2 h11
  have d4 : 15015 ∣ n := (by norm_num : Nat.Coprime 1155 13).mul_dvd_of_dvd_of_dvd d3 h13
  obtain ⟨s0, c0⟩ := sigma_three_pow 1 (by norm_num)
  obtain ⟨s1, c1⟩ := sigma_and_card_mul_prime (a := 3) (p := 5) (by norm_num) (by norm_num) (by norm_num)
  obtain ⟨s2, c2⟩ := sigma_and_card_mul_prime (a := 15) (p := 7) (by norm_num) (by norm_num) (by norm_num)
  obtain ⟨s3, c3⟩ := sigma_and_card_mul_prime (a := 105) (p := 11) (by norm_num) (by norm_num) (by norm_num)
  obtain ⟨s4, c4⟩ := sigma_and_card_mul_prime (a := 1155) (p := 13) (by norm_num) (by norm_num) (by norm_num)
  norm_num [sum_range_succ] at s0 s1 s2 s3 s4 c0 c1 c2 c3 c4
  exact reject_abundant_of_sigma ha hp hc (by norm_num) d4 (by omega) (by omega)

private lemma not_5_7_11_of_ge2 {n : ℕ} (ha : n.Abundant)
    (hp : ∀ d ∈ n.properDivisors, d.Deficient) (hc : n.primeFactors.card = 13)
    (he : 2 ≤ n.factorization 3) : ¬ (5 ∣ n ∧ 7 ∣ n ∧ 11 ∣ n) := by
  rintro ⟨h5, h7, h11⟩
  have h9 : 9 ∣ n := (Nat.prime_three.pow_dvd_iff_le_factorization (k := 2) ha.pos.ne').mpr he
  have d1 : 45 ∣ n := (by norm_num : Nat.Coprime 9 5).mul_dvd_of_dvd_of_dvd h9 h5
  have d2 : 315 ∣ n := (by norm_num : Nat.Coprime 45 7).mul_dvd_of_dvd_of_dvd d1 h7
  have d3 : 3465 ∣ n := (by norm_num : Nat.Coprime 315 11).mul_dvd_of_dvd_of_dvd d2 h11
  obtain ⟨s0, c0⟩ := sigma_three_pow 2 (by norm_num)
  obtain ⟨s1, c1⟩ := sigma_and_card_mul_prime (a := 9) (p := 5) (by norm_num) (by norm_num) (by norm_num)
  obtain ⟨s2, c2⟩ := sigma_and_card_mul_prime (a := 45) (p := 7) (by norm_num) (by norm_num) (by norm_num)
  obtain ⟨s3, c3⟩ := sigma_and_card_mul_prime (a := 315) (p := 11) (by norm_num) (by norm_num) (by norm_num)
  norm_num [sum_range_succ] at s0 s1 s2 s3 c0 c1 c2 c3
  exact reject_abundant_of_sigma ha hp hc (by norm_num) d3 (by omega) (by omega)

private lemma not_5_7_of_ge3 {n : ℕ} (ha : n.Abundant)
    (hp : ∀ d ∈ n.properDivisors, d.Deficient) (hc : n.primeFactors.card = 13)
    (he : 3 ≤ n.factorization 3) : ¬ (5 ∣ n ∧ 7 ∣ n) := by
  rintro ⟨h5, h7⟩
  have h27 : 27 ∣ n := (Nat.prime_three.pow_dvd_iff_le_factorization (k := 3) ha.pos.ne').mpr he
  have d1 : 135 ∣ n := (by norm_num : Nat.Coprime 27 5).mul_dvd_of_dvd_of_dvd h27 h5
  have d2 : 945 ∣ n := (by norm_num : Nat.Coprime 135 7).mul_dvd_of_dvd_of_dvd d1 h7
  obtain ⟨s0, c0⟩ := sigma_three_pow 3 (by norm_num)
  obtain ⟨s1, c1⟩ := sigma_and_card_mul_prime (a := 27) (p := 5) (by norm_num) (by norm_num) (by norm_num)
  obtain ⟨s2, c2⟩ := sigma_and_card_mul_prime (a := 135) (p := 7) (by norm_num) (by norm_num) (by norm_num)
  norm_num [sum_range_succ] at s0 s1 s2 c0 c1 c2
  exact reject_abundant_of_sigma ha hp hc (by norm_num) d2 (by omega) (by omega)

private lemma sigma_4455 : sigma 1 4455 = 8712 ∧ (4455 : ℕ).primeFactors.card ≤ 3 := by
  obtain ⟨s0, c0⟩ := sigma_three_pow 4 (by norm_num)
  obtain ⟨s1, c1⟩ := sigma_and_card_mul_prime (a := 81) (p := 5) (by norm_num) (by norm_num) (by norm_num)
  obtain ⟨s2, c2⟩ := sigma_and_card_mul_prime (a := 405) (p := 11) (by norm_num) (by norm_num) (by norm_num)
  norm_num [sum_range_succ] at s0 s1 s2 c0 c1 c2
  exact ⟨s2, by omega⟩

private lemma not_5_11_of_ge4 {n : ℕ} (hn : n < 10 ^ 21) (ho : Odd n) (ha : n.Abundant)
    (hp : ∀ d ∈ n.properDivisors, d.Deficient) (hc : n.primeFactors.card = 13)
    (he : 4 ≤ n.factorization 3) : ¬ (5 ∣ n ∧ 11 ∣ n) := by
  rintro ⟨h5, h11⟩
  have hn7 : ¬ 7 ∣ n := fun h7 => not_5_7_of_ge3 ha hp hc (by omega) ⟨h5, h7⟩
  have h81 : 81 ∣ n := (Nat.prime_three.pow_dvd_iff_le_factorization (k := 4) ha.pos.ne').mpr he
  have h405 : 405 ∣ n := (by norm_num : Nat.Coprime 81 5).mul_dvd_of_dvd_of_dvd h81 h5
  have h4455 : 4455 ∣ n := (by norm_num : Nat.Coprime 405 11).mul_dvd_of_dvd_of_dvd h405 h11
  obtain ⟨hs4455, hc4455⟩ := sigma_4455
  have reject_q {q : ℕ} (hq : q.Prime) (hq12 : 12 ≤ q) (hq43 : q ≤ 43) (hqd : q ∣ n) : False := by
    have hcop : Nat.Coprime 4455 q := by
      refine ((hq.coprime_iff_not_dvd).2 fun hd => ?_).symm
      have : q ∣ 81 * 55 := hd
      rcases hq.prime.dvd_mul.mp this with h1 | h2
      · have : q ∣ 3 ^ 4 := h1
        have := hq.dvd_of_dvd_pow this
        have := (Nat.prime_dvd_prime_iff_eq hq Nat.prime_three).mp this
        omega
      · rcases hq.prime.dvd_mul.mp (show q ∣ 5 * 11 from h2) with h5' | h11'
        · have := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp h5'; omega
        · have := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp h11'; omega
    obtain ⟨sq, cq⟩ := sigma_and_card_mul_prime (by norm_num) hq hcop
    rw [hs4455] at sq
    exact reject_abundant_of_sigma ha hp hc (mul_ne_zero (by norm_num) hq.ne_zero)
      (hcop.mul_dvd_of_dvd_of_dvd h4455 hqd) (by omega) (by omega)
  have h3m : 3 ∈ n.primeFactors := by
    rw [← Nat.support_factorization, Finsupp.mem_support_iff]; omega
  have h5m : 5 ∈ n.primeFactors.erase 3 :=
    mem_erase.mpr ⟨by decide, Nat.mem_primeFactors.mpr ⟨by norm_num, h5, ha.pos.ne'⟩⟩
  have h11m : 11 ∈ (n.primeFactors.erase 3).erase 5 :=
    mem_erase.mpr ⟨by decide, mem_erase.mpr ⟨by decide, Nat.mem_primeFactors.mpr ⟨by norm_num, h11, ha.pos.ne'⟩⟩⟩
  let S' := ((n.primeFactors.erase 3).erase 5).erase 11
  have hS'c : S'.card = 10 := by
    simp [S', card_erase_of_mem h11m, card_erase_of_mem h5m, card_erase_of_mem h3m, hc]
  let T : Finset ℕ := {47, 53, 59, 61, 67, 71, 73, 79, 83, 89}
  have hTc : T.card = 10 := by decide
  have hTp : (∏ p ∈ T, p) = 1816798556036292277 := by decide
  have hSlarge : ∀ p ∈ S' \ T, 89 ≤ p := by
    intro p hm
    obtain ⟨hs, ht⟩ := mem_sdiff.mp hm
    obtain ⟨ne11, hs2⟩ := mem_erase.mp hs
    obtain ⟨ne5, hs3⟩ := mem_erase.mp hs2
    obtain ⟨ne3, hpf⟩ := mem_erase.mp hs3
    have pr := Nat.prime_of_mem_primeFactors hpf
    have pd := Nat.dvd_of_mem_primeFactors hpf
    have ne2 : p ≠ 2 := fun e => ho.not_two_dvd_nat (e ▸ pd)
    have ne7 : p ≠ 7 := fun e => hn7 (e ▸ pd)
    by_contra! lt
    have h47 : 47 ≤ p := by
      by_contra! lt47
      have bounds : ∀ q : Fin 47, q.val.Prime → q.val ≠ 2 → q.val ≠ 3 →
          q.val ≠ 5 → q.val ≠ 7 → q.val ≠ 11 → 12 ≤ q.val ∧ q.val ≤ 43 := by decide
      obtain ⟨h12, h43⟩ := bounds ⟨p, lt47⟩ pr ne2 ne3 ne5 ne7 ne11
      exact reject_q pr h12 h43 pd
    have census : ∀ q : Fin 89, q.val.Prime → 47 ≤ q.val → q.val ∈ T := by decide
    exact ht (census ⟨p, lt⟩ pr h47)
  have hlow := prod_ge_of_cap (hTc.trans hS'c.symm) (by decide) hSlarge
  rw [hTp] at hlow
  let S := n.primeFactors.erase 3
  have hS511 : (∏ p ∈ S', p) * 5 * 11 = ∏ p ∈ S, p := by
    have e1 : (∏ p ∈ S', p) * 11 = ∏ p ∈ (S.erase 5), p := Finset.prod_erase_mul _ _ h11m
    have e2 : (∏ p ∈ S.erase 5, p) * 5 = ∏ p ∈ S, p := Finset.prod_erase_mul _ _ h5m
    linarith [e1, e2]
  have hpow : (3 : ℕ) ^ 4 ≤ 3 ^ n.factorization 3 := Nat.pow_le_pow_right (by decide) he
  have hle := prod_subset_mul_three_pow_le ha.pos.ne' h3m S Subset.rfl
  have hmul : (1816798556036292277 * 5 * 11) * 3 ^ 4 ≤ (∏ p ∈ S, p) * 3 ^ n.factorization 3 := by
    rw [← hS511]
    exact Nat.mul_le_mul (Nat.mul_le_mul_right 11 (Nat.mul_le_mul_right 5 hlow)) hpow
  omega

private lemma not_7_11_13_of_ge6 {n : ℕ} (ha : n.Abundant)
    (hp : ∀ d ∈ n.properDivisors, d.Deficient) (hc : n.primeFactors.card = 13)
    (he : 6 ≤ n.factorization 3) : ¬ (7 ∣ n ∧ 11 ∣ n ∧ 13 ∣ n) := by
  rintro ⟨h7, h11, h13⟩
  have h729 : 729 ∣ n := (Nat.prime_three.pow_dvd_iff_le_factorization (k := 6) ha.pos.ne').mpr he
  have d1 : 5103 ∣ n := (by norm_num : Nat.Coprime 729 7).mul_dvd_of_dvd_of_dvd h729 h7
  have d2 : 56133 ∣ n := (by norm_num : Nat.Coprime 5103 11).mul_dvd_of_dvd_of_dvd d1 h11
  have d3 : 729729 ∣ n := (by norm_num : Nat.Coprime 56133 13).mul_dvd_of_dvd_of_dvd d2 h13
  obtain ⟨s0, c0⟩ := sigma_three_pow 6 (by norm_num)
  obtain ⟨s1, c1⟩ := sigma_and_card_mul_prime (a := 729) (p := 7) (by norm_num) (by norm_num) (by norm_num)
  obtain ⟨s2, c2⟩ := sigma_and_card_mul_prime (a := 5103) (p := 11) (by norm_num) (by norm_num) (by norm_num)
  obtain ⟨s3, c3⟩ := sigma_and_card_mul_prime (a := 56133) (p := 13) (by norm_num) (by norm_num) (by norm_num)
  norm_num [sum_range_succ] at s0 s1 s2 s3 c0 c1 c2 c3
  exact reject_abundant_of_sigma ha hp hc (by norm_num) d3 (by omega) (by omega)

private lemma three_exponent_le_eight {n : ℕ} (hn : n < 10 ^ 21) (ho : Odd n)
    (ha : n.Abundant) (hp : ∀ d ∈ n.properDivisors, d.Deficient)
    (hc : n.primeFactors.card = 13) : n.factorization 3 ≤ 8 := by
  by_contra! he9
  have h3m : 3 ∈ n.primeFactors := by
    rw [← Nat.support_factorization, Finsupp.mem_support_iff]; omega
  let S := n.primeFactors.erase 3
  have hSc : S.card = 12 := by simp [S, card_erase_of_mem h3m, hc]
  have hpow : (3 : ℕ) ^ 9 ≤ 3 ^ n.factorization 3 := Nat.pow_le_pow_right (by decide) he9
  have hle := prod_subset_mul_three_pow_le ha.pos.ne' h3m S Subset.rfl
  by_cases h5 : 5 ∣ n
  · have hn7 : ¬ 7 ∣ n := fun h7 => not_5_7_of_ge3 ha hp hc (by omega) ⟨h5, h7⟩
    have hn11 : ¬ 11 ∣ n := fun h11 => not_5_11_of_ge4 hn ho ha hp hc (by omega) ⟨h5, h11⟩
    let T : Finset ℕ := {5, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53}
    have hTc : T.card = 12 := by decide
    have hTp : (∏ p ∈ T, p) = 70539304063181915 := by decide
    have hSlarge : ∀ p ∈ S \ T, 53 ≤ p := by
      intro p hm
      obtain ⟨hs, ht⟩ := mem_sdiff.mp hm
      obtain ⟨ne3, hpf⟩ := mem_erase.mp hs
      have pr := Nat.prime_of_mem_primeFactors hpf
      have pd := Nat.dvd_of_mem_primeFactors hpf
      have ne2 : p ≠ 2 := fun e => ho.not_two_dvd_nat (e ▸ pd)
      have ne7 : p ≠ 7 := fun e => hn7 (e ▸ pd)
      have ne11 : p ≠ 11 := fun e => hn11 (e ▸ pd)
      by_contra! lt
      have census : ∀ q : Fin 53, q.val.Prime → q.val ≠ 2 → q.val ≠ 3 →
          q.val ≠ 7 → q.val ≠ 11 → q.val ∈ T := by decide
      exact ht (census ⟨p, lt⟩ pr ne2 ne3 ne7 ne11)
    have hlow := prod_ge_of_cap (hTc.trans hSc.symm) (by decide) hSlarge
    rw [hTp] at hlow
    have hmul := Nat.mul_le_mul hlow hpow
    omega
  · have hmiss : ¬ 7 ∣ n ∨ ¬ 11 ∣ n ∨ ¬ 13 ∣ n := by
      by_contra! hall
      exact not_7_11_13_of_ge6 ha hp hc (by omega) hall
    rcases hmiss with hn7 | hn11 | hn13
    · let T7 : Finset ℕ := {11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53}
      have hTc : T7.card = 12 := by decide
      have hTp : (∏ p ∈ T7, p) = 155186468939000213 := by decide
      have hSlarge : ∀ p ∈ S \ T7, 53 ≤ p := by
        intro p hm
        obtain ⟨hs, ht⟩ := mem_sdiff.mp hm
        obtain ⟨ne3, hpf⟩ := mem_erase.mp hs
        have pr := Nat.prime_of_mem_primeFactors hpf
        have pd := Nat.dvd_of_mem_primeFactors hpf
        have ne2 : p ≠ 2 := fun e => ho.not_two_dvd_nat (e ▸ pd)
        have ne5 : p ≠ 5 := fun e => h5 (e ▸ pd)
        have ne7 : p ≠ 7 := fun e => hn7 (e ▸ pd)
        by_contra! lt
        have census : ∀ q : Fin 53, q.val.Prime → q.val ≠ 2 → q.val ≠ 3 →
            q.val ≠ 5 → q.val ≠ 7 → q.val ∈ T7 := by decide
        exact ht (census ⟨p, lt⟩ pr ne2 ne3 ne5 ne7)
      have hlow := prod_ge_of_cap (hTc.trans hSc.symm) (by decide) hSlarge
      rw [hTp] at hlow
      have hmul := Nat.mul_le_mul hlow hpow
      omega
    · let T11 : Finset ℕ := {7, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53}
      have hTc : T11.card = 12 := by decide
      have hTp : (∏ p ∈ T11, p) = 98755025688454681 := by decide
      have hSlarge : ∀ p ∈ S \ T11, 53 ≤ p := by
        intro p hm
        obtain ⟨hs, ht⟩ := mem_sdiff.mp hm
        obtain ⟨ne3, hpf⟩ := mem_erase.mp hs
        have pr := Nat.prime_of_mem_primeFactors hpf
        have pd := Nat.dvd_of_mem_primeFactors hpf
        have ne2 : p ≠ 2 := fun e => ho.not_two_dvd_nat (e ▸ pd)
        have ne5 : p ≠ 5 := fun e => h5 (e ▸ pd)
        have ne11 : p ≠ 11 := fun e => hn11 (e ▸ pd)
        by_contra! lt
        have census : ∀ q : Fin 53, q.val.Prime → q.val ≠ 2 → q.val ≠ 3 →
            q.val ≠ 5 → q.val ≠ 11 → q.val ∈ T11 := by decide
        exact ht (census ⟨p, lt⟩ pr ne2 ne3 ne5 ne11)
      have hlow := prod_ge_of_cap (hTc.trans hSc.symm) (by decide) hSlarge
      rw [hTp] at hlow
      have hmul := Nat.mul_le_mul hlow hpow
      omega
    · let T : Finset ℕ := {7, 11, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53}
      have hTc : T.card = 12 := by decide
      have hTp : (∏ p ∈ T, p) = 83561944813307807 := by decide
      have hSlarge : ∀ p ∈ S \ T, 53 ≤ p := by
        intro p hm
        obtain ⟨hs, ht⟩ := mem_sdiff.mp hm
        obtain ⟨ne3, hpf⟩ := mem_erase.mp hs
        have pr := Nat.prime_of_mem_primeFactors hpf
        have pd := Nat.dvd_of_mem_primeFactors hpf
        have ne2 : p ≠ 2 := fun e => ho.not_two_dvd_nat (e ▸ pd)
        have ne5 : p ≠ 5 := fun e => h5 (e ▸ pd)
        have ne13 : p ≠ 13 := fun e => hn13 (e ▸ pd)
        by_contra! lt
        have census : ∀ q : Fin 53, q.val.Prime → q.val ≠ 2 → q.val ≠ 3 →
            q.val ≠ 5 → q.val ≠ 13 → q.val ∈ T := by decide
        exact ht (census ⟨p, lt⟩ pr ne2 ne3 ne5 ne13)
      have hlow := prod_ge_of_cap (hTc.trans hSc.symm) (by decide) hSlarge
      rw [hTp] at hlow
      have hmul := Nat.mul_le_mul hlow hpow
      omega

def H1 : Prop :=
  ∀ n < 10 ^ 21, Odd n → n.Abundant → (∀ d ∈ n.properDivisors, d.Deficient) →
    n.primeFactors.card = 13 → n.factorization 3 = 1 →
    ¬ (5 ∣ n ∧ 7 ∣ n ∧ 11 ∣ n ∧ 13 ∣ n) → n.Pseudoperfect

def H2 : Prop :=
  ∀ n < 10 ^ 21, Odd n → n.Abundant → (∀ d ∈ n.properDivisors, d.Deficient) →
    n.primeFactors.card = 13 → n.factorization 3 = 2 →
    ¬ (5 ∣ n ∧ 7 ∣ n ∧ 11 ∣ n) → n.Pseudoperfect

def H3 : Prop :=
  ∀ n < 10 ^ 21, Odd n → n.Abundant → (∀ d ∈ n.properDivisors, d.Deficient) →
    n.primeFactors.card = 13 → (n.factorization 3 = 3 ∨ n.factorization 3 = 4) →
    ¬ (5 ∣ n ∧ 7 ∣ n) → (n.factorization 3 = 4 → ¬ (5 ∣ n ∧ 11 ∣ n)) → n.Pseudoperfect

def H4 : Prop :=
  ∀ n < 10 ^ 21, Odd n → n.Abundant → (∀ d ∈ n.properDivisors, d.Deficient) →
    n.primeFactors.card = 13 → 5 ≤ n.factorization 3 → n.factorization 3 ≤ 8 →
    ¬ (5 ∣ n ∧ 7 ∣ n) → ¬ (5 ∣ n ∧ 11 ∣ n) →
    (6 ≤ n.factorization 3 → ¬ (7 ∣ n ∧ 11 ∣ n ∧ 13 ∣ n)) → n.Pseudoperfect

theorem main : H1 → H2 → H3 → H4 →
    OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H4_R1.H4 := by
  intro h1 h2 h34 h58 n hn ho ha hp h3 hc
  have hpos : 0 < n.factorization 3 := Nat.prime_three.factorization_pos_of_dvd ha.pos.ne' h3
  have hle8 : n.factorization 3 ≤ 8 := three_exponent_le_eight hn ho ha hp hc
  have cases : n.factorization 3 = 1 ∨ n.factorization 3 = 2 ∨
      (n.factorization 3 = 3 ∨ n.factorization 3 = 4) ∨ 5 ≤ n.factorization 3 := by omega
  rcases cases with e1 | e2 | e34 | e5
  · exact h1 n hn ho ha hp hc e1 (not_5_7_11_13 ha hp hc h3)
  · exact h2 n hn ho ha hp hc e2 (not_5_7_11_of_ge2 ha hp hc (by omega))
  · exact h34 n hn ho ha hp hc e34
      (not_5_7_of_ge3 ha hp hc (by omega))
      (fun e4 => not_5_11_of_ge4 hn ho ha hp hc (by omega))
  · exact h58 n hn ho ha hp hc e5 hle8
      (not_5_7_of_ge3 ha hp hc (by omega))
      (not_5_11_of_ge4 hn ho ha hp hc (by omega))
      (fun e6 => not_7_11_13_of_ge6 ha hp hc e6)

end OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H4_R1_H4_R1
