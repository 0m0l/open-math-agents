import OMAReductions.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H4_R1_H1_R3_H2_R1
import Mathlib

/-!
Step Erdos470.erdos_470.variants.odd_weird_10_pow_21.R1.H1.R2.H4.R1.H1.R3.H2.R1.H1.

No such n exists. Write n = 3 m with 3 not dividing m. Then m has nine prime factors, all at
least 13, and sigma(n) = 4 sigma(m). The multiplicative bound sigma(m) prod (p - 1) < m prod p
(over the prime factors p of m) and a finite check show that four thirds times prod p/(p - 1) is
below 2 for any nine primes from 13 upward (the worst case, 13 to 43, gives about 1.955), so n
cannot be abundant. The multiplicative bound and the large-prime replacement are adapted from
the reduction file of the step R1.H2.R1 in this tree (credited there to woshuajolk and mejiasd3v).
-/

namespace OMA.Scout21E470NinePrimes

open ArithmeticFunction Finset

lemma sigma_prime_pow_mul_pred_add_one {p : ℕ} (hp : p.Prime) (a : ℕ) :
    sigma 1 (p ^ a) * (p - 1) + 1 = p ^ (a + 1) := by
  rw [sigma_one_apply_prime_pow hp]
  have h := geom_sum_mul_add (p - 1) (a + 1)
  have hp1 : p - 1 + 1 = p := Nat.sub_add_cancel hp.one_lt.le
  rw [hp1] at h
  exact h

theorem sigma_mul_prod_pred_lt (n : ℕ) (hn : 2 ≤ n) :
    sigma 1 n * ∏ p ∈ n.primeFactors, (p - 1) < n * ∏ p ∈ n.primeFactors, p := by
  have hn0 : n ≠ 0 := by omega
  have hσ : sigma 1 n = ∏ p ∈ n.primeFactors, sigma 1 (p ^ n.factorization p) := by
    rw [isMultiplicative_sigma.multiplicative_factorization _ hn0, Finsupp.prod,
      Nat.support_factorization]
  have hnprod : n = ∏ p ∈ n.primeFactors, p ^ n.factorization p := by
    conv_lhs => rw [← Nat.prod_factorization_pow_eq_self hn0]
    rw [Finsupp.prod, Nat.support_factorization]
  have hne : n.primeFactors.Nonempty := Nat.nonempty_primeFactors.mpr (by omega)
  calc sigma 1 n * ∏ p ∈ n.primeFactors, (p - 1)
      = ∏ p ∈ n.primeFactors, (sigma 1 (p ^ n.factorization p) * (p - 1)) := by
        rw [hσ, Finset.prod_mul_distrib]
    _ < ∏ p ∈ n.primeFactors, (p ^ n.factorization p * p) := by
        apply Finset.prod_lt_prod_of_nonempty
        · intro p hp
          have hpp := Nat.prime_of_mem_primeFactors hp
          have h := sigma_prime_pow_mul_pred_add_one hpp (n.factorization p)
          have h2 : 2 ≤ p ^ (n.factorization p + 1) :=
            le_trans hpp.two_le (Nat.le_self_pow (by omega) p)
          omega
        · intro p hp
          have hpp := Nat.prime_of_mem_primeFactors hp
          have h := sigma_prime_pow_mul_pred_add_one hpp (n.factorization p)
          rw [pow_succ] at h
          omega
        · exact hne
    _ = (∏ p ∈ n.primeFactors, p ^ n.factorization p) * ∏ p ∈ n.primeFactors, p := by
        rw [Finset.prod_mul_distrib]
    _ = n * ∏ p ∈ n.primeFactors, p := by rw [← hnprod]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 5000000 in
lemma finite_check :
    ∀ A ∈ ({13, 17, 19, 23, 29, 31, 37, 41, 43} : Finset ℕ).powerset,
      2 * (∏ p ∈ A, p) * 47 ^ (9 - A.card) ≤ 3 * (∏ p ∈ A, (p - 1)) * 46 ^ (9 - A.card) := by
  decide

lemma large_prime_product_bound (B : Finset ℕ) (hB : ∀ p ∈ B, 47 ≤ p) :
    (∏ p ∈ B, p) * 46 ^ B.card ≤ (∏ p ∈ B, (p - 1)) * 47 ^ B.card := by
  calc (∏ p ∈ B, p) * 46 ^ B.card = ∏ p ∈ B, (p * 46) := by
        simp [Finset.prod_mul_distrib]
    _ ≤ ∏ p ∈ B, ((p - 1) * 47) := by
        apply Finset.prod_le_prod
        · intro p _; exact Nat.zero_le _
        · intro p hp; have := hB p hp; omega
    _ = (∏ p ∈ B, (p - 1)) * 47 ^ B.card := by simp [Finset.prod_mul_distrib]

theorem nine_primes_bound (S : Finset ℕ) (hS : ∀ p ∈ S, p.Prime ∧ 13 ≤ p) (hc : S.card = 9) :
    2 * ∏ p ∈ S, p ≤ 3 * ∏ p ∈ S, (p - 1) := by
  let A := S.filter (fun p => p ≤ 46)
  let B := S.filter (fun p => ¬ p ≤ 46)
  have hsplit : ∀ f : ℕ → ℕ, (∏ p ∈ A, f p) * (∏ p ∈ B, f p) = ∏ p ∈ S, f p :=
    fun f => Finset.prod_filter_mul_prod_filter_not S (fun p => p ≤ 46) f
  have card_split : A.card + B.card = S.card := Finset.card_filter_add_card_filter_not _
  have hA : A ⊆ {13, 17, 19, 23, 29, 31, 37, 41, 43} := by
    intro p hp
    obtain ⟨hpS, hp46⟩ := Finset.mem_filter.mp hp
    obtain ⟨hpp, hp13⟩ := hS p hpS
    interval_cases p <;> first | decide | norm_num at hpp
  have hB : ∀ p ∈ B, 47 ≤ p := by
    intro p hp
    have := (Finset.mem_filter.mp hp).2
    omega
  have hfin := finite_check A (Finset.mem_powerset.mpr hA)
  have hBc : 9 - A.card = B.card := by omega
  rw [hBc] at hfin
  have hlarge := large_prime_product_bound B hB
  rw [← hsplit, ← hsplit]
  have hY : 0 < 46 ^ B.card := by positivity
  apply Nat.le_of_mul_le_mul_right (c := 46 ^ B.card) _ hY
  calc 2 * ((∏ p ∈ A, p) * ∏ p ∈ B, p) * 46 ^ B.card
      = 2 * (∏ p ∈ A, p) * ((∏ p ∈ B, p) * 46 ^ B.card) := by ring
    _ ≤ 2 * (∏ p ∈ A, p) * ((∏ p ∈ B, (p - 1)) * 47 ^ B.card) :=
        Nat.mul_le_mul_left _ hlarge
    _ = (2 * (∏ p ∈ A, p) * 47 ^ B.card) * ∏ p ∈ B, (p - 1) := by ring
    _ ≤ (3 * (∏ p ∈ A, (p - 1)) * 46 ^ B.card) * ∏ p ∈ B, (p - 1) :=
        Nat.mul_le_mul_right _ hfin
    _ = 3 * ((∏ p ∈ A, (p - 1)) * ∏ p ∈ B, (p - 1)) * 46 ^ B.card := by ring

theorem vacuous : OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H4_R1_H1_R3_H2_R1.H1 := by
  intro n hn ho ha hpd h3 hc h9 hsmall
  obtain ⟨h5, h7, h11⟩ := hsmall
  exfalso
  obtain ⟨m, rfl⟩ := h3
  have hcop : Nat.Coprime 3 m := (Nat.Prime.coprime_iff_not_dvd Nat.prime_three).mpr
    (fun h => h9 (by obtain ⟨k, rfl⟩ := h; exact ⟨k, by ring⟩))
  have hn0 : 3 * m ≠ 0 := ha.pos.ne'
  have hm0 : m ≠ 0 := by omega
  have hsig : sigma 1 (3 * m) = 4 * sigma 1 m := by
    rw [isMultiplicative_sigma.map_mul_of_coprime hcop]
    congr 1
  have habund : 2 * (3 * m) < sigma 1 (3 * m) := by
    have h := ha
    unfold Nat.Abundant at h
    rw [sigma_one_apply, Nat.sum_divisors_eq_sum_properDivisors_add_self]
    omega
  have hcardm : m.primeFactors.card = 9 := by
    rw [Nat.primeFactors_mul (by norm_num) hm0, Nat.prime_three.primeFactors,
      Finset.card_union_of_disjoint (by
        rw [Finset.disjoint_singleton_left]
        intro h
        exact (Nat.Prime.coprime_iff_not_dvd Nat.prime_three).mp hcop
          (Nat.dvd_of_mem_primeFactors h))] at hc
    simp at hc
    omega
  have hge : ∀ p ∈ m.primeFactors, p.Prime ∧ 13 ≤ p := by
    intro p hp
    have hpp := Nat.prime_of_mem_primeFactors hp
    have hpm := Nat.dvd_of_mem_primeFactors hp
    have hpn : p ∣ 3 * m := Dvd.dvd.mul_left hpm 3
    have hodd : Odd p := ho.of_dvd_nat hpn
    refine ⟨hpp, Nat.le_of_not_lt fun hlt => ?_⟩
    have h2 := hpp.two_le
    interval_cases p
    · exact absurd hodd (by decide)
    · exact (Nat.Prime.coprime_iff_not_dvd Nat.prime_three).mp hcop hpm
    · exact absurd hodd (by decide)
    · exact h5 hpn
    · exact absurd hodd (by decide)
    · exact h7 hpn
    · exact absurd hodd (by decide)
    · exact absurd hpp (by norm_num)
    · exact absurd hodd (by decide)
    · exact h11 hpn
    · exact absurd hodd (by decide)
  have hm2 : 2 ≤ m := by
    by_contra h
    have : m = 1 := by omega
    subst this
    simp at hcardm
  have hkey := nine_primes_bound m.primeFactors hge hcardm
  have hmul := sigma_mul_prod_pred_lt m hm2
  have hs : 3 * m < 2 * sigma 1 m := by omega
  have e1 := Nat.mul_le_mul_right (∏ p ∈ m.primeFactors, (p - 1)) hs.le
  have e2 := Nat.mul_le_mul_left m hkey
  nlinarith [e1, e2, hmul]

end OMA.Scout21E470NinePrimes

theorem OMA.solution : OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H4_R1_H1_R3_H2_R1.H1 := OMA.Scout21E470NinePrimes.vacuous
