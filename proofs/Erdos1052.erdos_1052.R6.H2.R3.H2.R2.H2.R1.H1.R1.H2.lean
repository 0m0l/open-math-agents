import OMAReductions.R_Erdos1052_erdos_1052_R6_H2_R3_H2_R2_H2_R1_H1_R1
import Mathlib

open scoped BigOperators Classical
open Finset

private lemma prod_factorization_dvd (n : ℕ) (hn : n ≠ 0) (S : Finset ℕ)
    (hS : S ⊆ n.primeFactors) :
    (∏ p ∈ S, p ^ n.factorization p) ∣ n := by
  have h := Finset.prod_dvd_prod_of_subset S n.primeFactors
    (fun p => p ^ n.factorization p) hS
  rwa [(Nat.prod_primeFactors_pow_factorization hn).symm] at h

private lemma prod_sdiff_mul_prod (n : ℕ) (hn : n ≠ 0) (S : Finset ℕ)
    (hS : S ⊆ n.primeFactors) :
    (∏ p ∈ n.primeFactors \ S, p ^ n.factorization p) *
      (∏ p ∈ S, p ^ n.factorization p) = n := by
  rw [Finset.prod_sdiff hS]
  exact (Nat.prod_primeFactors_pow_factorization hn).symm

private lemma coprime_prod_sdiff (n : ℕ) (S : Finset ℕ)
    (hS : S ⊆ n.primeFactors) :
    Nat.Coprime (∏ p ∈ S, p ^ n.factorization p)
      (∏ p ∈ n.primeFactors \ S, p ^ n.factorization p) := by
  rw [Nat.coprime_prod_left_iff]
  intro p hp
  rw [Nat.coprime_prod_right_iff]
  intro q hq
  have hps : p ∈ n.primeFactors := hS hp
  have hqs : q ∈ n.primeFactors := (Finset.mem_sdiff.mp hq).1
  have hqnot : q ∉ S := (Finset.mem_sdiff.mp hq).2
  have hpq : p ≠ q := by
    intro h
    exact hqnot (h ▸ hp)
  exact Nat.Coprime.pow _ _ ((Nat.coprime_primes
    (Nat.prime_of_mem_primeFactors hps)
    (Nat.prime_of_mem_primeFactors hqs)).mpr hpq)

private lemma prod_factorization_div (n : ℕ) (hn : 0 < n) (S : Finset ℕ)
    (hS : S ⊆ n.primeFactors) :
    n / (∏ p ∈ S, p ^ n.factorization p) =
      ∏ p ∈ n.primeFactors \ S, p ^ n.factorization p := by
  have hdpos : 0 < ∏ p ∈ S, p ^ n.factorization p :=
    Finset.prod_pos fun p hp =>
      pow_pos (Nat.prime_of_mem_primeFactors (hS hp)).pos _
  have hdc : (∏ p ∈ n.primeFactors \ S, p ^ n.factorization p) *
      (∏ p ∈ S, p ^ n.factorization p) = n :=
    prod_sdiff_mul_prod n hn.ne' S hS
  exact Nat.div_eq_of_eq_mul_left hdpos hdc.symm

private lemma factorization_prod_subset (n : ℕ) (S : Finset ℕ)
    (hS : S ⊆ n.primeFactors) (p : ℕ) :
    (∏ q ∈ S, q ^ n.factorization q).factorization p =
      if p ∈ S then n.factorization p else 0 := by
  classical
  rw [Nat.factorization_prod_apply]
  · trans ∑ q ∈ S, (if q = p then n.factorization q else 0)
    · apply Finset.sum_congr rfl
      intro q hq
      rw [(Nat.prime_of_mem_primeFactors (hS hq)).factorization_pow]
      simp [Finsupp.single_apply]
    · by_cases hpS : p ∈ S
      · rw [Finset.sum_eq_single p]
        · simp [hpS]
        · intro q hq hqp
          simp [hqp]
        · intro hpnot
          exact absurd hpS hpnot
      · rw [Finset.sum_eq_zero]
        · simp [hpS]
        · intro q hq
          have hqp : q ≠ p := fun h => hpS (h ▸ hq)
          simp [hqp]
  · intro q hq
    exact pow_ne_zero _ (Nat.prime_of_mem_primeFactors (hS hq)).ne_zero

private lemma prod_factorization_inj (n : ℕ) (hn : n ≠ 0) {S T : Finset ℕ}
    (hS : S ⊆ n.primeFactors) (hT : T ⊆ n.primeFactors)
    (hST : (∏ p ∈ S, p ^ n.factorization p) =
      (∏ p ∈ T, p ^ n.factorization p)) : S = T := by
  classical
  ext p
  by_cases hp : p ∈ n.primeFactors
  · have hpos : n.factorization p ≠ 0 :=
      (Nat.prime_of_mem_primeFactors hp).factorization_pos_of_dvd hn
        (Nat.dvd_of_mem_primeFactors hp) |>.ne'
    have hval : (∏ q ∈ S, q ^ n.factorization q).factorization p =
        (∏ q ∈ T, q ^ n.factorization q).factorization p := by rw [hST]
    rw [factorization_prod_subset n S hS p, factorization_prod_subset n T hT p] at hval
    by_cases hpS : p ∈ S
    · have hpT : p ∈ T := by
        by_contra hnot
        simp [hpS, hnot] at hval
        exact hpos hval
      simp [hpS, hpT]
    · have hpT : p ∉ T := by
        intro hmem
        simp [hpS, hmem] at hval
        exact hpos hval.symm
      simp [hpS, hpT]
  · constructor
    · intro hmem
      exact absurd (hS hmem) hp
    · intro hmem
      exact absurd (hT hmem) hp

private lemma prod_factorization_mem_unitary (n : ℕ) (hn : 0 < n) (S : Finset ℕ)
    (hS : S ⊆ n.primeFactors) :
    (∏ p ∈ S, p ^ n.factorization p) ∈
      n.divisors.filter (fun d => Nat.Coprime d (n / d)) := by
  refine Finset.mem_filter.mpr ⟨?_, ?_⟩
  · exact Nat.mem_divisors.mpr ⟨prod_factorization_dvd n hn.ne' S hS, hn.ne'⟩
  · rw [prod_factorization_div n hn S hS]
    exact coprime_prod_sdiff n S hS

private lemma eq_prod_factorization_of_mem_unitary (n : ℕ) (hn : 0 < n) {d : ℕ}
    (hd : d ∈ n.divisors.filter (fun e => Nat.Coprime e (n / e))) :
    d = ∏ p ∈ d.primeFactors, p ^ n.factorization p := by
  have hdvd : d ∣ n := (Nat.mem_divisors.mp (Finset.mem_filter.mp hd).1).1
  have hd0 : d ≠ 0 := by
    intro h0
    rw [h0] at hdvd
    exact hn.ne' (Nat.zero_dvd.mp hdvd)
  have hcop : Nat.Coprime d (n / d) := (Finset.mem_filter.mp hd).2
  have hdk : d * (n / d) = n := Nat.mul_div_cancel' hdvd
  have hk0 : n / d ≠ 0 := by
    intro hk
    rw [hk, mul_zero] at hdk
    exact hn.ne' hdk.symm
  have hexp : ∀ p ∈ d.primeFactors, d.factorization p = n.factorization p := by
    intro p hp
    have hpd : p ∣ d := Nat.dvd_of_mem_primeFactors hp
    have hpnot : ¬ p ∣ n / d := by
      intro hpk
      have hpg : p ∣ Nat.gcd d (n / d) := Nat.dvd_gcd hpd hpk
      rw [hcop.gcd_eq_one] at hpg
      exact (Nat.prime_of_mem_primeFactors hp).ne_one (Nat.dvd_one.mp hpg)
    have hmult : (d * (n / d)).factorization p =
        d.factorization p + (n / d).factorization p := by
      rw [Nat.factorization_mul hd0 hk0]
      rfl
    rw [hdk] at hmult
    simp only [Nat.factorization_eq_zero_of_not_dvd hpnot, add_zero] at hmult
    exact hmult.symm
  calc
    d = ∏ p ∈ d.primeFactors, p ^ d.factorization p :=
      Nat.prod_primeFactors_pow_factorization hd0
    _ = ∏ p ∈ d.primeFactors, p ^ n.factorization p := by
      apply Finset.prod_congr rfl
      intro p hp
      rw [hexp p hp]

private lemma sum_unitary (n : ℕ) (hn : 0 < n) :
    (∑ d ∈ n.divisors.filter (fun d => Nat.Coprime d (n / d)), d) =
      ∏ p ∈ n.primeFactors, (1 + p ^ n.factorization p) := by
  classical
  rw [Finset.prod_one_add]
  refine (Finset.sum_bij (fun S _ => ∏ p ∈ S, p ^ n.factorization p)
    ?_ ?_ ?_ ?_).symm
  · intro S hS
    exact prod_factorization_mem_unitary n hn S (Finset.mem_powerset.mp hS)
  · intro S hS T hT hST
    exact prod_factorization_inj n hn.ne'
      (Finset.mem_powerset.mp hS) (Finset.mem_powerset.mp hT) hST
  · intro d hd
    refine ⟨d.primeFactors, ?_, ?_⟩
    · have hdvd : d ∣ n :=
        (Nat.mem_divisors.mp (Finset.mem_filter.mp hd).1).1
      exact Finset.mem_powerset.mpr (Nat.primeFactors_mono hdvd hn.ne')
    · exact (eq_prod_factorization_of_mem_unitary n hn hd).symm
  · intro S hS
    rfl

private lemma properUnitaryDivisors_eq_erase (n : ℕ) (hn : 0 < n) :
    Erdos1052.properUnitaryDivisors n =
      (n.divisors.filter (fun d => Nat.Coprime d (n / d))).erase n := by
  classical
  ext d
  simp only [Erdos1052.properUnitaryDivisors, Finset.mem_filter,
    Finset.mem_Ico, Nat.mem_divisors, Finset.mem_erase]
  constructor
  · rintro ⟨⟨h1, hlt⟩, hdvd, hcop⟩
    exact ⟨fun h => by rw [h] at hlt; exact lt_irrefl n hlt,
      ⟨hdvd, hn.ne'⟩, hcop⟩
  · rintro ⟨hne, ⟨hdvd, -⟩, hcop⟩
    have hpos : 0 < d := by
      by_contra h0
      have hdz : d = 0 := by omega
      rw [hdz] at hdvd
      exact hn.ne' (Nat.zero_dvd.mp hdvd)
    have hle : d ≤ n := Nat.le_of_dvd hn hdvd
    exact ⟨⟨hpos, lt_of_le_of_ne hle hne⟩, hdvd, hcop⟩

theorem OMA.solution :
    OMA.R_Erdos1052_erdos_1052_R6_H2_R3_H2_R2_H2_R1_H1_R1.H2 := by
  intro n hn1
  by_cases hn0 : n = 0
  · subst n
    simp [Erdos1052.IsUnitaryPerfect]
  · have hn : 0 < n := Nat.pos_of_ne_zero hn0
    have hunit := sum_unitary n hn
    have hproper := properUnitaryDivisors_eq_erase n hn
    have hnmem : n ∈ n.divisors.filter (fun d => Nat.Coprime d (n / d)) := by
      refine Finset.mem_filter.mpr ⟨Nat.mem_divisors.mpr ⟨dvd_refl n, hn.ne'⟩, ?_⟩
      rw [Nat.div_self hn]
      exact Nat.coprime_one_right n
    have herase : (∑ d ∈
        (n.divisors.filter (fun d => Nat.Coprime d (n / d))).erase n, d) + n =
        ∑ d ∈ n.divisors.filter (fun d => Nat.Coprime d (n / d)), d :=
      Finset.sum_erase_add _ _ hnmem
    constructor
    · intro h
      rw [Erdos1052.IsUnitaryPerfect] at h
      obtain ⟨hsum, hpos⟩ := h
      refine ⟨hpos, ?_⟩
      rw [← hunit, ← herase]
      have hprop : (∑ d ∈ Erdos1052.properUnitaryDivisors n, d) = n := hsum
      rw [hproper] at hprop
      rw [hprop]
      ring
    · intro h
      obtain ⟨hpos, hprod⟩ := h
      refine ⟨?_, hpos⟩
      rw [hproper]
      have hU : (∑ d ∈ n.divisors.filter
          (fun d => Nat.Coprime d (n / d)), d) = 2 * n := by
        rw [hunit]
        exact hprod
      rw [← herase] at hU
      omega
