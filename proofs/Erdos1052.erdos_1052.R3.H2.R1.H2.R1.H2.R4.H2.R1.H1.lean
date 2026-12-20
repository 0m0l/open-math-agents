import OMAReductions.R_Erdos1052_erdos_1052_R3_H2_R1_H2_R1_H2_R4_H2_R1
import Mathlib

open Nat Finset
-- Step Erdos1052.erdos_1052.R3.H2.R1.H2.R1.H2.R4.H2.R1.H1: hypothesis H1 of reduction Erdos1052.erdos_1052.R3.H2.R1.H2.R1.H2.R4.H2.R1
-- Credit: @weed1231
-- The unitary divisor sum lemmas below (renamed wb1052_*) are copied from the merged reduction
-- Erdos1052.erdos_1052.R3.H2.R2 (credit Salofe).

theorem wb1052_sum_all (n : ℕ) (hn : 0 < n) :
    ∑ d ∈ n.divisors.filter (fun d => d.Coprime (n / d)), d
      = (∑ i ∈ Erdos1052.properUnitaryDivisors n, i) + n := by
  have hset : n.divisors.filter (fun d => d.Coprime (n / d))
      = insert n (Erdos1052.properUnitaryDivisors n) := by
    ext d
    simp only [Finset.mem_filter, mem_divisors, Finset.mem_insert,
      Erdos1052.properUnitaryDivisors, Finset.mem_Ico]
    constructor
    · rintro ⟨⟨hd, -⟩, hc⟩
      rcases (le_of_dvd hn hd).lt_or_eq with h | h
      · right; exact ⟨⟨pos_of_dvd_of_pos hd hn, h⟩, hd, hc⟩
      · left; exact h
    · rintro (rfl | ⟨⟨_, _⟩, hd, hc⟩)
      · refine ⟨⟨dvd_rfl, hn.ne'⟩, ?_⟩
        rw [Nat.div_self hn.ne']; exact coprime_one_right _
      · exact ⟨⟨hd, hn.ne'⟩, hc⟩
  rw [hset, sum_insert, add_comm]
  simp [Erdos1052.properUnitaryDivisors]

theorem wb1052_prod_ne_zero (n : ℕ) (T : Finset ℕ) (hT : T ⊆ n.primeFactors) :
    (∏ p ∈ T, p ^ n.factorization p) ≠ 0 :=
  prod_ne_zero_iff.2 fun _ hp =>
    pow_ne_zero _ (mem_primeFactors.1 (hT hp)).1.ne_zero

theorem wb1052_sub_mem (n : ℕ) (hn : 0 < n) (T : Finset ℕ) (hT : T ⊆ n.primeFactors) :
    (∏ p ∈ T, p ^ n.factorization p) ∈ n.divisors.filter (fun d => d.Coprime (n / d)) := by
  have hn' : (∏ p ∈ n.primeFactors \ T, p ^ n.factorization p)
      * (∏ p ∈ T, p ^ n.factorization p) = n := by
    rw [prod_sdiff hT]
    exact (prod_primeFactors_pow_factorization hn.ne').symm
  have hd0 : 0 < ∏ p ∈ T, p ^ n.factorization p :=
    pos_of_ne_zero (wb1052_prod_ne_zero n T hT)
  have hdiv : n / (∏ p ∈ T, p ^ n.factorization p)
      = ∏ p ∈ n.primeFactors \ T, p ^ n.factorization p := by
    exact Nat.div_eq_of_eq_mul_left hd0 hn'.symm
  simp only [mem_filter, mem_divisors]
  refine ⟨⟨Dvd.intro_left _ hn', hn.ne'⟩, ?_⟩
  rw [hdiv]
  apply Coprime.prod_left
  intro p hp
  apply Coprime.prod_right
  intro q hq
  rw [Finset.mem_sdiff] at hq
  have hpP := (mem_primeFactors.1 (hT hp)).1
  have hqP := (mem_primeFactors.1 hq.1).1
  apply Coprime.pow
  rw [coprime_primes hpP hqP]
  rintro rfl
  exact hq.2 hp

theorem wb1052_fact_ne (n p : ℕ) (hp : p ∈ n.primeFactors) : n.factorization p ≠ 0 := by
  have h := mem_primeFactors.1 hp
  exact (Prime.factorization_pos_of_dvd h.1 h.2.2 h.2.1).ne'

theorem wb1052_pf_prod (n : ℕ) (T : Finset ℕ) (hT : T ⊆ n.primeFactors) :
    (∏ p ∈ T, p ^ n.factorization p).primeFactors = T := by
  ext p
  rw [mem_primeFactors]
  constructor
  · rintro ⟨hp, hdvd, -⟩
    obtain ⟨q, hq, hpq⟩ := (Prime.dvd_finsetProd_iff hp.prime _).1 hdvd
    have hqP := (mem_primeFactors.1 (hT hq)).1
    rw [(prime_dvd_prime_iff_eq hp hqP).1 (hp.dvd_of_dvd_pow hpq)]
    exact hq
  · intro hp
    have hpP := mem_primeFactors.1 (hT hp)
    refine ⟨hpP.1, ?_, wb1052_prod_ne_zero n T hT⟩
    exact dvd_trans (dvd_pow_self p (wb1052_fact_ne n p (hT hp)))
      (dvd_prod_of_mem _ hp)

theorem wb1052_right_inv (n : ℕ) (hn : 0 < n) (d : ℕ)
    (hd : d ∈ n.divisors.filter (fun d => d.Coprime (n / d))) :
    ∏ p ∈ d.primeFactors, p ^ n.factorization p = d := by
  simp only [mem_filter, mem_divisors] at hd
  obtain ⟨⟨hd, -⟩, hc⟩ := hd
  have hd0 : d ≠ 0 := ne_zero_of_dvd_ne_zero hn.ne' hd
  have hq0 : n / d ≠ 0 := (div_pos (le_of_dvd hn hd) (pos_of_ne_zero hd0)).ne'
  conv_rhs => rw [prod_primeFactors_pow_factorization hd0]
  apply prod_congr rfl
  intro p hp
  have hp' := mem_primeFactors.1 hp
  have hnd : n = d * (n / d) := (Nat.mul_div_cancel' hd).symm
  have hz : (n / d).factorization p = 0 := by
    apply factorization_eq_zero_of_not_dvd
    intro h
    have := Nat.dvd_gcd hp'.2.1 h
    rw [Coprime.gcd_eq_one hc] at this
    exact hp'.1.not_dvd_one this
  have h2 : n.factorization p = d.factorization p := by
    conv_lhs => rw [hnd]
    rw [Nat.factorization_mul hd0 hq0, Finsupp.add_apply, hz, add_zero]
  rw [h2]

theorem wb1052_sum_eq_prod (n : ℕ) (hn : 0 < n) :
    ∑ d ∈ n.divisors.filter (fun d => d.Coprime (n / d)), d
      = ∏ p ∈ n.primeFactors, (1 + p ^ n.factorization p) := by
  rw [prod_one_add]
  symm
  apply sum_nbij' (fun T => ∏ p ∈ T, p ^ n.factorization p) (fun d => d.primeFactors)
  · intro T hT
    rw [Finset.mem_powerset] at hT
    exact wb1052_sub_mem n hn T hT
  · intro d hd
    simp only [mem_filter, mem_divisors] at hd
    rw [Finset.mem_powerset]
    exact primeFactors_mono hd.1.1 hn.ne'
  · intro T hT
    rw [Finset.mem_powerset] at hT
    exact wb1052_pf_prod n T hT
  · intro d hd
    exact wb1052_right_inv n hn d hd
  · intro T _
    rfl

theorem wb1052_formula (n : ℕ) (h : Erdos1052.IsUnitaryPerfect n) :
    ∏ p ∈ n.primeFactors, (1 + p ^ n.factorization p) = 2 * n := by
  rw [← wb1052_sum_eq_prod n h.2, wb1052_sum_all n h.2, h.1]
  ring

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R3_H2_R1_H2_R1_H2_R4_H2_R1.H1 := by
  intro n hn
  have hf := wb1052_formula n hn
  have hn0 : n ≠ 0 := hn.2.ne'
  rw [← factorization_def n prime_two]
  have key : (∏ p ∈ n.primeFactors, (1 + p ^ n.factorization p)).factorization 2 =
      n.factorization 2 + 1 := by
    rw [hf, Nat.factorization_mul (by norm_num : (2 : ℕ) ≠ 0) hn0, Finsupp.add_apply,
      prime_two.factorization_self]
    ring
  rw [factorization_prod (fun _ _ => by positivity), Finsupp.finsetSum_apply] at key
  by_cases h2 : 2 ∈ n.primeFactors
  · rw [← add_sum_erase _ _ h2] at key
    have hpos : 0 < n.factorization 2 :=
      prime_two.factorization_pos_of_dvd hn0 (dvd_of_mem_primeFactors h2)
    have h0 : (1 + 2 ^ n.factorization 2).factorization 2 = 0 := by
      apply factorization_eq_zero_of_not_dvd
      obtain ⟨k, hk⟩ : ∃ k, n.factorization 2 = k + 1 := ⟨n.factorization 2 - 1, by omega⟩
      rw [hk, pow_succ]
      omega
    omega
  · rw [erase_eq_self.mpr h2]
    omega
