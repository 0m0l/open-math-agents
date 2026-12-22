import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H1_R1_H1_R3_H1_R1_H1_R3
import Mathlib

-- Credit: @lennyRug


-- Source: https://github.com/lefttosolve2/open-math-agents/blob/8de755eb6a3441c60f16627980ba1cc2c7cd5ca9/proofs/Erdos1052.erdos_1052.R3.H2.R1.H2.R2.H2.R1.H3.R1.H1.R1.H2.lean#L7-L124 (via LTS Wiki)
namespace HarvestUnitaryProduct

theorem mem_udiv {n d : ℕ} :
    d ∈ Finset.filter (fun d => Nat.Coprime d (n / d)) n.divisors ↔ d ∣ n ∧ n ≠ 0 ∧ d.Coprime (n / d) := by
  simp [and_assoc]

theorem self_mem_udiv {n : ℕ} (hn : n ≠ 0) :
    n ∈ Finset.filter (fun d => Nat.Coprime d (n / d)) n.divisors := by
  rw [mem_udiv, Nat.div_self (Nat.pos_of_ne_zero hn)]
  exact ⟨dvd_rfl, hn, Nat.coprime_one_right n⟩

theorem proper_eq_erase (n : ℕ) :
    Erdos1052.properUnitaryDivisors n = (Finset.filter (fun d => Nat.Coprime d (n / d)) n.divisors).erase n := by
  ext d
  simp only [Erdos1052.properUnitaryDivisors, Finset.mem_filter, Finset.mem_Ico, Finset.mem_erase,
    Nat.mem_divisors]
  constructor
  · rintro ⟨⟨h1, h2⟩, hd, hc⟩
    exact ⟨h2.ne, ⟨hd, by omega⟩, hc⟩
  · rintro ⟨hne, ⟨hd, hn⟩, hc⟩
    have hd0 : d ≠ 0 := by rintro rfl; exact hn (zero_dvd_iff.mp hd)
    exact ⟨⟨Nat.pos_of_ne_zero hd0,
      lt_of_le_of_ne (Nat.le_of_dvd (Nat.pos_of_ne_zero hn) hd) hne⟩, hd, hc⟩

theorem sum_udiv_eq_sum_proper_add {n : ℕ} (hn : n ≠ 0) :
    ∑ d ∈ Finset.filter (fun d => Nat.Coprime d (n / d)) n.divisors, d =
      (∑ i ∈ Erdos1052.properUnitaryDivisors n, i) + n := by
  rw [proper_eq_erase, Finset.sum_erase_add _ _ (self_mem_udiv hn)]

-- A unitary perfect number is positive and its unitary divisor sum equals 2 * n.
theorem sum_udiv_of_isUnitaryPerfect {n : ℕ} (h : Erdos1052.IsUnitaryPerfect n) :
    0 < n ∧ ∑ d ∈ Finset.filter (fun d => Nat.Coprime d (n / d)) n.divisors, d = 2 * n := by
  obtain ⟨hs, hpos⟩ := h
  refine ⟨hpos, ?_⟩
  rw [sum_udiv_eq_sum_proper_add hpos.ne', hs]
  ring

theorem factorization_of_mem_udiv {n d : ℕ}
    (h : d ∈ Finset.filter (fun d => Nat.Coprime d (n / d)) n.divisors) (p : ℕ) :
    d.factorization p = if p ∈ d.primeFactors then n.factorization p else 0 := by
  obtain ⟨hd, hn, hc⟩ := mem_udiv.mp h
  have hd0 : d ≠ 0 := by rintro rfl; exact hn (zero_dvd_iff.mp hd)
  have hq : n / d ≠ 0 :=
    (Nat.div_pos (Nat.le_of_dvd (Nat.pos_of_ne_zero hn) hd) (Nat.pos_of_ne_zero hd0)).ne'
  have hmul : n = d * (n / d) := (Nat.mul_div_cancel' hd).symm
  split_ifs with hp
  · have hpp := Nat.prime_of_mem_primeFactors hp
    have hpd := Nat.dvd_of_mem_primeFactors hp
    have hnd : ¬ p ∣ n / d := by
      intro h'
      have := Nat.dvd_gcd hpd h'
      rw [hc.gcd_eq_one] at this
      exact hpp.not_dvd_one this
    conv_rhs => rw [hmul]
    rw [Nat.factorization_mul hd0 hq, Finsupp.add_apply,
      Nat.factorization_eq_zero_of_not_dvd hnd, add_zero]
  · by_contra h'
    exact hp (Nat.support_factorization d ▸ Finsupp.mem_support_iff.mpr h')

theorem ppart_ne_zero {n : ℕ} {S : Finset ℕ} (hS : S ⊆ n.primeFactors) :
    ∏ p ∈ S, p ^ n.factorization p ≠ 0 :=
  Finset.prod_ne_zero_iff.mpr fun _p hp =>
    pow_ne_zero _ (Nat.prime_of_mem_primeFactors (hS hp)).ne_zero

theorem factorization_ppart {n : ℕ} {S : Finset ℕ} (hS : S ⊆ n.primeFactors) (q : ℕ) :
    (∏ p ∈ S, p ^ n.factorization p).factorization q = if q ∈ S then n.factorization q else 0 := by
  rw [Nat.factorization_prod (fun p hp =>
    pow_ne_zero _ (Nat.prime_of_mem_primeFactors (hS hp)).ne_zero), Finsupp.finsetSum_apply]
  rw [Finset.sum_congr rfl (fun p hp => by
    rw [(Nat.prime_of_mem_primeFactors (hS hp)).factorization_pow, Finsupp.single_apply])]
  exact Finset.sum_ite_eq' S q _

theorem primeFactors_ppart {n : ℕ} {S : Finset ℕ} (hS : S ⊆ n.primeFactors) :
    (∏ p ∈ S, p ^ n.factorization p).primeFactors = S := by
  ext q
  rw [← Nat.support_factorization, Finsupp.mem_support_iff, factorization_ppart hS]
  split_ifs with h
  · simp only [h, iff_true]
    exact Finsupp.mem_support_iff.mp (by rw [Nat.support_factorization]; exact hS h)
  · simp [h]

theorem ppart_mem_udiv {n : ℕ} (hn : n ≠ 0) {S : Finset ℕ} (hS : S ⊆ n.primeFactors) :
    (∏ p ∈ S, p ^ n.factorization p) ∈ Finset.filter (fun d => Nat.Coprime d (n / d)) n.divisors := by
  have h0 := ppart_ne_zero hS
  have hdvd : (∏ p ∈ S, p ^ n.factorization p) ∣ n := by
    rw [← Nat.factorization_le_iff_dvd h0 hn]
    intro q
    rw [factorization_ppart hS]
    split_ifs <;> simp
  refine mem_udiv.mpr ⟨hdvd, hn, Nat.coprime_of_dvd fun p hp h1 h2 => ?_⟩
  have hq : n / (∏ p ∈ S, p ^ n.factorization p) ≠ 0 :=
    (Nat.div_pos (Nat.le_of_dvd (Nat.pos_of_ne_zero hn) hdvd) (Nat.pos_of_ne_zero h0)).ne'
  have e1 := (hp.dvd_iff_one_le_factorization h0).mp h1
  have e2 := (hp.dvd_iff_one_le_factorization hq).mp h2
  rw [factorization_ppart hS] at e1
  rw [Nat.factorization_div hdvd, Finsupp.tsub_apply, factorization_ppart hS] at e2
  split_ifs at e1 e2 <;> omega

theorem eq_ppart_of_mem_udiv {n d : ℕ}
    (h : d ∈ Finset.filter (fun d => Nat.Coprime d (n / d)) n.divisors) :
    d = ∏ p ∈ d.primeFactors, p ^ n.factorization p := by
  obtain ⟨hd, hn, -⟩ := mem_udiv.mp h
  have hd0 : d ≠ 0 := by rintro rfl; exact hn (zero_dvd_iff.mp hd)
  have hsub := Nat.primeFactors_mono hd hn
  exact Nat.eq_of_factorization_eq hd0 (ppart_ne_zero hsub) fun q => by
    rw [factorization_of_mem_udiv h, factorization_ppart hsub]

-- Product formula: the unitary divisor sum of n is the product of (1 + p^a) over p^a || n.
theorem sum_udiv_eq_prod {n : ℕ} (hn : n ≠ 0) :
    ∑ d ∈ Finset.filter (fun d => Nat.Coprime d (n / d)) n.divisors, d =
      ∏ p ∈ n.primeFactors, (1 + p ^ n.factorization p) := by
  rw [Finset.prod_one_add]
  exact Finset.sum_nbij' (fun d => d.primeFactors) (fun S => ∏ p ∈ S, p ^ n.factorization p)
    (fun d hd => Finset.mem_powerset.mpr (Nat.primeFactors_mono (mem_udiv.mp hd).1 hn))
    (fun S hS => ppart_mem_udiv hn (Finset.mem_powerset.mp hS))
    (fun d hd => (eq_ppart_of_mem_udiv hd).symm)
    (fun S hS => primeFactors_ppart (Finset.mem_powerset.mp hS))
    (fun d hd => eq_ppart_of_mem_udiv hd)


theorem cross (n : ℕ) (hn : Erdos1052.IsUnitaryPerfect n) :
    ∀ q ∈ n.primeFactors.erase 2,
      q ^ n.factorization q ∣ ∏ p ∈ n.primeFactors.erase q, (1 + p ^ n.factorization p) ∧
        1 + q ^ n.factorization q ∣ 2 * (n / q ^ n.factorization q) := by
  obtain ⟨hpos, hsum⟩ := sum_udiv_of_isUnitaryPerfect hn
  rw [sum_udiv_eq_prod hpos.ne'] at hsum
  intro q hq
  have hqm : q ∈ n.primeFactors := Finset.mem_of_mem_erase hq
  have hsplit := Finset.mul_prod_erase n.primeFactors (fun p => 1 + p ^ n.factorization p) hqm
  rw [hsum] at hsplit
  have hcop : Nat.Coprime (q ^ n.factorization q) (1 + q ^ n.factorization q) := by simp
  have hdvd : q ^ n.factorization q ∣ n := Nat.ordProj_dvd n q
  constructor
  · have h1 : q ^ n.factorization q ∣
        (1 + q ^ n.factorization q) * ∏ p ∈ n.primeFactors.erase q, (1 + p ^ n.factorization p) := by
      rw [hsplit]
      exact Dvd.dvd.mul_left hdvd 2
    exact hcop.dvd_of_dvd_mul_left h1
  · have h2 : 2 * n = q ^ n.factorization q * (2 * (n / q ^ n.factorization q)) := by
      rw [mul_left_comm, Nat.mul_div_cancel' hdvd]
    have h3 : 1 + q ^ n.factorization q ∣ q ^ n.factorization q * (2 * (n / q ^ n.factorization q)) := by
      rw [← h2, ← hsplit]
      exact dvd_mul_right _ _
    exact hcop.symm.dvd_of_dvd_mul_left h3

theorem basic (n : ℕ) (hn : Erdos1052.IsUnitaryPerfect n) :
    2 ∣ n ∧ ∃ p ∈ n.primeFactors, p ≠ 2 := by
  obtain ⟨hpos, hsum⟩ := sum_udiv_of_isUnitaryPerfect hn
  rw [sum_udiv_eq_prod hpos.ne'] at hsum
  constructor
  · by_contra h2
    have hall : ∀ p ∈ n.primeFactors, p ≠ 2 := by
      intro p hp h
      exact h2 (h ▸ Nat.dvd_of_mem_primeFactors hp)
    have h1 : (2 : ℕ) ^ n.primeFactors.card ∣ ∏ p ∈ n.primeFactors, (1 + p ^ n.factorization p) := by
      rw [← Finset.prod_const]
      apply Finset.prod_dvd_prod_of_dvd
      intro p hp
      have hpp := Nat.prime_of_mem_primeFactors hp
      have hodd : Odd (p ^ n.factorization p) := (hpp.odd_of_ne_two (hall p hp)).pow
      exact even_iff_two_dvd.mp (by simpa [add_comm] using hodd.add_one)
    rw [hsum] at h1
    have h3 := (Nat.prime_two.pow_dvd_iff_le_factorization (by omega : 2 * n ≠ 0)).mp h1
    rw [Nat.factorization_mul (by norm_num) hpos.ne', Finsupp.add_apply,
      Nat.prime_two.factorization_self, Nat.factorization_eq_zero_of_not_dvd h2] at h3
    obtain ⟨x, hx⟩ := Finset.card_le_one_iff_subset_singleton.mp h3
    rcases Finset.subset_singleton_iff.mp hx with he | he
    · rw [he] at hsum
      simp at hsum
      omega
    · rw [he] at hsum
      simp only [Finset.prod_singleton] at hsum
      have hd : x ^ n.factorization x ∣ n := Nat.ordProj_dvd n x
      have hd2 : x ^ n.factorization x ∣ 1 + x ^ n.factorization x := by
        rw [hsum]
        exact Dvd.dvd.mul_left hd 2
      have hd1 : x ^ n.factorization x ∣ 1 := (Nat.dvd_add_left (dvd_refl _)).mp hd2
      have h1' : x ^ n.factorization x = 1 := Nat.dvd_one.mp hd1
      rw [h1'] at hsum
      have hn1 : n = 1 := by omega
      have hxm : x ∈ n.primeFactors := by rw [he]; exact Finset.mem_singleton_self x
      rw [hn1] at hxm
      simp at hxm
  · by_contra hno
    push Not at hno
    have hsub : n.primeFactors ⊆ {2} := fun p hp => Finset.mem_singleton.mpr (hno p hp)
    rcases Finset.subset_singleton_iff.mp hsub with he | he
    · rw [he] at hsum
      simp at hsum
      omega
    · rw [he] at hsum
      simp only [Finset.prod_singleton] at hsum
      have h2m : 2 ∈ n.primeFactors := by rw [he]; exact Finset.mem_singleton_self 2
      have hfac : 1 ≤ n.factorization 2 :=
        (Nat.prime_two.dvd_iff_one_le_factorization hpos.ne').mp (Nat.dvd_of_mem_primeFactors h2m)
      obtain ⟨k, hk⟩ : (2 : ℕ) ∣ 2 ^ n.factorization 2 := dvd_pow_self 2 (by omega)
      omega

theorem oddpart (n : ℕ) (hn : Erdos1052.IsUnitaryPerfect n) :
    ∃ m : ℕ, Odd m ∧ 3 ≤ m ∧ n = 2 ^ padicValNat 2 n * m := by
  obtain ⟨p, hp, hp2⟩ := (basic n hn).2
  have hpos := hn.2
  have hpp := Nat.prime_of_mem_primeFactors hp
  have hfac : padicValNat 2 n = n.factorization 2 := (Nat.factorization_def n Nat.prime_two).symm
  rw [hfac]
  have hmul : 2 ^ n.factorization 2 * (n / 2 ^ n.factorization 2) = n :=
    Nat.ordProj_mul_ordCompl_eq_self n 2
  have hnd : ¬ 2 ∣ n / 2 ^ n.factorization 2 := Nat.not_dvd_ordCompl Nat.prime_two hpos.ne'
  have hpm : p ∣ n / 2 ^ n.factorization 2 := by
    have h1 : p ∣ 2 ^ n.factorization 2 * (n / 2 ^ n.factorization 2) := by
      rw [hmul]
      exact Nat.dvd_of_mem_primeFactors hp
    rcases (Nat.Prime.dvd_mul hpp).mp h1 with h | h
    · exact absurd ((Nat.prime_dvd_prime_iff_eq hpp Nat.prime_two).mp (hpp.dvd_of_dvd_pow h)) hp2
    · exact h
  have hmpos : 0 < n / 2 ^ n.factorization 2 := Nat.ordCompl_pos 2 hpos.ne'
  have hple := Nat.le_of_dvd hmpos hpm
  have hp2' := hpp.two_le
  refine ⟨n / 2 ^ n.factorization 2, ?_, by omega, hmul.symm⟩
  rw [Nat.odd_iff]
  omega

theorem simple (n : ℕ) (hn : Erdos1052.IsUnitaryPerfect n) :
    ∀ p ∈ n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1),
      3 ≤ p ∧ (p + 1) / 2 ∣ n ∧ 1 + p ∣ 2 * (n / p) := by
  intro p hp
  obtain ⟨hpm, hp2, he⟩ := Finset.mem_filter.mp hp
  have hpp := Nat.prime_of_mem_primeFactors hpm
  have hc := (cross n hn p (Finset.mem_erase.mpr ⟨hp2, hpm⟩)).2
  rw [he, pow_one] at hc
  have h2le := hpp.two_le
  have hodd : p % 2 = 1 := by
    rcases hpp.eq_two_or_odd with h | h
    · exact absurd h hp2
    · exact h
  refine ⟨by omega, ?_, hc⟩
  have hk : 1 + p = 2 * ((p + 1) / 2) := by omega
  rw [hk] at hc
  have h3 : (p + 1) / 2 ∣ n / p := Nat.dvd_of_mul_dvd_mul_left (by norm_num) hc
  exact h3.trans (Nat.div_dvd_of_dvd (Nat.dvd_of_mem_primeFactors hpm))

end HarvestUnitaryProduct

open HarvestUnitaryProduct in
theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H1_R1_H1_R3_H1_R1_H1_R3.H3 := by
  exact fun n hn => oddpart n hn
