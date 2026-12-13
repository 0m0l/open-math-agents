import OMAReductions.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H1_R1
import Mathlib.NumberTheory.ArithmeticFunction.Misc
import Mathlib.NumberTheory.FactorisationProperties
import Mathlib.Tactic

open Finset ArithmeticFunction
open scoped BigOperators sigma

/-!
The geometric abundancy bound on prime powers forces the support in the
low 3-valuation and missing-13 cases. Compare two equal-cardinality supports
by exchanging the primes in their set differences.
Credit: @BulletproofXXII
-/

namespace OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H1_R1_H4_R1

theorem primeIndex_nonneg (p e : ℕ) : 0 ≤ (fun (p e : ℕ) => (∑ i ∈ Finset.range (e + 1), (p : ℚ) ^ i) / (p : ℚ) ^ e) p e := by
  dsimp only []
  positivity

theorem primeIndex_le (p e : ℕ) (hp : 2 ≤ p) : (fun (p e : ℕ) => (∑ i ∈ Finset.range (e + 1), (p : ℚ) ^ i) / (p : ℚ) ^ e) p e ≤ (fun p : ℕ => (p : ℚ) / ((p : ℚ) - 1)) p := by
  have hpq : (2 : ℚ) ≤ p := by exact_mod_cast hp
  dsimp only []
  apply (div_le_div_iff₀ (pow_pos (by linarith) e) (by linarith)).mpr
  rw [geom_sum_mul, pow_succ]
  linarith

theorem rho_nonneg (p : ℕ) (hp : 2 ≤ p) : 0 ≤ (fun p : ℕ => (p : ℚ) / ((p : ℚ) - 1)) p := by
  have hpq : (2 : ℚ) ≤ p := by exact_mod_cast hp
  dsimp only []
  apply div_nonneg <;> linarith

theorem rho_decreasing {p q : ℕ} (hp : 2 ≤ p) (hq : p ≤ q) : (fun p : ℕ => (p : ℚ) / ((p : ℚ) - 1)) q ≤ (fun p : ℕ => (p : ℚ) / ((p : ℚ) - 1)) p := by
  have hpq : (2 : ℚ) ≤ p := by exact_mod_cast hp
  have hqq : (p : ℚ) ≤ q := by exact_mod_cast hq
  dsimp only []
  apply (div_le_div_iff₀ (by linarith) (by linarith)).mpr
  nlinarith

theorem abundance_factorization {n : ℕ} (hn : 0 < n) :
    n.abundancyIndex = ∏ p ∈ n.primeFactors, (fun (p e : ℕ) => (∑ i ∈ Finset.range (e + 1), (p : ℚ) ^ i) / (p : ℚ) ^ e) p (n.factorization p) := by
  have hd : n ≠ 0 := hn.ne'
  have hfac := Nat.prod_factorization_pow_eq_self hd
  rw [Finsupp.prod, Nat.support_factorization] at hfac
  have hsig := sigma_eq_prod_primeFactors_sum_range_factorization_pow_mul (k := 1) hd
  simp only [Nat.mul_one] at hsig
  have hfacQ : (∏ p ∈ n.primeFactors, (p : ℚ) ^ n.factorization p) = n := by exact_mod_cast hfac
  unfold Nat.abundancyIndex
  have heq : (∑ x ∈ n.divisors, x) = σ 1 n := by rw [sigma_one_apply]
  rw [heq]
  dsimp only []
  rw [Finset.prod_div_distrib, hfacQ]
  exact congrArg (fun z : ℚ => z / n) (by exact_mod_cast hsig)

theorem abundance_from_tail {n : ℕ} (hn : 0 < n) (ha : n.Abundant)
    (he : 2 ≤ n.factorization 3) :
    2 < (fun (p e : ℕ) => (∑ i ∈ Finset.range (e + 1), (p : ℚ) ^ i) / (p : ℚ) ^ e) 3 (n.factorization 3) *
      ∏ p ∈ n.primeFactors.erase 3, (fun p : ℕ => (p : ℚ) / ((p : ℚ) - 1)) p := by
  have h3 : 3 ∈ n.primeFactors := by
    rw [← Nat.support_factorization, Finsupp.mem_support_iff]
    omega
  have ha' := Nat.abundant_iff_two_lt_abundancyIndex.mp ha
  rw [abundance_factorization hn,
    ← Finset.mul_prod_erase _ _ h3] at ha'
  apply ha'.trans_le
  apply mul_le_mul_of_nonneg_left _ (primeIndex_nonneg _ _)
  apply Finset.prod_le_prod (fun p _ => primeIndex_nonneg p _)
  intro p hp
  exact primeIndex_le _ _ (Nat.prime_of_mem_primeFactors (Finset.mem_of_mem_erase hp)).two_le

theorem exchange_bound {P B : Finset ℕ} {f : ℕ → ℚ} {u l : ℚ}
    (hc : P.card = B.card) (hne : P ≠ B) (hl : 0 < l) (hu : 0 ≤ u)
    (hul : u ≤ l) (hf : ∀ p ∈ P, 0 ≤ f p)
    (hout : ∀ p ∈ P \ B, f p ≤ u) (hmiss : ∀ p ∈ B \ P, l ≤ f p) :
    (∏ p ∈ P, f p) ≤ u / l * ∏ p ∈ B, f p := by
  classical
  have hcard : (P \ B).card = (B \ P).card := by
    have h₁ := Finset.card_sdiff_add_card_inter P B
    have h₂ := Finset.card_sdiff_add_card_inter B P
    rw [Finset.inter_comm B P] at h₂
    omega
  have hpos : 0 < (P \ B).card := by
    by_contra! h
    have hzero : (P \ B).card = 0 := by omega
    have hsub : P ⊆ B := Finset.sdiff_eq_empty_iff_subset.mp (Finset.card_eq_zero.mp hzero)
    exact hne (Finset.eq_of_subset_of_card_le hsub hc.ge)
  have upper : (∏ p ∈ P \ B, f p) ≤ u ^ (P \ B).card := by
    rw [← Finset.prod_const]
    exact Finset.prod_le_prod (fun p hp => hf p (Finset.mem_sdiff.mp hp).1) hout
  have low : l ^ (P \ B).card ≤ (∏ p ∈ B \ P, f p) := by
    rw [hcard, ← Finset.prod_const]
    exact Finset.prod_le_prod (fun _ _ => hl.le) hmiss
  obtain ⟨k, hk⟩ : ∃ k, (P \ B).card = k + 1 := ⟨(P \ B).card - 1, by omega⟩
  have hpow : u ^ (P \ B).card ≤ u / l * l ^ (P \ B).card := by
    rw [hk, pow_succ, pow_succ]
    calc
      u ^ k * u ≤ l ^ k * u := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hu hul k) hu
      _ = u / l * (l ^ k * l) := by field_simp
  have hd : (∏ p ∈ P \ B, f p) ≤ u / l * (∏ p ∈ B \ P, f p) :=
    upper.trans (hpow.trans (mul_le_mul_of_nonneg_left low (div_nonneg hu hl.le)))
  have hcommon : 0 ≤ ∏ p ∈ P ∩ B, f p :=
    Finset.prod_nonneg fun p hp => hf p (Finset.mem_inter.mp hp).1
  have hP : (∏ p ∈ P \ B, f p) * (∏ p ∈ P ∩ B, f p) = ∏ p ∈ P, f p := by
    rw [← Finset.prod_union (Finset.disjoint_sdiff_inter P B), Finset.sdiff_union_inter]
  have hB : (∏ p ∈ B \ P, f p) * (∏ p ∈ P ∩ B, f p) = ∏ p ∈ B, f p := by
    rw [Finset.inter_comm P B,
      ← Finset.prod_union (Finset.disjoint_sdiff_inter B P), Finset.sdiff_union_inter]
  rw [← hP, ← hB, ← mul_assoc]
  exact mul_le_mul_of_nonneg_right hd hcommon


theorem six_tail_data {n : ℕ} (ho : Odd n) (hsize : n.primeFactors.card = 6)
    (he : 2 ≤ n.factorization 3) (h5 : ¬ 5 ∣ n) (h7 : ¬ 7 ∣ n) :
    0 < n ∧ 3 ∈ n.primeFactors ∧ (n.primeFactors.erase 3).card = 5 ∧
      ∀ p ∈ n.primeFactors.erase 3, p.Prime ∧ p ≠ 2 ∧ p ≠ 3 ∧ p ≠ 5 ∧ p ≠ 7 := by
  have hn : 0 < n := Nat.pos_of_ne_zero (fun h => by simp [h] at ho)
  have h3 : 3 ∈ n.primeFactors := by
    rw [← Nat.support_factorization, Finsupp.mem_support_iff]
    omega
  refine ⟨hn, h3, by rw [Finset.card_erase_of_mem h3, hsize], ?_⟩
  intro p hp
  obtain ⟨hp3, hp⟩ := Finset.mem_erase.mp hp
  have hdiv := Nat.dvd_of_mem_primeFactors hp
  refine ⟨Nat.prime_of_mem_primeFactors hp, ?_, hp3, ?_, ?_⟩
  · rintro rfl
    exact (Nat.not_even_iff_odd.mpr ho) (even_iff_two_dvd.mpr hdiv)
  · rintro rfl
    exact h5 hdiv
  · rintro rfl
    exact h7 hdiv

theorem support_if_three_square {n : ℕ} (ho : Odd n) (ha : n.Abundant)
    (hsize : n.primeFactors.card = 6) (he : n.factorization 3 = 2)
    (h5 : ¬ 5 ∣ n) (h7 : ¬ 7 ∣ n) :
    n.primeFactors = {3, 11, 13, 17, 19, 23} := by
  obtain ⟨hn,h3,hcard,hpr⟩ := six_tail_data ho hsize (by omega) h5 h7
  let T := n.primeFactors.erase 3
  let B : Finset ℕ := {11, 13, 17, 19, 23}
  have hT : T = B := by
    by_contra hne
    have hprod : (∏ p ∈ T, (fun p : ℕ => (p : ℚ) / ((p : ℚ) - 1)) p) ≤ (fun p : ℕ => (p : ℚ) / ((p : ℚ) - 1)) 29 / (fun p : ℕ => (p : ℚ) / ((p : ℚ) - 1)) 23 * (∏ p ∈ B, (fun p : ℕ => (p : ℚ) / ((p : ℚ) - 1)) p) := by
      apply exchange_bound (hcard.trans (by decide : B.card = 5).symm) hne
        (by norm_num) (by norm_num) (by norm_num)
      · intro p hp
        exact rho_nonneg p (hpr p hp).1.two_le
      · intro p hp
        obtain ⟨hm, hk⟩ := Finset.mem_sdiff.mp hp
        obtain ⟨hprime,h2,h3',h5',h7'⟩ := hpr p hm
        apply rho_decreasing (by decide)
        by_contra! hlt
        have cert : ∀ q : Fin 29, q.val.Prime → q.val = 2 ∨ q.val = 3 ∨
            q.val = 5 ∨ q.val = 7 ∨ q.val ∈ B := by decide
        rcases cert ⟨p,hlt⟩ hprime with h | h | h | h | h
        · exact h2 h
        · exact h3' h
        · exact h5' h
        · exact h7' h
        · exact hk h
      · intro p hp
        have hm : p ∈ B := (Finset.mem_sdiff.mp hp).1
        simp [B, Finset.mem_insert] at hm
        rcases hm with rfl | rfl | rfl | rfl | rfl <;> norm_num
    have hlarge := abundance_from_tail hn ha (by omega)
    rw [he] at hlarge
    have hc : (fun (p e : ℕ) => (∑ i ∈ Finset.range (e + 1), (p : ℚ) ^ i) / (p : ℚ) ^ e) 3 2 * ((fun p : ℕ => (p : ℚ) / ((p : ℚ) - 1)) 29 / (fun p : ℕ => (p : ℚ) / ((p : ℚ) - 1)) 23 * ∏ p ∈ B, (fun p : ℕ => (p : ℚ) / ((p : ℚ) - 1)) p) ≤ 2 := by
      norm_num [B, Finset.prod_insert, Finset.sum_range_succ]
    exact (not_lt_of_ge ((mul_le_mul_of_nonneg_left hprod (primeIndex_nonneg 3 2)).trans hc)) hlarge
  rw [← Finset.insert_erase h3]
  exact congrArg (insert 3) hT

theorem support_if_missing_thirteen {n : ℕ} (ho : Odd n) (ha : n.Abundant)
    (hsize : n.primeFactors.card = 6) (he : 2 ≤ n.factorization 3)
    (h5 : ¬ 5 ∣ n) (h7 : ¬ 7 ∣ n) (h13 : ¬ 13 ∣ n) :
    n.primeFactors = {3, 11, 17, 19, 23, 29} ∧ 5 ≤ n.factorization 3 := by
  obtain ⟨hn,h3,hcard,hpr⟩ := six_tail_data ho hsize he h5 h7
  let T := n.primeFactors.erase 3
  let B : Finset ℕ := {11, 17, 19, 23, 29}
  have hlarge := abundance_from_tail hn ha he
  have hT : T = B := by
    by_contra hne
    have hprod : (∏ p ∈ T, (fun p : ℕ => (p : ℚ) / ((p : ℚ) - 1)) p) ≤ (fun p : ℕ => (p : ℚ) / ((p : ℚ) - 1)) 31 / (fun p : ℕ => (p : ℚ) / ((p : ℚ) - 1)) 29 * (∏ p ∈ B, (fun p : ℕ => (p : ℚ) / ((p : ℚ) - 1)) p) := by
      apply exchange_bound (hcard.trans (by decide : B.card = 5).symm) hne
        (by norm_num) (by norm_num) (by norm_num)
      · intro p hp
        exact rho_nonneg p (hpr p hp).1.two_le
      · intro p hp
        obtain ⟨hm, hk⟩ := Finset.mem_sdiff.mp hp
        obtain ⟨hprime,h2,h3',h5',h7'⟩ := hpr p hm
        have h13' : p ≠ 13 := fun h => h13 (h ▸ Nat.dvd_of_mem_primeFactors (Finset.mem_of_mem_erase hm))
        apply rho_decreasing (by decide)
        by_contra! hlt
        have cert : ∀ q : Fin 31, q.val.Prime → q.val = 2 ∨ q.val = 3 ∨
            q.val = 5 ∨ q.val = 7 ∨ q.val = 13 ∨ q.val ∈ B := by decide
        rcases cert ⟨p,hlt⟩ hprime with h | h | h | h | h | h
        · exact h2 h
        · exact h3' h
        · exact h5' h
        · exact h7' h
        · exact h13' h
        · exact hk h
      · intro p hp
        have hm : p ∈ B := (Finset.mem_sdiff.mp hp).1
        simp [B, Finset.mem_insert] at hm
        rcases hm with rfl | rfl | rfl | rfl | rfl <;> norm_num
    have hpos : 0 ≤ ∏ p ∈ T, (fun p : ℕ => (p : ℚ) / ((p : ℚ) - 1)) p :=
      Finset.prod_nonneg fun p hp => rho_nonneg _ (hpr p hp).1.two_le
    have hu := mul_le_mul_of_nonneg_right (primeIndex_le 3 (n.factorization 3) (by decide)) hpos
    have hv := mul_le_mul_of_nonneg_left hprod (rho_nonneg 3 (by decide))
    have hc : (fun p : ℕ => (p : ℚ) / ((p : ℚ) - 1)) 3 * ((fun p : ℕ => (p : ℚ) / ((p : ℚ) - 1)) 31 / (fun p : ℕ => (p : ℚ) / ((p : ℚ) - 1)) 29 * ∏ p ∈ B, (fun p : ℕ => (p : ℚ) / ((p : ℚ) - 1)) p) ≤ 2 := by
      norm_num [B, Finset.prod_insert]
    exact (not_lt_of_ge (hu.trans (hv.trans hc))) hlarge
  constructor
  · rw [← Finset.insert_erase h3]
    exact congrArg (insert 3) hT
  · by_contra! hlt
    change 2 < (fun (p e : ℕ) => (∑ i ∈ Finset.range (e + 1), (p : ℚ) ^ i) / (p : ℚ) ^ e) 3 (n.factorization 3) * ∏ p ∈ T, (fun p : ℕ => (p : ℚ) / ((p : ℚ) - 1)) p at hlarge
    rw [hT] at hlarge
    have hcap : ∀ e : Fin 5, (fun (p e : ℕ) => (∑ i ∈ Finset.range (e + 1), (p : ℚ) ^ i) / (p : ℚ) ^ e) 3 e.val * (∏ p ∈ B, (fun p : ℕ => (p : ℚ) / ((p : ℚ) - 1)) p) ≤ 2 := by
      intro e
      fin_cases e <;> norm_num [B, Finset.prod_insert, Finset.sum_range_succ]
    exact (not_lt_of_ge (hcap ⟨n.factorization 3,hlt⟩)) hlarge

theorem support_if_missing_seventeen_nineteen {n : ℕ} (ho : Odd n) (ha : n.Abundant)
    (hsize : n.primeFactors.card = 6) (he : 2 ≤ n.factorization 3)
    (h5 : ¬ 5 ∣ n) (h7 : ¬ 7 ∣ n) (h17 : ¬ 17 ∣ n) (h19 : ¬ 19 ∣ n) :
    n.primeFactors = {3, 11, 13, 23, 29, 31} := by
  obtain ⟨hn,h3,hcard,hpr⟩ := six_tail_data ho hsize he h5 h7
  let T := n.primeFactors.erase 3
  let B : Finset ℕ := {11, 13, 23, 29, 31}
  have hT : T = B := by
    by_contra hne
    have hprod : (∏ p ∈ T, (fun p : ℕ => (p : ℚ) / ((p : ℚ) - 1)) p) ≤ (fun p : ℕ => (p : ℚ) / ((p : ℚ) - 1)) 37 / (fun p : ℕ => (p : ℚ) / ((p : ℚ) - 1)) 31 * (∏ p ∈ B, (fun p : ℕ => (p : ℚ) / ((p : ℚ) - 1)) p) := by
      apply exchange_bound (hcard.trans (by decide : B.card = 5).symm) hne
        (by norm_num) (by norm_num) (by norm_num)
      · intro p hp
        exact rho_nonneg p (hpr p hp).1.two_le
      · intro p hp
        obtain ⟨hm, hk⟩ := Finset.mem_sdiff.mp hp
        obtain ⟨hprime,h2,h3',h5',h7'⟩ := hpr p hm
        have hpd := Nat.dvd_of_mem_primeFactors (Finset.mem_of_mem_erase hm)
        apply rho_decreasing (by decide)
        by_contra! hlt
        have cert : ∀ q : Fin 37, q.val.Prime → q.val = 2 ∨ q.val = 3 ∨
            q.val = 5 ∨ q.val = 7 ∨ q.val = 17 ∨ q.val = 19 ∨ q.val ∈ B := by decide
        rcases cert ⟨p,hlt⟩ hprime with h | h | h | h | h | h | h
        · exact h2 h
        · exact h3' h
        · exact h5' h
        · exact h7' h
        · exact h17 (h ▸ hpd)
        · exact h19 (h ▸ hpd)
        · exact hk h
      · intro p hp
        have hm : p ∈ B := (Finset.mem_sdiff.mp hp).1
        simp [B, Finset.mem_insert] at hm
        rcases hm with rfl | rfl | rfl | rfl | rfl <;> norm_num
    have hpos : 0 ≤ ∏ p ∈ T, (fun p : ℕ => (p : ℚ) / ((p : ℚ) - 1)) p :=
      Finset.prod_nonneg fun p hp => rho_nonneg _ (hpr p hp).1.two_le
    have hu := mul_le_mul_of_nonneg_right (primeIndex_le 3 (n.factorization 3) (by decide)) hpos
    have hv := mul_le_mul_of_nonneg_left hprod (rho_nonneg 3 (by decide))
    have hc : (fun p : ℕ => (p : ℚ) / ((p : ℚ) - 1)) 3 * ((fun p : ℕ => (p : ℚ) / ((p : ℚ) - 1)) 37 / (fun p : ℕ => (p : ℚ) / ((p : ℚ) - 1)) 31 * ∏ p ∈ B, (fun p : ℕ => (p : ℚ) / ((p : ℚ) - 1)) p) ≤ 2 := by
      norm_num [B, Finset.prod_insert]
    exact (not_lt_of_ge (hu.trans (hv.trans hc))) (abundance_from_tail hn ha he)
  rw [← Finset.insert_erase h3]
  exact congrArg (insert 3) hT

theorem primeIndex_eq {p e : ℕ} (hp : p.Prime) :
    (fun (p e : ℕ) => (∑ i ∈ Finset.range (e + 1), (p : ℚ) ^ i) / (p : ℚ) ^ e) p e = (p ^ e).abundancyIndex := by
  unfold Nat.abundancyIndex
  rw [← sigma_one_apply, sigma_one_apply_prime_pow hp]
  push_cast
  rfl

theorem primeIndex_mono {p e f : ℕ} (hp : p.Prime) (hef : e ≤ f) :
    (fun (p e : ℕ) => (∑ i ∈ Finset.range (e + 1), (p : ℚ) ^ i) / (p : ℚ) ^ e) p e ≤ (fun (p e : ℕ) => (∑ i ∈ Finset.range (e + 1), (p : ℚ) ^ i) / (p : ℚ) ^ e) p f := by
  rw [primeIndex_eq hp, primeIndex_eq hp]
  exact Nat.abundancyIndex_le_of_dvd (pow_ne_zero _ hp.ne_zero) (pow_dvd_pow p hef)

theorem exponent_forced {n p k : ℕ} (hn : 0 < n) (ha : n.Abundant)
    (hp : p ∈ n.primeFactors)
    (hcap : (fun (p e : ℕ) => (∑ i ∈ Finset.range (e + 1), (p : ℚ) ^ i) / (p : ℚ) ^ e) p k * (∏ q ∈ n.primeFactors.erase p, (fun p : ℕ => (p : ℚ) / ((p : ℚ) - 1)) q) ≤ 2) :
    k < n.factorization p := by
  by_contra! h
  have ha' := Nat.abundant_iff_two_lt_abundancyIndex.mp ha
  rw [abundance_factorization hn, ← Finset.mul_prod_erase _ _ hp] at ha'
  have hprod :
      (∏ q ∈ n.primeFactors.erase p, (fun (p e : ℕ) => (∑ i ∈ Finset.range (e + 1), (p : ℚ) ^ i) / (p : ℚ) ^ e) q (n.factorization q)) ≤
        ∏ q ∈ n.primeFactors.erase p, (fun p : ℕ => (p : ℚ) / ((p : ℚ) - 1)) q := by
    apply Finset.prod_le_prod (fun q _ => primeIndex_nonneg _ _)
    intro q hq
    exact primeIndex_le _ _ (Nat.prime_of_mem_primeFactors (Finset.mem_of_mem_erase hq)).two_le
  have hmono := primeIndex_mono (Nat.prime_of_mem_primeFactors hp) h
  have hrho : 0 ≤ ∏ q ∈ n.primeFactors.erase p, (fun p : ℕ => (p : ℚ) / ((p : ℚ) - 1)) q :=
    Finset.prod_nonneg fun q hq => rho_nonneg _ (Nat.prime_of_mem_primeFactors (Finset.mem_of_mem_erase hq)).two_le
  apply (not_lt_of_ge (le_trans _ hcap)) ha'
  exact (mul_le_mul_of_nonneg_left hprod (primeIndex_nonneg _ _)).trans
    (mul_le_mul_of_nonneg_right hmono hrho)

theorem small_contains_seventeen_or_nineteen {n : ℕ}
    (hlim : n < 10 ^ 21) (ho : Odd n) (ha : n.Abundant)
    (hsize : n.primeFactors.card = 6) (he : 2 ≤ n.factorization 3)
    (h5 : ¬ 5 ∣ n) (h7 : ¬ 7 ∣ n) : 17 ∣ n ∨ 19 ∣ n := by
  by_contra! h
  have hs := support_if_missing_seventeen_nineteen ho ha hsize he h5 h7 h.1 h.2
  have hn : 0 < n := Nat.pos_of_ne_zero (fun h => by simp [h] at ho)
  have hp (p : ℕ) (hp : p ∈ ({3, 11, 13, 23, 29, 31} : Finset ℕ)) :
      p ∈ n.primeFactors := hs ▸ hp
  have h3 : 10 < n.factorization 3 := exponent_forced hn ha (hp 3 (by decide)) (by
    rw [hs]
    norm_num [Finset.prod_insert, Finset.sum_range_succ])
  have h11 : 4 < n.factorization 11 := exponent_forced hn ha (hp 11 (by decide)) (by
    rw [hs, show ({3, 11, 13, 23, 29, 31} : Finset ℕ).erase 11 = {3, 13, 23, 29, 31} by decide]
    norm_num [Finset.prod_insert, Finset.sum_range_succ])
  have h13 : 3 < n.factorization 13 := exponent_forced hn ha (hp 13 (by decide)) (by
    rw [hs, show ({3, 11, 13, 23, 29, 31} : Finset ℕ).erase 13 = {3, 11, 23, 29, 31} by decide]
    norm_num [Finset.prod_insert, Finset.sum_range_succ])
  have h23 : 2 < n.factorization 23 := exponent_forced hn ha (hp 23 (by decide)) (by
    rw [hs, show ({3, 11, 13, 23, 29, 31} : Finset ℕ).erase 23 = {3, 11, 13, 29, 31} by decide]
    norm_num [Finset.prod_insert, Finset.sum_range_succ])
  have h29 : 0 < n.factorization 29 := by
    have hi := hp 29 (by decide)
    rw [← Nat.support_factorization, Finsupp.mem_support_iff] at hi
    omega
  have h31 : 0 < n.factorization 31 := by
    have hi := hp 31 (by decide)
    rw [← Nat.support_factorization, Finsupp.mem_support_iff] at hi
    omega
  have hm := Nat.prod_factorization_pow_eq_self hn.ne'
  rw [Finsupp.prod, Nat.support_factorization, hs] at hm
  norm_num [Finset.prod_insert] at hm
  have hbad : 10 ^ 21 ≤ n := by
    calc
      10 ^ 21 ≤ 3 ^ 11 * (11 ^ 5 * (13 ^ 4 * (23 ^ 3 * (29 ^ 1 * 31 ^ 1)))) := by decide
      _ ≤ n := by
        rw [← hm]
        gcongr <;> omega
  omega

/-- Two cases with completely prescribed six-prime support. -/
def H1 : Prop :=
  ∀ n < 10 ^ 21, n.Abundant → (∀ d ∈ n.properDivisors, d.Deficient) →
    ((n.factorization 3 = 2 ∧ n.primeFactors = {3, 11, 13, 17, 19, 23}) ∨
     (5 ≤ n.factorization 3 ∧ n.primeFactors = {3, 11, 17, 19, 23, 29})) →
    n.Pseudoperfect

/-- If the small-exponent case does not apply, both 11 and 13 occur. -/
def H2 : Prop :=
  ∀ n < 10 ^ 21, Odd n → n.Abundant → (∀ d ∈ n.properDivisors, d.Deficient) →
    n.primeFactors.card = 6 → 3 ≤ n.factorization 3 → ¬ 5 ∣ n → ¬ 7 ∣ n →
    11 ∣ n → 13 ∣ n → (17 ∣ n ∨ 19 ∣ n) → n.Pseudoperfect

theorem main : H1 → H2 → OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H1_R1.H4 := by
  intro hfixed hrest n hn ho ha hp hc he h5 h7 h11
  by_cases h13 : 13 ∣ n
  · by_cases htwo : n.factorization 3 = 2
    · exact hfixed n hn ha hp (Or.inl ⟨htwo, support_if_three_square ho ha hc htwo h5 h7⟩)
    · exact hrest n hn ho ha hp hc (by omega) h5 h7 h11 h13
        (small_contains_seventeen_or_nineteen hn ho ha hc he h5 h7)
  · obtain ⟨hs, hv⟩ := support_if_missing_thirteen ho ha hc he h5 h7 h13
    exact hfixed n hn ha hp (Or.inr ⟨hv, hs⟩)

end OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H1_R1_H4_R1
