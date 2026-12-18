import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H4_R2_H1_R41

/-!
For a unitary perfect number coprime to three, each odd exact prime power is one
modulo six. Removing the smallest such power at each step bounds the product
of their abundancy ratios by the product for the sequence 7, 13, 19, … .
-/

namespace FreiEstimate

open Finset

def ratio (q : ℕ) : ℚ := (1 + (q : ℚ)) / (q : ℚ)

def envelope : ℕ → ℕ → ℚ
  | 0, _ => 1
  | k + 1, j => ratio (6 * j + 1) * envelope k (j + 1)

lemma one_le_ratio {q : ℕ} (h : 0 < q) : 1 ≤ ratio q := by
  have hp : 0 < (q : ℚ) := by exact_mod_cast h
  rw [ratio, le_div_iff₀ hp]
  linarith

lemma ratio_anti {q r : ℕ} (h : 0 < q) (hle : q ≤ r) : ratio r ≤ ratio q := by
  have hq : 0 < (q : ℚ) := by exact_mod_cast h
  have hqr : (q : ℚ) ≤ r := by exact_mod_cast hle
  have hr : 0 < (r : ℚ) := lt_of_lt_of_le hq hqr
  rw [ratio, ratio, div_le_div_iff₀ hr hq]
  linarith

lemma one_le_envelope (k j : ℕ) : 1 ≤ envelope k j := by
  induction k generalizing j with
  | zero => rfl
  | succ k ih =>
    exact one_le_mul_of_one_le_of_one_le (one_le_ratio (by omega)) (ih (j + 1))

lemma prod_le_envelope (k j : ℕ) (S : Finset ℕ) (hk : S.card ≤ k)
    (hS : ∀ q ∈ S, 6 * j + 1 ≤ q ∧ q % 6 = 1) :
    ∏ q ∈ S, ratio q ≤ envelope k j := by
  induction k generalizing S j with
  | zero =>
    have : S = ∅ := card_eq_zero.mp (by omega)
    simp [this, envelope]
  | succ k ih =>
    rcases S.eq_empty_or_nonempty with rfl | hne
    · simpa using one_le_envelope (k + 1) j
    let m := S.min' hne
    have hm : m ∈ S := S.min'_mem hne
    rw [← mul_prod_erase S ratio hm, envelope]
    apply mul_le_mul (ratio_anti (by omega) (hS m hm).1)
    · apply ih
      · rw [card_erase_of_mem hm]
        omega
      · intro q hq
        obtain ⟨hqm, hqS⟩ := mem_erase.mp hq
        have hmin : m ≤ q := S.min'_le q hqS
        have hmj := hS m hm
        have hqj := hS q hqS
        exact ⟨by omega, hqj.2⟩
    · exact prod_nonneg fun q hq => le_trans zero_le_one (one_le_ratio (by
        have := (hS q (mem_of_mem_erase hq)).1
        omega))
    · exact le_trans zero_le_one (one_le_ratio (by omega))

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1000000 in
lemma finite_bound : ∀ b : Fin 25, b.val ≠ 0 →
    ratio (2 ^ (2 * b.val)) * envelope (2 * b.val + 1) 1 < 2 := by
  decide +kernel

open OMA.R_Erdos1052_erdos_1052_R1 (prod_eq_two_mul prod_primeFactors_pow_self card_odd_primeFactors_le)

abbrev primePower (n p : ℕ) := p ^ n.factorization p

lemma residue {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n) (h3 : ¬ 3 ∣ n)
    {p : ℕ} (hp : p ∈ n.primeFactors) : primePower n p % 3 = 1 := by
  have hsucc : 1 + primePower n p ∣ 2 * n := by
    rw [← prod_eq_two_mul hn]
    exact dvd_prod_of_mem (fun t => 1 + primePower n t) hp
  have hfirst : ¬ 3 ∣ primePower n p := fun h => h3 (h.trans (Nat.ordProj_dvd n p))
  have hnext : ¬ 3 ∣ 1 + primePower n p := by
    intro h
    rcases Nat.prime_three.dvd_mul.mp (h.trans hsucc) with hh | hh
    · norm_num at hh
    · exact h3 hh
  omega

lemma ratio_product {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n) :
    ∏ p ∈ n.primeFactors, ratio (primePower n p) = 2 := by
  have hnum : ∏ p ∈ n.primeFactors, (1 + (primePower n p : ℚ)) = 2 * (n : ℚ) := by
    exact_mod_cast prod_eq_two_mul hn
  have hden : ∏ p ∈ n.primeFactors, (primePower n p : ℚ) = (n : ℚ) := by
    exact_mod_cast prod_primeFactors_pow_self hn.2.ne'
  simp only [ratio, prod_div_distrib, hnum, hden]
  have hnq : (n : ℚ) ≠ 0 := by exact_mod_cast hn.2.ne'
  exact (div_eq_iff hnq).mpr rfl

lemma lower_bound {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hmod : ∀ p ∈ n.primeFactors, primePower n p % 3 = 1)
    (h2 : 2 ∈ n.primeFactors) (he : Even (padicValNat 2 n)) : 50 ≤ padicValNat 2 n := by
  let P := n.primeFactors.erase 2
  let S := P.image (primePower n)
  have hmem {p : ℕ} (hp : p ∈ P) := (mem_erase.mp hp).2
  have hexp {p : ℕ} (hp : p ∈ n.primeFactors) : n.factorization p ≠ 0 :=
    ((Nat.prime_of_mem_primeFactors hp).factorization_pos_of_dvd hn.2.ne'
      (Nat.dvd_of_mem_primeFactors hp)).ne'
  have hinj : Set.InjOn (primePower n) (P : Set ℕ) := by
    intro p hp q hq heq
    exact ((Nat.prime_of_mem_primeFactors (hmem hp)).pow_inj'
      (Nat.prime_of_mem_primeFactors (hmem hq)) (hexp (hmem hp)) (hexp (hmem hq)) heq).1
  have hcard : S.card ≤ padicValNat 2 n + 1 := by
    have hP : P = n.primeFactors.filter (fun p => p ≠ 2) := by
      ext p
      simp [P, and_comm]
    calc
      S.card ≤ P.card := card_image_le
      _ ≤ padicValNat 2 n + 1 := hP ▸ card_odd_primeFactors_le hn
  have hS : ∀ q ∈ S, 6 * 1 + 1 ≤ q ∧ q % 6 = 1 := by
    intro q hq
    obtain ⟨p, hp, rfl⟩ := mem_image.mp hq
    have hprime := Nat.prime_of_mem_primeFactors (hmem hp)
    have hodd : Odd (primePower n p) := (hprime.odd_of_ne_two (mem_erase.mp hp).1).pow
    have hgt : 1 < primePower n p := one_lt_pow' hprime.one_lt (hexp (hmem hp))
    have hr3 := hmod p (hmem hp)
    have hr2 := Nat.odd_iff.mp hodd
    constructor <;> omega
  have hbound := prod_le_envelope _ 1 S hcard hS
  have hprod : ratio (2 ^ padicValNat 2 n) * (∏ q ∈ S, ratio q) = 2 := by
    have hpow : primePower n 2 = 2 ^ padicValNat 2 n := by
      rw [primePower, Nat.factorization_def n Nat.prime_two]
    rw [← hpow, show (∏ q ∈ S, ratio q) = ∏ p ∈ P, ratio (primePower n p) from prod_image hinj]
    exact (mul_prod_erase n.primeFactors (fun p => ratio (primePower n p)) h2).trans
      (ratio_product hn)
  have hpos : 0 < padicValNat 2 n := by
    rw [← Nat.factorization_def n Nat.prime_two]
    exact Nat.pos_of_ne_zero (hexp h2)
  by_contra! hlt
  obtain ⟨b, hb⟩ := he
  have hb' : padicValNat 2 n = 2 * b := by omega
  have hb0 : b ≠ 0 := by omega
  have hfin := finite_bound (⟨b, by omega⟩ : Fin 25) hb0
  change ratio (2 ^ (2 * b)) * envelope (2 * b + 1) 1 < 2 at hfin
  rw [← hb'] at hfin
  have hnonneg : 0 ≤ ratio (2 ^ padicValNat 2 n) :=
    zero_le_one.trans (one_le_ratio (by positivity))
  have hle := mul_le_mul_of_nonneg_left hbound hnonneg
  rw [hprod] at hle
  exact (not_lt_of_ge hle) hfin

end FreiEstimate

open FreiEstimate
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1
  (two_dvd_of_isUnitaryPerfect three_dvd_two_pow_add_one)

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H4_R2_H1_R41.H1 := by
  intro n hn h3
  have hm : ∀ p ∈ n.primeFactors, primePower n p % 3 = 1 := fun _ hp => residue hn h3 hp
  have h2 : 2 ∈ n.primeFactors := Nat.mem_primeFactors.mpr
    ⟨Nat.prime_two, two_dvd_of_isUnitaryPerfect hn, hn.2.ne'⟩
  have he : Even (padicValNat 2 n) := by
    rw [Nat.even_iff]
    by_contra h
    have hd := three_dvd_two_pow_add_one (m := padicValNat 2 n) (by omega)
    have hr := hm 2 h2
    rw [primePower, Nat.factorization_def n Nat.prime_two] at hr
    omega
  exact ⟨he, lower_bound hn hm h2 he, fun p hp _ => hm p hp⟩
