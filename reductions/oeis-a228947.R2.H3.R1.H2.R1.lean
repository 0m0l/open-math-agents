import OMAReductions.R_oeis_a228947_R2_H3_R1
import Mathlib

/-!
# Reduction `oeis-a228947.R2.H3.R1.H2.R1`

Unconditionally proves for any odd `m` with `4 ≤ ω(m)`, `¬ 3 ∣ m`, and
`σ(m²) = m² + φ(m²)`:
1. The strict golden-ratio inequality `m * φ(m) + φ(m)² < m²`.
2. In the `ω(m) = 4` regime, BOTH `5 ∣ m` and `7 ∣ m` are forced (otherwise
   `φ(m)/m ≥ (4/5)(10/11)(12/13)(16/17) = 1536/2431 > 5/8`, contradicting
   the golden-ratio bound).

Splits `OMA.R_oeis_a228947_R2_H3_R1.H2` into `H1` (`ω(m) = 4` with `5 ∣ m`
and `7 ∣ m` forced) and `H2` (`5 ≤ ω(m)`), enriching both with the proved
golden-ratio bound.
-/

namespace OMA.R_oeis_a228947_R2_H3_R1_H2_R1

private lemma totient_sq_eq (m : ℕ) (hm : 0 < m) :
    Nat.totient (m ^ 2) = m * Nat.totient m := by
  have _ := hm
  have h1 : (Nat.totient (m ^ 2) : ℚ) =
      ((m ^ 2 : ℕ) : ℚ) * ∏ p ∈ (m ^ 2).primeFactors, (1 - (p : ℚ)⁻¹) :=
    Nat.totient_eq_mul_prod_factors (m ^ 2)
  have h2 : (Nat.totient m : ℚ) =
      (m : ℚ) * ∏ p ∈ m.primeFactors, (1 - (p : ℚ)⁻¹) :=
    Nat.totient_eq_mul_prod_factors m
  have hpf : (m ^ 2).primeFactors = m.primeFactors := by
    rw [Nat.primeFactors_pow m (by norm_num : 2 ≠ 0)]
  have hq : (Nat.totient (m ^ 2) : ℚ) = ((m * Nat.totient m : ℕ) : ℚ) := by
    rw [h1, hpf, Nat.cast_mul, h2, Nat.cast_pow]
    ring
  exact_mod_cast hq

private lemma sigma_sq_mul_totient_prime_pow_lt {p k : ℕ} (hp : p.Prime) (hk : 0 < k) :
    ArithmeticFunction.sigma 1 (p ^ (2 * k)) * Nat.totient (p ^ k) < p ^ (3 * k) := by
  have hp_pos : 0 < p := hp.pos
  have hp1 : 1 ≤ p := hp_pos
  have hsig : ArithmeticFunction.sigma 1 (p ^ (2 * k)) * (p - 1) + 1 = p ^ (2 * k + 1) := by
    rw [ArithmeticFunction.sigma_one_apply_prime_pow hp]
    have h := geom_sum_mul (p : ℤ) (2 * k + 1)
    have hcast :
        (((∑ i ∈ Finset.range (2 * k + 1), p ^ i) * (p - 1) + 1 : ℕ) : ℤ) =
          ((p ^ (2 * k + 1) : ℕ) : ℤ) := by
      push_cast [Nat.cast_sub hp1]
      linarith
    exact_mod_cast hcast
  have hsig_lt : ArithmeticFunction.sigma 1 (p ^ (2 * k)) * (p - 1) < p ^ (2 * k + 1) := by
    omega
  have htot : Nat.totient (p ^ k) = p ^ (k - 1) * (p - 1) :=
    Nat.totient_prime_pow hp hk
  rw [htot]
  calc
    ArithmeticFunction.sigma 1 (p ^ (2 * k)) * (p ^ (k - 1) * (p - 1))
        = (ArithmeticFunction.sigma 1 (p ^ (2 * k)) * (p - 1)) * p ^ (k - 1) := by ring
    _ < p ^ (2 * k + 1) * p ^ (k - 1) :=
        Nat.mul_lt_mul_of_pos_right hsig_lt (pow_pos hp_pos (k - 1))
    _ = p ^ (3 * k) := by
        rw [← pow_add]
        congr 1
        omega

private lemma nat_prod_lt_prod {ι : Type*} [DecidableEq ι] (s : Finset ι) (hs : s.Nonempty)
    (f g : ι → ℕ) (hpos : ∀ i ∈ s, 0 < f i) (hlt : ∀ i ∈ s, f i < g i) :
    ∏ i ∈ s, f i < ∏ i ∈ s, g i := by
  induction hs using Finset.Nonempty.cons_induction with
  | singleton a =>
    simpa using hlt a (by simp)
  | cons a t ha ht ih =>
    rw [Finset.prod_cons, Finset.prod_cons]
    have hfa : 0 < f a := hpos a (by simp)
    have hga : f a < g a := hlt a (by simp)
    have hft : 0 < ∏ i ∈ t, f i := Finset.prod_pos (fun i hi => hpos i (by simp [hi]))
    have hgt : ∏ i ∈ t, f i < ∏ i ∈ t, g i :=
      ih (fun i hi => hpos i (by simp [hi])) (fun i hi => hlt i (by simp [hi]))
    exact lt_trans (Nat.mul_lt_mul_of_pos_right hga hft)
      (Nat.mul_lt_mul_of_pos_left hgt (lt_trans hfa hga))

private lemma isMul_map_prod (f : ℕ → ℕ) (h1 : f 1 = 1)
    (hmul : ∀ {a b : ℕ}, Nat.Coprime a b → f (a * b) = f a * f b)
    {ι : Type*} [DecidableEq ι] (s : Finset ι) (g : ι → ℕ)
    (hpw : (s : Set ι).Pairwise (fun i j => Nat.Coprime (g i) (g j))) :
    f (∏ i ∈ s, g i) = ∏ i ∈ s, f (g i) := by
  induction s using Finset.induction_on with
  | empty => simp [h1]
  | insert a t ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha]
    have hcop : Nat.Coprime (g a) (∏ i ∈ t, g i) :=
      Nat.Coprime.prod_right fun i hi =>
        hpw (by simp) (by simp [hi]) (fun h => ha (h ▸ hi))
    rw [hmul hcop, ih (hpw.mono (by simp))]

private lemma sigma_sq_mul_totient_lt (m : ℕ) (hm : 1 < m) :
    ArithmeticFunction.sigma 1 (m ^ 2) * Nat.totient m < m ^ 3 := by
  have hm_ne : m ≠ 0 := by omega
  have hfac : ∏ p ∈ m.primeFactors, p ^ m.factorization p = m := by
    have h := Nat.prod_factorization_pow_eq_self hm_ne
    simpa [Finsupp.prod, Nat.support_factorization] using h
  have hpw : (m.primeFactors : Set ℕ).Pairwise
      (fun p q => Nat.Coprime (p ^ m.factorization p) (q ^ m.factorization q)) := by
    intro p hp q hq hpq
    exact ((Nat.coprime_primes (Nat.prime_of_mem_primeFactors hp)
      (Nat.prime_of_mem_primeFactors hq)).mpr hpq).pow _ _
  have hpw2 : (m.primeFactors : Set ℕ).Pairwise
      (fun p q => Nat.Coprime (p ^ (2 * m.factorization p)) (q ^ (2 * m.factorization q))) := by
    intro p hp q hq hpq
    exact ((Nat.coprime_primes (Nat.prime_of_mem_primeFactors hp)
      (Nat.prime_of_mem_primeFactors hq)).mpr hpq).pow _ _
  have hfac_sq : m ^ 2 = ∏ p ∈ m.primeFactors, p ^ (2 * m.factorization p) := by
    conv_lhs => rw [← hfac]
    rw [← Finset.prod_pow]
    refine Finset.prod_congr rfl fun p _ => ?_
    rw [← pow_mul, mul_comm]
  have hsig_prod : ArithmeticFunction.sigma 1 (m ^ 2) =
      ∏ p ∈ m.primeFactors, ArithmeticFunction.sigma 1 (p ^ (2 * m.factorization p)) := by
    rw [hfac_sq]
    exact isMul_map_prod (ArithmeticFunction.sigma 1)
      ArithmeticFunction.isMultiplicative_sigma.map_one
      ArithmeticFunction.isMultiplicative_sigma.map_mul_of_coprime _ _ hpw2
  have htot_prod : Nat.totient m =
      ∏ p ∈ m.primeFactors, Nat.totient (p ^ m.factorization p) := by
    conv_lhs => rw [← hfac]
    exact isMul_map_prod Nat.totient Nat.totient_one Nat.totient_mul _ _ hpw
  have hpow_prod : m ^ 3 = ∏ p ∈ m.primeFactors, p ^ (3 * m.factorization p) := by
    conv_lhs => rw [← hfac]
    rw [← Finset.prod_pow]
    refine Finset.prod_congr rfl fun p _ => ?_
    rw [← pow_mul, mul_comm]
  rw [hsig_prod, htot_prod, ← Finset.prod_mul_distrib, hpow_prod]
  have hne : m.primeFactors.Nonempty := by
    rw [Finset.nonempty_iff_ne_empty]
    intro he
    have := Nat.primeFactors_eq_empty.mp he
    omega
  refine nat_prod_lt_prod m.primeFactors hne _ _ ?_ ?_
  · intro p hp
    have hpp : p.Prime := Nat.prime_of_mem_primeFactors hp
    have hkp : 0 < m.factorization p := Nat.pos_of_ne_zero (by
      rwa [← Finsupp.mem_support_iff, Nat.support_factorization])
    have hsig_pos : 0 < ArithmeticFunction.sigma 1 (p ^ (2 * m.factorization p)) := by
      rw [ArithmeticFunction.sigma_one_apply_prime_pow hpp]
      exact Finset.sum_pos (fun i _ => pow_pos hpp.pos i) (by simp)
    have htot_pos : 0 < Nat.totient (p ^ m.factorization p) :=
      Nat.totient_pos.mpr (pow_pos hpp.pos _)
    exact Nat.mul_pos hsig_pos htot_pos
  · intro p hp
    have hpp : p.Prime := Nat.prime_of_mem_primeFactors hp
    have hkp : 0 < m.factorization p := Nat.pos_of_ne_zero (by
      rwa [← Finsupp.mem_support_iff, Nat.support_factorization])
    exact sigma_sq_mul_totient_prime_pow_lt hpp hkp

private lemma golden_ratio_bound (m : ℕ) (hm : 1 < m)
    (h : ArithmeticFunction.sigma 1 (m ^ 2) = m ^ 2 + Nat.totient (m ^ 2)) :
    m * Nat.totient m + Nat.totient m ^ 2 < m ^ 2 := by
  have hpos : 0 < m := by omega
  have hlt := sigma_sq_mul_totient_lt m hm
  rw [h, totient_sq_eq m hpos] at hlt
  have hlhs : (m ^ 2 + m * Nat.totient m) * Nat.totient m =
      m * (m * Nat.totient m + Nat.totient m ^ 2) := by ring
  have hrhs : m ^ 3 = m * m ^ 2 := by ring
  rw [hlhs, hrhs] at hlt
  exact Nat.lt_of_mul_lt_mul_left hlt

private lemma not_golden_ratio_of_ge_five_eighths {m : ℕ} (hm : 0 < m)
    (h : (5 : ℚ) / 8 ≤ (Nat.totient m : ℚ) / (m : ℚ)) :
    ¬ (m * Nat.totient m + Nat.totient m ^ 2 < m ^ 2) := by
  intro hlt
  have hm_q : (0 : ℚ) < (m : ℚ) := by exact_mod_cast hm
  have hle_q : (5 : ℚ) * (m : ℚ) ≤ 8 * (Nat.totient m : ℚ) := by
    have := (div_le_div_iff₀ (by norm_num : (0 : ℚ) < 8) hm_q).mp h
    linarith
  have hle : 5 * m ≤ 8 * Nat.totient m := by exact_mod_cast hle_q
  nlinarith

private lemma one_sub_inv_mono {a b : ℕ} (ha : 0 < a) (hab : a ≤ b) :
    (1 : ℚ) - (a : ℚ)⁻¹ ≤ 1 - (b : ℚ)⁻¹ := by
  have haq : (0 : ℚ) < (a : ℚ) := by exact_mod_cast ha
  have habq : (a : ℚ) ≤ (b : ℚ) := by exact_mod_cast hab
  have := inv_anti₀ haq habq
  linarith

private lemma prime_ge_five {p : ℕ} (hp : p.Prime) (h2 : p ≠ 2) (h3 : p ≠ 3) : 5 ≤ p := by
  have := hp.two_le
  by_contra hlt
  interval_cases p
  · exact h2 rfl
  · exact h3 rfl
  · norm_num at hp

private lemma prime_ge_seven {p : ℕ} (hp : p.Prime) (h2 : p ≠ 2) (h3 : p ≠ 3) (h5 : p ≠ 5) :
    7 ≤ p := by
  have := prime_ge_five hp h2 h3
  by_contra hlt
  interval_cases p
  · exact h5 rfl
  · norm_num at hp

private lemma prime_gt_five_ne_seven_ge_eleven {p : ℕ} (hp : p.Prime) (h : 5 < p) (h7 : p ≠ 7) :
    11 ≤ p := by
  by_contra hlt
  interval_cases p
  · norm_num at hp
  · exact h7 rfl
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp

private lemma prime_gt_seven_ge_eleven {p : ℕ} (hp : p.Prime) (h : 7 < p) : 11 ≤ p := by
  by_contra hlt
  interval_cases p <;> norm_num at hp

private lemma prime_gt_eleven_ge_thirteen {p : ℕ} (hp : p.Prime) (h : 11 < p) : 13 ≤ p := by
  by_contra hlt
  interval_cases p
  norm_num at hp

private lemma prime_gt_thirteen_ge_seventeen {p : ℕ} (hp : p.Prime) (h : 13 < p) : 17 ≤ p := by
  by_contra hlt
  interval_cases p <;> norm_num at hp

private lemma five_and_seven_dvd_of_card_four_not_three_dvd
    (m : ℕ) (hodd : Odd m) (hcard : m.primeFactors.card = 4) (h3 : ¬ 3 ∣ m)
    (hgold : m * Nat.totient m + Nat.totient m ^ 2 < m ^ 2) :
    5 ∣ m ∧ 7 ∣ m := by
  have hm_pos : 0 < m := by
    by_contra h0
    have : m = 0 := by omega
    subst this
    simp at hcard
  have hm_ne : m ≠ 0 := hm_pos.ne'
  have h2 : ¬ 2 ∣ m := by
    rintro ⟨k, hk⟩
    rcases hodd with ⟨t, ht⟩
    omega
  set l := m.primeFactors.sort (· ≤ ·) with hl_def
  have hlen : l.length = 4 := by
    rw [Finset.length_sort, hcard]
  have hsorted : l.Pairwise (· < ·) := by
    have hle : l.Pairwise (· ≤ ·) := Finset.pairwise_sort m.primeFactors (· ≤ ·)
    have hnd : l.Nodup := m.primeFactors.sort_nodup (· ≤ ·)
    change l.Pairwise (· ≠ ·) at hnd
    rw [List.pairwise_iff_getElem] at hle hnd ⊢
    intro i j hi hj hij
    exact lt_of_le_of_ne (hle i j hi hj hij) (hnd i j hi hj hij)
  have hmem_l : ∀ p ∈ l, p.Prime ∧ p ≠ 2 ∧ p ≠ 3 := by
    intro p hp
    have hpm : p ∈ m.primeFactors := (Finset.mem_sort (· ≤ ·)).mp hp
    have hpp : p.Prime := Nat.prime_of_mem_primeFactors hpm
    have hdvd : p ∣ m := Nat.dvd_of_mem_primeFactors hpm
    refine ⟨hpp, ?_, ?_⟩
    · rintro rfl; exact h2 hdvd
    · rintro rfl; exact h3 hdvd
  have hprod_eq : (Nat.totient m : ℚ) / (m : ℚ) =
      (l.map (fun p : ℕ => (1 : ℚ) - (p : ℚ)⁻¹)).prod := by
    have hm_q : (m : ℚ) ≠ 0 := by exact_mod_cast hm_ne
    rw [Nat.totient_eq_mul_prod_factors m, mul_div_cancel_left₀ _ hm_q,
      Finset.prod_eq_multiset_prod]
    have hval : m.primeFactors.val = ↑l := (m.primeFactors.sort_eq (· ≤ ·)).symm
    rw [hval, Multiset.map_coe, Multiset.prod_coe]
  obtain ⟨p₀, p₁, p₂, p₃, hl_eq⟩ : ∃ p₀ p₁ p₂ p₃, l = [p₀, p₁, p₂, p₃] := by
    match l with
    | [p₀, p₁, p₂, p₃] => exact ⟨p₀, p₁, p₂, p₃, rfl⟩
    | [] => simp at hlen
    | [_] => simp at hlen
    | [_, _] => simp at hlen
    | [_, _, _] => simp at hlen
    | _ :: _ :: _ :: _ :: _ :: _ => simp at hlen
  have hsorted' := hsorted
  have hmem_l' := hmem_l
  rw [hl_eq] at hsorted' hmem_l' hprod_eq
  simp only [List.pairwise_cons, List.mem_cons, List.not_mem_nil, or_false,
    forall_eq_or_imp, forall_eq, List.Pairwise.nil, and_true] at hsorted'
  rcases hsorted' with ⟨⟨h01, _, _⟩, ⟨h12, _⟩, h23⟩
  have ⟨hp0, hp0_2, hp0_3⟩ := hmem_l' p₀ (by simp)
  have ⟨hp1, _, _⟩ := hmem_l' p₁ (by simp)
  have ⟨hp2, _, _⟩ := hmem_l' p₂ (by simp)
  have ⟨hp3, _, _⟩ := hmem_l' p₃ (by simp)
  simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one] at hprod_eq
  have h5_dvd : 5 ∣ m := by
    by_contra h5
    have hp0_ne5 : p₀ ≠ 5 := by
      rintro rfl
      exact h5 (Nat.dvd_of_mem_primeFactors
        ((Finset.mem_sort (· ≤ ·)).mp (by rw [← hl_def, hl_eq]; simp)))
    have h0ge : 7 ≤ p₀ := prime_ge_seven hp0 hp0_2 hp0_3 hp0_ne5
    have h1ge : 11 ≤ p₁ := prime_gt_seven_ge_eleven hp1 (by omega)
    have h2ge : 13 ≤ p₂ := prime_gt_eleven_ge_thirteen hp2 (by omega)
    have h3ge : 17 ≤ p₃ := prime_gt_thirteen_ge_seventeen hp3 (by omega)
    have hb0 : (1 : ℚ) - (7 : ℚ)⁻¹ ≤ 1 - (p₀ : ℚ)⁻¹ := one_sub_inv_mono (by norm_num) h0ge
    have hb1 : (1 : ℚ) - (11 : ℚ)⁻¹ ≤ 1 - (p₁ : ℚ)⁻¹ := one_sub_inv_mono (by norm_num) h1ge
    have hb2 : (1 : ℚ) - (13 : ℚ)⁻¹ ≤ 1 - (p₂ : ℚ)⁻¹ := one_sub_inv_mono (by norm_num) h2ge
    have hb3 : (1 : ℚ) - (17 : ℚ)⁻¹ ≤ 1 - (p₃ : ℚ)⁻¹ := one_sub_inv_mono (by norm_num) h3ge
    have hge : (5 : ℚ) / 8 ≤ (Nat.totient m : ℚ) / (m : ℚ) := by
      rw [hprod_eq]
      have h23 : ((1 : ℚ) - 13⁻¹) * (1 - 17⁻¹) ≤ (1 - (p₂ : ℚ)⁻¹) * (1 - (p₃ : ℚ)⁻¹) :=
        mul_le_mul hb2 hb3 (by norm_num) (by linarith)
      have h123 : ((1 : ℚ) - 11⁻¹) * ((1 - 13⁻¹) * (1 - 17⁻¹)) ≤
          (1 - (p₁ : ℚ)⁻¹) * ((1 - (p₂ : ℚ)⁻¹) * (1 - (p₃ : ℚ)⁻¹)) :=
        mul_le_mul hb1 h23 (by norm_num) (by linarith)
      have h0123 : ((1 : ℚ) - 7⁻¹) * ((1 - 11⁻¹) * ((1 - 13⁻¹) * (1 - 17⁻¹))) ≤
          (1 - (p₀ : ℚ)⁻¹) * ((1 - (p₁ : ℚ)⁻¹) * ((1 - (p₂ : ℚ)⁻¹) * (1 - (p₃ : ℚ)⁻¹))) :=
        mul_le_mul hb0 h123 (by norm_num) (by linarith)
      linarith [show (5 : ℚ) / 8 ≤ (1 - 7⁻¹) * ((1 - 11⁻¹) * ((1 - 13⁻¹) * (1 - 17⁻¹))) by norm_num]
    exact not_golden_ratio_of_ge_five_eighths hm_pos hge hgold
  have h7_dvd : 7 ∣ m := by
    by_contra h7
    have hp1_ne7 : p₁ ≠ 7 := by
      rintro rfl
      exact h7 (Nat.dvd_of_mem_primeFactors
        ((Finset.mem_sort (· ≤ ·)).mp (by rw [← hl_def, hl_eq]; simp)))
    have h0ge : 5 ≤ p₀ := prime_ge_five hp0 hp0_2 hp0_3
    have h1ge : 11 ≤ p₁ := prime_gt_five_ne_seven_ge_eleven hp1 (by omega) hp1_ne7
    have h2ge : 13 ≤ p₂ := prime_gt_eleven_ge_thirteen hp2 (by omega)
    have h3ge : 17 ≤ p₃ := prime_gt_thirteen_ge_seventeen hp3 (by omega)
    have hb0 : (1 : ℚ) - (5 : ℚ)⁻¹ ≤ 1 - (p₀ : ℚ)⁻¹ := one_sub_inv_mono (by norm_num) h0ge
    have hb1 : (1 : ℚ) - (11 : ℚ)⁻¹ ≤ 1 - (p₁ : ℚ)⁻¹ := one_sub_inv_mono (by norm_num) h1ge
    have hb2 : (1 : ℚ) - (13 : ℚ)⁻¹ ≤ 1 - (p₂ : ℚ)⁻¹ := one_sub_inv_mono (by norm_num) h2ge
    have hb3 : (1 : ℚ) - (17 : ℚ)⁻¹ ≤ 1 - (p₃ : ℚ)⁻¹ := one_sub_inv_mono (by norm_num) h3ge
    have hge : (5 : ℚ) / 8 ≤ (Nat.totient m : ℚ) / (m : ℚ) := by
      rw [hprod_eq]
      have h23 : ((1 : ℚ) - 13⁻¹) * (1 - 17⁻¹) ≤ (1 - (p₂ : ℚ)⁻¹) * (1 - (p₃ : ℚ)⁻¹) :=
        mul_le_mul hb2 hb3 (by norm_num) (by linarith)
      have h123 : ((1 : ℚ) - 11⁻¹) * ((1 - 13⁻¹) * (1 - 17⁻¹)) ≤
          (1 - (p₁ : ℚ)⁻¹) * ((1 - (p₂ : ℚ)⁻¹) * (1 - (p₃ : ℚ)⁻¹)) :=
        mul_le_mul hb1 h23 (by norm_num) (by linarith)
      have h0123 : ((1 : ℚ) - 5⁻¹) * ((1 - 11⁻¹) * ((1 - 13⁻¹) * (1 - 17⁻¹))) ≤
          (1 - (p₀ : ℚ)⁻¹) * ((1 - (p₁ : ℚ)⁻¹) * ((1 - (p₂ : ℚ)⁻¹) * (1 - (p₃ : ℚ)⁻¹))) :=
        mul_le_mul hb0 h123 (by norm_num) (by linarith)
      linarith [show (5 : ℚ) / 8 ≤ (1 - 5⁻¹) * ((1 - 11⁻¹) * ((1 - 13⁻¹) * (1 - 17⁻¹))) by norm_num]
    exact not_golden_ratio_of_ge_five_eighths hm_pos hge hgold
  exact ⟨h5_dvd, h7_dvd⟩

/-- Odd `m` with `ω(m) = 4`, `¬ 3 ∣ m`, forced `5 ∣ m` and `7 ∣ m`, `m ∣ σ(m²)`,
and the strict golden-ratio bound `m * φ(m) + φ(m)² < m²`. -/
def H1 : Prop :=
  ∀ m : ℕ, Odd m → m.primeFactors.card = 4 →
    ¬ 3 ∣ m → 5 ∣ m → 7 ∣ m →
    m ∣ ArithmeticFunction.sigma 1 (m ^ 2) →
    m * Nat.totient m + Nat.totient m ^ 2 < m ^ 2 →
    ArithmeticFunction.sigma 1 (m ^ 2) ≠ m ^ 2 + Nat.totient (m ^ 2)

/-- Odd `m` with `5 ≤ ω(m)`, `¬ 3 ∣ m`, `m ∣ σ(m²)`, and the strict golden-ratio bound. -/
def H2 : Prop :=
  ∀ m : ℕ, Odd m → 5 ≤ m.primeFactors.card →
    ¬ 3 ∣ m →
    m ∣ ArithmeticFunction.sigma 1 (m ^ 2) →
    m * Nat.totient m + Nat.totient m ^ 2 < m ^ 2 →
    ArithmeticFunction.sigma 1 (m ^ 2) ≠ m ^ 2 + Nat.totient (m ^ 2)

theorem main : H1 → H2 → OMA.R_oeis_a228947_R2_H3_R1.H2 := by
  intro h1 h2 m hodd hcard h3 hdiv he
  have hm1 : 1 < m := by
    have hpos : 0 < m.primeFactors.card := by omega
    obtain ⟨p, hp⟩ := Finset.card_pos.mp hpos
    exact lt_of_lt_of_le (Nat.prime_of_mem_primeFactors hp).one_lt
      (Nat.le_of_dvd (by rcases hodd with ⟨k, rfl⟩; omega) (Nat.dvd_of_mem_primeFactors hp))
  have hgr := golden_ratio_bound m hm1 he
  rcases Nat.lt_or_ge m.primeFactors.card 5 with hlt | hge
  · have h4 : m.primeFactors.card = 4 := by omega
    obtain ⟨h5, h7⟩ := five_and_seven_dvd_of_card_four_not_three_dvd m hodd h4 h3 hgr
    exact h1 m hodd h4 h3 h5 h7 hdiv hgr he
  · exact h2 m hodd hge h3 hdiv hgr he

end OMA.R_oeis_a228947_R2_H3_R1_H2_R1
