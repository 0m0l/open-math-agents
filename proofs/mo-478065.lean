import OMAStatements.S_mo_478065
import Mathlib.Tactic

namespace OMA.Mo478065Helper

open OMA.S_mo_478065

private lemma coprime_mul_three {a b c : ℕ}
    (hab : Nat.Coprime a b) (_ : Nat.Coprime b c) (hca : Nat.Coprime c a) :
    Nat.Coprime a (b * c) :=
  hab.mul_right hca.symm

private lemma part1_euler_ne_zero {p q r : ℕ} (hp : 2 ≤ p) (hq : 2 ≤ q) (hr : 2 ≤ r)
    (hcop : PairwiseCoprime p q r) : orbifoldEulerChar p q r ≠ 0 := by
  intro h
  simp only [orbifoldEulerChar] at h
  have hp0 : (p : ℚ) ≠ 0 := by positivity
  have hq0 : (q : ℚ) ≠ 0 := by positivity
  have hr0 : (r : ℚ) ≠ 0 := by positivity
  have hrat : (q : ℚ) * r + p * r + p * q = p * q * r := by
    field_simp at h
    linarith
  have hint : (q : ℤ) * r + p * r + p * q = p * q * r := by exact_mod_cast hrat
  have hdvd_int : (p : ℤ) ∣ (q : ℤ) * r := ⟨(q : ℤ) * r - r - q, by linarith⟩
  have hdvd : p ∣ q * r := by exact_mod_cast hdvd_int
  have hcop_qr : Nat.Coprime p (q * r) := coprime_mul_three hcop.1 hcop.2.1 hcop.2.2
  have hp1 : p = 1 := Nat.dvd_one.mp (hcop_qr ▸ Nat.dvd_gcd (dvd_refl p) hdvd)
  omega

private lemma part1_trichotomy {p q r : ℕ} (hp : 2 ≤ p) (hq : 2 ≤ q) (hr : 2 ≤ r)
    (hcop : PairwiseCoprime p q r) (hpq : p < q) (hqr : q < r) :
    0 < orbifoldEulerChar p q r ↔ p = 2 ∧ q = 3 ∧ r = 5 := by
  constructor
  · intro hpos
    simp only [orbifoldEulerChar] at hpos
    have hp2 : p = 2 := by
      by_contra hpne
      have hp3 : (3 : ℚ) ≤ p := by exact_mod_cast (by omega : 3 ≤ p)
      have hq4 : (4 : ℚ) ≤ q := by exact_mod_cast (by omega : 4 ≤ q)
      have hr5 : (5 : ℚ) ≤ r := by exact_mod_cast (by omega : 5 ≤ r)
      have h1 : 1 / (p : ℚ) ≤ 1 / 3 := one_div_le_one_div_of_le (by norm_num) hp3
      have h2 : 1 / (q : ℚ) ≤ 1 / 4 := one_div_le_one_div_of_le (by norm_num) hq4
      have h3 : 1 / (r : ℚ) ≤ 1 / 5 := one_div_le_one_div_of_le (by norm_num) hr5
      linarith
    subst hp2
    have hq3 : q = 3 := by
      by_contra hqne
      have hq4 : (4 : ℚ) ≤ q := by exact_mod_cast (by omega : 4 ≤ q)
      have hr5 : (5 : ℚ) ≤ r := by exact_mod_cast (by omega : 5 ≤ r)
      have h2 : 1 / (q : ℚ) ≤ 1 / 4 := one_div_le_one_div_of_le (by norm_num) hq4
      have h3 : 1 / (r : ℚ) ≤ 1 / 5 := one_div_le_one_div_of_le (by norm_num) hr5
      linarith
    subst hq3
    have hrlt : r < 6 := by
      by_contra hr6
      have hr6' : (6 : ℚ) ≤ r := by exact_mod_cast (by omega : 6 ≤ r)
      have h3 : 1 / (r : ℚ) ≤ 1 / 6 := one_div_le_one_div_of_le (by norm_num) hr6'
      linarith
    have hr45 : r = 4 ∨ r = 5 := by omega
    rcases hr45 with rfl | rfl
    · exfalso
      have := hcop.2.2
      norm_num [Nat.Coprime] at this
    · exact ⟨rfl, rfl, rfl⟩
  · rintro ⟨rfl, rfl, rfl⟩
    norm_num [orbifoldEulerChar]

private lemma homology_coprime_one {p q r : ℕ}
    (hab : Nat.Coprime p q) (hbc : Nat.Coprime q r) (hca : Nat.Coprime r p)
    (e0 : ℤ) : Int.gcd (homologyOrder e0 p q r) (p : ℤ) = 1 := by
  set g := Int.gcd (homologyOrder e0 p q r) (p : ℤ)
  have hdvd1 : (g : ℤ) ∣ homologyOrder e0 p q r := Int.gcd_dvd_left _ _
  have hdvd2 : (g : ℤ) ∣ (p : ℤ) := Int.gcd_dvd_right _ _
  have hsub : homologyOrder e0 p q r =
      (p : ℤ) * (e0 * q * r + q + r) + (q : ℤ) * r := by
    simp only [homologyOrder]; ring
  have hdvd1' : (g : ℤ) ∣ (p : ℤ) * (e0 * q * r + q + r) + (q : ℤ) * r := hsub ▸ hdvd1
  have hdvd_qr : (g : ℤ) ∣ (q : ℤ) * r :=
    (Int.dvd_add_right (dvd_mul_of_dvd_left hdvd2 _)).mp hdvd1'
  have hnat1 : g ∣ p := Int.natCast_dvd_natCast.mp hdvd2
  have hnat2 : g ∣ q * r := by exact_mod_cast hdvd_qr
  have hcop_qr : Nat.Coprime p (q * r) := coprime_mul_three hab hbc hca
  exact Nat.dvd_one.mp (hcop_qr ▸ Nat.dvd_gcd hnat1 hnat2)

private lemma part1_homology_gcd {p q r : ℕ} (hcop : PairwiseCoprime p q r) (e0 : ℤ) :
    Int.gcd (homologyOrder e0 p q r) (p * q * r : ℤ) = 1 := by
  have hp1 : Nat.Coprime (homologyOrder e0 p q r).natAbs p :=
    homology_coprime_one hcop.1 hcop.2.1 hcop.2.2 e0
  have hq1 : Nat.Coprime (homologyOrder e0 p q r).natAbs q := by
    have hsym : homologyOrder e0 p q r = homologyOrder e0 q r p := by
      simp only [homologyOrder]; ring
    have := homology_coprime_one hcop.2.1 hcop.2.2 hcop.1 e0
    rwa [← hsym] at this
  have hr1 : Nat.Coprime (homologyOrder e0 p q r).natAbs r := by
    have hsym : homologyOrder e0 p q r = homologyOrder e0 r p q := by
      simp only [homologyOrder]; ring
    have := homology_coprime_one hcop.2.2 hcop.1 hcop.2.1 e0
    rwa [← hsym] at this
  have hmul : Nat.Coprime (homologyOrder e0 p q r).natAbs (p * q * r) :=
    (hp1.mul_right hq1).mul_right hr1
  have hnat : ((p : ℤ) * q * r).natAbs = p * q * r := by
    exact_mod_cast Int.natAbs_natCast (p * q * r)
  simp only [Int.gcd, hnat]
  exact hmul.gcd_eq_one

private lemma part1_homology_ne_zero {p q r : ℕ} (hp : 2 ≤ p) (hq : 2 ≤ q) (hr : 2 ≤ r)
    (hcop : PairwiseCoprime p q r) (e0 : ℤ) : homologyOrder e0 p q r ≠ 0 := by
  intro h0
  have hgcd := part1_homology_gcd hcop e0
  rw [h0] at hgcd
  simp only [Int.gcd_zero_left] at hgcd
  have hnat : ((p : ℤ) * q * r).natAbs = p * q * r := by
    exact_mod_cast Int.natAbs_natCast (p * q * r)
  rw [hnat] at hgcd
  have h4 : 4 ≤ p * q := by nlinarith
  nlinarith

private lemma part1_seifert_ne_zero {p q r : ℕ} (hp : 2 ≤ p) (hq : 2 ≤ q) (hr : 2 ≤ r)
    (hcop : PairwiseCoprime p q r) (e0 : ℤ) :
    seifertEulerNumber (standardSeifert e0 p q r hp hq hr) ≠ 0 := by
  intro h0
  simp only [seifertEulerNumber, standardSeifert] at h0
  have hp0 : (p : ℚ) ≠ 0 := by positivity
  have hq0 : (q : ℚ) ≠ 0 := by positivity
  have hr0 : (r : ℚ) ≠ 0 := by positivity
  have hN : (homologyOrder e0 p q r : ℚ) = 0 := by
    simp only [homologyOrder]
    push_cast
    field_simp at h0
    linear_combination -h0
  have hN0 : homologyOrder e0 p q r = 0 := by exact_mod_cast hN
  exact part1_homology_ne_zero hp hq hr hcop e0 hN0

private lemma part2_rigidity {p q r : ℕ} (_ : 2 ≤ p) (_ : 2 ≤ q) (_ : 2 ≤ r)
    (hcop : PairwiseCoprime p q r)
    (G : Type) [Group G] [Fintype G] (C : RegularOrbifoldCover p q r G) :
    orderOf C.g1 * orderOf C.g2 * orderOf C.g3 ∣ C.degree ∧
    (1 < C.degree →
      2 ≤ orderOf C.g1 ∧ 2 ≤ orderOf C.g2 ∧ 2 ≤ orderOf C.g3 ∧
      (C.numExceptionalFibers = 0 ∨ 6 ≤ C.numExceptionalFibers) ∧
      C.numExceptionalFibers ≠ 3) := by
  set d1 := orderOf C.g1
  set d2 := orderOf C.g2
  set d3 := orderOf C.g3
  have hd1p : d1 ∣ p := orderOf_dvd_of_pow_eq_one C.hp
  have hd2q : d2 ∣ q := orderOf_dvd_of_pow_eq_one C.hq
  have hd3r : d3 ∣ r := orderOf_dvd_of_pow_eq_one C.hr
  have hc12 : Nat.Coprime d1 d2 := hcop.1.coprime_dvd_left hd1p |>.coprime_dvd_right hd2q
  have hc23 : Nat.Coprime d2 d3 := hcop.2.1.coprime_dvd_left hd2q |>.coprime_dvd_right hd3r
  have hc31 : Nat.Coprime d3 d1 := hcop.2.2.coprime_dvd_left hd3r |>.coprime_dvd_right hd1p
  have hd1m : d1 ∣ C.degree := orderOf_dvd_card
  have hd2m : d2 ∣ C.degree := orderOf_dvd_card
  have hd3m : d3 ∣ C.degree := orderOf_dvd_card
  have hdvd : d1 * d2 * d3 ∣ C.degree :=
    (hc31.symm.mul_left hc23).mul_dvd_of_dvd_of_dvd
      (hc12.mul_dvd_of_dvd_of_dvd hd1m hd2m) hd3m
  refine ⟨hdvd, ?_⟩
  intro hdeg
  have hnt : ∃ x : G, x ≠ 1 := by
    have : Nontrivial G := Fintype.one_lt_card_iff_nontrivial.mp hdeg
    exact exists_ne (1 : G)
  have hd1_ne1 : d1 ≠ 1 := by
    intro h1
    have hg1 : C.g1 = 1 := orderOf_eq_one_iff.mp h1
    have h23 : C.g2 * C.g3 = 1 := by simpa [hg1] using C.hprod
    have hg3 : C.g3 = C.g2⁻¹ := eq_inv_of_mul_eq_one_right h23
    have hd23 : d3 = d2 := by simp [d2, d3, hg3, orderOf_inv]
    have hd21 : d2 = 1 := by simpa [Nat.Coprime, hd23] using hc23
    have hg2 : C.g2 = 1 := orderOf_eq_one_iff.mp hd21
    have hg3' : C.g3 = 1 := by simp [hg3, hg2]
    have hsub : Subgroup.closure ({C.g1, C.g2, C.g3} : Set G) = ⊥ := by
      rw [eq_bot_iff, Subgroup.closure_le]
      intro x hx
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
      rcases hx with rfl | rfl | rfl <;> simp [hg1, hg2, hg3']
    rw [C.hgen] at hsub
    obtain ⟨x, hx⟩ := hnt
    have : x ∈ (⊥ : Subgroup G) := hsub ▸ Subgroup.mem_top x
    exact hx (Subgroup.mem_bot.mp this)
  have hd2_ne1 : d2 ≠ 1 := by
    intro h1
    have hg2 : C.g2 = 1 := orderOf_eq_one_iff.mp h1
    have h13 : C.g1 * C.g3 = 1 := by simpa [hg2] using C.hprod
    have hg3 : C.g3 = C.g1⁻¹ := eq_inv_of_mul_eq_one_right h13
    have hd13 : d3 = d1 := by simp [d1, d3, hg3, orderOf_inv]
    have hd11 : d1 = 1 := by simpa [Nat.Coprime, hd13] using hc31
    exact hd1_ne1 hd11
  have hd3_ne1 : d3 ≠ 1 := by
    intro h1
    have hg3 : C.g3 = 1 := orderOf_eq_one_iff.mp h1
    have h12 : C.g1 * C.g2 = 1 := by simpa [hg3] using C.hprod
    have hg2 : C.g2 = C.g1⁻¹ := eq_inv_of_mul_eq_one_right h12
    have hd12 : d2 = d1 := by simp [d1, d2, hg2, orderOf_inv]
    have hd11 : d1 = 1 := by simpa [Nat.Coprime, hd12] using hc12
    exact hd1_ne1 hd11
  have hd1_pos : 0 < d1 := orderOf_pos C.g1
  have hd2_pos : 0 < d2 := orderOf_pos C.g2
  have hd3_pos : 0 < d3 := orderOf_pos C.g3
  have hd1_ge2 : 2 ≤ d1 := by omega
  have hd2_ge2 : 2 ≤ d2 := by omega
  have hd3_ge2 : 2 ≤ d3 := by omega
  have hle : d1 * d2 * d3 ≤ C.degree := Nat.le_of_dvd (by omega) hdvd
  have h6_of_cop : ∀ a b : ℕ, 2 ≤ a → 2 ≤ b → Nat.Coprime a b → 6 ≤ a * b := by
    intro a b ha hb hab
    have hne : a ≠ b := by
      intro h
      subst h
      have : a = 1 := by simpa [Nat.Coprime] using hab
      omega
    rcases (show a = 2 ∨ 3 ≤ a by omega) with rfl | ha3
    · have : 3 ≤ b := by omega
      nlinarith
    · nlinarith
  have h6_1 : 6 ≤ C.degree / d1 := by
    have hprod6 : 6 ≤ d2 * d3 := h6_of_cop d2 d3 hd2_ge2 hd3_ge2 hc23
    have hdiv : d2 * d3 ≤ C.degree / d1 :=
      (Nat.le_div_iff_mul_le hd1_pos).mpr (by nlinarith)
    omega
  have h6_2 : 6 ≤ C.degree / d2 := by
    have hprod6 : 6 ≤ d1 * d3 := h6_of_cop d1 d3 hd1_ge2 hd3_ge2 hc31.symm
    have hdiv : d1 * d3 ≤ C.degree / d2 :=
      (Nat.le_div_iff_mul_le hd2_pos).mpr (by nlinarith)
    omega
  have h6_3 : 6 ≤ C.degree / d3 := by
    have hprod6 : 6 ≤ d1 * d2 := h6_of_cop d1 d2 hd1_ge2 hd2_ge2 hc12
    have hdiv : d1 * d2 ≤ C.degree / d3 :=
      (Nat.le_div_iff_mul_le hd3_pos).mpr (by nlinarith)
    omega
  refine ⟨hd1_ge2, hd2_ge2, hd3_ge2, ?_, ?_⟩
  · simp only [RegularOrbifoldCover.numExceptionalFibers, RegularOrbifoldCover.degree] at *
    change (if d1 < p then Fintype.card G / d1 else 0) +
           (if d2 < q then Fintype.card G / d2 else 0) +
           (if d3 < r then Fintype.card G / d3 else 0) = 0 ∨
      6 ≤ (if d1 < p then Fintype.card G / d1 else 0) +
          (if d2 < q then Fintype.card G / d2 else 0) +
          (if d3 < r then Fintype.card G / d3 else 0)
    by_cases h1 : d1 < p <;> by_cases h2 : d2 < q <;> by_cases h3 : d3 < r <;>
      simp [h1, h2, h3] <;> omega
  · intro h3
    simp only [RegularOrbifoldCover.numExceptionalFibers, RegularOrbifoldCover.degree] at *
    change (if d1 < p then Fintype.card G / d1 else 0) +
           (if d2 < q then Fintype.card G / d2 else 0) +
           (if d3 < r then Fintype.card G / d3 else 0) = 3 at h3
    by_cases h1 : d1 < p <;> by_cases h2 : d2 < q <;> by_cases h3' : d3 < r <;>
      simp [h1, h2, h3'] at h3 <;> omega

private lemma part3_pure_fiber_iff {p q r ℓ : ℕ}
    (hcop : PairwiseCoprime p q r) (e0 : ℤ) (hℓ : 1 ≤ ℓ) :
    Nonempty (PureFiberQuotient e0 p q r ℓ) ↔ (ℓ : ℤ) ∣ homologyOrder e0 p q r := by
  have : NeZero ℓ := ⟨by omega⟩
  constructor
  · rintro ⟨φ⟩
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
    have hha : (p : ZMod ℓ) * φ.fa + 1 = 0 := φ.ha
    have hhb : (q : ZMod ℓ) * φ.fb + 1 = 0 := φ.hb
    have hhc : (r : ZMod ℓ) * φ.fc + 1 = 0 := φ.hc
    have habc : φ.fa + φ.fb + φ.fc = (e0 : ZMod ℓ) := φ.habc
    simp only [homologyOrder]
    push_cast
    linear_combination ((q : ZMod ℓ) * r) * hha + ((p : ZMod ℓ) * r) * hhb +
      ((p : ZMod ℓ) * q) * hhc - ((p : ZMod ℓ) * q * r) * habc
  · intro hdvd
    have hℓ_dvd_abs : ℓ ∣ (homologyOrder e0 p q r).natAbs := Int.natCast_dvd.mp hdvd
    have hgcd := part1_homology_gcd hcop e0
    have hnat : ((p : ℤ) * q * r).natAbs = p * q * r := by
      exact_mod_cast Int.natAbs_natCast (p * q * r)
    have hcop_abs : Nat.Coprime (homologyOrder e0 p q r).natAbs (p * q * r) := by
      simpa [Int.gcd, hnat] using hgcd
    have hcop_pqr : Nat.Coprime ℓ (p * q * r) := hcop_abs.coprime_dvd_left hℓ_dvd_abs
    have hcop_p : Nat.Coprime p ℓ := (hcop_pqr.coprime_dvd_right (dvd_mul_of_dvd_left (dvd_mul_right p q) r)).symm
    have hcop_q : Nat.Coprime q ℓ := (hcop_pqr.coprime_dvd_right (dvd_mul_of_dvd_left (dvd_mul_left q p) r)).symm
    have hcop_r : Nat.Coprime r ℓ := (hcop_pqr.coprime_dvd_right (dvd_mul_left r (p * q))).symm
    refine ⟨⟨-(p : ZMod ℓ)⁻¹, -(q : ZMod ℓ)⁻¹, -(r : ZMod ℓ)⁻¹, ?_, ?_, ?_, ?_⟩⟩
    · rw [mul_neg, ZMod.coe_mul_inv_eq_one p hcop_p, neg_add_cancel]
    · rw [mul_neg, ZMod.coe_mul_inv_eq_one q hcop_q, neg_add_cancel]
    · rw [mul_neg, ZMod.coe_mul_inv_eq_one r hcop_r, neg_add_cancel]
    · have hN0 : (homologyOrder e0 p q r : ZMod ℓ) = 0 :=
        (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr hdvd
      have hmul : ((p * q * r : ℕ) : ZMod ℓ) * (-(p : ZMod ℓ)⁻¹ + -(q : ZMod ℓ)⁻¹ + -(r : ZMod ℓ)⁻¹ - (e0 : ZMod ℓ)) = 0 := by
        have hp1 : (p : ZMod ℓ) * (p : ZMod ℓ)⁻¹ = 1 := ZMod.coe_mul_inv_eq_one p hcop_p
        have hq1 : (q : ZMod ℓ) * (q : ZMod ℓ)⁻¹ = 1 := ZMod.coe_mul_inv_eq_one q hcop_q
        have hr1 : (r : ZMod ℓ) * (r : ZMod ℓ)⁻¹ = 1 := ZMod.coe_mul_inv_eq_one r hcop_r
        simp only [homologyOrder] at hN0
        push_cast at hN0 ⊢
        linear_combination -((q : ZMod ℓ) * r) * hp1 - ((p : ZMod ℓ) * r) * hq1 -
          ((p : ZMod ℓ) * q) * hr1 - hN0
      have hinv : ((p * q * r : ℕ) : ZMod ℓ) * ((p * q * r : ℕ) : ZMod ℓ)⁻¹ = 1 :=
        ZMod.coe_mul_inv_eq_one (p * q * r) hcop_pqr.symm
      have hsub : -(p : ZMod ℓ)⁻¹ + -(q : ZMod ℓ)⁻¹ + -(r : ZMod ℓ)⁻¹ - (e0 : ZMod ℓ) = 0 := by
        calc -(p : ZMod ℓ)⁻¹ + -(q : ZMod ℓ)⁻¹ + -(r : ZMod ℓ)⁻¹ - (e0 : ZMod ℓ)
            = 1 * (-(p : ZMod ℓ)⁻¹ + -(q : ZMod ℓ)⁻¹ + -(r : ZMod ℓ)⁻¹ - (e0 : ZMod ℓ)) := (one_mul _).symm
          _ = (((p * q * r : ℕ) : ZMod ℓ) * ((p * q * r : ℕ) : ZMod ℓ)⁻¹) *
                (-(p : ZMod ℓ)⁻¹ + -(q : ZMod ℓ)⁻¹ + -(r : ZMod ℓ)⁻¹ - (e0 : ZMod ℓ)) := by rw [hinv]
          _ = ((p * q * r : ℕ) : ZMod ℓ)⁻¹ *
                (((p * q * r : ℕ) : ZMod ℓ) * (-(p : ZMod ℓ)⁻¹ + -(q : ZMod ℓ)⁻¹ + -(r : ZMod ℓ)⁻¹ - (e0 : ZMod ℓ))) := by ring
          _ = 0 := by rw [hmul, mul_zero]
      exact sub_eq_zero.mp hsub

private lemma part3_pure_fiber_unique {e0 : ℤ} {p q r ℓ : ℕ}
    (φ ψ : PureFiberQuotient e0 p q r ℓ) : φ = ψ := by
  have h1 : φ.fa = ψ.fa := by linear_combination -ψ.fa * φ.ha + φ.fa * ψ.ha
  have h2 : φ.fb = ψ.fb := by linear_combination -ψ.fb * φ.hb + φ.fb * ψ.hb
  have h3 : φ.fc = ψ.fc := by linear_combination -ψ.fc * φ.hc + φ.fc * ψ.hc
  cases φ; cases ψ; congr 1

private lemma inv_zmod_lift_spec (ℓ n : ℕ) (hn : 2 ≤ n) (hcop : Nat.Coprime ℓ n) :
    ∃ b : ℤ, ((ℓ : ℤ) * b - 1) % (n : ℤ) = 0 ∧ Int.gcd b n = 1 := by
  have : NeZero n := ⟨by omega⟩
  refine ⟨((ℓ : ZMod n)⁻¹.val : ℤ), ?_, ?_⟩
  · apply Int.emod_eq_zero_of_dvd
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
    push_cast
    rw [ZMod.natCast_zmod_val, ZMod.coe_mul_inv_eq_one ℓ hcop, sub_self]
  · set b : ℤ := ((ℓ : ZMod n)⁻¹.val : ℤ)
    have hdvd_n : (n : ℤ) ∣ (ℓ : ℤ) * b - 1 := by
      rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
      dsimp only [b]
      push_cast
      rw [ZMod.natCast_zmod_val, ZMod.coe_mul_inv_eq_one ℓ hcop, sub_self]
    set g := Int.gcd b (n : ℤ)
    have hg1 : (g : ℤ) ∣ b := Int.gcd_dvd_left _ _
    have hg2 : (g : ℤ) ∣ (n : ℤ) := Int.gcd_dvd_right _ _
    have hg_sub : (g : ℤ) ∣ (ℓ : ℤ) * b - 1 := dvd_trans hg2 hdvd_n
    have hg_one : (g : ℤ) ∣ 1 := by
      have := dvd_sub (dvd_mul_of_dvd_right hg1 (ℓ : ℤ)) hg_sub
      simpa using this
    exact Int.natCast_dvd_natCast.mp hg_one |> Nat.dvd_one.mp

private lemma dvd_sub_of_inv {ℓ a b c : ℕ} {e0 K ba bb bc : ℤ}
    (hcop : Nat.Coprime ℓ a)
    (hba : (a : ℤ) ∣ (ℓ : ℤ) * ba - 1)
    (hK : (ℓ : ℤ) * K = e0 * a * b * c + a * b + b * c + c * a) :
    (a : ℤ) ∣ K - (ba * b * c + bb * a * c + bc * a * b) := by
  have hcop_int : IsCoprime (a : ℤ) (ℓ : ℤ) := Nat.isCoprime_iff_coprime.mpr hcop.symm
  apply hcop_int.dvd_of_dvd_mul_left
  have hrew : (ℓ : ℤ) * (K - (ba * b * c + bb * a * c + bc * a * b)) =
      (a : ℤ) * (e0 * b * c + b + c - ℓ * bb * c - ℓ * bc * b) -
        ((ℓ : ℤ) * ba - 1) * (b * c) := by
    linear_combination hK
  rw [hrew]
  exact dvd_sub (dvd_mul_right _ _) (dvd_mul_of_dvd_left hba _)

private lemma part3_exists_cover {p q r : ℕ} (hp : 2 ≤ p) (hq : 2 ≤ q) (hr : 2 ≤ r)
    (hcop : PairwiseCoprime p q r) (e0 : ℤ) {ℓ : ℕ} (hℓ : 1 ≤ ℓ)
    (hdvd : (ℓ : ℤ) ∣ homologyOrder e0 p q r) :
    ∃ M' : SeifertSpace,
      M'.p = p ∧ M'.q = q ∧ M'.r = r ∧
      ((ℓ : ℤ) * M'.b1 - 1) % (p : ℤ) = 0 ∧
      ((ℓ : ℤ) * M'.b2 - 1) % (q : ℤ) = 0 ∧
      ((ℓ : ℤ) * M'.b3 - 1) % (r : ℤ) = 0 ∧
      IsFiberCoverData (standardSeifert e0 p q r hp hq hr) M' 1 ℓ ∧
      (ℓ : ℚ) = seifertEulerNumber (standardSeifert e0 p q r hp hq hr) /
        seifertEulerNumber M' := by
  have hℓ_dvd_abs : ℓ ∣ (homologyOrder e0 p q r).natAbs := Int.natCast_dvd.mp hdvd
  have hnat : ((p : ℤ) * q * r).natAbs = p * q * r := by
    exact_mod_cast Int.natAbs_natCast (p * q * r)
  have hcop_abs : Nat.Coprime (homologyOrder e0 p q r).natAbs (p * q * r) := by
    simpa [Int.gcd, hnat] using part1_homology_gcd hcop e0
  have hcop_pqr : Nat.Coprime ℓ (p * q * r) := hcop_abs.coprime_dvd_left hℓ_dvd_abs
  have hcop_p : Nat.Coprime ℓ p := hcop_pqr.coprime_dvd_right (dvd_mul_of_dvd_left (dvd_mul_right p q) r)
  have hcop_q : Nat.Coprime ℓ q := hcop_pqr.coprime_dvd_right (dvd_mul_of_dvd_left (dvd_mul_left q p) r)
  have hcop_r : Nat.Coprime ℓ r := hcop_pqr.coprime_dvd_right (dvd_mul_left r (p * q))
  obtain ⟨b1, hb1_mod, hb1_gcd⟩ := inv_zmod_lift_spec ℓ p hp hcop_p
  obtain ⟨b2, hb2_mod, hb2_gcd⟩ := inv_zmod_lift_spec ℓ q hq hcop_q
  obtain ⟨b3, hb3_mod, hb3_gcd⟩ := inv_zmod_lift_spec ℓ r hr hcop_r
  obtain ⟨K, hK⟩ := hdvd
  have hK' : (ℓ : ℤ) * K = e0 * p * q * r + p * q + q * r + r * p := hK.symm
  set S : ℤ := b1 * q * r + b2 * p * r + b3 * p * q
  have hp_dvd_K : (p : ℤ) ∣ K - S :=
    dvd_sub_of_inv hcop_p (Int.dvd_of_emod_eq_zero hb1_mod) hK'
  have hq_dvd_K : (q : ℤ) ∣ K - S := by
    have hK_q : (ℓ : ℤ) * K = e0 * q * p * r + q * p + p * r + r * q := by linear_combination hK'
    have h := dvd_sub_of_inv (bb := b1) (bc := b3) hcop_q (Int.dvd_of_emod_eq_zero hb2_mod) hK_q
    convert h using 2; ring
  have hr_dvd_K : (r : ℤ) ∣ K - S := by
    have hK_r : (ℓ : ℤ) * K = e0 * r * p * q + r * p + p * q + q * r := by linear_combination hK'
    have h := dvd_sub_of_inv (bb := b1) (bc := b2) hcop_r (Int.dvd_of_emod_eq_zero hb3_mod) hK_r
    convert h using 2; ring
  have hpq_cop : IsCoprime (p : ℤ) (q : ℤ) := Nat.isCoprime_iff_coprime.mpr hcop.1
  have hpqr_cop : IsCoprime ((p : ℤ) * q) (r : ℤ) :=
    Nat.isCoprime_iff_coprime.mpr (hcop.2.2.symm.mul_left hcop.2.1)
  have hpqr_dvd : (p : ℤ) * q * r ∣ K - S :=
    hpqr_cop.mul_dvd (hpq_cop.mul_dvd hp_dvd_K hq_dvd_K) hr_dvd_K
  obtain ⟨e0', he0'⟩ := hpqr_dvd
  let M' : SeifertSpace :=
    { e0 := e0'
      p := p
      q := q
      r := r
      b1 := b1
      b2 := b2
      b3 := b3
      hp := hp
      hq := hq
      hr := hr
      hcop1 := hb1_gcd
      hcop2 := hb2_gcd
      hcop3 := hb3_gcd }
  have heuler : seifertEulerNumber M' =
      ((1 : ℚ) / (ℓ : ℚ)) * seifertEulerNumber (standardSeifert e0 p q r hp hq hr) := by
    have hsum_int : (ℓ : ℤ) * (e0' * p * q * r + b1 * q * r + b2 * p * r + b3 * p * q) =
        homologyOrder e0 p q r := by
      have h1 : e0' * p * q * r + S = K := by linarith
      calc (ℓ : ℤ) * (e0' * p * q * r + b1 * q * r + b2 * p * r + b3 * p * q)
          = (ℓ : ℤ) * (e0' * p * q * r + S) := by simp only [S]; ring
        _ = (ℓ : ℤ) * K := by rw [h1]
        _ = homologyOrder e0 p q r := hK.symm
    have hsum_rat : (ℓ : ℚ) * (e0' * p * q * r + b1 * q * r + b2 * p * r + b3 * p * q) =
        (homologyOrder e0 p q r : ℚ) := by exact_mod_cast hsum_int
    simp only [seifertEulerNumber, standardSeifert, M']
    have hp0 : (p : ℚ) ≠ 0 := by positivity
    have hq0 : (q : ℚ) ≠ 0 := by positivity
    have hr0 : (r : ℚ) ≠ 0 := by positivity
    have hℓ0 : (ℓ : ℚ) ≠ 0 := by positivity
    simp only [homologyOrder] at hsum_rat
    push_cast at hsum_rat
    field_simp
    linear_combination -hsum_rat
  refine ⟨M', rfl, rfl, rfl, hb1_mod, hb2_mod, hb3_mod, ?_, ?_⟩
  · refine ⟨le_rfl, hℓ, ?_, ?_⟩
    · simp [M', standardSeifert]
    · simpa using heuler
  · have he_ne : seifertEulerNumber (standardSeifert e0 p q r hp hq hr) ≠ 0 :=
      part1_seifert_ne_zero hp hq hr hcop e0
    have hℓ0 : (ℓ : ℚ) ≠ 0 := by positivity
    rw [heuler]
    field_simp

private lemma part3_degree_formulas {p q r : ℕ} (hp : 2 ≤ p) (hq : 2 ≤ q) (hr : 2 ≤ r)
    (hcop : PairwiseCoprime p q r) (e0 : ℤ)
    (M' : SeifertSpace) (m ℓ : ℕ)
    (hcov : IsFiberCoverData (standardSeifert e0 p q r hp hq hr) M' m ℓ) :
    (m : ℚ) = orbifoldEulerChar M'.p M'.q M'.r / orbifoldEulerChar p q r ∧
    (ℓ : ℚ) = (orbifoldEulerChar M'.p M'.q M'.r / orbifoldEulerChar p q r) *
      (seifertEulerNumber (standardSeifert e0 p q r hp hq hr) /
        seifertEulerNumber M') ∧
    ((m * ℓ : ℕ) : ℚ) = (orbifoldEulerChar M'.p M'.q M'.r / orbifoldEulerChar p q r) ^ 2 *
      (seifertEulerNumber (standardSeifert e0 p q r hp hq hr) /
        seifertEulerNumber M') := by
  rcases hcov with ⟨hm, hℓ, hchi, he⟩
  have hchi0 : orbifoldEulerChar p q r ≠ 0 := part1_euler_ne_zero hp hq hr hcop
  have he0 : seifertEulerNumber (standardSeifert e0 p q r hp hq hr) ≠ 0 :=
    part1_seifert_ne_zero hp hq hr hcop e0
  have hm0 : (m : ℚ) ≠ 0 := by positivity
  have hℓ0 : (ℓ : ℚ) ≠ 0 := by positivity
  have he'0 : seifertEulerNumber M' ≠ 0 := by
    rw [he]
    exact mul_ne_zero (div_ne_zero hm0 hℓ0) he0
  change orbifoldEulerChar M'.p M'.q M'.r = (m : ℚ) * orbifoldEulerChar p q r at hchi
  refine ⟨?_, ?_, ?_⟩
  · rw [hchi]; field_simp
  · rw [hchi, he]; field_simp
  · rw [hchi, he]; push_cast; field_simp

private lemma part4_sharpness :
    ∃ (G : Type) (_ : Group G) (_ : Fintype G) (C : RegularOrbifoldCover 2 5 10 G),
      C.degree = 2 ∧
      C.numExceptionalFibers = 3 ∧
      orbifoldEulerChar 5 5 5 = 2 * orbifoldEulerChar 2 5 10 := by
  refine ⟨Multiplicative (ZMod 2), inferInstance, inferInstance, ?_, ?_, ?_, ?_⟩
  · refine
      { g1 := Multiplicative.ofAdd (1 : ZMod 2)
        g2 := Multiplicative.ofAdd (0 : ZMod 2)
        g3 := Multiplicative.ofAdd (1 : ZMod 2)
        hprod := ?_
        hp := ?_
        hq := ?_
        hr := ?_
        hgen := ?_ }
    · decide
    · decide
    · decide
    · decide
    · rw [eq_top_iff]
      intro x _
      have h : ∀ y : Multiplicative (ZMod 2),
          y = Multiplicative.ofAdd (0 : ZMod 2) ∨ y = Multiplicative.ofAdd (1 : ZMod 2) := by decide
      rcases h x with rfl | rfl
      · exact Subgroup.subset_closure (by simp)
      · exact Subgroup.subset_closure (by simp)
  · simp [RegularOrbifoldCover.degree]
  · simp only [RegularOrbifoldCover.numExceptionalFibers]
    have hg1 : orderOf (Multiplicative.ofAdd (1 : ZMod 2)) = 2 := by
      have hdvd : orderOf (Multiplicative.ofAdd (1 : ZMod 2)) ∣ 2 :=
        orderOf_dvd_of_pow_eq_one (by decide)
      have hle : orderOf (Multiplicative.ofAdd (1 : ZMod 2)) ≤ 2 :=
        Nat.le_of_dvd (by decide) hdvd
      have hne1 : orderOf (Multiplicative.ofAdd (1 : ZMod 2)) ≠ 1 := by
        intro h
        have := orderOf_eq_one_iff.mp h
        contradiction
      have hpos : 0 < orderOf (Multiplicative.ofAdd (1 : ZMod 2)) := orderOf_pos _
      omega
    have hcard : Fintype.card (Multiplicative (ZMod 2)) = 2 := by simp
    simp [hg1, hcard]
  · norm_num [orbifoldEulerChar]

end OMA.Mo478065Helper

theorem OMA.solution : type_of% @OMA.S_mo_478065.main := by
  refine ⟨?_, ?_, ?_, OMA.Mo478065Helper.part4_sharpness⟩
  · intro p q r hp hq hr hcop
    refine ⟨OMA.Mo478065Helper.part1_euler_ne_zero hp hq hr hcop,
      fun ⟨hpq, hqr⟩ => OMA.Mo478065Helper.part1_trichotomy hp hq hr hcop hpq hqr,
      fun e0 hp' hq' hr' =>
        ⟨OMA.Mo478065Helper.part1_seifert_ne_zero hp' hq' hr' hcop e0,
         OMA.Mo478065Helper.part1_homology_ne_zero hp' hq' hr' hcop e0,
         OMA.Mo478065Helper.part1_homology_gcd hcop e0⟩⟩
  · intro p q r hp hq hr hcop G _ _ C
    exact OMA.Mo478065Helper.part2_rigidity hp hq hr hcop G C
  · intro p q r hp hq hr hcop e0
    refine ⟨?_, ?_⟩
    · intro ℓ hℓ
      refine ⟨OMA.Mo478065Helper.part3_pure_fiber_iff hcop e0 hℓ,
        fun φ ψ => OMA.Mo478065Helper.part3_pure_fiber_unique φ ψ,
        fun hdvd => OMA.Mo478065Helper.part3_exists_cover hp hq hr hcop e0 hℓ hdvd⟩
    · intro M' m ℓ hcov
      exact OMA.Mo478065Helper.part3_degree_formulas hp hq hr hcop e0 M' m ℓ hcov
