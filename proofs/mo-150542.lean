import OMAStatements.S_mo_150542
import Mathlib

namespace OMA.MO150542

open OMA.S_mo_150542

open OMA.S_mo_150542

theorem main' : 
    (∀ (R : Type*) [CommRing R] (r : R),
      icoT r ^ 2 - icoH r ^ 3 = 1728 * icoF r ^ 5) ∧
    (∀ (K : Type*) [Field K] (r : K),
      icoF r ≠ 0 → 1728 - icoJ r = icoT r ^ 2 / icoF r ^ 5) ∧
    (∀ (K : Type*) [Field K] (r : K),
      r ≠ 0 →
      (-r⁻¹)⁻¹ - (-r⁻¹) = r⁻¹ - r ∧
      (icoF r ≠ 0 → icoF (-r⁻¹) ≠ 0 ∧ icoJ (-r⁻¹) = icoJ r)) ∧
    (∀ (R : Type*) [CommRing R] (r : R),
      octH r ^ 3 - octT r ^ 2 = 108 * octF r ^ 4) ∧
    (∀ (K : Type*) [Field K] (r : K),
      octF r ≠ 0 →
      octJ r - 1728 = 16 * octT r ^ 2 / octF r ^ 4 ∧
      (r ≠ 0 → octF r⁻¹ ≠ 0 ∧ octJ r⁻¹ = octJ r)) ∧
    (∀ (R : Type*) [CommRing R] (lam : R),
      256 * (lam ^ 2 - lam + 1) ^ 3 - 1728 * (lam ^ 2 * (lam - 1) ^ 2) =
        64 * ((lam + 1) * (2 * lam - 1) * (lam - 2)) ^ 2) ∧
    (∀ (K : Type*) [Field K] (lam : K),
      lam ≠ 0 → lam ≠ 1 →
      lamJ lam - 1728 =
        64 * ((lam + 1) * (2 * lam - 1) * (lam - 2)) ^ 2 / (lam ^ 2 * (lam - 1) ^ 2) ∧
      lamJ (1 - lam) = lamJ lam ∧
      lamJ lam⁻¹ = lamJ lam)
    := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro R _ r
    simp only [OMA.S_mo_150542.icoT, OMA.S_mo_150542.icoH, OMA.S_mo_150542.icoF]
    ring
  · intro K _ r hF
    have h1 : OMA.S_mo_150542.icoT r ^ 2 - OMA.S_mo_150542.icoH r ^ 3
        = 1728 * OMA.S_mo_150542.icoF r ^ 5 := by
      simp only [OMA.S_mo_150542.icoT, OMA.S_mo_150542.icoH, OMA.S_mo_150542.icoF]
      ring
    have hne : OMA.S_mo_150542.icoF r ^ 5 ≠ 0 := pow_ne_zero 5 hF
    unfold OMA.S_mo_150542.icoJ
    rw [eq_div_iff hne, sub_mul, div_mul_cancel₀ _ hne]
    linear_combination (-1 : K) * h1
  · intro K _ r hr
    constructor
    · rw [inv_neg, inv_inv]
      ring
    · intro hF
      have hF' : OMA.S_mo_150542.icoF (-r⁻¹) = OMA.S_mo_150542.icoF r / r ^ 12 := by
        simp only [OMA.S_mo_150542.icoF]
        field_simp
        ring
      have hH' : OMA.S_mo_150542.icoH (-r⁻¹) = OMA.S_mo_150542.icoH r / r ^ 20 := by
        simp only [OMA.S_mo_150542.icoH]
        field_simp
        ring
      have hd : OMA.S_mo_150542.icoF r / r ^ 12 ≠ 0 := div_ne_zero hF (pow_ne_zero 12 hr)
      constructor
      · rw [hF']
        exact hd
      · unfold OMA.S_mo_150542.icoJ
        rw [hF', hH', div_eq_div_iff (pow_ne_zero 5 hd) (pow_ne_zero 5 hF)]
        ring
  · intro R _ r
    simp only [OMA.S_mo_150542.octH, OMA.S_mo_150542.octT, OMA.S_mo_150542.octF]
    ring
  · intro K _ r hF
    have h4 : OMA.S_mo_150542.octH r ^ 3 - OMA.S_mo_150542.octT r ^ 2
        = 108 * OMA.S_mo_150542.octF r ^ 4 := by
      simp only [OMA.S_mo_150542.octH, OMA.S_mo_150542.octT, OMA.S_mo_150542.octF]
      ring
    have hne : OMA.S_mo_150542.octF r ^ 4 ≠ 0 := pow_ne_zero 4 hF
    constructor
    · unfold OMA.S_mo_150542.octJ
      rw [eq_div_iff hne, sub_mul, div_mul_cancel₀ _ hne]
      linear_combination (16 : K) * h4
    · intro hr
      have hF' : OMA.S_mo_150542.octF r⁻¹ = -OMA.S_mo_150542.octF r / r ^ 6 := by
        simp only [OMA.S_mo_150542.octF]
        field_simp
        ring
      have hH' : OMA.S_mo_150542.octH r⁻¹ = OMA.S_mo_150542.octH r / r ^ 8 := by
        simp only [OMA.S_mo_150542.octH]
        field_simp
        ring
      have hd : -OMA.S_mo_150542.octF r / r ^ 6 ≠ 0 :=
        div_ne_zero (neg_ne_zero.mpr hF) (pow_ne_zero 6 hr)
      constructor
      · rw [hF']
        exact hd
      · unfold OMA.S_mo_150542.octJ
        rw [hF', hH', div_eq_div_iff (pow_ne_zero 4 hd) hne]
        ring
  · intro R _ lam
    ring
  · intro K _ lam h0 h1
    have h6 : 256 * (lam ^ 2 - lam + 1) ^ 3 - 1728 * (lam ^ 2 * (lam - 1) ^ 2)
        = 64 * ((lam + 1) * (2 * lam - 1) * (lam - 2)) ^ 2 := by ring
    have hD : lam ^ 2 * (lam - 1) ^ 2 ≠ 0 :=
      mul_ne_zero (pow_ne_zero 2 h0) (pow_ne_zero 2 (sub_ne_zero.mpr h1))
    refine ⟨?_, ?_, ?_⟩
    · unfold OMA.S_mo_150542.lamJ
      rw [eq_div_iff hD, sub_mul, div_mul_cancel₀ _ hD]
      linear_combination h6
    · have hm : (1 - lam - 1 : K) ≠ 0 := by
        intro h
        apply h0
        linear_combination (-1 : K) * h
      have hD' : (1 - lam) ^ 2 * (1 - lam - 1) ^ 2 ≠ 0 :=
        mul_ne_zero (pow_ne_zero 2 (sub_ne_zero.mpr (Ne.symm h1))) (pow_ne_zero 2 hm)
      unfold OMA.S_mo_150542.lamJ
      rw [div_eq_div_iff hD' hD]
      ring
    · have hi : lam⁻¹ - 1 ≠ 0 := by
        intro h
        apply h1
        have h2 : lam⁻¹ = 1 := sub_eq_zero.mp h
        rw [← inv_inv lam, h2, inv_one]
      have hD'' : lam⁻¹ ^ 2 * (lam⁻¹ - 1) ^ 2 ≠ 0 :=
        mul_ne_zero (pow_ne_zero 2 (inv_ne_zero h0)) (pow_ne_zero 2 hi)
      unfold OMA.S_mo_150542.lamJ
      rw [div_eq_div_iff hD'' hD]
      field_simp
      ring

end OMA.MO150542

theorem OMA.solution : type_of% @OMA.S_mo_150542.main := by
  exact OMA.MO150542.main'
