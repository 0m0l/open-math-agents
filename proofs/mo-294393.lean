import OMAStatements.S_mo_294393
import Mathlib

open OMA.S_mo_294393

namespace OMA.P_mo_294393

lemma invariant {R : Type} [CommRing R] (a b : SylvesterCoeffs R)
    (h1 : sigma1 b = sigma1 a) (h2 : sigma2 b = sigma2 a)
    (h3 : sigma3 b = sigma3 a) (h4 : sigma4 b = sigma4 a)
    (h5 : sigma5 b = sigma5 a) (hv : vandermonde5 b = -vandermonde5 a) :
    I8 b = I8 a ∧ I16 b = I16 a ∧ I24 b = I24 a ∧ I32 b = I32 a ∧
    I40 b = I40 a ∧ I100 b = -I100 a ∧ I100 b ^ 2 = I100 a ^ 2 := by
  simp only [I8, I16, I24, I32, I40, I100, h1, h2, h3, h4, h5, hv]
  exact ⟨trivial, trivial, trivial, trivial, trivial, by ring, by ring⟩

lemma scaling {R : Type} [CommRing R] (t : R) (a : SylvesterCoeffs R) :
    I8 (a.smul t) = t ^ 8 * I8 a ∧
    I16 (a.smul t) = t ^ 16 * I16 a ∧
    I24 (a.smul t) = t ^ 24 * I24 a ∧
    I32 (a.smul t) = t ^ 32 * I32 a ∧
    I40 (a.smul t) = t ^ 40 * I40 a ∧
    I100 (a.smul t) = t ^ 100 * I100 a := by
  have h1 : sigma1 (a.smul t) = t * sigma1 a := by
    simp only [sigma1, SylvesterCoeffs.smul]
    ring
  have h2 : sigma2 (a.smul t) = t ^ 2 * sigma2 a := by
    simp only [sigma2, SylvesterCoeffs.smul]
    ring
  have h3 : sigma3 (a.smul t) = t ^ 3 * sigma3 a := by
    simp only [sigma3, SylvesterCoeffs.smul]
    ring
  have h4 : sigma4 (a.smul t) = t ^ 4 * sigma4 a := by
    simp only [sigma4, SylvesterCoeffs.smul]
    ring
  have h5 : sigma5 (a.smul t) = t ^ 5 * sigma5 a := by
    simp only [sigma5, SylvesterCoeffs.smul]
    ring
  have hv : vandermonde5 (a.smul t) = t ^ 10 * vandermonde5 a := by
    simp only [vandermonde5, SylvesterCoeffs.smul, ← mul_sub, pow_succ, pow_zero, one_mul]
    ac_rfl
  simp only [I8, I16, I24, I32, I40, I100, h1, h2, h3, h4, h5, hv]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> ring

lemma permuting {R : Type} [CommRing R] :
    IsPrimaryInvariantSkew100 (R := R) swap01 ∧
    IsPrimaryInvariantSkew100 (R := R) swap12 ∧
    IsPrimaryInvariantSkew100 (R := R) swap23 ∧
    IsPrimaryInvariantSkew100 (R := R) swap34 := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro a
    apply invariant
    all_goals simp only [swap01, sigma1, sigma2, sigma3, sigma4, sigma5, vandermonde5]
    all_goals try ac_rfl
    rw [show a.a1 - a.a0 = -(a.a0 - a.a1) by ring]
    simp only [neg_mul, mul_neg]
    congr 1
    ac_rfl
  · intro a
    apply invariant
    all_goals simp only [swap12, sigma1, sigma2, sigma3, sigma4, sigma5, vandermonde5]
    all_goals try ac_rfl
    rw [show a.a2 - a.a1 = -(a.a1 - a.a2) by ring]
    simp only [neg_mul, mul_neg]
    congr 1
    ac_rfl
  · intro a
    apply invariant
    all_goals simp only [swap23, sigma1, sigma2, sigma3, sigma4, sigma5, vandermonde5]
    all_goals try ac_rfl
    rw [show a.a3 - a.a2 = -(a.a2 - a.a3) by ring]
    simp only [neg_mul, mul_neg]
    congr 1
    ac_rfl
  · intro a
    apply invariant
    all_goals simp only [swap34, sigma1, sigma2, sigma3, sigma4, sigma5, vandermonde5]
    all_goals try ac_rfl
    rw [show a.a4 - a.a3 = -(a.a3 - a.a4) by ring]
    simp only [neg_mul, mul_neg]
    congr 1
    ac_rfl

lemma recovering {K : Type} [Field K] (h : (2 : K) ≠ 0)
    (s v8 v16 v24 v32 : K) (hs : s ≠ 0) :
    ∃ q : K × K × K × K,
      salmonPrimary q.1 q.2.1 q.2.2.1 q.2.2.2 s = (v8, v16, v24, v32, s ^ 8) ∧
      ∀ q' : K × K × K × K,
        salmonPrimary q'.1 q'.2.1 q'.2.2.1 q'.2.2.2 s = (v8, v16, v24, v32, s ^ 8) →
        q' = q := by
  have h4 : (4 : K) ≠ 0 := by
    rw [show (4 : K) = 2 * 2 by ring]
    exact mul_ne_zero h h
  have h4s : 4 * s ≠ 0 := mul_ne_zero h4 hs
  let q4 := v24 / s ^ 4
  let q3 := (q4 ^ 2 - v8) / (4 * s)
  refine ⟨(v16 / s ^ 3, v32 / s ^ 6, q3, q4), ?_, ?_⟩
  · have hm : q3 * (4 * s) = q4 ^ 2 - v8 := div_mul_cancel₀ _ h4s
    simp only [salmonPrimary, Prod.mk.injEq]
    refine ⟨?_, div_mul_cancel₀ _ (pow_ne_zero _ hs),
      div_mul_cancel₀ _ (pow_ne_zero _ hs), div_mul_cancel₀ _ (pow_ne_zero _ hs), trivial⟩
    linear_combination -hm
  · rintro ⟨a, b, c, d⟩ he
    simp only [salmonPrimary, Prod.mk.injEq] at he
    obtain ⟨he8, he16, he24, he32, _⟩ := he
    have ha : a = v16 / s ^ 3 := (eq_div_iff (pow_ne_zero _ hs)).2 he16
    have hb : b = v32 / s ^ 6 := (eq_div_iff (pow_ne_zero _ hs)).2 he32
    have hd : d = q4 := (eq_div_iff (pow_ne_zero _ hs)).2 he24
    have hc : c = q3 := by
      change c = (q4 ^ 2 - v8) / (4 * s)
      apply (eq_div_iff h4s).2
      rw [hd] at he8
      linear_combination -he8
    rw [ha, hb, hc, hd]

end OMA.P_mo_294393

open OMA.P_mo_294393

theorem OMA.solution : type_of% @OMA.S_mo_294393.main := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro R _ a x y z w
    simp only [sylvesterCubic, swap01, swap12, swap23, swap34]
    refine ⟨?_, ?_, ?_, ?_⟩ <;> ring
  · intro R _ t a
    exact scaling t a
  · intro R _
    exact permuting
  · intro R _ a
    simp only [I8, I16, I24, I32, I40]
    exact ⟨trivial, trivial, trivial, trivial, by ring⟩
  · intro K _
    exact recovering
  · intro K _ a
    simp only [I100, mul_ne_zero_iff, pow_ne_zero_iff (by decide : (18 : ℕ) ≠ 0),
      vandermonde5, AllDistinct5, sub_ne_zero, and_assoc]
  · intro R _
    norm_num [I8, I16, I24, I32, I40, I100, sigma1, sigma2, sigma3, sigma4, sigma5, vandermonde5]
