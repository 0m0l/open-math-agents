import OMAStatements.S_mo_485529
import Mathlib
open Complex renaming normSq → 𝒜,star_def → 𝒪,normSq_nonneg → 𝒯,ofReal_mul → 𝒰,normSq_ofReal → 𝒱,ofReal_re → 𝒳,conj_ofReal → 𝒴,sub_re → 𝓃,re_sum → 𝓈,mul_re → 𝓌,ofReal_sum → 𝓍,normSq_apply → 𝓐,add_re → 𝓒,ofReal_div → 𝓓,normSq_neg → 𝓔,conj_re → 𝓚,conj_im → 𝓛,normSq_pos → 𝓠,ofReal_im → 𝓢,normSq_eq_zero → 𝓣,normSq_zero → 𝓫,continuous_normSq → 𝓯,ofReal_injective → 𝓰,sub_im → 𝓲,ofReal_add → 𝓵,re → 𝓸,add_im → 𝓹,ofReal_sub → 𝔀,mul_conj → 𝔉,one_re → 𝔍,mul_im → 𝔎,zero_re → 𝔙,ofReal_zero → 𝔚,ofReal_pow → 𝔛,ofReal_ofNat → 𝔜,ofReal_intCast → 𝔞,normSq_one → 𝔟,normSq_conj → 𝔡,neg_re → 𝔢,neg_im → 𝔣,natCast_re → 𝔤,natCast_im → 𝔥,im → 𝔦,ext → 𝔧,conj_conj → 𝔨
open Filter renaming Tendsto → 𝓺,atTop → 𝓼
open Finset renaming sum_congr → 𝒞,mul_sum → 𝒥,sum_add_distrib → 𝒦,sum_nonneg → 𝒽,sum_sub_distrib → 𝒿,sum_mul → 𝓀,sum_comm → 𝓇,sum_le_sum → 𝓉,mem_univ → 𝓊,sum_insert → 𝓧,sum_neg_distrib → 𝓨,sum_apply → 𝓪,prod_eq_zero → 𝓬,sum_eq_single → 𝓳,sum_const_zero → 𝓽,single_le_sum → 𝓾,mem_singleton → 𝓿,subset_univ → 𝔃,mem_insert → 𝔈,univ → 𝔗,sum_subset → 𝔴,sum_singleton → 𝔵,sum_eq_zero → 𝔶,prod_subset → 𝔷,prod_pair → 𝔸,prod_insert → 𝔹,prod_congr → 𝔾
open Fintype renaming sum_prod_type → 𝓗
open Function renaming comp_apply → 𝓑,Injective → 𝓜
open Matrix renaming conjTranspose_apply → 𝒩,cons_val_zero → 𝒶,cons_val_one → 𝒷,of_apply → 𝒹,mulVec_mulVec → 𝒾,one_mulVec → 𝓁,head_cons → 𝓂,mul_apply → 𝓅,cons_val' → 𝓆,mulVec → 𝓋,conjTranspose_conjTranspose → 𝓎,smul_mul → 𝓏,mul_smul → 𝓖,mul_assoc → 𝓘,conjTranspose_smul → 𝓙,mul_one → 𝓥,smul_apply → 𝓦,one_apply → 𝓩,smul_mulVec → 𝓭,mulVec_smul → 𝓮,one_apply_eq → 𝓴,neg_mulVec → 𝓶,det_conjTranspose → 𝓻,mulVec_zero → 𝔂,mulVec_sub → 𝔅,add_mulVec → 𝔇,det_apply → 𝔊,sub_mul → 𝔏,one_mul → 𝔐,mul_sub → 𝔑,det_mul → 𝔒,of → 𝔘,sub_mulVec → 𝔩,sub_apply → 𝔪,neg_apply → 𝔫,det_one → 𝔬,det → 𝔭,conjTranspose_sub → 𝔮,conjTranspose_one → 𝔯,conjTranspose_neg → 𝔰,conjTranspose_mul → 𝔱,conjTranspose_add → 𝔲,add_apply → 𝔳
open Real renaming sqrt → 𝒢,sq_sqrt → 𝒲,mul_self_sqrt → 𝒵,sqrt_pos → 𝒸,sqrt_nonneg → 𝒻,sqrt_mul → 𝓱,sqrt_zero → 𝔖,sqrt_div → 𝕀
open Set renaming finite_iUnion → 𝓷,mem_singleton_iff → 𝔁,finite_singleton → 𝔄,mem_setOf_eq → 𝔓


open OMA.S_mo_485529
open scoped BigOperators

namespace MO485529

/-! ### Section 1: Elementary Complex & 2D Inner-Product Helpers -/

private lemma star_mul_self_eq (z : ℂ) : star z * z = (𝒜              z : ℂ) := by
  simpa [𝒪               , mul_comm] using 𝔉                z

private lemma mul_star_self_eq (z : ℂ) : z * star z = (𝒜              z : ℂ) := by
  simpa [𝒪               ] using 𝔉                z

private lemma normSq_eq_re_star_mul (z : ℂ) : 𝒜              z = (star z * z).re := by
  rw [star_mul_self_eq, 𝒳                ]

private lemma normSq_star (z : ℂ) : 𝒜              (star z) = 𝒜              z := by
  rw [𝒪               , 𝔡                  ]

private lemma eq_ofReal_of_star_eq {z : ℂ} (h : star z = z) : z = (z.re : ℂ) := by
  apply 𝔧          
  · simp
  · have him := congr_arg 𝔦          h
    simp only [𝒪               , 𝓛              ] at him
    simp only [𝓢                ]
    linarith

private lemma re_sq_le_normSq (z : ℂ) : z.re ^ 2 ≤ 𝒜              z := by
  rw [𝓐                   ]
  nlinarith [sq_nonneg z.im]

private def ip2 (a b : Fin 2 → ℂ) : ℂ :=
  star (a 0) * b 0 + star (a 1) * b 1

private def normSq2 (a : Fin 2 → ℂ) : ℝ :=
  𝒜              (a 0) + 𝒜              (a 1)

private lemma normSq2_nonneg (a : Fin 2 → ℂ) : 0 ≤ normSq2 a :=
  add_nonneg (𝒯                     _) (𝒯                     _)

private lemma ip2_self (a : Fin 2 → ℂ) : ip2 a a = (normSq2 a : ℂ) := by
  simp only [ip2, normSq2, star_mul_self_eq, 𝓵                 ]

private lemma ip2_conj_symm (a b : Fin 2 → ℂ) : star (ip2 a b) = ip2 b a := by
  simp only [ip2, star_add, star_mul', star_star]
  ring

private lemma ip2_add_left (a b c : Fin 2 → ℂ) :
    ip2 (a + b) c = ip2 a c + ip2 b c := by
  simp only [ip2, Pi.add_apply, star_add]
  ring

private lemma ip2_add_right (a b c : Fin 2 → ℂ) :
    ip2 a (b + c) = ip2 a b + ip2 a c := by
  simp only [ip2, Pi.add_apply]
  ring

private lemma ip2_sub_left (a b c : Fin 2 → ℂ) :
    ip2 (a - b) c = ip2 a c - ip2 b c := by
  simp only [ip2, Pi.sub_apply, star_sub]
  ring

private lemma ip2_sub_right (a b c : Fin 2 → ℂ) :
    ip2 a (b - c) = ip2 a b - ip2 a c := by
  simp only [ip2, Pi.sub_apply]
  ring

private lemma ip2_smul_left (c : ℂ) (a b : Fin 2 → ℂ) :
    ip2 (c • a) b = star c * ip2 a b := by
  simp only [ip2, Pi.smul_apply, smul_eq_mul, star_mul']
  ring

private lemma ip2_smul_right (c : ℂ) (a b : Fin 2 → ℂ) :
    ip2 a (c • b) = c * ip2 a b := by
  simp only [ip2, Pi.smul_apply, smul_eq_mul]
  ring

private lemma normSq2_smul (c : ℂ) (a : Fin 2 → ℂ) :
    normSq2 (c • a) = 𝒜              c * normSq2 a := by
  simp only [normSq2, Pi.smul_apply, smul_eq_mul, map_mul]
  ring

private lemma normSq2_eq_zero_iff (a : Fin 2 → ℂ) : normSq2 a = 0 ↔ a = 0 := by
  constructor
  · intro h
    simp only [normSq2] at h
    have h0 : 𝒜              (a 0) = 0 := by
      linarith [𝒯                     (a 0), 𝒯                     (a 1)]
    have h1 : 𝒜              (a 1) = 0 := by
      linarith [𝒯                     (a 0), 𝒯                     (a 1)]
    ext i
    fin_cases i
    · exact 𝓣.mp                      h0
    · exact 𝓣.mp                      h1
  · intro h
    subst h
    simp [normSq2]

private lemma normSq_ip2_le (a b : Fin 2 → ℂ) :
    𝒜              (ip2 a b) ≤ normSq2 a * normSq2 b := by
  have hlag : normSq2 a * normSq2 b - 𝒜              (ip2 a b) =
      𝒜              (a 0 * b 1 - a 1 * b 0) := by
    simp only [normSq2, ip2, 𝓐                   , 𝓒             , 𝓹             ,
      𝓃             , 𝓲             , 𝓌             , 𝔎             ,
      𝒪               , 𝓚              , 𝓛              ]
    ring
  linarith [𝒯                     (a 0 * b 1 - a 1 * b 0)]

private lemma ip2_mulVec (M : Matrix (Fin 2) (Fin 2) ℂ) (a b : Fin 2 → ℂ) :
    ip2 a (M.mulVec b) = ip2 (M.conjTranspose.mulVec a) b := by
  simp only [ip2, 𝓋            , dotProduct, Fin.sum_univ_two,
    𝒩                         , star_add, star_mul', star_star]
  ring

private lemma normSq2_mulVec_of_unitary {U : Matrix (Fin 2) (Fin 2) ℂ}
    (hU : U.conjTranspose * U = 1) (v : Fin 2 → ℂ) :
    normSq2 (U.mulVec v) = normSq2 v := by
  have h : (normSq2 (U.mulVec v) : ℂ) = (normSq2 v : ℂ) := by
    rw [← ip2_self, ip2_mulVec, 𝒾                   , hU, 𝓁                , ip2_self]
  exact 𝓰                        h

private lemma weighted_normSq_add {a b : ℂ} {A B P Q c d : ℝ}
    (hc : 0 < c) (hd : 0 < d)
    (hA : 0 ≤ A) (hB : 0 ≤ B) (hP : 0 ≤ P) (hQ : 0 ≤ Q)
    (hwt : P / c + Q / d = 1)
    (ha : 𝒜              a ≤ A * P)
    (hb : 𝒜              b ≤ B * Q) :
    𝒜              (a + b) ≤ c * A + d * B := by
  have hre : (star a * b).re ≤ 𝒢         (A * P) * 𝒢         (B * Q) := by
    have h1 : ((star a * b).re) ^ 2 ≤ (A * P) * (B * Q) := by
      have hsq : ((star a * b).re) ^ 2 ≤ 𝒜              (star a * b) := re_sq_le_normSq _
      rw [map_mul, normSq_star] at hsq
      exact le_trans hsq (mul_le_mul ha hb (𝒯                     _) (mul_nonneg hA hP))
    have h2 : (𝒢         (A * P) * 𝒢         (B * Q)) ^ 2 = (A * P) * (B * Q) := by
      rw [mul_pow, 𝒲            (mul_nonneg hA hP), 𝒲            (mul_nonneg hB hQ)]
    have hnn : 0 ≤ 𝒢         (A * P) * 𝒢         (B * Q) :=
      mul_nonneg (𝒻                _) (𝒻                _)
    nlinarith
  have hexp : 𝒜              (a + b) =
      𝒜              a + 𝒜              b + 2 * (star a * b).re := by
    simp only [𝓐                   , 𝓒             , 𝓹             ,
      𝓌             , 𝒪               , 𝓚              , 𝓛              ]
    ring
  have hcross : 2 * (𝒢         (A * P) * 𝒢         (B * Q)) ≤
      c * A * (Q / d) + d * B * (P / c) := by
    have hnn1 : 0 ≤ c * A * (Q / d) := by positivity
    have hnn2 : 0 ≤ d * B * (P / c) := by positivity
    have hprod : (c * A * (Q / d)) * (d * B * (P / c)) = (A * P) * (B * Q) := by
      field_simp [ne_of_gt hc, ne_of_gt hd]
    have hsqrt_eq : 𝒢         (c * A * (Q / d)) * 𝒢         (d * B * (P / c)) =
        𝒢         (A * P) * 𝒢         (B * Q) := by
      rw [← 𝓱             hnn1, hprod, 𝓱             (mul_nonneg hA hP)]
    have hsq_nn : 0 ≤ (𝒢         (c * A * (Q / d)) - 𝒢         (d * B * (P / c))) ^ 2 :=
      sq_nonneg _
    nlinarith [𝒲            hnn1, 𝒲            hnn2]
  have hcomb : A * P + B * Q + c * A * (Q / d) + d * B * (P / c) =
      (c * A + d * B) * (P / c + Q / d) := by
    field_simp [ne_of_gt hc, ne_of_gt hd]; ring
  rw [hwt, mul_one] at hcomb
  linarith

/-! ### Section 2: 2x2 Positive-Definite Matrix Inverse and Cauchy-Schwarz -/

private lemma posDef2_inv_and_cs
    (P : Matrix (Fin 2) (Fin 2) ℂ)
    (hH : P.conjTranspose = P)
    (d : ℝ) (hd : 0 < d)
    (hP : ∀ x : Fin 2 → ℂ, d * normSq2 x ≤ (ip2 x (P.mulVec x)).re) :
    ∃ Pinv : Matrix (Fin 2) (Fin 2) ℂ,
      P * Pinv = 1 ∧
      (∀ x y : Fin 2 → ℂ,
        𝒜              (ip2 x y) ≤
          (ip2 x (P.mulVec x)).re * (ip2 y (Pinv.mulVec y)).re) := by
  have hP00_star : star (P 0 0) = P 0 0 := by
    have := congr_fun (congr_fun hH 0) 0
    simpa [𝒩                         ] using this
  have hP11_star : star (P 1 1) = P 1 1 := by
    have := congr_fun (congr_fun hH 1) 1
    simpa [𝒩                         ] using this
  have hP01_star : star (P 1 0) = P 0 1 := by
    have := congr_fun (congr_fun hH 0) 1
    simpa [𝒩                         ] using this
  have hP10_star : star (P 0 1) = P 1 0 := by
    have := congr_fun (congr_fun hH 1) 0
    simpa [𝒩                         ] using this
  have hP00_re : d ≤ (P 0 0).re := by
    have h0 := hP ![1, 0]
    simp only [normSq2, ip2, 𝓋            , dotProduct, Fin.sum_univ_two,
      𝒶                   , 𝒷                  , 𝓂               ,
      𝔟                 , 𝓫                  , add_zero, mul_one, mul_zero,
      star_one, star_zero, one_mul, zero_mul] at h0
    linarith
  have hP00_eq : P 0 0 = ((P 0 0).re : ℂ) := eq_ofReal_of_star_eq hP00_star
  have hdet_star : star (P 0 0 * P 1 1 - P 0 1 * P 1 0) = P 0 0 * P 1 1 - P 0 1 * P 1 0 := by
    simp only [star_sub, star_mul', hP00_star, hP11_star, hP01_star, hP10_star]
    ring
  set detR : ℝ := (P 0 0 * P 1 1 - P 0 1 * P 1 0).re
  have hdet_eq : P 0 0 * P 1 1 - P 0 1 * P 1 0 = (detR : ℂ) := eq_ofReal_of_star_eq hdet_star
  have hdet_pos : 0 < detR := by
    let x0 : Fin 2 → ℂ := ![-P 0 1, P 0 0]
    have hx := hP x0
    have hx_ip : ip2 x0 (P.mulVec x0) = P 0 0 * (P 0 0 * P 1 1 - P 0 1 * P 1 0) := by
      simp only [x0, ip2, 𝓋            , dotProduct, Fin.sum_univ_two,
        𝒶                   , 𝒷                  , star_neg, hP00_star, hP10_star]
      ring
    have hx_re : (ip2 x0 (P.mulVec x0)).re = (P 0 0).re * detR := by
      rw [hx_ip, hdet_eq, hP00_eq, ← 𝒰                 , 𝒳                , 𝒳                ]
    have hx_norm : 0 < normSq2 x0 := by
      have h00 : 0 < 𝒜              (P 0 0) := by
        rw [hP00_eq, 𝒱                    ]
        nlinarith
      simp only [x0, normSq2, 𝒶                   , 𝒷                  , 𝓂               ]
      linarith [𝒯                     (-P 0 1)]
    have hprod_pos : 0 < (P 0 0).re * detR := by
      rw [← hx_re]
      exact lt_of_lt_of_le (mul_pos hd hx_norm) hx
    nlinarith
  have hdet_ne : (detR : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (ne_of_gt hdet_pos)
  let Pinv : Matrix (Fin 2) (Fin 2) ℂ :=
    !![P 1 1 / (detR : ℂ), -P 0 1 / (detR : ℂ);
       -P 1 0 / (detR : ℂ), P 0 0 / (detR : ℂ)]
  have hPinvH : Pinv.conjTranspose = Pinv := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [Pinv, 𝒩                         , hP00_star, hP11_star, hP01_star, hP10_star,
        star_div₀, 𝒪               ]
  have hPPinv : P * Pinv = 1 := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp only [Pinv, 𝓅               , Fin.sum_univ_two, 𝒹              ,
        𝓆               , 𝒶                   , 𝒷                  , 𝓂               ,
        𝓩               , ↓reduceIte, Fin.zero_eta, Fin.mk_one, Fin.reduceEq]
    · field_simp [hdet_ne]; rw [← hdet_eq]; ring
    · field_simp [hdet_ne]; ring
    · field_simp [hdet_ne]; ring
    · field_simp [hdet_ne]; rw [← hdet_eq]; ring
  have hPinv_quad : ∀ y : Fin 2 → ℂ,
      ip2 y (Pinv.mulVec y) = ip2 (Pinv.mulVec y) (P.mulVec (Pinv.mulVec y)) := by
    intro y
    calc ip2 y (Pinv.mulVec y)
        = ip2 (Pinv.mulVec y) y := by rw [ip2_mulVec, hPinvH]
      _ = ip2 (Pinv.mulVec y) ((P * Pinv).mulVec y) := by rw [hPPinv, 𝓁                ]
      _ = ip2 (Pinv.mulVec y) (P.mulVec (Pinv.mulVec y)) := by rw [𝒾                   ]
  have hPinv_nn : ∀ y : Fin 2 → ℂ, 0 ≤ (ip2 y (Pinv.mulVec y)).re := by
    intro y
    rw [hPinv_quad y]
    exact le_trans (mul_nonneg (le_of_lt hd) (normSq2_nonneg _)) (hP _)
  have hcs : ∀ x y : Fin 2 → ℂ,
      𝒜              (ip2 x y) ≤
        (ip2 x (P.mulVec x)).re * (ip2 y (Pinv.mulVec y)).re := by
    intro x y
    have h_herm_re : ∀ z : Fin 2 → ℂ, ip2 z (P.mulVec z) = ((ip2 z (P.mulVec z)).re : ℂ) := by
      intro z
      apply eq_ofReal_of_star_eq
      rw [ip2_conj_symm, ip2_mulVec, hH]
    have hy_re_eq : ip2 y (Pinv.mulVec y) = ((ip2 y (Pinv.mulVec y)).re : ℂ) := by
      rw [hPinv_quad y]; exact h_herm_re _
    set qy : ℝ := (ip2 y (Pinv.mulVec y)).re
    by_cases hqy : qy = 0
    · have hPy0 : Pinv.mulVec y = 0 := by
        have h1 := hP (Pinv.mulVec y)
        rw [← hPinv_quad y] at h1
        have h2 : normSq2 (Pinv.mulVec y) ≤ 0 := by nlinarith
        exact (normSq2_eq_zero_iff _).mp (le_antisymm h2 (normSq2_nonneg _))
      have hy0 : y = 0 := by
        have := congr_arg (P.mulVec) hPy0
        rw [𝒾                   , hPPinv, 𝓁                , 𝔂                 ] at this
        exact this
      subst hy0
      simp [ip2, qy]
    · have hqy_pos : 0 < qy := lt_of_le_of_ne (hPinv_nn y) (Ne.symm hqy)
      let lam : ℂ := ip2 y x / (qy : ℂ)
      let w : Fin 2 → ℂ := x - lam • Pinv.mulVec y
      have hw0 : 0 ≤ (ip2 w (P.mulVec w)).re :=
        le_trans (mul_nonneg (le_of_lt hd) (normSq2_nonneg w)) (hP w)
      have hPw : P.mulVec w = P.mulVec x - lam • y := by
        simp only [w, 𝔅                , 𝓮                 , 𝒾                   , hPPinv,
          𝓁                ]
      have hquad : ip2 w (P.mulVec w) =
          ip2 x (P.mulVec x) - (𝒜              (ip2 x y) / qy : ℝ) := by
        rw [hPw]
        simp only [w, ip2_sub_left, ip2_sub_right, ip2_smul_left, ip2_smul_right]
        have h1 : ip2 (Pinv.mulVec y) (P.mulVec x) = ip2 y x := by
          rw [ip2_mulVec, hH, 𝒾                   , hPPinv, 𝓁                ]
        have h2 : ip2 (Pinv.mulVec y) y = (qy : ℂ) := by
          rw [← hPinvH, ← ip2_mulVec, hy_re_eq]
        rw [h1, h2]
        have hqy_ne : (qy : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (ne_of_gt hqy_pos)
        have hns : (𝒜              (ip2 x y) : ℂ) = ip2 y x * ip2 x y := by
          rw [← ip2_conj_symm x y, star_mul_self_eq]
        have hlam_star : star lam = ip2 x y / (qy : ℂ) := by
          simp only [lam, star_div₀, ip2_conj_symm, 𝒪               , 𝒴                  ]
        simp only [𝓓                 ]
        rw [hns, hlam_star]
        simp only [lam]
        field_simp [hqy_ne]
        ring
      rw [hquad, 𝓃             , 𝒳                ] at hw0
      have hdiv : 𝒜              (ip2 x y) / qy ≤ (ip2 x (P.mulVec x)).re := by linarith
      exact (div_le_iff₀ hqy_pos).mp hdiv
  exact ⟨Pinv, hPPinv, hcs⟩

/-! ### Section 3: Lemma 2 (One-Point Extension Lemma) -/

private lemma quadratic_cs_sesq {α : Type*} [Fintype α]
    (K : (α → ℂ) → (α → ℂ) → ℂ)
    (haddL : ∀ a b c, K (a + b) c = K a c + K b c)
    (haddR : ∀ a b c, K a (b + c) = K a b + K a c)
    (hsmulL : ∀ c a b, K (c • a) b = star c * K a b)
    (hsmulR : ∀ c a b, K a (c • b) = c * K a b)
    (hsym : ∀ a b, star (K a b) = K b a)
    (hnn : ∀ a, 0 ≤ (K a a).re)
    (x y : α → ℂ) :
    𝒜              (K x y) ≤ (K x x).re * (K y y).re := by
  have hreal : ∀ z, K z z = ((K z z).re : ℂ) := fun z => eq_ofReal_of_star_eq (hsym z z)
  have hsubL : ∀ a b c, K (a - b) c = K a c - K b c := by
    intro a b c
    rw [sub_eq_add_neg, haddL, ← neg_one_smul ℂ b, hsmulL]
    simp [sub_eq_add_neg]
  have hsubR : ∀ a b c, K a (b - c) = K a b - K a c := by
    intro a b c
    rw [sub_eq_add_neg, haddR, ← neg_one_smul ℂ c, hsmulR]
    simp [sub_eq_add_neg]
  by_cases hy : (K y y).re = 0
  · have hKyy : K y y = 0 := by rw [hreal y, hy, 𝔚                  ]
    by_contra hlt
    push Not at hlt
    have hxy_ne : K x y ≠ 0 := by
      intro h0; rw [h0, 𝓫                  , hy, mul_zero] at hlt; exact lt_irrefl _ hlt
    let t : ℝ := ((K x x).re + 1) / 𝒜              (K x y)
    let w : α → ℂ := x - ((t : ℂ) * K y x) • y
    have hw := hnn w
    have hKw : K w w = K x x - (2 * t * 𝒜              (K x y) : ℝ) := by
      simp only [w, hsubL, hsubR, hsmulL, hsmulR, hKyy, mul_zero, sub_zero]
      have h1 : star ((t : ℂ) * K y x) = (t : ℂ) * K x y := by
        simp only [star_mul', hsym, 𝒪               , 𝒴                  ]
      have h2 : K y x * K x y = (𝒜              (K x y) : ℂ) := by
        rw [← hsym x y, star_mul_self_eq]
      rw [h1]
      simp only [𝒰                 , 𝔜                   ]
      linear_combination -(t : ℂ) * h2 - (t : ℂ) * h2
    rw [hKw, 𝓃             , 𝒳                ] at hw
    have hns_pos : 0 < 𝒜              (K x y) := 𝓠.mpr                  hxy_ne
    have hsimp : t * 𝒜              (K x y) = (K x x).re + 1 :=
      div_mul_cancel₀ _ (ne_of_gt hns_pos)
    linarith [hnn x]
  · have hy_pos : 0 < (K y y).re := lt_of_le_of_ne (hnn y) (Ne.symm hy)
    let qy : ℝ := (K y y).re
    let lam : ℂ := K y x / (qy : ℂ)
    let w : α → ℂ := x - lam • y
    have hw := hnn w
    have hKw : K w w = K x x - (𝒜              (K x y) / qy : ℝ) := by
      simp only [w, hsubL, hsubR, hsmulL, hsmulR]
      rw [hreal y]
      have hqy_ne : (qy : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (ne_of_gt hy_pos)
      have hns : (𝒜              (K x y) : ℂ) = K y x * K x y := by
        rw [← hsym x y, star_mul_self_eq]
      have hlam_star : star lam = K x y / (qy : ℂ) := by
        simp only [lam, star_div₀, hsym, 𝒪               , 𝒴                  ]
      simp only [𝓓                 ]
      rw [hns, hlam_star]
      simp only [lam]
      field_simp [hqy_ne]
      ring
    rw [hKw, 𝓃             , 𝒳                ] at hw
    exact (div_le_iff₀ hy_pos).mp (by linarith)

private lemma sqrt_mul_bound_of_family {α β δ γ : ℝ}
    (hα : 0 ≤ α) (hβ : 0 ≤ β) (hδ : 0 ≤ δ) (hγ : 0 ≤ γ)
    (hfam : ∀ t : ℝ, 0 < t → γ ^ 2 ≤ (t + α) * (δ / t + β)) :
    γ ≤ 𝒢         (α * β) + 𝒢         δ := by
  have hsq : γ ^ 2 ≤ (𝒢         (α * β) + 𝒢         δ) ^ 2 := by
    by_cases hβ0 : β = 0
    · subst hβ0
      simp only [mul_zero, 𝔖             , zero_add, 𝒲            hδ]
      by_contra hlt
      push Not at hlt
      let eps : ℝ := γ ^ 2 - δ
      have heps : 0 < eps := by linarith
      by_cases hδ0 : δ = 0
      · have h1 := hfam 1 one_pos
        rw [hδ0] at h1 hlt
        have h1' : γ ^ 2 ≤ 0 := by linarith [show (1 + α) * (0 / 1 + 0) = 0 by ring]
        linarith
      · have hδ_pos : 0 < δ := lt_of_le_of_ne hδ (Ne.symm hδ0)
        let t : ℝ := (α * δ + 1) / (eps / 2)
        have ht : 0 < t := div_pos (by positivity) (by linarith)
        have h1 := hfam t ht
        have h2 : (t + α) * (δ / t + 0) = δ + α * δ / t := by
          field_simp [ne_of_gt ht]; ring
        rw [h2] at h1
        have h3 : α * δ / t ≤ eps / 2 := by
          have ht_ge : α * δ / (eps / 2) ≤ t := by
            apply div_le_div_of_nonneg_right _ (by linarith)
            linarith
          rw [div_le_iff₀ ht]
          have : (eps / 2) * (α * δ / (eps / 2)) = α * δ := mul_div_cancel₀ _ (by linarith)
          nlinarith
        linarith
    · have hβ_pos : 0 < β := lt_of_le_of_ne hβ (Ne.symm hβ0)
      by_cases hαδ : α * δ = 0
      · have hsq_eq : (𝒢         (α * β) + 𝒢         δ) ^ 2 = α * β + δ := by
          rw [add_sq, 𝒲            (mul_nonneg hα hβ), 𝒲            hδ]
          have : 𝒢         (α * β) * 𝒢         δ = 0 := by
            rw [← 𝓱             (mul_nonneg hα hβ)]
            have : α * β * δ = 0 := by rw [mul_right_comm, hαδ, zero_mul]
            rw [this, 𝔖             ]
          linarith
        rw [hsq_eq]
        by_contra hlt
        push Not at hlt
        let eps : ℝ := γ ^ 2 - (α * β + δ)
        have heps : 0 < eps := by linarith
        let t : ℝ := eps / (2 * β)
        have ht : 0 < t := div_pos heps (by linarith)
        have h1 := hfam t ht
        have h2 : (t + α) * (δ / t + β) = α * β + δ + t * β := by
          have : α * δ / t = 0 := by rw [hαδ, zero_div]
          calc (t + α) * (δ / t + β)
              = δ + t * β + α * δ / t + α * β := by field_simp [ne_of_gt ht]; ring
            _ = α * β + δ + t * β := by rw [this]; ring
        rw [h2] at h1
        have h3 : t * β = eps / 2 := by
          simp only [t]; field_simp [ne_of_gt hβ_pos]
        linarith
      · have hαδ_pos : 0 < α * δ := lt_of_le_of_ne (mul_nonneg hα hδ) (Ne.symm hαδ)
        let t : ℝ := 𝒢         (α * δ / β)
        have ht : 0 < t := 𝒸.mpr             (div_pos hαδ_pos hβ_pos)
        have h1 := hfam t ht
        have ht2 : t ^ 2 = α * δ / β := 𝒲            (le_of_lt (div_pos hαδ_pos hβ_pos))
        have h2 : (t + α) * (δ / t + β) = (𝒢         (α * β) + 𝒢         δ) ^ 2 := by
          have htb : t * β = 𝒢         (α * β) * 𝒢         δ := by
            have hL : 0 ≤ t * β := mul_nonneg (le_of_lt ht) hβ
            have hR : 0 ≤ 𝒢         (α * β) * 𝒢         δ :=
              mul_nonneg (𝒻                _) (𝒻                _)
            nlinarith [𝒲            (mul_nonneg hα hβ), 𝒲            hδ,
              show (t * β) ^ 2 = α * β * δ by
                calc (t * β) ^ 2 = t ^ 2 * β ^ 2 := by ring
                  _ = (α * δ / β) * β ^ 2 := by rw [ht2]
                  _ = α * β * δ := by field_simp [ne_of_gt hβ_pos],
              show (𝒢         (α * β) * 𝒢         δ) ^ 2 = α * β * δ by
                rw [mul_pow, 𝒲            (mul_nonneg hα hβ), 𝒲            hδ]]
          have hadt : α * δ / t = t * β := by
            rw [div_eq_iff (ne_of_gt ht)]
            calc α * δ = (α * δ / β) * β := by field_simp [ne_of_gt hβ_pos]
              _ = t ^ 2 * β := by rw [ht2]
              _ = t * β * t := by ring
          calc (t + α) * (δ / t + β)
              = α * β + δ + t * β + α * δ / t := by field_simp [ne_of_gt ht]; ring
            _ = α * β + δ + 2 * (𝒢         (α * β) * 𝒢         δ) := by rw [hadt, htb]; ring
            _ = (𝒢         (α * β) + 𝒢         δ) ^ 2 := by
                rw [add_sq, 𝒲            (mul_nonneg hα hβ), 𝒲            hδ]; ring
        linarith
  nlinarith [𝒻                (α * β), 𝒻                δ]

private lemma sum_lt {M : Type*} [AddCommMonoid M] {n : ℕ} (f : Fin n → Fin n → M)
    (h : ∀ p, f p p = 0) :
    ∑ p, ∑ r, f p r = ∑ p, ∑ r, if p < r then f p r + f r p else 0 := by
  have e : ∀ p r, f p r = (if p < r then f p r else 0) + if r < p then f p r else 0 := by
    intro p r; rcases lt_trichotomy p r with h1 | rfl | h1 <;> simp [*, lt_asymm]
  simp_rw [ite_add_zero, 𝒦                     ]
  rw [𝓇               (γ := Fin n) (f := fun p r => if p < r then f r p else 0), ← 𝒦                     ]
  simp_rw [← 𝒦                     , ← e]

private lemma sum_lt_sym {n : ℕ} (f : Fin n → Fin n → ℝ) (hs : ∀ p r, f r p = f p r)
    (h0 : ∀ p, f p p = 0) :
    ∑ p, ∑ r, (if p < r then f p r else 0) = (1 / 2) * ∑ p, ∑ r, f p r := by
  rw [sum_lt f h0]
  simp_rw [𝒥             , hs, mul_ite]
  ring_nf

private lemma lagrange_complex_sum {n : ℕ} (a b : Fin n → ℂ) :
    (∑ p : Fin n, ∑ r : Fin n, if p < r then
      𝒜              (star (a p) * b r - star (a r) * b p) else 0) =
    (∑ p : Fin n, 𝒜              (a p)) * (∑ r : Fin n, 𝒜              (b r)) -
      𝒜              (∑ p : Fin n, a p * b p) := by
  rw [sum_lt_sym _ (fun p r => by rw [← 𝓔                 , neg_sub]) fun p => by simp]
  have hexp : ∀ p r : Fin n,
      𝒜              (star (a p) * b r - star (a r) * b p) =
      𝒜              (a p) * 𝒜              (b r) +
      𝒜              (a r) * 𝒜              (b p) -
      2 * (star (a p * b p) * (a r * b r)).re := by
    intro p r
    simp only [𝓐                   , 𝓃             , 𝓲             ,
      𝓌             , 𝔎             , 𝒪               , 𝓚              , 𝓛              ]
    ring
  have htot : ∑ p : Fin n, ∑ r : Fin n,
      𝒜              (star (a p) * b r - star (a r) * b p) =
    2 * ((∑ p : Fin n, 𝒜              (a p)) * (∑ r : Fin n, 𝒜              (b r)) -
      𝒜              (∑ p : Fin n, a p * b p)) := by
    simp_rw [hexp, 𝒿                     , 𝒦                     ]
    have h1 : (∑ p : Fin n, ∑ r : Fin n, 𝒜              (a p) * 𝒜              (b r)) =
        (∑ p, 𝒜              (a p)) * (∑ r, 𝒜              (b r)) := by
      rw [𝓀             ]
      refine 𝒞                rfl fun p _ => (𝒥              _ _ _).symm
    have h2 : (∑ p : Fin n, ∑ r : Fin n, 𝒜              (a r) * 𝒜              (b p)) =
        (∑ p, 𝒜              (a p)) * (∑ r, 𝒜              (b r)) := by
      rw [𝓇              ]
      exact h1
    have h3 : (∑ p : Fin n, ∑ r : Fin n, 2 * (star (a p * b p) * (a r * b r)).re) =
        2 * 𝒜              (∑ p : Fin n, a p * b p) := by
      simp_rw [← 𝒥             ]
      congr 1
      rw [normSq_eq_re_star_mul]
      rw [star_sum, 𝓀             , 𝓈             ]
      refine 𝒞                rfl fun p _ => ?_
      rw [𝒥             , 𝓈             ]
    rw [h1, h2, h3]; ring
  linarith

set_option maxHeartbeats 800000 in
private lemma one_point_extension (n : ℕ)
    (U : Fin n → Fin n → Matrix (Fin 2) (Fin 2) ℂ)
    (hU : ∀ p r, p < r → (U p r).conjTranspose * U p r = 1)
    (v : Fin n → Fin 2 → ℂ)
    (hIH : ∀ u : Fin n → Fin 2 → ℂ,
      (∑ p : Fin n, ∑ r : Fin n, if p < r then
        𝒜              (ip2 (u p) ((U p r).mulVec (v r)) - ip2 (u r) ((U p r).mulVec (v p)))
        else 0) ≤ (∑ p, normSq2 (u p)) * (∑ p, normSq2 (v p)))
    (u : Fin n → Fin 2 → ℂ) (x v0 : Fin 2 → ℂ) :
    (∑ p : Fin n, ∑ r : Fin n, if p < r then
      𝒜              (ip2 (u p) ((U p r).mulVec (v r)) - ip2 (u r) ((U p r).mulVec (v p)))
      else 0) +
    (∑ p : Fin n, 𝒜              (ip2 (u p) v0 - ip2 x (v p))) ≤
    ((∑ p, normSq2 (u p)) + normSq2 x) * ((∑ p, normSq2 (v p)) + normSq2 v0) := by
  set Su : ℝ := ∑ p, normSq2 (u p)
  set Sv : ℝ := ∑ p, normSq2 (v p)
  have hSu_nn : 0 ≤ Su := 𝒽                 fun p _ => normSq2_nonneg (u p)
  have hSv_nn : 0 ≤ Sv := 𝒽                 fun p _ => normSq2_nonneg (v p)
  have hx_nn : 0 ≤ normSq2 x := normSq2_nonneg x
  have hv0_nn : 0 ≤ normSq2 v0 := normSq2_nonneg v0
  by_cases hSv0 : Sv = 0
  · have hvz : ∀ p, v p = 0 := fun p => (normSq2_eq_zero_iff (v p)).mp
      (le_antisymm (le_trans (𝓾                    (fun q _ => normSq2_nonneg (v q)) (𝓊               p))
        (le_of_eq hSv0)) (normSq2_nonneg _))
    simp only [hvz, 𝔂                 , ip2, Pi.zero_apply, mul_zero, add_zero, sub_zero,
      𝓫                  , ite_self, 𝓽                    , zero_add]
    rw [hSv0, zero_add]
    calc (∑ p, 𝒜              (ip2 (u p) v0))
        ≤ ∑ p, normSq2 (u p) * normSq2 v0 := 𝓉                 fun p _ => normSq_ip2_le (u p) v0
      _ = Su * normSq2 v0 := (𝓀              _ _ _).symm
      _ ≤ (Su + normSq2 x) * normSq2 v0 := by nlinarith
  by_cases hSu0 : Su = 0
  · have huz : ∀ p, u p = 0 := fun p => (normSq2_eq_zero_iff (u p)).mp
      (le_antisymm (le_trans (𝓾                    (fun q _ => normSq2_nonneg (u q)) (𝓊               p))
        (le_of_eq hSu0)) (normSq2_nonneg _))
    simp only [huz, ip2, Pi.zero_apply, star_zero, zero_mul, add_zero, sub_self, zero_sub,
      𝓔                 , 𝓫                  , ite_self, 𝓽                    , zero_add]
    rw [hSu0, zero_add]
    calc (∑ p, 𝒜              (ip2 x (v p)))
        ≤ ∑ p, normSq2 x * normSq2 (v p) := 𝓉                 fun p _ => normSq_ip2_le x (v p)
      _ = normSq2 x * Sv := (𝒥              _ _ _).symm
      _ ≤ normSq2 x * (Sv + normSq2 v0) := by nlinarith
  by_cases hx0 : normSq2 x = 0
  · have hx_eq : x = 0 := (normSq2_eq_zero_iff x).mp hx0
    subst hx_eq
    have h1 := hIH u
    have h2 : ∑ p, 𝒜              (ip2 (u p) v0 - ip2 0 (v p)) ≤ Su * normSq2 v0 := by
      simp only [ip2, Pi.zero_apply, star_zero, zero_mul, add_zero, sub_zero]
      calc (∑ p, 𝒜              (ip2 (u p) v0))
          ≤ ∑ p, normSq2 (u p) * normSq2 v0 := 𝓉                 fun p _ => normSq_ip2_le (u p) v0
        _ = Su * normSq2 v0 := (𝓀              _ _ _).symm
    rw [hx0, add_zero]
    linarith
  by_cases hv0_0 : normSq2 v0 = 0
  · have hv0_eq : v0 = 0 := (normSq2_eq_zero_iff v0).mp hv0_0
    subst hv0_eq
    have h1 := hIH u
    have h2 : ∑ p, 𝒜              (ip2 (u p) 0 - ip2 x (v p)) ≤ normSq2 x * Sv := by
      simp only [ip2, Pi.zero_apply, mul_zero, add_zero, zero_sub, 𝓔                 ]
      calc (∑ p, 𝒜              (ip2 x (v p)))
          ≤ ∑ p, normSq2 x * normSq2 (v p) := 𝓉                 fun p _ => normSq_ip2_le x (v p)
        _ = normSq2 x * Sv := (𝒥              _ _ _).symm
    rw [hv0_0, add_zero]
    linarith
  have hSu_pos : 0 < Su := lt_of_le_of_ne hSu_nn (Ne.symm hSu0)
  have hSv_pos : 0 < Sv := lt_of_le_of_ne hSv_nn (Ne.symm hSv0)
  have hx_pos : 0 < normSq2 x := lt_of_le_of_ne hx_nn (Ne.symm hx0)
  have hv0_pos : 0 < normSq2 v0 := lt_of_le_of_ne hv0_nn (Ne.symm hv0_0)
  set nu : ℝ := 𝒢         Su
  set nv : ℝ := 𝒢         Sv
  have hnu_pos : 0 < nu := 𝒸.mpr             hSu_pos
  have hnv_pos : 0 < nv := 𝒸.mpr             hSv_pos
  set u' : Fin n → Fin 2 → ℂ := fun p => ((nu : ℂ)⁻¹) • u p
  set v' : Fin n → Fin 2 → ℂ := fun p => ((nv : ℂ)⁻¹) • v p
  set s : ℝ := 𝒢         (normSq2 v0) / nv
  set ρ : ℝ := 𝒢         (normSq2 x) / nu
  have hs_pos : 0 < s := div_pos (𝒸.mpr             hv0_pos) hnv_pos
  have hρ_pos : 0 < ρ := div_pos (𝒸.mpr             hx_pos) hnu_pos
  set e : Fin 2 → ℂ := ((𝒢         (normSq2 v0) : ℂ)⁻¹) • v0
  set xhat : Fin 2 → ℂ := ((𝒢         (normSq2 x) : ℂ)⁻¹) • x
  have hu'_norm : ∑ p, normSq2 (u' p) = 1 := by
    simp only [u', normSq2_smul, map_inv₀, 𝒱                    ]
    rw [← 𝒥             , show nu * nu = Su from 𝒵                  (le_of_lt hSu_pos)]
    change Su⁻¹ * Su = 1
    exact inv_mul_cancel₀ (ne_of_gt hSu_pos)
  have hv'_norm : ∑ p, normSq2 (v' p) = 1 := by
    simp only [v', normSq2_smul, map_inv₀, 𝒱                    ]
    rw [← 𝒥             , show nv * nv = Sv from 𝒵                  (le_of_lt hSv_pos)]
    change Sv⁻¹ * Sv = 1
    exact inv_mul_cancel₀ (ne_of_gt hSv_pos)
  have he_norm : normSq2 e = 1 := by
    simp only [e, normSq2_smul, map_inv₀, 𝒱                    ,
      𝒵                  (le_of_lt hv0_pos)]
    field_simp [ne_of_gt hv0_pos]
  have hxhat_norm : normSq2 xhat = 1 := by
    simp only [xhat, normSq2_smul, map_inv₀, 𝒱                    ,
      𝒵                  (le_of_lt hx_pos)]
    field_simp [ne_of_gt hx_pos]
  -- Define conjugate-linear-in-1st-arg, linear-in-2nd-arg form BM
  let L : Fin n → Fin n → (Fin n → Fin 2 → ℂ) → ℂ :=
    fun p r w => ip2 (w p) ((U p r).mulVec (v' r)) - ip2 (w r) ((U p r).mulVec (v' p))
  let BM : (Fin n → Fin 2 → ℂ) → (Fin n → Fin 2 → ℂ) → ℂ :=
    fun w1 w2 => ∑ p : Fin n, ∑ r : Fin n, if p < r then L p r w1 * star (L p r w2) else 0
  have hL_add : ∀ p r w1 w2, L p r (w1 + w2) = L p r w1 + L p r w2 := by
    intro p r w1 w2; simp only [L, Pi.add_apply, ip2_add_left]; ring
  have hL_smul : ∀ p r (c : ℂ) w, L p r (c • w) = star c * L p r w := by
    intro p r c w; simp only [L, Pi.smul_apply, ip2_smul_left]; ring
  have hBM_self : ∀ w, BM w w = ((∑ p : Fin n, ∑ r : Fin n, if p < r then
      𝒜              (L p r w) else 0 : ℝ) : ℂ) := by
    intro w
    simp only [BM, 𝓍                 ]
    refine 𝒞                rfl fun p _ => 𝒞                rfl fun r _ => ?_
    split_ifs <;> [exact mul_star_self_eq _; simp]
  have hBM_nn : ∀ w, 0 ≤ (BM w w).re := by
    intro w
    rw [hBM_self w, 𝒳                ]
    exact 𝒽                 fun p _ => 𝒽                 fun r _ => by
      split_ifs <;> [exact 𝒯                     _; exact le_refl 0]
  have hBM_le : ∀ w, (BM w w).re ≤ ∑ p, normSq2 (w p) := by
    intro w
    rw [hBM_self w, 𝒳                ]
    have hsc := hIH w
    have hL_eq : ∀ p r, 𝒜              (L p r w) =
        (Sv)⁻¹ * 𝒜              (ip2 (w p) ((U p r).mulVec (v r)) - ip2 (w r) ((U p r).mulVec (v p))) := by
      intro p r
      simp only [L, v', 𝓮                 , ip2_smul_right, ← mul_sub, map_mul, map_inv₀,
        𝒱                    ]
      rw [show nv * nv = Sv from 𝒵                  (le_of_lt hSv_pos)]
    have hsum_eq : (∑ p : Fin n, ∑ r : Fin n, if p < r then 𝒜              (L p r w) else 0) =
        Sv⁻¹ * (∑ p : Fin n, ∑ r : Fin n, if p < r then
          𝒜              (ip2 (w p) ((U p r).mulVec (v r)) - ip2 (w r) ((U p r).mulVec (v p)))
          else 0) := by
      rw [𝒥             ]
      refine 𝒞                rfl fun p _ => ?_
      rw [𝒥             ]
      refine 𝒞                rfl fun r _ => ?_
      split_ifs <;> [exact hL_eq p r; simp]
    rw [hsum_eq, inv_mul_le_iff₀ hSv_pos]
    linarith
  -- Step 1: Block positivity bound for (η ⊗ e)
  let Vmul : (Fin n → ℂ) → (Fin 2 → ℂ) := fun η j => ∑ p : Fin n, v' p j * η p
  have hStep1 : ∀ η : Fin n → ℂ,
      (BM (fun p => η p • e) (fun p => η p • e)).re ≤
        (∑ p, 𝒜              (η p)) - normSq2 (Vmul η) := by
    intro η
    rw [hBM_self, 𝒳                ]
    have hterm : ∀ p r : Fin n, p < r →
        𝒜              (L p r (fun q => η q • e)) ≤
          normSq2 (star (η p) • v' r - star (η r) • v' p) := by
      intro p r hpr
      have hrewrite : L p r (fun q => η q • e) =
          ip2 e ((U p r).mulVec (star (η p) • v' r - star (η r) • v' p)) := by
        simp only [L, ip2_smul_left, 𝔅                , 𝓮                 ,
          ip2_sub_right, ip2_smul_right]
      rw [hrewrite]
      calc 𝒜              (ip2 e ((U p r).mulVec (star (η p) • v' r - star (η r) • v' p)))
          ≤ normSq2 e * normSq2 ((U p r).mulVec (star (η p) • v' r - star (η r) • v' p)) :=
            normSq_ip2_le _ _
        _ = normSq2 (star (η p) • v' r - star (η r) • v' p) := by
            rw [he_norm, one_mul, normSq2_mulVec_of_unitary (hU p r hpr)]
    have hsum1 : (∑ p : Fin n, ∑ r : Fin n, if p < r then
        𝒜              (L p r (fun q => η q • e)) else 0) ≤
        ∑ p : Fin n, ∑ r : Fin n, if p < r then
          normSq2 (star (η p) • v' r - star (η r) • v' p) else 0 := by
      refine 𝓉                 fun p _ => 𝓉                 fun r _ => ?_
      split_ifs with hpr
      · exact hterm p r hpr
      · exact le_refl 0
    have hlag0 := lagrange_complex_sum η (fun p => v' p 0)
    have hlag1 := lagrange_complex_sum η (fun p => v' p 1)
    have hsum2 : (∑ p : Fin n, ∑ r : Fin n, if p < r then
        normSq2 (star (η p) • v' r - star (η r) • v' p) else 0) =
        (∑ p, 𝒜              (η p)) - normSq2 (Vmul η) := by
      have hsplit : ∀ p r : Fin n,
          (if p < r then normSq2 (star (η p) • v' r - star (η r) • v' p) else 0) =
          (if p < r then 𝒜              (star (η p) * v' r 0 - star (η r) * v' p 0) else 0) +
          (if p < r then 𝒜              (star (η p) * v' r 1 - star (η r) * v' p 1) else 0) := by
        intro p r; split_ifs <;> simp [normSq2]
      simp_rw [hsplit, 𝒦                     ]
      rw [hlag0, hlag1]
      have hvn : (∑ p, 𝒜              (v' p 0)) + (∑ p, 𝒜              (v' p 1)) = 1 := by
        rw [← 𝒦                     ]; exact hv'_norm
      have hV0 : (∑ p : Fin n, η p * v' p 0) = Vmul η 0 := by
        simp only [Vmul]; refine 𝒞                rfl fun p _ => mul_comm _ _
      have hV1 : (∑ p : Fin n, η p * v' p 1) = Vmul η 1 := by
        simp only [Vmul]; refine 𝒞                rfl fun p _ => mul_comm _ _
      rw [hV0, hV1]
      simp only [normSq2]
      linear_combination (∑ p, 𝒜              (η p)) * hvn
    linarith
  -- Define S = V V^*, Stilde = 1 - S, r, β, α, δ
  let S : Matrix (Fin 2) (Fin 2) ℂ :=
    𝔘         fun i j => ∑ p : Fin n, v' p i * star (v' p j)
  let Stilde : Matrix (Fin 2) (Fin 2) ℂ := 1 - S
  have hSH : S.conjTranspose = S := by
    ext i j
    simp only [S, 𝒩                         , 𝒹              , star_sum, star_mul', star_star]
    refine 𝒞                rfl fun p _ => mul_comm _ _
  have hS_quad : ∀ y : Fin 2 → ℂ, ip2 y (S.mulVec y) = ((∑ p, 𝒜              (ip2 y (v' p)) : ℝ) : ℂ) := by
    intro y
    simp only [S, ip2, 𝓋            , dotProduct, Fin.sum_univ_two, 𝒹              ,
      𝓍                 , mul_add]
    simp_rw [𝓀             , 𝒥             , ← 𝒦                     ]
    refine 𝒞                rfl fun p _ => ?_
    rw [← star_mul_self_eq (star (y 0) * v' p 0 + star (y 1) * v' p 1)]
    simp only [star_add, star_mul', star_star]
    ring
  have hStilde_quad : ∀ y : Fin 2 → ℂ,
      (ip2 y (Stilde.mulVec y)).re = normSq2 y - ∑ p, 𝒜              (ip2 y (v' p)) := by
    intro y
    have h1 : ip2 y (Stilde.mulVec y) = (normSq2 y : ℂ) - ip2 y (S.mulVec y) := by
      simp only [Stilde, 𝔩                , 𝓁                , ip2_sub_right, ip2_self]
    rw [h1, 𝓃             , 𝒳                , hS_quad y, 𝒳                ]
  have hStilde_nn : ∀ y : Fin 2 → ℂ, 0 ≤ (ip2 y (Stilde.mulVec y)).re := by
    intro y
    rw [hStilde_quad y]
    have hle : (∑ p, 𝒜              (ip2 y (v' p))) ≤ normSq2 y * 1 := by
      rw [← hv'_norm, 𝒥             ]
      exact 𝓉                 fun p _ => normSq_ip2_le y (v' p)
    linarith
  have hVmul_norm_le : ∀ η : Fin n → ℂ, normSq2 (Vmul η) ≤ ∑ p, 𝒜              (η p) := by
    intro η
    linarith [hStep1 η, hBM_nn (fun p => η p • e)]
  -- Sesquilinear CS for BM and BK = I - BM
  let toF : (Fin n → Fin 2 → ℂ) → (Fin n × Fin 2 → ℂ) := fun w ij => w ij.1 ij.2
  let fromF : (Fin n × Fin 2 → ℂ) → (Fin n → Fin 2 → ℂ) := fun f p j => f (p, j)
  let BMf : (Fin n × Fin 2 → ℂ) → (Fin n × Fin 2 → ℂ) → ℂ := fun f g => BM (fromF f) (fromF g)
  let BKf : (Fin n × Fin 2 → ℂ) → (Fin n × Fin 2 → ℂ) → ℂ :=
    fun f g => (∑ ij : Fin n × Fin 2, star (f ij) * g ij) - BMf f g
  have hsum_ip : ∀ w1 w2 : Fin n → Fin 2 → ℂ,
      (∑ ij : Fin n × Fin 2, star (toF w1 ij) * toF w2 ij) = ∑ p : Fin n, ip2 (w1 p) (w2 p) := by
    intro w1 w2
    rw [𝓗                    ]
    refine 𝒞                rfl fun p _ => by simp [toF, ip2, Fin.sum_univ_two]
  have hBMf_addL : ∀ a b c, BMf (a + b) c = BMf a c + BMf b c := by
    intro a b c
    simp only [BMf, BM, fromF]
    have h : (fun p j => (a + b) (p, j)) = (fun p j => a (p, j)) + (fun p j => b (p, j)) := rfl
    rw [h]
    simp_rw [hL_add, add_mul]
    simp only [ite_add_zero, 𝒦                     ]
  have hBMf_addR : ∀ a b c, BMf a (b + c) = BMf a b + BMf a c := by
    intro a b c
    simp only [BMf, BM, fromF]
    have h : (fun p j => (b + c) (p, j)) = (fun p j => b (p, j)) + (fun p j => c (p, j)) := rfl
    rw [h]
    simp_rw [hL_add, star_add, mul_add]
    simp only [ite_add_zero, 𝒦                     ]
  have hBMf_smulL : ∀ s1 a b, BMf (s1 • a) b = star s1 * BMf a b := by
    intro s1 a b
    simp only [BMf, BM, fromF]
    have h : (fun p j => (s1 • a) (p, j)) = s1 • (fun p j => a (p, j)) := rfl
    rw [h]
    simp_rw [hL_smul]
    rw [𝒥             ]; refine 𝒞                rfl fun p _ => ?_
    rw [𝒥             ]; refine 𝒞                rfl fun r _ => ?_
    split_ifs <;> [ring; simp]
  have hBMf_smulR : ∀ s1 a b, BMf a (s1 • b) = s1 * BMf a b := by
    intro s1 a b
    simp only [BMf, BM, fromF]
    have h : (fun p j => (s1 • b) (p, j)) = s1 • (fun p j => b (p, j)) := rfl
    rw [h]
    simp_rw [hL_smul, star_mul', star_star]
    rw [𝒥             ]; refine 𝒞                rfl fun p _ => ?_
    rw [𝒥             ]; refine 𝒞                rfl fun r _ => ?_
    split_ifs <;> [ring; simp]
  have hBMf_sym : ∀ a b, star (BMf a b) = BMf b a := by
    intro a b
    simp only [BMf, BM, star_sum]
    refine 𝒞                rfl fun p _ => 𝒞                rfl fun r _ => ?_
    split_ifs <;> [simp [star_mul', mul_comm]; simp]
  have hBM_cs : ∀ w1 w2 : Fin n → Fin 2 → ℂ,
      𝒜              (BM w1 w2) ≤ (BM w1 w1).re * (BM w2 w2).re := by
    intro w1 w2
    exact quadratic_cs_sesq BMf hBMf_addL hBMf_addR hBMf_smulL hBMf_smulR hBMf_sym
      (fun a => hBM_nn (fromF a)) (toF w1) (toF w2)
  have hBK_cs : ∀ w1 w2 : Fin n → Fin 2 → ℂ,
      𝒜              ((∑ p, ip2 (w1 p) (w2 p)) - BM w1 w2) ≤
        ((∑ p, normSq2 (w1 p)) - (BM w1 w1).re) * ((∑ p, normSq2 (w2 p)) - (BM w2 w2).re) := by
    intro w1 w2
    have hcs := quadratic_cs_sesq BKf
      (fun a b c => by
        simp only [BKf, hBMf_addL]
        have h1 : (∑ ij, star ((a + b) ij) * c ij) =
            (∑ ij, star (a ij) * c ij) + (∑ ij, star (b ij) * c ij) := by
          simp_rw [Pi.add_apply, star_add, add_mul, 𝒦                     ]
        rw [h1]; ring)
      (fun a b c => by
        simp only [BKf, hBMf_addR]
        have h1 : (∑ ij, star (a ij) * (b + c) ij) =
            (∑ ij, star (a ij) * b ij) + (∑ ij, star (a ij) * c ij) := by
          simp_rw [Pi.add_apply, mul_add, 𝒦                     ]
        rw [h1]; ring)
      (fun s1 a b => by
        simp only [BKf, hBMf_smulL]
        have h1 : (∑ ij, star ((s1 • a) ij) * b ij) = star s1 * (∑ ij, star (a ij) * b ij) := by
          rw [𝒥             ]; refine 𝒞                rfl fun ij _ => ?_
          simp only [Pi.smul_apply, smul_eq_mul, star_mul']; ring
        rw [h1]; ring)
      (fun s1 a b => by
        simp only [BKf, hBMf_smulR]
        have h1 : (∑ ij, star (a ij) * (s1 • b) ij) = s1 * (∑ ij, star (a ij) * b ij) := by
          rw [𝒥             ]; refine 𝒞                rfl fun ij _ => ?_
          simp only [Pi.smul_apply, smul_eq_mul]; ring
        rw [h1]; ring)
      (fun a b => by
        simp only [BKf, star_sub, hBMf_sym, star_sum]
        congr 1
        refine 𝒞                rfl fun ij _ => by simp [star_mul', mul_comm])
      (fun a => by
        simp only [BKf, 𝓃             ]
        have h1 : (∑ ij : Fin n × Fin 2, star (a ij) * a ij).re = ∑ p, normSq2 (fromF a p) := by
          rw [𝓗                    , 𝓈             ]
          refine 𝒞                rfl fun p _ => ?_
          simp only [Fin.sum_univ_two, 𝓒             , normSq2, fromF, normSq_eq_re_star_mul]
        rw [h1]
        linarith [hBM_le (fromF a)])
      (toF w1) (toF w2)
    have hdiag : ∀ w : Fin n → Fin 2 → ℂ,
        (BKf (toF w) (toF w)).re = (∑ p, normSq2 (w p)) - (BM w w).re := by
      intro w
      simp only [BKf, BMf, hsum_ip, ip2_self, 𝓃             , ← 𝓍                 , 𝒳                ]
      rfl
    have hoff : BKf (toF w1) (toF w2) = (∑ p, ip2 (w1 p) (w2 p)) - BM w1 w2 := by
      simp only [BKf, BMf, hsum_ip]; rfl
    rw [hoff, hdiag w1, hdiag w2] at hcs
    exact hcs
  let r : Fin n → ℂ := fun p => ip2 e (u' p)
  set δ : ℝ := 1 - (BM u' u').re
  set β : ℝ := 1 - ∑ p, 𝒜              (r p)
  set α : ℝ := (ip2 xhat (Stilde.mulVec xhat)).re
  have hδ_nn : 0 ≤ δ := by have := hBM_le u'; rw [hu'_norm] at this; linarith
  have hδ_le : δ ≤ 1 := by linarith [hBM_nn u']
  have hβ_nn : 0 ≤ β := by
    have hle : (∑ p, 𝒜              (r p)) ≤ 1 := by
      rw [← hu'_norm]
      refine 𝓉                 fun p _ => ?_
      simpa [he_norm] using normSq_ip2_le e (u' p)
    linarith
  have hα_nn : 0 ≤ α := hStilde_nn xhat
  -- Step 3: Prove ‖ip2 xhat (Vmul r)‖ ≤ √(α β) + √δ via 2x2 Woodbury trick
  set γ : ℝ := 𝒢         (𝒜              (ip2 xhat (Vmul r)))
  have hγ_nn : 0 ≤ γ := 𝒻                _
  have hγ_sq : γ ^ 2 = 𝒜              (ip2 xhat (Vmul r)) :=
    𝒲            (𝒯                     _)
  have hγ_fam : ∀ t : ℝ, 0 < t → γ ^ 2 ≤ (t + α) * (δ / t + β) := by
    intro t ht
    set c : ℝ := 1 + δ / t
    set d : ℝ := (t + δ) / (1 + t)
    have hc_pos : 0 < c := by positivity
    have hd_pos : 0 < d := div_pos (by linarith) (by linarith)
    have hcd_eq : c - d = (t + δ) / (t * (1 + t)) := by
      simp only [c, d]; field_simp [ne_of_gt ht, show (1 + t) ≠ 0 by linarith]; ring
    have hcd_pos : 0 < c - d := by rw [hcd_eq]; exact div_pos (by linarith) (by positivity)
    have hwt : (1 - δ) / c + δ / d = 1 := by
      have htd_ne : t + δ ≠ 0 := by linarith
      simp only [c, d]
      field_simp [ne_of_gt ht, show (1 + t) ≠ 0 by linarith, htd_ne]
      ring
    have hd_eq : d = (c - d) * t := by
      rw [hcd_eq]
      simp only [d]
      field_simp [ne_of_gt ht, show (1 + t) ≠ 0 by linarith]
    -- Weighted CS bound for any η : Fin n → ℂ
    have hη_bound : ∀ η : Fin n → ℂ,
        𝒜              (∑ p, star (η p) * r p) ≤
          c * (∑ p, 𝒜              (η p)) - (c - d) * normSq2 (Vmul η) := by
      intro η
      let w1 : Fin n → Fin 2 → ℂ := fun p => η p • e
      have hsum_w1 : ∑ p, ip2 (w1 p) (u' p) = ∑ p, star (η p) * r p := by
        refine 𝒞                rfl fun p _ => by simp [w1, r, ip2_smul_left]
      have hnorm_w1 : ∑ p, normSq2 (w1 p) = ∑ p, 𝒜              (η p) := by
        refine 𝒞                rfl fun p _ => by simp [w1, normSq2_smul, he_norm]
      have hsplit : (∑ p, star (η p) * r p) =
          BM w1 u' + ((∑ p, ip2 (w1 p) (u' p)) - BM w1 u') := by rw [hsum_w1]; ring
      have ha : 𝒜              (BM w1 u') ≤ (BM w1 w1).re * (1 - δ) := by
        have := hBM_cs w1 u'
        have h1 : (BM u' u').re = 1 - δ := by linarith
        rwa [h1] at this
      have hb : 𝒜              ((∑ p, ip2 (w1 p) (u' p)) - BM w1 u') ≤
          ((∑ p, 𝒜              (η p)) - (BM w1 w1).re) * δ := by
        have := hBK_cs w1 u'
        rw [hnorm_w1, hu'_norm] at this
        exact this
      have hA_nn : 0 ≤ (BM w1 w1).re := hBM_nn w1
      have hB_nn : 0 ≤ (∑ p, 𝒜              (η p)) - (BM w1 w1).re := by
        have := hBM_le w1; rw [hnorm_w1] at this; linarith
      have hwcs := weighted_normSq_add hc_pos hd_pos hA_nn hB_nn (by linarith) hδ_nn hwt ha hb
      rw [← hsplit] at hwcs
      have hst1 := hStep1 η
      nlinarith
    -- Define 2x2 matrix Pt = d • 1 + (c - d) • Stilde and invert it
    let Pt : Matrix (Fin 2) (Fin 2) ℂ :=
      (d : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) + ((c - d : ℝ) : ℂ) • Stilde
    have hPtH : Pt.conjTranspose = Pt := by
      simp only [Pt, Stilde, 𝔲                       , 𝓙                        ,
        𝔮                       , 𝔯                       , hSH, 𝒪               ,
        𝒴                  ]
    have hPt_quad : ∀ y : Fin 2 → ℂ,
        (ip2 y (Pt.mulVec y)).re = d * normSq2 y + (c - d) * (ip2 y (Stilde.mulVec y)).re := by
      intro y
      have h1 : ip2 y (Pt.mulVec y) =
          (d : ℂ) * (normSq2 y : ℂ) + ((c - d : ℝ) : ℂ) * ip2 y (Stilde.mulVec y) := by
        simp only [Pt, 𝔇                , 𝓭                 , 𝓁                ,
          ip2_add_right, ip2_smul_right, ip2_self]
      rw [h1, 𝓒             , ← 𝒰                 , 𝒳                ,
        𝓌             , 𝒳                , 𝓢                , zero_mul, sub_zero]
    have hPt_lb : ∀ y : Fin 2 → ℂ, d * normSq2 y ≤ (ip2 y (Pt.mulVec y)).re := by
      intro y
      rw [hPt_quad y]
      linarith [mul_nonneg (le_of_lt hcd_pos) (hStilde_nn y)]
    obtain ⟨Pinv, hPPinv, hPt_cs⟩ :=
      posDef2_inv_and_cs Pt hPtH d hd_pos hPt_lb
    -- Explicit Woodbury vector η
    let w : Fin 2 → ℂ := Pinv.mulVec (Vmul r)
    let η : Fin n → ℂ := fun p => ((c : ℂ)⁻¹) * (r p + ((c - d : ℝ) : ℂ) * ip2 (v' p) w)
    have hc_ne : (c : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (ne_of_gt hc_pos)
    have hSmul : ∀ z : Fin 2 → ℂ, ∀ j : Fin 2,
        S.mulVec z j = ∑ p : Fin n, v' p j * ip2 (v' p) z := by
      intro z j
      simp only [S, 𝓋            , dotProduct, Fin.sum_univ_two, 𝒹              , ip2]
      simp_rw [𝓀             , mul_add, 𝒦                     ]
      congr 1 <;> refine 𝒞                rfl fun p _ => by ring
    have hVη : Vmul η = w := by
      ext j
      have h1 : Vmul η j = ((c : ℂ)⁻¹) * (Vmul r j + ((c - d : ℝ) : ℂ) * S.mulVec w j) := by
        simp only [Vmul, η]
        rw [hSmul w j]
        simp_rw [mul_left_comm (v' _ j) ((c : ℂ)⁻¹), ← 𝒥             ]
        congr 1
        simp_rw [mul_add, 𝒦                     ]
        congr 1
        rw [𝒥             ]
        refine 𝒞                rfl fun p _ => by ring
      have h2 : Pt + ((c - d : ℝ) : ℂ) • S = (c : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
        ext a b
        simp only [Pt, Stilde, 𝔳               , 𝓦                , 𝔪               ,
          smul_eq_mul, 𝔀                 ]
        ring
      have h3 : Vmul r j + ((c - d : ℝ) : ℂ) * S.mulVec w j = (c : ℂ) * w j := by
        have hPtw : Pt.mulVec w = Vmul r := by
          simp only [w, 𝒾                   , hPPinv, 𝓁                ]
        have h4 : (Pt + ((c - d : ℝ) : ℂ) • S).mulVec w j =
            Pt.mulVec w j + ((c - d : ℝ) : ℂ) * S.mulVec w j := by
          simp only [𝔇                , 𝓭                 , Pi.add_apply, Pi.smul_apply,
            smul_eq_mul]
        rw [← hPtw, ← h4, h2, 𝓭                 , 𝓁                , Pi.smul_apply,
          smul_eq_mul]
      rw [h1, h3, inv_mul_cancel_left₀ hc_ne]
    -- Helper: ∑ p, star (f p) * ip2 (v' p) z = ip2 (Vmul f) z
    have hip_Vmul : ∀ (f : Fin n → ℂ) (z : Fin 2 → ℂ),
        (∑ p : Fin n, star (f p) * ip2 (v' p) z) = ip2 (Vmul f) z := by
      intro f z
      simp only [ip2, Vmul, star_sum, star_mul']
      simp_rw [mul_add, 𝒦                     , 𝓀             ]
      congr 1 <;> refine 𝒞                rfl fun p _ => by ring
    -- Compute ∑ p, star (η p) * r p = (S_η : ℂ)
    set S_η : ℝ := c * (∑ p, 𝒜              (η p)) - (c - d) * normSq2 w
    have hηr : (∑ p : Fin n, star (η p) * r p) = (S_η : ℂ) := by
      have hr_eq : ∀ p, r p = (c : ℂ) * η p - ((c - d : ℝ) : ℂ) * ip2 (v' p) w := by
        intro p
        simp only [η]
        rw [mul_inv_cancel_left₀ hc_ne]
        ring
      calc (∑ p : Fin n, star (η p) * r p)
          = ∑ p, star (η p) * ((c : ℂ) * η p - ((c - d : ℝ) : ℂ) * ip2 (v' p) w) :=
            𝒞                rfl fun p _ => by rw [hr_eq p]
        _ = (c : ℂ) * (∑ p, star (η p) * η p) -
            ((c - d : ℝ) : ℂ) * (∑ p, star (η p) * ip2 (v' p) w) := by
            simp_rw [mul_sub, 𝒿                     , 𝒥             ]
            congr 1 <;> refine 𝒞                rfl fun p _ => by ring
        _ = (c : ℂ) * ((∑ p, 𝒜              (η p) : ℝ) : ℂ) -
            ((c - d : ℝ) : ℂ) * (normSq2 w : ℂ) := by
            rw [hip_Vmul η w, hVη, ip2_self]
            congr 2
            simp only [𝓍                 ]
            exact 𝒞                rfl fun p _ => star_mul_self_eq (η p)
        _ = (S_η : ℂ) := by simp [S_η]
    have hSη_le_one : S_η ≤ 1 := by
      have hb := hη_bound η
      rw [hηr, hVη, 𝒱                    ] at hb
      have hsq : S_η * S_η ≤ S_η := hb
      nlinarith only [hsq]
    -- Compute c * S_η = ∑ normSq (r p) + (c - d) * (ip2 (Vmul r) (Pinv.mulVec (Vmul r))).re
    have hcSη : c * S_η = (∑ p, 𝒜              (r p)) +
        (c - d) * (ip2 (Vmul r) (Pinv.mulVec (Vmul r))).re := by
      have h1 : (S_η : ℂ) = ∑ p : Fin n, star (r p) * η p := by
        have := congr_arg star hηr
        simp only [star_sum, star_mul', star_star, 𝒪               , 𝒴                  ] at this
        rw [← this]
        exact 𝒞                rfl fun p _ => by simp [𝒪               , mul_comm]
      have h2 : ((c * S_η : ℝ) : ℂ) = ((∑ p, 𝒜              (r p) : ℝ) : ℂ) +
          ((c - d : ℝ) : ℂ) * ip2 (Vmul r) (Pinv.mulVec (Vmul r)) := by
        rw [𝒰                 , h1, 𝒥             ]
        calc (∑ p : Fin n, (c : ℂ) * (star (r p) * η p))
            = ∑ p, star (r p) * (r p + ((c - d : ℝ) : ℂ) * ip2 (v' p) w) := by
              refine 𝒞                rfl fun p _ => ?_
              simp only [η]
              rw [mul_left_comm, mul_inv_cancel_left₀ hc_ne]
          _ = (∑ p, star (r p) * r p) +
              ((c - d : ℝ) : ℂ) * (∑ p, star (r p) * ip2 (v' p) w) := by
              simp_rw [mul_add, 𝒦                     , 𝒥             ]
              congr 1; refine 𝒞                rfl fun p _ => by ring
          _ = ((∑ p, 𝒜              (r p) : ℝ) : ℂ) +
              ((c - d : ℝ) : ℂ) * ip2 (Vmul r) (Pinv.mulVec (Vmul r)) := by
              rw [hip_Vmul r w]
              congr 1
              simp only [𝓍                 ]
              exact 𝒞                rfl fun p _ => star_mul_self_eq (r p)
      have h3 := congr_arg 𝓸          h2
      simpa [𝓒             , 𝓌             , 𝒳                , 𝓢                ] using h3
    have hPinv_bd : (c - d) * (ip2 (Vmul r) (Pinv.mulVec (Vmul r))).re ≤ δ / t + β := by
      have h1 : c * S_η ≤ c := by nlinarith only [hc_pos, hSη_le_one]
      have hc_def : c = 1 + δ / t := rfl
      have hβ_def : β = 1 - ∑ p, 𝒜              (r p) := rfl
      linarith only [hcSη, h1, hc_def, hβ_def]
    have hPt_xhat : (ip2 xhat (Pt.mulVec xhat)).re = (c - d) * (t + α) := by
      rw [hPt_quad xhat, hxhat_norm, mul_one]
      have hα_def : α = (ip2 xhat (Stilde.mulVec xhat)).re := rfl
      linear_combination hd_eq - (c - d) * hα_def
    have hcs_final := hPt_cs xhat (Vmul r)
    rw [hPt_xhat, ← hγ_sq] at hcs_final
    calc γ ^ 2
        ≤ (c - d) * (t + α) * (ip2 (Vmul r) (Pinv.mulVec (Vmul r))).re := hcs_final
      _ = (t + α) * ((c - d) * (ip2 (Vmul r) (Pinv.mulVec (Vmul r))).re) := by ring
      _ ≤ (t + α) * (δ / t + β) := mul_le_mul_of_nonneg_left hPinv_bd (by linarith)
  have hγ_le : γ ≤ 𝒢         (α * β) + 𝒢         δ :=
    sqrt_mul_bound_of_family hα_nn hβ_nn hδ_nn hγ_nn hγ_fam
  -- Step 2: Assemble normalized gap ≥ 0
  have hnorm_ineq :
      (BM u' u').re +
      (∑ p : Fin n, 𝒜              (ip2 (u' p) ((s : ℂ) • e) - ip2 ((ρ : ℂ) • xhat) (v' p))) ≤
      (1 + ρ ^ 2) * (1 + s ^ 2) := by
    have hterm_exp : ∀ p : Fin n,
        𝒜              (ip2 (u' p) ((s : ℂ) • e) - ip2 ((ρ : ℂ) • xhat) (v' p)) =
        s ^ 2 * 𝒜              (r p) + ρ ^ 2 * 𝒜              (ip2 xhat (v' p)) -
          2 * s * ρ * (r p * ip2 xhat (v' p)).re := by
      intro p
      have h1 : ip2 (u' p) ((s : ℂ) • e) = (s : ℂ) * star (r p) := by
        rw [ip2_smul_right, ← ip2_conj_symm e (u' p)]
      have h2 : ip2 ((ρ : ℂ) • xhat) (v' p) = (ρ : ℂ) * ip2 xhat (v' p) := by
        rw [ip2_smul_left, 𝒪               , 𝒴                  ]
      rw [h1, h2]
      have hsub : ∀ a b : ℂ, 𝒜              (a - b) =
          𝒜              a + 𝒜              b - 2 * (star a * b).re := by
        intro a b
        simp only [𝓐                   , 𝓃             , 𝓲             ,
          𝓌             , 𝒪               , 𝓚              , 𝓛              ]
        ring
      rw [hsub]
      have ha : 𝒜              ((s : ℂ) * star (r p)) = s ^ 2 * 𝒜              (r p) := by
        rw [map_mul, 𝒱                    , normSq_star]; ring
      have hb : 𝒜              ((ρ : ℂ) * ip2 xhat (v' p)) =
          ρ ^ 2 * 𝒜              (ip2 xhat (v' p)) := by
        rw [map_mul, 𝒱                    ]; ring
      have hc : (star ((s : ℂ) * star (r p)) * ((ρ : ℂ) * ip2 xhat (v' p))).re =
          s * ρ * (r p * ip2 xhat (v' p)).re := by
        have hEq : star ((s : ℂ) * star (r p)) * ((ρ : ℂ) * ip2 xhat (v' p)) =
            ((s * ρ : ℝ) : ℂ) * (r p * ip2 xhat (v' p)) := by
          rw [star_mul', star_star]
          simp only [𝒪               , 𝒴                  , 𝒰                 ]
          ring
        rw [hEq, 𝓌             , 𝒳                , 𝓢                , zero_mul, sub_zero]
      rw [ha, hb, hc]; ring
    have hsum_exp :
        (∑ p : Fin n, 𝒜              (ip2 (u' p) ((s : ℂ) • e) - ip2 ((ρ : ℂ) • xhat) (v' p))) =
        s ^ 2 * (1 - β) + ρ ^ 2 * (1 - α) - 2 * s * ρ * (ip2 xhat (Vmul r)).re := by
      simp_rw [hterm_exp, 𝒿                     , 𝒦                     , ← 𝒥             ]
      have h1 : ∑ p, 𝒜              (r p) = 1 - β := by linarith
      have h2 : ∑ p, 𝒜              (ip2 xhat (v' p)) = 1 - α := by
        have := hStilde_quad xhat
        rw [hxhat_norm] at this
        linarith
      have h3 : (∑ p, (r p * ip2 xhat (v' p)).re) = (ip2 xhat (Vmul r)).re := by
        rw [← 𝓈             ]
        congr 1
        simp only [ip2, Vmul]
        simp_rw [mul_add, 𝒦                     , 𝒥             ]
        congr 1 <;> refine 𝒞                rfl fun p _ => by ring
      rw [h1, h2, h3]
    rw [hsum_exp]
    have hre_ge : -(ip2 xhat (Vmul r)).re ≤ γ := by
      have h1 : ((ip2 xhat (Vmul r)).re) ^ 2 ≤ γ ^ 2 := by
        rw [hγ_sq]; exact re_sq_le_normSq _
      nlinarith
    have hre_bound : -(ip2 xhat (Vmul r)).re ≤ 𝒢         (α * β) + 𝒢         δ :=
      le_trans hre_ge hγ_le
    have hsq1 : 0 ≤ (s * 𝒢         β - ρ * 𝒢         α) ^ 2 := sq_nonneg _
    have hsq2 : 0 ≤ (s * ρ - 𝒢         δ) ^ 2 := sq_nonneg _
    have hsqrt_ab : 𝒢         (α * β) = 𝒢         α * 𝒢         β := 𝓱             hα_nn β
    have hδ_def : δ = 1 - (BM u' u').re := rfl
    have hsρ : 0 ≤ s * ρ := mul_nonneg (le_of_lt hs_pos) (le_of_lt hρ_pos)
    have hprod_le : -(2 * s * ρ * (ip2 xhat (Vmul r)).re) ≤
        2 * s * ρ * (𝒢         α * 𝒢         β + 𝒢         δ) := by
      rw [← hsqrt_ab]
      nlinarith only [hre_bound, hsρ]
    nlinarith only [hprod_le, hsq1, hsq2, hδ_def,
      𝒲            hα_nn, 𝒲            hβ_nn, 𝒲            hδ_nn]
  -- Un-normalize from (u', v', xhat, e) back to (u, v, x, v0)
  have hmul : Su * Sv * ((BM u' u').re +
      (∑ p : Fin n, 𝒜              (ip2 (u' p) ((s : ℂ) • e) - ip2 ((ρ : ℂ) • xhat) (v' p)))) ≤
      Su * Sv * ((1 + ρ ^ 2) * (1 + s ^ 2)) :=
    mul_le_mul_of_nonneg_left hnorm_ineq (mul_nonneg hSu_nn hSv_nn)
  have hLHS1 : Su * Sv * (BM u' u').re =
      ∑ p : Fin n, ∑ r : Fin n, if p < r then
        𝒜              (ip2 (u p) ((U p r).mulVec (v r)) - ip2 (u r) ((U p r).mulVec (v p)))
      else 0 := by
    rw [hBM_self u', 𝒳                , 𝒥             ]
    refine 𝒞                rfl fun p _ => ?_
    rw [𝒥             ]
    refine 𝒞                rfl fun r _ => ?_
    split_ifs
    · have hL : L p r u' = (((nu * nv : ℝ) : ℂ)⁻¹) *
          (ip2 (u p) ((U p r).mulVec (v r)) - ip2 (u r) ((U p r).mulVec (v p))) := by
        simp only [L, u', v', 𝓮                 , ip2_smul_left, ip2_smul_right,
          𝒪               , map_inv₀, 𝒴                  , 𝒰                 , mul_inv]
        ring
      rw [hL, map_mul, map_inv₀, 𝒱                    ]
      have hnunv : (nu * nv) * (nu * nv) = Su * Sv := by
        calc (nu * nv) * (nu * nv) = (nu * nu) * (nv * nv) := by ring
          _ = Su * Sv := by rw [𝒵                  (le_of_lt hSu_pos), 𝒵                  (le_of_lt hSv_pos)]
      rw [hnunv]
      field_simp [ne_of_gt hSu_pos, ne_of_gt hSv_pos]
    · simp
  have hLHS2 : Su * Sv *
      (∑ p : Fin n, 𝒜              (ip2 (u' p) ((s : ℂ) • e) - ip2 ((ρ : ℂ) • xhat) (v' p))) =
      ∑ p : Fin n, 𝒜              (ip2 (u p) v0 - ip2 x (v p)) := by
    rw [𝒥             ]
    refine 𝒞                rfl fun p _ => ?_
    have hse : ((s : ℂ) • e) = ((nv : ℂ)⁻¹) • v0 := by
      ext j
      simp only [s, e, Pi.smul_apply, smul_eq_mul, 𝓓                 ]
      have hne : (𝒢         (normSq2 v0) : ℂ) ≠ 0 :=
        Complex.ofReal_ne_zero.mpr (ne_of_gt (𝒸.mpr             hv0_pos))
      field_simp [hne]
    have hρx : ((ρ : ℂ) • xhat) = ((nu : ℂ)⁻¹) • x := by
      ext j
      simp only [ρ, xhat, Pi.smul_apply, smul_eq_mul, 𝓓                 ]
      have hne : (𝒢         (normSq2 x) : ℂ) ≠ 0 :=
        Complex.ofReal_ne_zero.mpr (ne_of_gt (𝒸.mpr             hx_pos))
      field_simp [hne]
    rw [hse, hρx]
    have hdiff : ip2 (u' p) (((nv : ℂ)⁻¹) • v0) - ip2 (((nu : ℂ)⁻¹) • x) (v' p) =
        (((nu * nv : ℝ) : ℂ)⁻¹) * (ip2 (u p) v0 - ip2 x (v p)) := by
      simp only [u', v', ip2_smul_left, ip2_smul_right,
        𝒪               , map_inv₀, 𝒴                  , 𝒰                 , mul_inv]
      ring
    rw [hdiff, map_mul, map_inv₀, 𝒱                    ]
    have hnunv : (nu * nv) * (nu * nv) = Su * Sv := by
      calc (nu * nv) * (nu * nv) = (nu * nu) * (nv * nv) := by ring
        _ = Su * Sv := by rw [𝒵                  (le_of_lt hSu_pos), 𝒵                  (le_of_lt hSv_pos)]
    rw [hnunv]
    field_simp [ne_of_gt hSu_pos, ne_of_gt hSv_pos]
  have hRHS : Su * Sv * ((1 + ρ ^ 2) * (1 + s ^ 2)) = (Su + normSq2 x) * (Sv + normSq2 v0) := by
    have hρ2 : Su * ρ ^ 2 = normSq2 x := by
      simp only [ρ, div_pow, 𝒲            (le_of_lt hx_pos)]
      rw [show nu ^ 2 = Su from 𝒲            (le_of_lt hSu_pos)]
      field_simp [ne_of_gt hSu_pos]
    have hs2 : Sv * s ^ 2 = normSq2 v0 := by
      simp only [s, div_pow, 𝒲            (le_of_lt hv0_pos)]
      rw [show nv ^ 2 = Sv from 𝒲            (le_of_lt hSv_pos)]
      field_simp [ne_of_gt hSv_pos]
    calc Su * Sv * ((1 + ρ ^ 2) * (1 + s ^ 2))
        = (Su + Su * ρ ^ 2) * (Sv + Sv * s ^ 2) := by ring
      _ = (Su + normSq2 x) * (Sv + normSq2 v0) := by rw [hρ2, hs2]
  linarith

/-! ### Section 4: Lemma 1 (Quaternionic Möbius Reduction) & Target 2 -/

private def qNormSq (q : ℂ × ℂ) : ℝ :=
  𝒜              q.1 + 𝒜              q.2

private def qSub (p r : ℂ × ℂ) : ℂ × ℂ :=
  (p.1 - r.1, p.2 - r.2)

private lemma qNormSq_nonneg (q : ℂ × ℂ) : 0 ≤ qNormSq q :=
  add_nonneg (𝒯                     _) (𝒯                     _)

private lemma qNormSq_pos_of_ne {q : ℂ × ℂ} (hq : q ≠ (0, 0)) : 0 < qNormSq q := by
  by_contra h
  push Not at h
  simp only [qNormSq] at h
  have h0 : 𝒜              q.1 = 0 := by
    linarith [𝒯                     q.1, 𝒯                     q.2]
  have h1 : 𝒜              q.2 = 0 := by
    linarith [𝒯                     q.1, 𝒯                     q.2]
  exact hq (Prod.ext (𝓣.mp                      h0) (𝓣.mp                      h1))

private lemma qSub_ne_zero {p r : ℂ × ℂ} (h : p ≠ r) : qSub p r ≠ (0, 0) := by
  intro heq
  apply h
  have h1 : p.1 - r.1 = 0 := congr_arg Prod.fst heq
  have h2 : p.2 - r.2 = 0 := congr_arg Prod.snd heq
  exact Prod.ext (sub_eq_zero.mp h1) (sub_eq_zero.mp h2)

private def dMat (q : ℂ × ℂ) : Matrix (Fin 2) (Fin 2) ℂ :=
  !![q.1, -q.2; star q.2, star q.1]

private lemma dMat_sub (p r : ℂ × ℂ) : dMat (qSub p r) = dMat p - dMat r := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [dMat, qSub, star_sub] <;> ring

private lemma dMat_conjTranspose_mul (q : ℂ × ℂ) :
    (dMat q).conjTranspose * dMat q = (qNormSq q : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp only [dMat, qNormSq, 𝓅               , 𝒩                         , Fin.sum_univ_two,
      𝒹              , 𝓆               , 𝒶                   , 𝒷                  ,
      𝓂               , 𝓦                , 𝓩               , smul_eq_mul,
      Fin.zero_eta, Fin.mk_one, ↓reduceIte, Fin.reduceEq, mul_one, mul_zero,
      star_neg, star_star, neg_mul_neg, 𝓵                 ]
  · rw [star_mul_self_eq, mul_star_self_eq]
  · ring
  · ring
  · rw [mul_star_self_eq, star_mul_self_eq]; ring

private lemma dMat_mul_conjTranspose (q : ℂ × ℂ) :
    dMat q * (dMat q).conjTranspose = (qNormSq q : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp only [dMat, qNormSq, 𝓅               , 𝒩                         , Fin.sum_univ_two,
      𝒹              , 𝓆               , 𝒶                   , 𝒷                  ,
      𝓂               , 𝓦                , 𝓩               , smul_eq_mul,
      Fin.zero_eta, Fin.mk_one, ↓reduceIte, Fin.reduceEq, mul_one, mul_zero,
      star_neg, star_star, neg_mul_neg, 𝓵                 ]
  · rw [mul_star_self_eq, mul_star_self_eq]
  · ring
  · ring
  · rw [star_mul_self_eq, star_mul_self_eq]; ring

private noncomputable def dHat (q : ℂ × ℂ) : Matrix (Fin 2) (Fin 2) ℂ :=
  ((𝒢         (qNormSq q) : ℂ)⁻¹) • dMat q

private lemma dHat_conjTranspose_mul {q : ℂ × ℂ} (hq : q ≠ (0, 0)) :
    (dHat q).conjTranspose * dHat q = 1 := by
  have hpos : 0 < qNormSq q := qNormSq_pos_of_ne hq
  simp only [dHat, 𝓙                        , 𝓏              , 𝓖              ,
    dMat_conjTranspose_mul, smul_smul, 𝒪               , map_inv₀, 𝒴                  ]
  have h1 : (𝒢         (qNormSq q) : ℂ)⁻¹ * ((𝒢         (qNormSq q) : ℂ)⁻¹ * (qNormSq q : ℂ)) = 1 := by
    have hsq : (𝒢         (qNormSq q) : ℂ) * (𝒢         (qNormSq q) : ℂ) = (qNormSq q : ℂ) := by
      rw [← 𝒰                 , 𝒵                  (le_of_lt hpos)]
    have hne : (𝒢         (qNormSq q) : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr (ne_of_gt (𝒸.mpr             hpos))
    rw [← hsq]; field_simp [hne]
  rw [h1, one_smul]

private lemma dHat_mul_conjTranspose {q : ℂ × ℂ} (hq : q ≠ (0, 0)) :
    dHat q * (dHat q).conjTranspose = 1 :=
  mul_eq_one_comm.mp (dHat_conjTranspose_mul hq)

private noncomputable def Umat (p r : ℂ × ℂ) : Matrix (Fin 2) (Fin 2) ℂ :=
  dHat (qSub p r)

private noncomputable def qInv (q : ℂ × ℂ) : ℂ × ℂ :=
  (star q.1 / (qNormSq q : ℂ), -q.2 / (qNormSq q : ℂ))

private lemma dMat_qInv (q : ℂ × ℂ) :
    dMat (qInv q) = ((qNormSq q : ℂ)⁻¹) • (dMat q).conjTranspose := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [dMat, qInv, 𝒩                         , div_eq_inv_mul,
      star_div₀, star_neg, 𝒪               ]

private lemma dMat_qInv_mul {q : ℂ × ℂ} (hq : q ≠ (0, 0)) :
    dMat (qInv q) * dMat q = 1 := by
  have hne : (qNormSq q : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (ne_of_gt (qNormSq_pos_of_ne hq))
  rw [dMat_qInv, 𝓏              , dMat_conjTranspose_mul, smul_smul, inv_mul_cancel₀ hne, one_smul]

private lemma dMat_mul_qInv {q : ℂ × ℂ} (hq : q ≠ (0, 0)) :
    dMat q * dMat (qInv q) = 1 :=
  mul_eq_one_comm.mp (dMat_qInv_mul hq)

private lemma mobius_identities {a b : ℂ × ℂ}
    (ha : a ≠ (0, 0)) (hb : b ≠ (0, 0)) (hab : a ≠ b) :
    qInv a ≠ qInv b ∧
    Umat (qInv a) (qInv b) = -((dHat a).conjTranspose * Umat a b * (dHat b).conjTranspose) ∧
    Umat (qInv a) (qInv b) = -((dHat b).conjTranspose * Umat a b * (dHat a).conjTranspose) := by
  have hna_pos : 0 < qNormSq a := qNormSq_pos_of_ne ha
  have hnb_pos : 0 < qNormSq b := qNormSq_pos_of_ne hb
  have hnab_pos : 0 < qNormSq (qSub a b) := qNormSq_pos_of_ne (qSub_ne_zero hab)
  set sa : ℝ := 𝒢         (qNormSq a)
  set sb : ℝ := 𝒢         (qNormSq b)
  set sab : ℝ := 𝒢         (qNormSq (qSub a b))
  have hsa_pos : 0 < sa := 𝒸.mpr             hna_pos
  have hsb_pos : 0 < sb := 𝒸.mpr             hnb_pos
  have hsab_pos : 0 < sab := 𝒸.mpr             hnab_pos
  have hinv_hat : ∀ q : ℂ × ℂ, q ≠ (0, 0) →
      dMat (qInv q) = ((𝒢         (qNormSq q) : ℂ)⁻¹) • (dHat q).conjTranspose := by
    intro q hq
    have hpos : 0 < qNormSq q := qNormSq_pos_of_ne hq
    simp only [dMat_qInv, dHat, 𝓙                        , smul_smul, 𝒪               ,
      map_inv₀, 𝒴                  ]
    congr 1
    rw [← mul_inv, ← 𝒰                 , 𝒵                  (le_of_lt hpos)]
  have hX1 : dMat (qSub (qInv a) (qInv b)) =
      -(((sa * sb : ℝ) : ℂ)⁻¹ • ((dHat a).conjTranspose * dMat (qSub a b) * (dHat b).conjTranspose)) := by
    have halg : dMat (qSub (qInv a) (qInv b)) =
        -(dMat (qInv a) * dMat (qSub a b) * dMat (qInv b)) := by
      rw [dMat_sub, dMat_sub, 𝔑             , 𝔏             ,
        dMat_qInv_mul ha, 𝔐             ,
        𝓘                (dMat (qInv a)) (dMat b), dMat_mul_qInv hb, 𝓥             ]
      abel
    rw [halg, hinv_hat a ha, hinv_hat b hb]
    simp only [𝓏              , 𝓖              , smul_smul, 𝒰                 , mul_inv]
    congr 2; ring
  have hX2 : dMat (qSub (qInv a) (qInv b)) =
      -(((sa * sb : ℝ) : ℂ)⁻¹ • ((dHat b).conjTranspose * dMat (qSub a b) * (dHat a).conjTranspose)) := by
    have halg : dMat (qSub (qInv a) (qInv b)) =
        -(dMat (qInv b) * dMat (qSub a b) * dMat (qInv a)) := by
      rw [dMat_sub, dMat_sub, 𝔑             , 𝔏             ,
        𝓘                (dMat (qInv b)) (dMat a), dMat_mul_qInv ha, 𝓥             ,
        dMat_qInv_mul hb, 𝔐             ]
      abel
    rw [halg, hinv_hat a ha, hinv_hat b hb]
    simp only [𝓏              , 𝓖              , smul_smul, 𝒰                 , mul_inv]
    congr 2
  have hnorm_eq : qNormSq (qSub (qInv a) (qInv b)) =
      qNormSq (qSub a b) / (qNormSq a * qNormSq b) := by
    have hprod : (dMat (qSub (qInv a) (qInv b))).conjTranspose * dMat (qSub (qInv a) (qInv b)) =
        ((qNormSq (qSub a b) / (qNormSq a * qNormSq b) : ℝ) : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
      rw [hX1]
      simp only [𝔰                       , 𝓙                        , 𝔱                       ,
        𝓎                                 , neg_mul, mul_neg, neg_neg,
        𝓏              , 𝓖              , smul_smul, 𝒪               , map_inv₀,
        𝒴                  ]
      have hmid : dHat b * ((dMat (qSub a b)).conjTranspose * dHat a) *
          ((dHat a).conjTranspose * dMat (qSub a b) * (dHat b).conjTranspose) =
          (qNormSq (qSub a b) : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
        calc dHat b * ((dMat (qSub a b)).conjTranspose * dHat a) *
              ((dHat a).conjTranspose * dMat (qSub a b) * (dHat b).conjTranspose)
            = dHat b * (dMat (qSub a b)).conjTranspose * (dHat a * (dHat a).conjTranspose) *
              dMat (qSub a b) * (dHat b).conjTranspose := by simp only [𝓘               ]
          _ = dHat b * ((dMat (qSub a b)).conjTranspose * dMat (qSub a b)) *
              (dHat b).conjTranspose := by
                rw [dHat_mul_conjTranspose ha, 𝓥             ]; simp only [𝓘               ]
          _ = (qNormSq (qSub a b) : ℂ) • (dHat b * (dHat b).conjTranspose) := by
                rw [dMat_conjTranspose_mul, 𝓖              , 𝓏              , 𝓥             ]
          _ = (qNormSq (qSub a b) : ℂ) • 1 := by rw [dHat_mul_conjTranspose hb]
      rw [hmid, smul_smul]
      congr 1
      have hsq : ((sa * sb : ℝ) : ℂ) * ((sa * sb : ℝ) : ℂ) = ((qNormSq a * qNormSq b : ℝ) : ℂ) := by
        rw [← 𝒰                 ]
        congr 1
        calc (sa * sb) * (sa * sb) = (sa * sa) * (sb * sb) := by ring
          _ = qNormSq a * qNormSq b := by
              rw [𝒵                  (le_of_lt hna_pos), 𝒵                  (le_of_lt hnb_pos)]
      have hne : ((sa * sb : ℝ) : ℂ) ≠ 0 :=
        Complex.ofReal_ne_zero.mpr (ne_of_gt (mul_pos hsa_pos hsb_pos))
      rw [𝓓                 , ← hsq]
      field_simp [hne]
    rw [dMat_conjTranspose_mul] at hprod
    have h00 := congr_fun (congr_fun hprod 0) 0
    simp only [𝓦                , 𝓴                  , smul_eq_mul, mul_one] at h00
    exact 𝓰                        h00
  have hne_inv : qInv a ≠ qInv b := by
    intro heq
    have h0 : qNormSq (qSub (qInv a) (qInv b)) = 0 := by
      rw [heq]; simp [qSub, qNormSq]
    have hpos : 0 < qNormSq (qSub a b) / (qNormSq a * qNormSq b) :=
      div_pos hnab_pos (mul_pos hna_pos hnb_pos)
    linarith
  have hsqrt_inv : 𝒢         (qNormSq (qSub (qInv a) (qInv b))) = sab / (sa * sb) := by
    rw [hnorm_eq, 𝕀             (le_of_lt hnab_pos), 𝓱             (le_of_lt hna_pos)]
  have hscale : ((𝒢         (qNormSq (qSub (qInv a) (qInv b))) : ℂ)⁻¹) *
      (((sa * sb : ℝ) : ℂ)⁻¹) = (sab : ℂ)⁻¹ := by
    rw [hsqrt_inv, 𝓓                 ]
    have h1 : ((sa * sb : ℝ) : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr (ne_of_gt (mul_pos hsa_pos hsb_pos))
    have h2 : (sab : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (ne_of_gt hsab_pos)
    field_simp [h1, h2]
  refine ⟨hne_inv, ?_, ?_⟩
  · change ((𝒢         (qNormSq (qSub (qInv a) (qInv b))) : ℂ)⁻¹) • dMat (qSub (qInv a) (qInv b)) =
      -((dHat a).conjTranspose * (((sab : ℂ)⁻¹) • dMat (qSub a b)) * (dHat b).conjTranspose)
    rw [hX1, smul_neg, smul_smul, hscale, 𝓖              , 𝓏              ]
  · change ((𝒢         (qNormSq (qSub (qInv a) (qInv b))) : ℂ)⁻¹) • dMat (qSub (qInv a) (qInv b)) =
      -((dHat b).conjTranspose * (((sab : ℂ)⁻¹) • dMat (qSub a b)) * (dHat a).conjTranspose)
    rw [hX2, smul_neg, smul_smul, hscale, 𝓖              , 𝓏              ]

private theorem target2_bound (n : ℕ) :
    ∀ (q : Fin n → ℂ × ℂ) (_hq : 𝓜                  q)
      (u v : Fin n → Fin 2 → ℂ),
    (∑ p : Fin n, ∑ r : Fin n, if p < r then
      𝒜              (ip2 (u p) ((Umat (q p) (q r)).mulVec (v r)) -
        ip2 (u r) ((Umat (q p) (q r)).mulVec (v p)))
      else 0) ≤
    (∑ p : Fin n, normSq2 (u p)) * (∑ p : Fin n, normSq2 (v p)) := by
  induction n with
  | zero =>
    intro q _ u v
    simp
  | succ n ih =>
    intro q hq u v
    set q0 : ℂ × ℂ := q (Fin.last n)
    set a : Fin n → ℂ × ℂ := fun p => qSub (q p.castSucc) q0
    have ha_ne : ∀ p : Fin n, a p ≠ (0, 0) := fun p =>
      qSub_ne_zero (fun h => Fin.castSucc_ne_last p (hq h))
    have ha_inj : 𝓜                  a := by
      intro p r h
      have h1 : q p.castSucc = q r.castSucc := by
        have hp1 := congr_arg Prod.fst h
        have hp2 := congr_arg Prod.snd h
        simp only [a, qSub] at hp1 hp2
        exact Prod.ext (sub_left_inj.mp hp1) (sub_left_inj.mp hp2)
      exact Fin.castSucc_injective n (hq h1)
    have hqsub_a : ∀ p r : Fin n, qSub (a p) (a r) = qSub (q p.castSucc) (q r.castSucc) := by
      intro p r
      simp only [a, qSub]
      exact Prod.ext (by ring) (by ring)
    set qt : Fin n → ℂ × ℂ := fun p => qInv (a p)
    have hqt_inj : 𝓜                  qt := by
      intro p r h
      by_contra hne
      have hab : a p ≠ a r := fun heq => hne (ha_inj heq)
      exact (mobius_identities (ha_ne p) (ha_ne r) hab).1 h
    set ut : Fin n → Fin 2 → ℂ := fun p => (dHat (a p)).conjTranspose.mulVec (u p.castSucc)
    set vt : Fin n → Fin 2 → ℂ := fun p => (dHat (a p)).mulVec (v p.castSucc)
    have hut_norm : ∀ p : Fin n, normSq2 (ut p) = normSq2 (u p.castSucc) := fun p =>
      normSq2_mulVec_of_unitary
        (by rw [𝓎                                 ]; exact dHat_mul_conjTranspose (ha_ne p)) _
    have hvt_norm : ∀ p : Fin n, normSq2 (vt p) = normSq2 (v p.castSucc) := fun p =>
      normSq2_mulVec_of_unitary (dHat_conjTranspose_mul (ha_ne p)) _
    -- Split the Fin (n + 1) double sum into (p < r in Fin n) + (p in Fin n vs Fin.last n)
    have hsplit_sum :
        (∑ p : Fin (n + 1), ∑ r : Fin (n + 1), if p < r then
          𝒜              (ip2 (u p) ((Umat (q p) (q r)).mulVec (v r)) -
            ip2 (u r) ((Umat (q p) (q r)).mulVec (v p)))
          else 0) =
        (∑ p : Fin n, ∑ r : Fin n, if p < r then
          𝒜              (ip2 (ut p) ((Umat (qt p) (qt r)).mulVec (vt r)) -
            ip2 (ut r) ((Umat (qt p) (qt r)).mulVec (vt p)))
          else 0) +
        (∑ p : Fin n, 𝒜              (ip2 (ut p) (v (Fin.last n)) -
          ip2 (u (Fin.last n)) (vt p))) := by
      rw [Fin.sum_univ_castSucc]
      have hlast : (∑ r : Fin (n + 1), if Fin.last n < r then
          𝒜              (ip2 (u (Fin.last n)) ((Umat (q (Fin.last n)) (q r)).mulVec (v r)) -
            ip2 (u r) ((Umat (q (Fin.last n)) (q r)).mulVec (v (Fin.last n))))
          else 0) = 0 := by
        refine 𝔶                  fun r _ => ?_
        simp [not_lt.mpr (Fin.le_last r)]
      rw [hlast, add_zero]
      simp_rw [Fin.sum_univ_castSucc, 𝒦                     ]
      congr 1
      · refine 𝒞                rfl fun p _ => 𝒞                rfl fun r _ => ?_
        have hlt_iff : p.castSucc < r.castSucc ↔ p < r := Fin.castSucc_lt_castSucc_iff
        split_ifs with h1 h2 h2
        · have hab : a p ≠ a r := fun heq => ne_of_lt h2 (ha_inj heq)
          obtain ⟨_, hM1, hM2⟩ := mobius_identities (ha_ne p) (ha_ne r) hab
          have hUeq : Umat (a p) (a r) = Umat (q p.castSucc) (q r.castSucc) := by
            simp only [Umat, hqsub_a]
          have hterm1 : ip2 (ut p) ((Umat (qt p) (qt r)).mulVec (vt r)) =
              -ip2 (u p.castSucc) ((Umat (q p.castSucc) (q r.castSucc)).mulVec (v r.castSucc)) := by
            rw [show Umat (qt p) (qt r) = _ from hM1, hUeq]
            simp only [ut, vt, 𝓶                ]
            have hneg : ∀ x y : Fin 2 → ℂ, ip2 x (-y) = -ip2 x y := by
              intro x y; simp only [ip2, Pi.neg_apply]; ring
            rw [hneg]
            congr 1
            calc ip2 ((dHat (a p)).conjTranspose.mulVec (u p.castSucc))
                  (((dHat (a p)).conjTranspose * Umat (q p.castSucc) (q r.castSucc) *
                    (dHat (a r)).conjTranspose).mulVec ((dHat (a r)).mulVec (v r.castSucc)))
                = ip2 ((dHat (a p)).conjTranspose.mulVec (u p.castSucc))
                  ((dHat (a p)).conjTranspose.mulVec
                    ((Umat (q p.castSucc) (q r.castSucc) *
                      ((dHat (a r)).conjTranspose * dHat (a r))).mulVec (v r.castSucc))) := by
                  simp only [𝒾                   , 𝓘               ]
              _ = ip2 ((dHat (a p) * (dHat (a p)).conjTranspose).mulVec (u p.castSucc))
                  ((Umat (q p.castSucc) (q r.castSucc) *
                    ((dHat (a r)).conjTranspose * dHat (a r))).mulVec (v r.castSucc)) := by
                  rw [ip2_mulVec, 𝓎                                 , 𝒾                   ]
              _ = ip2 (u p.castSucc) ((Umat (q p.castSucc) (q r.castSucc)).mulVec (v r.castSucc)) := by
                  rw [dHat_mul_conjTranspose (ha_ne p), dHat_conjTranspose_mul (ha_ne r),
                    𝓁                , 𝓥             ]
          have hterm2 : ip2 (ut r) ((Umat (qt p) (qt r)).mulVec (vt p)) =
              -ip2 (u r.castSucc) ((Umat (q p.castSucc) (q r.castSucc)).mulVec (v p.castSucc)) := by
            rw [show Umat (qt p) (qt r) = _ from hM2, hUeq]
            simp only [ut, vt, 𝓶                ]
            have hneg : ∀ x y : Fin 2 → ℂ, ip2 x (-y) = -ip2 x y := by
              intro x y; simp only [ip2, Pi.neg_apply]; ring
            rw [hneg]
            congr 1
            calc ip2 ((dHat (a r)).conjTranspose.mulVec (u r.castSucc))
                  (((dHat (a r)).conjTranspose * Umat (q p.castSucc) (q r.castSucc) *
                    (dHat (a p)).conjTranspose).mulVec ((dHat (a p)).mulVec (v p.castSucc)))
                = ip2 ((dHat (a r)).conjTranspose.mulVec (u r.castSucc))
                  ((dHat (a r)).conjTranspose.mulVec
                    ((Umat (q p.castSucc) (q r.castSucc) *
                      ((dHat (a p)).conjTranspose * dHat (a p))).mulVec (v p.castSucc))) := by
                  simp only [𝒾                   , 𝓘               ]
              _ = ip2 ((dHat (a r) * (dHat (a r)).conjTranspose).mulVec (u r.castSucc))
                  ((Umat (q p.castSucc) (q r.castSucc) *
                    ((dHat (a p)).conjTranspose * dHat (a p))).mulVec (v p.castSucc)) := by
                  rw [ip2_mulVec, 𝓎                                 , 𝒾                   ]
              _ = ip2 (u r.castSucc) ((Umat (q p.castSucc) (q r.castSucc)).mulVec (v p.castSucc)) := by
                  rw [dHat_mul_conjTranspose (ha_ne r), dHat_conjTranspose_mul (ha_ne p),
                    𝓁                , 𝓥             ]
          rw [hterm1, hterm2]
          have hneg_sub : ∀ x y : ℂ, -x - -y = -(x - y) := fun x y => by ring
          rw [hneg_sub, 𝓔                 ]
        · exact absurd (hlt_iff.mp h1) h2
        · exact absurd (hlt_iff.mpr h2) h1
        · rfl
      · refine 𝒞                rfl fun p _ => ?_
        rw [if_pos (Fin.castSucc_lt_last p)]
        have hUlast : Umat (q p.castSucc) (q (Fin.last n)) = dHat (a p) := rfl
        rw [hUlast]
        have h1 : ip2 (u p.castSucc) ((dHat (a p)).mulVec (v (Fin.last n))) =
            ip2 (ut p) (v (Fin.last n)) := ip2_mulVec _ _ _
        rw [h1]
    rw [hsplit_sum]
    have hRHS_eq :
        (∑ p : Fin (n + 1), normSq2 (u p)) * (∑ p : Fin (n + 1), normSq2 (v p)) =
        ((∑ p : Fin n, normSq2 (ut p)) + normSq2 (u (Fin.last n))) *
        ((∑ p : Fin n, normSq2 (vt p)) + normSq2 (v (Fin.last n))) := by
      rw [Fin.sum_univ_castSucc, Fin.sum_univ_castSucc]
      simp_rw [hut_norm, hvt_norm]
    rw [hRHS_eq]
    exact one_point_extension n (fun p r => Umat (qt p) (qt r))
      (fun p r hpr => dHat_conjTranspose_mul (qSub_ne_zero (fun h => ne_of_lt hpr (hqt_inj h))))
      vt (fun w => ih qt hqt_inj w vt) ut (u (Fin.last n)) (v (Fin.last n))

/-! ### Section 5: From Target 2 to |Z|² ≤ X_a X_b -/

private lemma cs_real_complex_sum {α : Type*} [Fintype α] (c : α → ℝ) (z : α → ℂ) :
    𝒜              (∑ i : α, (c i : ℂ) * z i) ≤
      (∑ i : α, (c i) ^ 2) * (∑ i : α, 𝒜              (z i)) := by
  let K : (α → ℂ) → (α → ℂ) → ℂ := fun f g => ∑ i : α, star (f i) * g i
  have hcs := quadratic_cs_sesq K
    (fun a b d => by
      simp only [K, Pi.add_apply, star_add, add_mul, 𝒦                     ])
    (fun a b d => by
      simp only [K, Pi.add_apply, mul_add, 𝒦                     ])
    (fun s a b => by
      simp only [K, Pi.smul_apply, smul_eq_mul, star_mul']
      rw [𝒥             ]; refine 𝒞                rfl fun i _ => by ring)
    (fun s a b => by
      simp only [K, Pi.smul_apply, smul_eq_mul]
      rw [𝒥             ]; refine 𝒞                rfl fun i _ => by ring)
    (fun a b => by
      simp only [K, star_sum, star_mul', star_star]
      refine 𝒞                rfl fun i _ => mul_comm _ _)
    (fun a => by
      simp only [K, 𝓈             , ← normSq_eq_re_star_mul]
      exact 𝒽                 fun i _ => 𝒯                     _)
    (fun i => (c i : ℂ)) z
  have h1 : K (fun i => (c i : ℂ)) z = ∑ i : α, (c i : ℂ) * z i := by
    simp only [K, 𝒪               , 𝒴                  ]
  have h2 : (K (fun i => (c i : ℂ)) (fun i => (c i : ℂ))).re = ∑ i : α, (c i) ^ 2 := by
    simp only [K, 𝓈             , ← normSq_eq_re_star_mul, 𝒱                    , sq]
  have h3 : (K z z).re = ∑ i : α, 𝒜              (z i) := by
    simp only [K, 𝓈             , ← normSq_eq_re_star_mul]
  rw [h1, h2, h3] at hcs
  exact hcs

private lemma quad_roots_finite {a b c : ℝ} (ha : a ≠ 0) :
    {t : ℝ | a * t ^ 2 + b * t + c = 0}.Finite := by
  let r1 : ℝ := (-b + 𝒢         (b ^ 2 - 4 * a * c)) / (2 * a)
  let r2 : ℝ := (-b - 𝒢         (b ^ 2 - 4 * a * c)) / (2 * a)
  refine (𝔄                    r1 |>.union (𝔄                    r2)).subset ?_
  intro t ht
  simp only [𝔓               ] at ht
  have hsq : (2 * a * t + b) ^ 2 = b ^ 2 - 4 * a * c := by linear_combination 4 * a * ht
  have hnn : 0 ≤ b ^ 2 - 4 * a * c := by nlinarith
  have hsq2 : (2 * a * t + b) ^ 2 = (𝒢         (b ^ 2 - 4 * a * c)) ^ 2 := by
    rw [hsq, 𝒲            hnn]
  have hor : 2 * a * t + b = 𝒢         (b ^ 2 - 4 * a * c) ∨
      2 * a * t + b = -𝒢         (b ^ 2 - 4 * a * c) := sq_eq_sq_iff_eq_or_eq_neg.mp hsq2
  have h2a : 2 * a ≠ 0 := mul_ne_zero two_ne_zero ha
  rcases hor with h | h
  · left; simp only [𝔁                    , r1]; field_simp [h2a]; linarith
  · right; simp only [𝔁                    , r2]; field_simp [h2a]; linarith

private def Mentry {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (u : Fin n → ℂ) (v : Fin n → ℝ)
    (p q : Fin n) : ℂ :=
  (A p q : ℂ) * (u p * (v q : ℂ) - u q * (v p : ℂ))

private def Nentry {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (v : Fin n → ℝ) (w : Fin n → ℂ)
    (q r : Fin n) : ℂ :=
  (A q r : ℂ) * ((v q : ℂ) * w r - (v r : ℂ) * w q)

private def Bblock {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (u : Fin n → ℂ) (v : Fin n → ℝ)
    (w : Fin n → ℂ) (p r : Fin n) : Matrix (Fin 2) (Fin 2) ℂ :=
  !![Mentry A u v p r, -Nentry A v w p r; star (Nentry A v w p r), star (Mentry A u v p r)]

private lemma Mentry_skew {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ} (hA : ∀ i j, A i j = A j i)
    (u : Fin n → ℂ) (v : Fin n → ℝ) (p q : Fin n) :
    Mentry A u v q p = -Mentry A u v p q := by
  simp only [Mentry, hA q p]; ring

private lemma Nentry_skew {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ} (hA : ∀ i j, A i j = A j i)
    (v : Fin n → ℝ) (w : Fin n → ℂ) (q r : Fin n) :
    Nentry A v w r q = -Nentry A v w q r := by
  simp only [Nentry, hA r q]; ring

private lemma Bblock_skew {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ} (hA : ∀ i j, A i j = A j i)
    (u : Fin n → ℂ) (v : Fin n → ℝ) (w : Fin n → ℂ) (p r : Fin n) :
    Bblock A u v w r p = -Bblock A u v w p r := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp only [Bblock, 𝔫               , 𝒹              , 𝓆               ,
      𝒶                   , 𝒷                  , Fin.zero_eta, Fin.mk_one]
  · exact Mentry_skew hA u v p r
  · rw [Nentry_skew hA v w p r]
  · rw [Nentry_skew hA v w p r, star_neg]
  · rw [Mentry_skew hA u v p r, star_neg]

private lemma Bblock_diag {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (u : Fin n → ℂ) (v : Fin n → ℝ) (w : Fin n → ℂ) (p : Fin n) :
    Bblock A u v w p p = 0 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Bblock, Mentry, Nentry]

private lemma Pplus_bound_strict {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    (hA : ∀ i j, A i j = A j i)
    (u w : Fin n → ℂ) (v : Fin n → ℝ) (hv : ∀ p, 0 < v p)
    (hq : 𝓜                  (fun p : Fin n => (u p / (v p : ℂ), -w p / (v p : ℂ))))
    (z y : Fin n → Fin 2 → ℂ) :
    𝒜              (∑ p : Fin n, ∑ r : Fin n, ip2 (z p) ((Bblock A u v w p r).mulVec (y r))) ≤
      ((∑ p : Fin n, ∑ r : Fin n, if p < r then
        𝒜              (Mentry A u v p r) + 𝒜              (Nentry A v w p r) else 0)) *
      (∑ p : Fin n, normSq2 (z p)) * (∑ p : Fin n, normSq2 (y p)) := by
  set q : Fin n → ℂ × ℂ := fun p => (u p / (v p : ℂ), -w p / (v p : ℂ))
  -- Rewrite double sum using skew-symmetry of Bblock
  have hsum_split :
      (∑ p : Fin n, ∑ r : Fin n, ip2 (z p) ((Bblock A u v w p r).mulVec (y r))) =
      ∑ p : Fin n, ∑ r : Fin n, if p < r then
        ip2 (z p) ((Bblock A u v w p r).mulVec (y r)) -
        ip2 (z r) ((Bblock A u v w p r).mulVec (y p))
      else 0 := by
    rw [sum_lt _ fun p => by simp [Bblock_diag, ip2]]
    refine 𝒞                rfl fun p _ => 𝒞                rfl fun r _ => ?_
    rw [Bblock_skew hA u v w p r, 𝓶                ]
    simp only [ip2, Pi.neg_apply]
    split_ifs <;> ring
  -- Factor Bblock p r = (c p r : ℂ) • Umat (q p) (q r) for p < r
  set c : Fin n × Fin n → ℝ := fun pr =>
    if pr.1 < pr.2 then
      A pr.1 pr.2 * v pr.1 * v pr.2 * 𝒢         (qNormSq (qSub (q pr.1) (q pr.2)))
    else 0
  set f : Fin n × Fin n → ℂ := fun pr =>
    if pr.1 < pr.2 then
      ip2 (z pr.1) ((Umat (q pr.1) (q pr.2)).mulVec (y pr.2)) -
      ip2 (z pr.2) ((Umat (q pr.1) (q pr.2)).mulVec (y pr.1))
    else 0
  have hB_factor : ∀ p r : Fin n, p < r →
      Bblock A u v w p r = (c (p, r) : ℂ) • Umat (q p) (q r) := by
    intro p r hpr
    have hvp : (v p : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (ne_of_gt (hv p))
    have hvr : (v r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (ne_of_gt (hv r))
    have hne : q p ≠ q r := fun h => ne_of_lt hpr (hq h)
    have hns_pos : 0 < qNormSq (qSub (q p) (q r)) := qNormSq_pos_of_ne (qSub_ne_zero hne)
    have hsqrt_ne : (𝒢         (qNormSq (qSub (q p) (q r))) : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr (ne_of_gt (𝒸.mpr             hns_pos))
    have hM_eq : Mentry A u v p r = ((A p r * v p * v r : ℝ) : ℂ) * (q p - q r).1 := by
      simp only [Mentry, q, Prod.fst_sub, 𝒰                 ]
      field_simp [hvp, hvr]
    have hN_eq : Nentry A v w p r = ((A p r * v p * v r : ℝ) : ℂ) * (q p - q r).2 := by
      simp only [Nentry, q, Prod.snd_sub, 𝒰                 ]
      field_simp [hvp, hvr]; ring
    have hsc : (c (p, r) : ℂ) * (𝒢         (qNormSq (qSub (q p) (q r))) : ℂ)⁻¹ =
        ((A p r * v p * v r : ℝ) : ℂ) := by
      simp only [c, hpr, ↓reduceIte, 𝒰                 ]
      field_simp [hsqrt_ne]
    ext i j
    simp only [Umat, dHat, smul_smul, hsc]
    fin_cases i <;> fin_cases j <;>
      simp only [Bblock, dMat, qSub, 𝒹              , 𝓆               , 𝒶                   ,
        𝒷                  , 𝓦                , smul_eq_mul,
        Fin.zero_eta, Fin.mk_one, hM_eq, hN_eq, Prod.fst_sub, Prod.snd_sub,
        star_mul', 𝒪               , 𝒴                  ] <;> ring
  have hsum_cf :
      (∑ p : Fin n, ∑ r : Fin n, ip2 (z p) ((Bblock A u v w p r).mulVec (y r))) =
      ∑ pr : Fin n × Fin n, (c pr : ℂ) * f pr := by
    rw [hsum_split, 𝓗                    ]
    refine 𝒞                rfl fun p _ => 𝒞                rfl fun r _ => ?_
    by_cases hpr : p < r
    · simp only [f, hpr, ↓reduceIte, hB_factor p r hpr, 𝓭                 ,
        ip2_smul_right]
      ring
    · simp [c, f, hpr]
  have hc_sq : (∑ pr : Fin n × Fin n, (c pr) ^ 2) =
      ∑ p : Fin n, ∑ r : Fin n, if p < r then
        𝒜              (Mentry A u v p r) + 𝒜              (Nentry A v w p r) else 0 := by
    rw [𝓗                    ]
    refine 𝒞                rfl fun p _ => 𝒞                rfl fun r _ => ?_
    by_cases hpr : p < r
    · simp only [c, hpr, ↓reduceIte]
      have hvp : (v p : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (ne_of_gt (hv p))
      have hvr : (v r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (ne_of_gt (hv r))
      have hM_eq : Mentry A u v p r = ((A p r * v p * v r : ℝ) : ℂ) * (qSub (q p) (q r)).1 := by
        simp only [Mentry, q, qSub, 𝒰                 ]
        field_simp [hvp, hvr]
      have hN_eq : Nentry A v w p r = ((A p r * v p * v r : ℝ) : ℂ) * (qSub (q p) (q r)).2 := by
        simp only [Nentry, q, qSub, 𝒰                 ]
        field_simp [hvp, hvr]; ring
      rw [hM_eq, hN_eq, map_mul, map_mul, 𝒱                    , mul_pow,
        𝒲            (qNormSq_nonneg _), qNormSq]
      ring
    · simp [c, hpr]
  have hf_sq : (∑ pr : Fin n × Fin n, 𝒜              (f pr)) ≤
      (∑ p : Fin n, normSq2 (z p)) * (∑ p : Fin n, normSq2 (y p)) := by
    rw [𝓗                    ]
    have heq : (∑ p : Fin n, ∑ r : Fin n, 𝒜              (f (p, r))) =
        ∑ p : Fin n, ∑ r : Fin n, if p < r then
          𝒜              (ip2 (z p) ((Umat (q p) (q r)).mulVec (y r)) -
            ip2 (z r) ((Umat (q p) (q r)).mulVec (y p)))
        else 0 := by
      refine 𝒞                rfl fun p _ => 𝒞                rfl fun r _ => ?_
      by_cases hpr : p < r <;> simp [f, hpr]
    rw [heq]
    exact target2_bound n q hq z y
  have hcs := cs_real_complex_sum c f
  rw [← hsum_cf, hc_sq] at hcs
  have hnn : 0 ≤ ∑ p : Fin n, ∑ r : Fin n, if p < r then
      𝒜              (Mentry A u v p r) + 𝒜              (Nentry A v w p r) else 0 :=
    𝒽                 fun p _ => 𝒽                 fun r _ => by
      split_ifs <;> [exact add_nonneg (𝒯                     _) (𝒯                     _); exact le_refl 0]
  calc 𝒜              (∑ p, ∑ r, ip2 (z p) ((Bblock A u v w p r).mulVec (y r)))
      ≤ (∑ p, ∑ r, if p < r then
          𝒜              (Mentry A u v p r) + 𝒜              (Nentry A v w p r) else 0) *
        (∑ pr, 𝒜              (f pr)) := hcs
    _ ≤ (∑ p, ∑ r, if p < r then
          𝒜              (Mentry A u v p r) + 𝒜              (Nentry A v w p r) else 0) *
        ((∑ p, normSq2 (z p)) * (∑ p, normSq2 (y p))) := mul_le_mul_of_nonneg_left hf_sq hnn
    _ = (∑ p, ∑ r, if p < r then
          𝒜              (Mentry A u v p r) + 𝒜              (Nentry A v w p r) else 0) *
        (∑ p, normSq2 (z p)) * (∑ p, normSq2 (y p)) := by ring

private lemma Pplus_bound_nonneg {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    (hA : ∀ i j, A i j = A j i)
    (u w : Fin n → ℂ) (v : Fin n → ℝ) (hv : ∀ p, 0 ≤ v p)
    (z y : Fin n → Fin 2 → ℂ) :
    𝒜              (∑ p : Fin n, ∑ r : Fin n, ip2 (z p) ((Bblock A u v w p r).mulVec (y r))) ≤
      ((∑ p : Fin n, ∑ r : Fin n, if p < r then
        𝒜              (Mentry A u v p r) + 𝒜              (Nentry A v w p r) else 0)) *
      (∑ p : Fin n, normSq2 (z p)) * (∑ p : Fin n, normSq2 (y p)) := by
  let ut : ℝ → Fin n → ℂ := fun t p => u p + (t : ℂ) * (p.val : ℂ)
  let vt : ℝ → Fin n → ℝ := fun t p => v p + t
  let bad : Set ℝ := ⋃ (p : Fin n) (r : Fin n) (_ : p ≠ r),
    {t : ℝ | ((p.val : ℝ) - (r.val : ℝ)) * t ^ 2 +
      ((u p).re - (u r).re + (p.val : ℝ) * v r - (r.val : ℝ) * v p) * t +
      ((u p).re * v r - (u r).re * v p) = 0}
  have hbad_fin : bad.Finite := by
    refine 𝓷                 fun p => 𝓷                 fun r => 𝓷                 fun hne => ?_
    have ha : (p.val : ℝ) - (r.val : ℝ) ≠ 0 := by
      intro h
      apply hne
      apply Fin.ext
      have h1 : (p.val : ℝ) = (r.val : ℝ) := sub_eq_zero.mp h
      exact Nat.cast_injective h1
    exact quad_roots_finite ha
  have hex_t : ∀ k : ℕ, ∃ t : ℝ, 0 < t ∧ t < 1 / ((k : ℝ) + 1) ∧ t ∉ bad := by
    intro k
    have hinf : (Set.Ioo (0 : ℝ) (1 / ((k : ℝ) + 1))).Infinite :=
      Set.Ioo_infinite (by positivity)
    obtain ⟨t, ht_mem, ht_not⟩ := (hinf.diff hbad_fin).nonempty
    exact ⟨t, ht_mem.1, ht_mem.2, ht_not⟩
  choose ts hts_pos hts_lt hts_good using hex_t
  have hts_tendsto : 𝓺              ts 𝓼            (nhds 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (tendsto_one_div_add_atTop_nhds_zero_nat)
      (fun k => le_of_lt (hts_pos k)) (fun k => le_of_lt (hts_lt k))
  let LHS : ℝ → ℝ := fun t =>
    𝒜              (∑ p : Fin n, ∑ r : Fin n, ip2 (z p) ((Bblock A (ut t) (vt t) w p r).mulVec (y r)))
  let RHS : ℝ → ℝ := fun t =>
    (∑ p : Fin n, ∑ r : Fin n, if p < r then
      𝒜              (Mentry A (ut t) (vt t) p r) + 𝒜              (Nentry A (vt t) w p r) else 0) *
    (∑ p : Fin n, normSq2 (z p)) * (∑ p : Fin n, normSq2 (y p))
  have hM_cont : ∀ p r : Fin n, Continuous (fun t : ℝ => Mentry A (ut t) (vt t) p r) := by
    intro p r
    simp only [Mentry, ut, vt]
    fun_prop
  have hN_cont : ∀ p r : Fin n, Continuous (fun t : ℝ => Nentry A (vt t) w p r) := by
    intro p r
    simp only [Nentry, vt]
    fun_prop
  have hLHS_cont : Continuous LHS := by
    have hsum : Continuous (fun t : ℝ =>
        ∑ p : Fin n, ∑ r : Fin n, ip2 (z p) ((Bblock A (ut t) (vt t) w p r).mulVec (y r))) := by
      refine continuous_finset_sum _ fun p _ => continuous_finset_sum _ fun r _ => ?_
      simp only [ip2, Bblock, 𝓋            , dotProduct, Fin.sum_univ_two, 𝒹              ,
        𝓆               , 𝒶                   , 𝒷                  , 𝓂               ]
      have hMp := hM_cont p r
      have hNp := hN_cont p r
      fun_prop
    exact 𝓯.comp                         hsum
  have hRHS_cont : Continuous RHS := by
    have hsum : Continuous (fun t : ℝ =>
        ∑ p : Fin n, ∑ r : Fin n, if p < r then
          𝒜              (Mentry A (ut t) (vt t) p r) + 𝒜              (Nentry A (vt t) w p r) else 0) := by
      refine continuous_finset_sum _ fun p _ => continuous_finset_sum _ fun r _ => ?_
      by_cases hpr : p < r
      · simp only [hpr, ↓reduceIte]
        exact (𝓯.comp                         (hM_cont p r)).add
          (𝓯.comp                         (hN_cont p r))
      · simp only [hpr, ↓reduceIte]; exact continuous_const
    exact (hsum.mul continuous_const).mul continuous_const
  have hineq_k : ∀ k : ℕ, LHS (ts k) ≤ RHS (ts k) := by
    intro k
    have hv_pos : ∀ p : Fin n, 0 < vt (ts k) p := fun p => by
      simp only [vt]; linarith [hv p, hts_pos k]
    have hq_inj : 𝓜                 
        (fun p : Fin n => (ut (ts k) p / (vt (ts k) p : ℂ), -w p / (vt (ts k) p : ℂ))) := by
      intro p r heq
      by_contra hne
      have h1 : ut (ts k) p / (vt (ts k) p : ℂ) = ut (ts k) r / (vt (ts k) r : ℂ) :=
        congr_arg Prod.fst heq
      have hvp : (vt (ts k) p : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (ne_of_gt (hv_pos p))
      have hvr : (vt (ts k) r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (ne_of_gt (hv_pos r))
      have hcross : ut (ts k) p * (vt (ts k) r : ℂ) - ut (ts k) r * (vt (ts k) p : ℂ) = 0 := by
        rw [div_eq_div_iff hvp hvr] at h1; exact sub_eq_zero.mpr h1
      have hre := congr_arg 𝓸          hcross
      simp only [ut, vt, 𝓃             , 𝓌             , 𝓒             , 𝒳                ,
        𝓢                , 𝔤                 , 𝔥                 , 𝔙              ,
        mul_zero, sub_zero] at hre
      have hmem : ts k ∈ bad := by
        simp only [bad, Set.mem_iUnion, 𝔓               ]
        exact ⟨p, r, hne, by linarith⟩
      exact hts_good k hmem
    exact Pplus_bound_strict hA (ut (ts k)) w (vt (ts k)) hv_pos hq_inj z y
  have hLHS_t : 𝓺              (fun k => LHS (ts k)) 𝓼            (nhds (LHS 0)) :=
    (hLHS_cont.tendsto 0).comp hts_tendsto
  have hRHS_t : 𝓺              (fun k => RHS (ts k)) 𝓼            (nhds (RHS 0)) :=
    (hRHS_cont.tendsto 0).comp hts_tendsto
  have h0 : LHS 0 ≤ RHS 0 := le_of_tendsto_of_tendsto hLHS_t hRHS_t (Filter.Eventually.of_forall hineq_k)
  simpa [LHS, RHS, ut, vt] using h0

private def det3 {n : ℕ} (u v w : Fin n → ℂ) (p q r : Fin n) : ℂ :=
  u p * (v q * w r - v r * w q) -
  u q * (v p * w r - v r * w p) +
  u r * (v p * w q - v q * w p)

private noncomputable def XaVal {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (u v : Fin n → ℂ) : ℝ :=
  (1 / 2 : ℝ) * ∑ p : Fin n, ∑ q : Fin n, (A p q) ^ 2 * 𝒜              (u p * v q - u q * v p)

private def ZVal {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (u v w : Fin n → ℂ) : ℂ :=
  ∑ p : Fin n, ∑ q : Fin n, ∑ r : Fin n,
    ((A p q * A q r : ℝ) : ℂ) * u p * v q * w r * star (det3 u v w p q r)

private lemma XaVal_nonneg {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (u v : Fin n → ℂ) :
    0 ≤ XaVal A u v := by
  simp only [XaVal]
  refine mul_nonneg (by positivity) (𝒽                 fun p _ => 𝒽                 fun q _ => ?_)
  exact mul_nonneg (sq_nonneg _) (𝒯                     _)

private lemma sum_lt_eq_Xa {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    (hA : ∀ i j, A i j = A j i) (a b : Fin n → ℂ) :
    (∑ p, ∑ r, if p < r then 𝒜              ((A p r : ℂ) * (a p * b r - a r * b p)) else 0) =
      XaVal A a b := by
  rw [sum_lt_sym _ (fun p r => by rw [hA, ← 𝓔                 , ← mul_neg, neg_sub])
    fun p => by simp]
  simp only [XaVal, map_mul, 𝒱                    , sq]

private lemma psd_diff_commutator_bound {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    (hA : ∀ i j, A i j = A j i)
    (u w : Fin n → ℂ) (v : Fin n → ℝ) (hv : ∀ p, 0 ≤ v p)
    (α β : Fin n → ℂ) :
    4 * (∑ p : Fin n, ∑ r : Fin n, star (α p) *
      (∑ q : Fin n, (Mentry A u v p q * Nentry A v w q r -
        Nentry A v w p q * Mentry A u v q r)) * β r).re ≤
      (XaVal A u (fun p => (v p : ℂ)) + XaVal A (fun p => (v p : ℂ)) w) *
        ((∑ p : Fin n, 𝒜              (α p)) + (∑ p : Fin n, 𝒜              (β p))) := by
  let z : Fin n → Fin 2 → ℂ := fun p => ![α p, β p]
  let yP : Fin n → Fin 2 → ℂ := fun q =>
    ∑ p : Fin n, (Bblock A u v w p q).conjTranspose.mulVec (z p)
  let yM : Fin n → Fin 2 → ℂ := fun q =>
    ∑ p : Fin n, (Bblock A u v (-w) p q).conjTranspose.mulVec (z p)
  -- Step A: PSD-difference algebraic identity
  have hdiff :
      (∑ q : Fin n, normSq2 (yM q)) - (∑ q : Fin n, normSq2 (yP q)) =
      4 * (∑ p : Fin n, ∑ r : Fin n, star (α p) *
        (∑ q : Fin n, (Mentry A u v p q * Nentry A v w q r -
          Nentry A v w p q * Mentry A u v q r)) * β r).re := by
    let aq : Fin n → ℂ := fun q => ∑ p : Fin n, star (Mentry A u v p q) * α p
    let bq : Fin n → ℂ := fun q => ∑ p : Fin n, Nentry A v w p q * β p
    let cq : Fin n → ℂ := fun q => ∑ p : Fin n, star (Nentry A v w p q) * α p
    let dq : Fin n → ℂ := fun q => ∑ p : Fin n, Mentry A u v p q * β p
    have hyP0 : ∀ q, yP q 0 = aq q + bq q := by
      intro q
      simp only [yP, aq, bq, z, Bblock, 𝓪               , 𝓋            , dotProduct,
        Fin.sum_univ_two, 𝒩                         , 𝒹              , 𝓆               ,
        𝒶                   , 𝒷                  , 𝓂               , star_star,
        𝒦                     ]
    have hyP1 : ∀ q, yP q 1 = -cq q + dq q := by
      intro q
      simp only [yP, cq, dq, z, Bblock, 𝓪               , 𝓋            , dotProduct,
        Fin.sum_univ_two, 𝒩                         , 𝒹              , 𝓆               ,
        𝒶                   , 𝒷                  , 𝓂               , star_neg, star_star,
        neg_mul, 𝒦                     , 𝓨                     ]
    have hNneg : ∀ p q, Nentry A v (-w) p q = -Nentry A v w p q := by
      intro p q; simp only [Nentry, Pi.neg_apply]; ring
    have hyM0 : ∀ q, yM q 0 = aq q - bq q := by
      intro q
      simp only [yM, aq, bq, z, Bblock, hNneg, 𝓪               , 𝓋            , dotProduct,
        Fin.sum_univ_two, 𝒩                         , 𝒹              , 𝓆               ,
        𝒶                   , 𝒷                  , 𝓂               , star_neg, star_star,
        neg_mul, sub_eq_add_neg, 𝒦                     , 𝓨                     ]
    have hyM1 : ∀ q, yM q 1 = cq q + dq q := by
      intro q
      simp only [yM, cq, dq, z, Bblock, hNneg, 𝓪               , 𝓋            , dotProduct,
        Fin.sum_univ_two, 𝒩                         , 𝒹              , 𝓆               ,
        𝒶                   , 𝒷                  , 𝓂               , neg_neg, star_star,
        𝒦                     ]
    have hpt : ∀ q : Fin n,
        normSq2 (yM q) - normSq2 (yP q) = 4 * (star (cq q) * dq q - star (aq q) * bq q).re := by
      intro q
      simp only [normSq2, hyM0 q, hyM1 q, hyP0 q, hyP1 q, 𝓐                   ,
        𝓒             , 𝓹             , 𝓃             , 𝓲             ,
        𝔢             , 𝔣             , 𝓌             , 𝒪               ,
        𝓚              , 𝓛              ]
      ring
    rw [← 𝒿                     ]
    simp_rw [hpt, ← 𝒥             , ← 𝓈             ]
    congr 2
    have hsum_cd : (∑ q : Fin n, star (cq q) * dq q) =
        ∑ p : Fin n, ∑ r : Fin n, star (α p) *
          (∑ q : Fin n, -Nentry A v w p q * Mentry A u v q r) * β r := by
      calc (∑ q : Fin n, star (cq q) * dq q)
          = ∑ q, ∑ p, ∑ r, (Nentry A v w p q * star (α p)) * (Mentry A u v r q * β r) := by
              refine 𝒞                rfl fun q _ => ?_
              simp only [cq, dq, star_sum, star_mul', star_star]
              simp_rw [𝓀             , 𝒥             ]
        _ = ∑ p, ∑ r, ∑ q, (Nentry A v w p q * star (α p)) * (Mentry A u v r q * β r) := by
              rw [𝓇              ]; refine 𝒞                rfl fun p _ => 𝓇              
        _ = ∑ p, ∑ r, star (α p) * (∑ q, -Nentry A v w p q * Mentry A u v q r) * β r := by
              refine 𝒞                rfl fun p _ => 𝒞                rfl fun r _ => ?_
              rw [𝒥             , 𝓀             ]
              refine 𝒞                rfl fun q _ => ?_
              rw [Mentry_skew hA u v q r]; ring
    have hsum_ab : (∑ q : Fin n, star (aq q) * bq q) =
        ∑ p : Fin n, ∑ r : Fin n, star (α p) *
          (∑ q : Fin n, -Mentry A u v p q * Nentry A v w q r) * β r := by
      calc (∑ q : Fin n, star (aq q) * bq q)
          = ∑ q, ∑ p, ∑ r, (Mentry A u v p q * star (α p)) * (Nentry A v w r q * β r) := by
              refine 𝒞                rfl fun q _ => ?_
              simp only [aq, bq, star_sum, star_mul', star_star]
              simp_rw [𝓀             , 𝒥             ]
        _ = ∑ p, ∑ r, ∑ q, (Mentry A u v p q * star (α p)) * (Nentry A v w r q * β r) := by
              rw [𝓇              ]; refine 𝒞                rfl fun p _ => 𝓇              
        _ = ∑ p, ∑ r, star (α p) * (∑ q, -Mentry A u v p q * Nentry A v w q r) * β r := by
              refine 𝒞                rfl fun p _ => 𝒞                rfl fun r _ => ?_
              rw [𝒥             , 𝓀             ]
              refine 𝒞                rfl fun q _ => ?_
              rw [Nentry_skew hA v w q r]; ring
    rw [𝒿                     , hsum_cd, hsum_ab]
    simp_rw [← 𝒿                     ]
    refine 𝒞                rfl fun p _ => 𝒞                rfl fun r _ => ?_
    rw [← sub_mul, ← mul_sub, ← 𝒿                     ]
    congr 2; refine 𝒞                rfl fun q _ => by ring
  -- Step B: Bound ∑ normSq2 (yM q) via Pplus_bound_nonneg applied to (u, v, -w)
  have hyM_bound : (∑ q : Fin n, normSq2 (yM q)) ≤
      (XaVal A u (fun p => (v p : ℂ)) + XaVal A (fun p => (v p : ℂ)) w) *
        (∑ p : Fin n, normSq2 (z p)) := by
    have hP := Pplus_bound_nonneg hA u (-w) v hv z yM
    have hsum_eq : (∑ p : Fin n, ∑ r : Fin n, ip2 (z p) ((Bblock A u v (-w) p r).mulVec (yM r))) =
        ((∑ q : Fin n, normSq2 (yM q) : ℝ) : ℂ) := by
      rw [𝓇              ]
      simp only [𝓍                 ]
      refine 𝒞                rfl fun r _ => ?_
      rw [← ip2_self (yM r)]
      have hip_sum : ∀ (f : Fin n → Fin 2 → ℂ) (b : Fin 2 → ℂ),
          ip2 (∑ p, f p) b = ∑ p, ip2 (f p) b := by
        intro f b
        simp only [ip2, 𝓪               , star_sum, 𝓀             , 𝒦                     ]
      rw [hip_sum]
      refine 𝒞                rfl fun p _ => ip2_mulVec _ _ _
    have hX_eq : (∑ p : Fin n, ∑ r : Fin n, if p < r then
        𝒜              (Mentry A u v p r) + 𝒜              (Nentry A v (-w) p r) else 0) =
        XaVal A u (fun p => (v p : ℂ)) + XaVal A (fun p => (v p : ℂ)) w := by
      have hsplit : ∀ p r : Fin n,
          (if p < r then 𝒜              (Mentry A u v p r) + 𝒜              (Nentry A v (-w) p r) else 0) =
          (if p < r then 𝒜              (Mentry A u v p r) else 0) +
          (if p < r then 𝒜              (Nentry A v w p r) else 0) := by
        intro p r
        split_ifs
        · congr 1
          have : Nentry A v (-w) p r = -Nentry A v w p r := by simp [Nentry]; ring
          rw [this, 𝓔                 ]
        · simp
      simp_rw [hsplit, 𝒦                     ]
      exact congrArg₂ (· + ·) (sum_lt_eq_Xa hA _ _) (sum_lt_eq_Xa hA _ _)
    rw [hsum_eq, 𝒱                    , hX_eq] at hP
    set S_yM : ℝ := ∑ q : Fin n, normSq2 (yM q)
    have hS_nn : 0 ≤ S_yM := 𝒽                 fun q _ => normSq2_nonneg _
    by_cases h0 : S_yM = 0
    · rw [h0]
      exact mul_nonneg (add_nonneg (XaVal_nonneg _ _ _) (XaVal_nonneg _ _ _))
        (𝒽                 fun p _ => normSq2_nonneg _)
    · have hpos : 0 < S_yM := lt_of_le_of_ne hS_nn (Ne.symm h0)
      nlinarith
  have hz_sum : (∑ p : Fin n, normSq2 (z p)) =
      (∑ p : Fin n, 𝒜              (α p)) + (∑ p : Fin n, 𝒜              (β p)) := by
    simp only [z, normSq2, 𝒶                   , 𝒷                  , 𝓂               ,
      𝒦                     ]
  have hyP_nn : 0 ≤ ∑ q : Fin n, normSq2 (yP q) := 𝒽                 fun q _ => normSq2_nonneg _
  rw [hz_sum] at hyM_bound
  linarith

private lemma normSq_Z_le_Xa_Xb_nonneg {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    (hA : ∀ i j, A i j = A j i)
    (u w : Fin n → ℂ) (v : Fin n → ℝ) (hv : ∀ p, 0 ≤ v p)
    (hu : ∑ p : Fin n, 𝒜              (u p) = 1)
    (hw : ∑ p : Fin n, 𝒜              (w p) = 1) :
    𝒜              (ZVal A u (fun p => (v p : ℂ)) w) ≤
      XaVal A u (fun p => (v p : ℂ)) * XaVal A (fun p => (v p : ℂ)) w := by
  set Z : ℂ := ZVal A u (fun p => (v p : ℂ)) w
  set Xa : ℝ := XaVal A u (fun p => (v p : ℂ))
  set Xb : ℝ := XaVal A (fun p => (v p : ℂ)) w
  have hXa_nn : 0 ≤ Xa := XaVal_nonneg _ _ _
  have hXb_nn : 0 ≤ Xb := XaVal_nonneg _ _ _
  -- Commutator identity: ∑ p, ∑ r, star(u p) * ([M, N]_{p r}) * star(w r) = star Z
  have hcomm_Z : (∑ p : Fin n, ∑ r : Fin n, star (u p) *
      (∑ q : Fin n, (Mentry A u v p q * Nentry A v w q r -
        Nentry A v w p q * Mentry A u v q r)) * star (w r)) = star Z := by
    have hinner : ∀ p q r : Fin n,
        Mentry A u v p q * Nentry A v w q r - Nentry A v w p q * Mentry A u v q r =
        ((A p q * A q r : ℝ) : ℂ) * (v q : ℂ) * det3 u (fun k => (v k : ℂ)) w p q r := by
      intro p q r
      simp only [Mentry, Nentry, det3, 𝒰                 ]
      ring
    simp_rw [hinner]
    simp only [Z, ZVal, star_sum, star_mul', star_star, 𝒪               , 𝒴                  ,
      𝔨                ]
    refine 𝒞                rfl fun p _ => ?_
    rw [𝓇              ]
    refine 𝒞                rfl fun r _ => ?_
    rw [𝒥             , 𝓀             ]
    refine 𝒞                rfl fun q _ => ?_
    ring
  -- Choose phase c with normSq c = 1 and (c * star Z).re = √(normSq Z)
  set c : ℂ := if Z = 0 then 1 else Z / (𝒢         (𝒜              Z) : ℂ)
  have hc_norm : 𝒜              c = 1 := by
    by_cases hZ : Z = 0
    · simp [c, hZ]
    · have hpos : 0 < 𝒜              Z := 𝓠.mpr                  hZ
      simp only [c, hZ, ↓reduceIte, map_div₀, 𝒱                    ,
        𝒵                  (le_of_lt hpos)]
      exact div_self (ne_of_gt hpos)
  have hcZ_re : (c * star Z).re = 𝒢         (𝒜              Z) := by
    by_cases hZ : Z = 0
    · simp [c, hZ]
    · have hpos : 0 < 𝒜              Z := 𝓠.mpr                  hZ
      have hsq : c * star Z = (𝒢         (𝒜              Z) : ℂ) := by
        simp only [c, hZ, ↓reduceIte]
        rw [div_mul_eq_mul_div, mul_star_self_eq]
        have hne : (𝒢         (𝒜              Z) : ℂ) ≠ 0 :=
          Complex.ofReal_ne_zero.mpr (ne_of_gt (𝒸.mpr             hpos))
        rw [div_eq_iff hne, ← 𝒰                 , 𝒵                  (le_of_lt hpos)]
      rw [hsq, 𝒳                ]
  -- Apply psd_diff_commutator_bound to scaled (t • u, t⁻¹ • w) with unscaled α = u, β = c • star w
  have hfamily : ∀ t : ℝ, 0 < t →
      2 * 𝒢         (𝒜              Z) ≤ t ^ 2 * Xa + t⁻¹ ^ 2 * Xb := by
    intro t ht
    have ht_ne : (t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (ne_of_gt ht)
    let ut : Fin n → ℂ := fun p => (t : ℂ) * u p
    let wt : Fin n → ℂ := fun p => (t : ℂ)⁻¹ * w p
    have hbd := psd_diff_commutator_bound hA ut wt v hv u (fun r => c * star (w r))
    have hM_sc : ∀ p q, Mentry A ut v p q = (t : ℂ) * Mentry A u v p q := by
      intro p q; simp only [Mentry, ut]; ring
    have hN_sc : ∀ q r, Nentry A v wt q r = (t : ℂ)⁻¹ * Nentry A v w q r := by
      intro q r; simp only [Nentry, wt]; ring
    have hcomm_sc' : (∑ p : Fin n, ∑ r : Fin n, star (u p) *
        (∑ q : Fin n, (Mentry A ut v p q * Nentry A v wt q r -
          Nentry A v wt p q * Mentry A ut v q r)) * (c * star (w r))) = c * star Z := by
      have hterm : ∀ p q r,
          Mentry A ut v p q * Nentry A v wt q r - Nentry A v wt p q * Mentry A ut v q r =
          Mentry A u v p q * Nentry A v w q r - Nentry A v w p q * Mentry A u v q r := by
        intro p q r
        rw [hM_sc, hN_sc, hN_sc, hM_sc]
        have h1 : (t : ℂ) * Mentry A u v p q * ((t : ℂ)⁻¹ * Nentry A v w q r) =
            Mentry A u v p q * Nentry A v w q r := by
          calc (t : ℂ) * Mentry A u v p q * ((t : ℂ)⁻¹ * Nentry A v w q r)
              = ((t : ℂ) * (t : ℂ)⁻¹) * (Mentry A u v p q * Nentry A v w q r) := by ring
            _ = Mentry A u v p q * Nentry A v w q r := by rw [mul_inv_cancel₀ ht_ne, one_mul]
        have h2 : (t : ℂ)⁻¹ * Nentry A v w p q * ((t : ℂ) * Mentry A u v q r) =
            Nentry A v w p q * Mentry A u v q r := by
          calc (t : ℂ)⁻¹ * Nentry A v w p q * ((t : ℂ) * Mentry A u v q r)
              = ((t : ℂ)⁻¹ * (t : ℂ)) * (Nentry A v w p q * Mentry A u v q r) := by ring
            _ = Nentry A v w p q * Mentry A u v q r := by rw [inv_mul_cancel₀ ht_ne, one_mul]
        rw [h1, h2]
      simp_rw [hterm]
      rw [← hcomm_Z, 𝒥             ]
      refine 𝒞                rfl fun p _ => ?_
      rw [𝒥             ]
      refine 𝒞                rfl fun r _ => by ring
    have hXa_sc : XaVal A ut (fun p => (v p : ℂ)) = t ^ 2 * Xa := by
      simp only [Xa, XaVal, ut]
      rw [mul_left_comm]
      congr 1
      rw [𝒥             ]
      refine 𝒞                rfl fun p _ => ?_
      rw [𝒥             ]; refine 𝒞                rfl fun q _ => ?_
      have h1 : (t : ℂ) * u p * (v q : ℂ) - (t : ℂ) * u q * (v p : ℂ) =
          (t : ℂ) * (u p * (v q : ℂ) - u q * (v p : ℂ)) := by ring
      rw [h1, map_mul, 𝒱                    ]; ring
    have hXb_sc : XaVal A (fun p => (v p : ℂ)) wt = t⁻¹ ^ 2 * Xb := by
      simp only [Xb, XaVal, wt]
      rw [mul_left_comm]
      congr 1
      rw [𝒥             ]
      refine 𝒞                rfl fun q _ => ?_
      rw [𝒥             ]; refine 𝒞                rfl fun r _ => ?_
      have h1 : (v q : ℂ) * ((t : ℂ)⁻¹ * w r) - (v r : ℂ) * ((t : ℂ)⁻¹ * w q) =
          (t : ℂ)⁻¹ * ((v q : ℂ) * w r - (v r : ℂ) * w q) := by ring
      rw [h1, map_mul, map_inv₀, 𝒱                    ]; ring
    have hβ_norm : ∑ r : Fin n, 𝒜              (c * star (w r)) = 1 := by
      simp_rw [map_mul, hc_norm, one_mul, normSq_star]
      exact hw
    rw [hcomm_sc', hcZ_re, hXa_sc, hXb_sc, hu, hβ_norm] at hbd
    linarith
  -- Deduce normSq Z ≤ Xa * Xb from ∀ t > 0, 2 * √(normSq Z) ≤ t^2 * Xa + t⁻¹^2 * Xb
  by_cases hXa0 : Xa = 0
  · rw [hXa0, zero_mul]
    by_contra hlt
    push Not at hlt
    have hpos : 0 < 𝒢         (𝒜              Z) := 𝒸.mpr             hlt
    let t : ℝ := 𝒢         ((Xb + 1) / 𝒢         (𝒜              Z))
    have ht : 0 < t := 𝒸.mpr             (div_pos (by linarith) hpos)
    have h1 := hfamily t ht
    rw [hXa0, mul_zero, zero_add] at h1
    have ht2 : t ^ 2 = (Xb + 1) / 𝒢         (𝒜              Z) :=
      𝒲            (le_of_lt (div_pos (by linarith) hpos))
    have hinv : t⁻¹ ^ 2 * Xb = Xb * 𝒢         (𝒜              Z) / (Xb + 1) := by
      rw [inv_pow, ht2]; field_simp [ne_of_gt hpos, show Xb + 1 ≠ 0 by linarith]
    rw [hinv] at h1
    have hlt2 : Xb * 𝒢         (𝒜              Z) / (Xb + 1) < 𝒢         (𝒜              Z) := by
      rw [div_lt_iff₀ (by linarith)]; nlinarith
    linarith
  · by_cases hXb0 : Xb = 0
    · rw [hXb0, mul_zero]
      by_contra hlt
      push Not at hlt
      have hpos : 0 < 𝒢         (𝒜              Z) := 𝒸.mpr             hlt
      let t : ℝ := 𝒢         (𝒢         (𝒜              Z) / (Xa + 1))
      have ht : 0 < t := 𝒸.mpr             (div_pos hpos (by linarith))
      have h1 := hfamily t ht
      rw [hXb0, mul_zero, add_zero] at h1
      have ht2 : t ^ 2 = 𝒢         (𝒜              Z) / (Xa + 1) :=
        𝒲            (le_of_lt (div_pos hpos (by linarith)))
      rw [ht2] at h1
      have hlt2 : 𝒢         (𝒜              Z) / (Xa + 1) * Xa < 𝒢         (𝒜              Z) := by
        rw [div_mul_eq_mul_div, div_lt_iff₀ (by linarith)]; nlinarith
      linarith
    · have hXa_pos : 0 < Xa := lt_of_le_of_ne hXa_nn (Ne.symm hXa0)
      have hXb_pos : 0 < Xb := lt_of_le_of_ne hXb_nn (Ne.symm hXb0)
      let t : ℝ := 𝒢         (𝒢         (Xb / Xa))
      have ht : 0 < t := 𝒸.mpr             (𝒸.mpr             (div_pos hXb_pos hXa_pos))
      have h1 := hfamily t ht
      have ht2 : t ^ 2 = 𝒢         (Xb / Xa) :=
        𝒲            (𝒻                _)
      have h2 : t ^ 2 * Xa + t⁻¹ ^ 2 * Xb = 2 * 𝒢         (Xa * Xb) := by
        rw [inv_pow, ht2]
        have hsr_pos : 0 < 𝒢         (Xb / Xa) := 𝒸.mpr             (div_pos hXb_pos hXa_pos)
        have hsq : 𝒢         (Xb / Xa) * Xa = 𝒢         (Xa * Xb) := by
          have hL : 0 ≤ 𝒢         (Xb / Xa) * Xa := mul_nonneg (le_of_lt hsr_pos) hXa_nn
          have hR : 0 ≤ 𝒢         (Xa * Xb) := 𝒻                _
          nlinarith [𝒲            (mul_nonneg hXa_nn hXb_nn),
            show (𝒢         (Xb / Xa) * Xa) ^ 2 = Xa * Xb by
              rw [mul_pow, 𝒲            (le_of_lt (div_pos hXb_pos hXa_pos))]
              field_simp [ne_of_gt hXa_pos]]
        have hinv : (𝒢         (Xb / Xa))⁻¹ * Xb = 𝒢         (Xa * Xb) := by
          have hL : 0 ≤ (𝒢         (Xb / Xa))⁻¹ * Xb :=
            mul_nonneg (inv_nonneg.mpr (le_of_lt hsr_pos)) hXb_nn
          have hR : 0 ≤ 𝒢         (Xa * Xb) := 𝒻                _
          nlinarith [𝒲            (mul_nonneg hXa_nn hXb_nn),
            show ((𝒢         (Xb / Xa))⁻¹ * Xb) ^ 2 = Xa * Xb by
              rw [mul_pow, inv_pow, 𝒲            (le_of_lt (div_pos hXb_pos hXa_pos))]
              field_simp [ne_of_gt hXa_pos, ne_of_gt hXb_pos]]
        linarith
      rw [h2] at h1
      have hsq : 𝒢         (𝒜              Z) ≤ 𝒢         (Xa * Xb) := by linarith
      nlinarith [𝒲            (𝒯                     Z), 𝒲            (mul_nonneg hXa_nn hXb_nn),
        𝒻                (𝒜              Z), 𝒻                (Xa * Xb)]

private lemma normSq_Z_le_Xa_Xb {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    (hA : ∀ i j, A i j = A j i)
    (u v w : Fin n → ℂ)
    (hu : ∑ p : Fin n, 𝒜              (u p) = 1)
    (hw : ∑ p : Fin n, 𝒜              (w p) = 1) :
    𝒜              (ZVal A u v w) ≤ XaVal A u v * XaVal A v w := by
  let vR : Fin n → ℝ := fun p => 𝒢         (𝒜              (v p))
  let φ : Fin n → ℂ := fun p => if v p = 0 then 1 else star (v p) / (vR p : ℂ)
  have hφ_norm : ∀ p, 𝒜              (φ p) = 1 := by
    intro p
    by_cases hv0 : v p = 0
    · simp [φ, hv0]
    · have hpos : 0 < 𝒜              (v p) := 𝓠.mpr                  hv0
      simp only [φ, hv0, ↓reduceIte, map_div₀, normSq_star, 𝒱                    ,
        vR, 𝒵                  (le_of_lt hpos)]
      exact div_self (ne_of_gt hpos)
  have hφ_mul : ∀ p, φ p * v p = (vR p : ℂ) := by
    intro p
    by_cases hv0 : v p = 0
    · simp [φ, vR, hv0]
    · have hpos : 0 < 𝒜              (v p) := 𝓠.mpr                  hv0
      have hne : (vR p : ℂ) ≠ 0 :=
        Complex.ofReal_ne_zero.mpr (ne_of_gt (𝒸.mpr             hpos))
      simp only [φ, hv0, ↓reduceIte]
      rw [div_mul_eq_mul_div, star_mul_self_eq, div_eq_iff hne, ← 𝒰                 ]
      simp only [vR, 𝒵                  (le_of_lt hpos)]
  let u' : Fin n → ℂ := fun p => φ p * u p
  let w' : Fin n → ℂ := fun p => φ p * w p
  have hu' : ∑ p : Fin n, 𝒜              (u' p) = 1 := by
    simp_rw [u', map_mul, hφ_norm, one_mul]; exact hu
  have hw' : ∑ p : Fin n, 𝒜              (w' p) = 1 := by
    simp_rw [w', map_mul, hφ_norm, one_mul]; exact hw
  have hXa_eq : XaVal A u' (fun p => (vR p : ℂ)) = XaVal A u v := by
    simp only [XaVal]
    congr 1; refine 𝒞                rfl fun p _ => 𝒞                rfl fun q _ => ?_
    congr 1
    have h1 : u' p * (vR q : ℂ) - u' q * (vR p : ℂ) = φ p * φ q * (u p * v q - u q * v p) := by
      simp only [u', ← hφ_mul]; ring
    rw [h1, map_mul, map_mul, hφ_norm p, hφ_norm q, one_mul, one_mul]
  have hXb_eq : XaVal A (fun p => (vR p : ℂ)) w' = XaVal A v w := by
    simp only [XaVal]
    congr 1; refine 𝒞                rfl fun q _ => 𝒞                rfl fun r _ => ?_
    congr 1
    have h1 : (vR q : ℂ) * w' r - (vR r : ℂ) * w' q = φ q * φ r * (v q * w r - v r * w q) := by
      simp only [w', ← hφ_mul]; ring
    rw [h1, map_mul, map_mul, hφ_norm q, hφ_norm r, one_mul, one_mul]
  have hZ_eq : ZVal A u' (fun p => (vR p : ℂ)) w' = ZVal A u v w := by
    simp only [ZVal]
    refine 𝒞                rfl fun p _ => 𝒞                rfl fun q _ =>
      𝒞                rfl fun r _ => ?_
    have hdet : det3 u' (fun k => (vR k : ℂ)) w' p q r =
        φ p * φ q * φ r * det3 u v w p q r := by
      simp only [det3, u', w', ← hφ_mul]; ring
    have hph : ∀ k, φ k * star (φ k) = 1 := fun k => by rw [mul_star_self_eq, hφ_norm k]; simp
    rw [hdet, star_mul', star_mul', star_mul']
    simp only [u', w', ← hφ_mul]
    calc ((A p q * A q r : ℝ) : ℂ) * (φ p * u p) * (φ q * v q) * (φ r * w r) *
          (star (φ p) * star (φ q) * star (φ r) * star (det3 u v w p q r))
        = ((A p q * A q r : ℝ) : ℂ) * u p * v q * w r * star (det3 u v w p q r) *
          ((φ p * star (φ p)) * (φ q * star (φ q)) * (φ r * star (φ r))) := by ring
      _ = ((A p q * A q r : ℝ) : ℂ) * u p * v q * w r * star (det3 u v w p q r) := by
          rw [hph p, hph q, hph r]; ring
  rw [← hZ_eq, ← hXa_eq, ← hXb_eq]
  exact normSq_Z_le_Xa_Xb_nonneg hA u' w' vR (fun p => 𝒻                _) hu' hw'

/-! ### Section 6: Permutation Sum Reduction & Main Theorem -/

private def sCoeff {n : ℕ} (U : Matrix (Fin n) (Fin n) ℂ) (σ : Equiv.Perm (Fin n)) : ℂ :=
  ((↑(Equiv.Perm.sign σ) : ℤ) : ℂ) * productCoeff U σ

private lemma unit_smul_complex (u : ℤˣ) (z : ℂ) : u • z = ((u : ℤ) : ℂ) * z := by
  rw [Units.smul_def, zsmul_eq_mul]

private lemma normSq_det_of_unitary {n : ℕ} {U : Matrix (Fin n) (Fin n) ℂ}
    (hU : U.conjTranspose * U = 1) : 𝒜              U.det = 1 := by
  have h1 : star U.det * U.det = 1 := by
    rw [← 𝓻                       , ← 𝔒             , hU, 𝔬             ]
  rw [star_mul_self_eq] at h1
  exact 𝓰                        (by simpa using h1)

private lemma restricted_sum_three {n : ℕ} {U : Matrix (Fin n) (Fin n) ℂ}
    (hU : U.conjTranspose * U = 1)
    {j0 j1 j2 : Fin n} (h01 : j0 ≠ j1) (h02 : j0 ≠ j2) (h12 : j1 ≠ j2)
    (p q r : Fin n) :
    (∑ σ : Equiv.Perm (Fin n), if σ j0 = p ∧ σ j1 = q ∧ σ j2 = r then sCoeff U σ else 0) =
      U.det * (U p j0 * U q j1 * U r j2 *
        star (det3 (fun k => U k j0) (fun k => U k j1) (fun k => U k j2) p q r)) := by
  let M : Matrix (Fin n) (Fin n) ℂ := 𝔘         fun k c =>
    if c = j0 then (if k = p then U p j0 else 0)
    else if c = j1 then (if k = q then U q j1 else 0)
    else if c = j2 then (if k = r then U r j2 else 0)
    else U k c
  have hM_det : M.det =
      ∑ σ : Equiv.Perm (Fin n), if σ j0 = p ∧ σ j1 = q ∧ σ j2 = r then sCoeff U σ else 0 := by
    rw [𝔊               ]
    refine 𝒞                rfl fun σ _ => ?_
    rw [unit_smul_complex]
    by_cases hσ : σ j0 = p ∧ σ j1 = q ∧ σ j2 = r
    · rw [if_pos hσ]
      simp only [sCoeff, productCoeff]
      congr 1
      refine 𝔾                 rfl fun c _ => ?_
      simp only [M, 𝒹              ]
      split_ifs with h0 _ h1 _ h2 _
      · subst h0; rw [hσ.1]
      · subst h0; exact absurd hσ.1 ‹_›
      · subst h1; rw [hσ.2.1]
      · subst h1; exact absurd hσ.2.1 ‹_›
      · subst h2; rw [hσ.2.2]
      · subst h2; exact absurd hσ.2.2 ‹_›
      · rfl
    · rw [if_neg hσ]
      have hprod0 : (∏ c : Fin n, M (σ c) c) = 0 := by
        by_cases h0 : σ j0 = p
        · by_cases h1 : σ j1 = q
          · have h2 : σ j2 ≠ r := fun hr => hσ ⟨h0, h1, hr⟩
            exact 𝓬                   (𝓊               j2)
              (by simp [M, h02.symm, h12.symm, h2])
          · exact 𝓬                   (𝓊               j1) (by simp [M, h01.symm, h1])
        · exact 𝓬                   (𝓊               j0) (by simp [M, h0])
      rw [hprod0, mul_zero]
  let B : Matrix (Fin n) (Fin n) ℂ := U.conjTranspose * M
  have hB_other : ∀ k c : Fin n, c ≠ j0 → c ≠ j1 → c ≠ j2 → B k c = if k = c then 1 else 0 := by
    intro k c hc0 hc1 hc2
    have h1 : B k c = (U.conjTranspose * U) k c := by
      simp only [B, 𝓅               ]
      refine 𝒞                rfl fun l _ => by simp [M, hc0, hc1, hc2]
    rw [h1, hU, 𝓩               ]
  have hB_j0 : ∀ k : Fin n, B k j0 = star (U p k) * U p j0 := by
    intro k
    simp only [B, 𝓅               , 𝒩                         , M, 𝒹              , ↓reduceIte]
    rw [𝓳                    p]
    · simp
    · intro l _ hl; simp [hl]
    · intro hp; exact absurd (𝓊               p) hp
  have hB_j1 : ∀ k : Fin n, B k j1 = star (U q k) * U q j1 := by
    intro k
    simp only [B, 𝓅               , 𝒩                         , M, 𝒹              ,
      h01.symm, ↓reduceIte]
    rw [𝓳                    q]
    · simp
    · intro l _ hl; simp [hl]
    · intro hq; exact absurd (𝓊               q) hq
  have hB_j2 : ∀ k : Fin n, B k j2 = star (U r k) * U r j2 := by
    intro k
    simp only [B, 𝓅               , 𝒩                         , M, 𝒹              ,
      h02.symm, h12.symm, ↓reduceIte]
    rw [𝓳                    r]
    · simp
    · intro l _ hl; simp [hl]
    · intro hr; exact absurd (𝓊               r) hr
  -- The 6 permutations of {j0, j1, j2}
  let s1 : Equiv.Perm (Fin n) := 1
  let s2 : Equiv.Perm (Fin n) := Equiv.swap j1 j2
  let s3 : Equiv.Perm (Fin n) := Equiv.swap j0 j1
  let s4 : Equiv.Perm (Fin n) := Equiv.swap j0 j1 * Equiv.swap j1 j2
  let s5 : Equiv.Perm (Fin n) := Equiv.swap j1 j2 * Equiv.swap j0 j1
  let s6 : Equiv.Perm (Fin n) := Equiv.swap j0 j2
  have hs_eval :
      (s1 j0 = j0 ∧ s1 j1 = j1 ∧ s1 j2 = j2) ∧
      (s2 j0 = j0 ∧ s2 j1 = j2 ∧ s2 j2 = j1) ∧
      (s3 j0 = j1 ∧ s3 j1 = j0 ∧ s3 j2 = j2) ∧
      (s4 j0 = j1 ∧ s4 j1 = j2 ∧ s4 j2 = j0) ∧
      (s5 j0 = j2 ∧ s5 j1 = j0 ∧ s5 j2 = j1) ∧
      (s6 j0 = j2 ∧ s6 j1 = j1 ∧ s6 j2 = j0) := by
    refine ⟨⟨rfl, rfl, rfl⟩,
      ⟨Equiv.swap_apply_of_ne_of_ne h01 h02, Equiv.swap_apply_left _ _, Equiv.swap_apply_right _ _⟩,
      ⟨Equiv.swap_apply_left _ _, Equiv.swap_apply_right _ _,
        Equiv.swap_apply_of_ne_of_ne h02.symm h12.symm⟩,
      ?_, ?_,
      ⟨Equiv.swap_apply_left _ _, Equiv.swap_apply_of_ne_of_ne h01.symm h12,
        Equiv.swap_apply_right _ _⟩⟩
    · simp only [s4, Equiv.Perm.coe_mul, 𝓑                  ,
        Equiv.swap_apply_of_ne_of_ne h01 h02, Equiv.swap_apply_left, Equiv.swap_apply_right,
        Equiv.swap_apply_of_ne_of_ne h02.symm h12.symm, and_self]
    · simp only [s5, Equiv.Perm.coe_mul, 𝓑                  ,
        Equiv.swap_apply_left, Equiv.swap_apply_right,
        Equiv.swap_apply_of_ne_of_ne h01 h02,
        Equiv.swap_apply_of_ne_of_ne h02.symm h12.symm, and_self]
  let S6 : Finset (Equiv.Perm (Fin n)) := {s1, s2, s3, s4, s5, s6}
  have hB_det : B.det = U p j0 * U q j1 * U r j2 *
      star (det3 (fun k => U k j0) (fun k => U k j1) (fun k => U k j2) p q r) := by
    rw [𝔊               ]
    have hsupp : ∀ σ : Equiv.Perm (Fin n), σ ∉ S6 →
        Equiv.Perm.sign σ • ∏ c : Fin n, B (σ c) c = 0 := by
      intro σ hσ
      rw [unit_smul_complex]
      suffices h0 : ∏ c : Fin n, B (σ c) c = 0 by rw [h0, mul_zero]
      by_contra hne
      have hall : ∀ c : Fin n, c ≠ j0 → c ≠ j1 → c ≠ j2 → σ c = c := by
        intro c hc0 hc1 hc2
        by_contra hsc
        apply hne
        exact 𝓬                   (𝓊               c)
          (by rw [hB_other (σ c) c hc0 hc1 hc2, if_neg hsc])
      have hmem3 : ∀ a : Fin n, σ a = j0 ∨ σ a = j1 ∨ σ a = j2 → a = j0 ∨ a = j1 ∨ a = j2 := by
        intro a ha
        by_contra hnot
        push Not at hnot
        have hfix := hall a hnot.1 hnot.2.1 hnot.2.2
        rcases ha with h | h | h <;> [exact hnot.1 (hfix.symm.trans h);
          exact hnot.2.1 (hfix.symm.trans h); exact hnot.2.2 (hfix.symm.trans h)]
      have hclosed : ∀ a : Fin n, (a = j0 ∨ a = j1 ∨ a = j2) →
          σ a = j0 ∨ σ a = j1 ∨ σ a = j2 := by
        intro a ha
        by_contra hnot
        push Not at hnot
        have hfix := hall (σ a) hnot.1 hnot.2.1 hnot.2.2
        have heq := σ.injective hfix
        rcases ha with rfl | rfl | rfl
        · exact hnot.1 heq
        · exact hnot.2.1 heq
        · exact hnot.2.2 heq
      have hmatch : ∀ τ : Equiv.Perm (Fin n),
          (∀ c, c ≠ j0 → c ≠ j1 → c ≠ j2 → τ c = c) →
          σ j0 = τ j0 → σ j1 = τ j1 → σ j2 = τ j2 → σ = τ := by
        intro τ hτ e0 e1 e2
        apply Equiv.ext; intro c
        by_cases hc0 : c = j0
        · subst hc0; exact e0
        · by_cases hc1 : c = j1
          · subst hc1; exact e1
          · by_cases hc2 : c = j2
            · subst hc2; exact e2
            · rw [hall c hc0 hc1 hc2, hτ c hc0 hc1 hc2]
      have hs_fix : ∀ τ ∈ S6, ∀ c, c ≠ j0 → c ≠ j1 → c ≠ j2 → τ c = c := by
        intro τ hτ c hc0 hc1 hc2
        simp only [S6, 𝔈                , 𝓿                   ] at hτ
        rcases hτ with rfl | rfl | rfl | rfl | rfl | rfl
        · rfl
        · exact Equiv.swap_apply_of_ne_of_ne hc1 hc2
        · exact Equiv.swap_apply_of_ne_of_ne hc0 hc1
        · simp only [s4, Equiv.Perm.coe_mul, 𝓑                  ,
            Equiv.swap_apply_of_ne_of_ne hc1 hc2, Equiv.swap_apply_of_ne_of_ne hc0 hc1]
        · simp only [s5, Equiv.Perm.coe_mul, 𝓑                  ,
            Equiv.swap_apply_of_ne_of_ne hc0 hc1, Equiv.swap_apply_of_ne_of_ne hc1 hc2]
        · exact Equiv.swap_apply_of_ne_of_ne hc0 hc2
      have h0 := hclosed j0 (Or.inl rfl)
      have h1 := hclosed j1 (Or.inr (Or.inl rfl))
      have h2 := hclosed j2 (Or.inr (Or.inr rfl))
      have hne01 : σ j0 ≠ σ j1 := fun h => h01 (σ.injective h)
      have hne02 : σ j0 ≠ σ j2 := fun h => h02 (σ.injective h)
      have hne12 : σ j1 ≠ σ j2 := fun h => h12 (σ.injective h)
      rcases h0 with e0 | e0 | e0 <;> rcases h1 with e1 | e1 | e1 <;> rcases h2 with e2 | e2 | e2
      all_goals try exact absurd (e0.trans e1.symm) hne01
      all_goals try exact absurd (e0.trans e2.symm) hne02
      all_goals try exact absurd (e1.trans e2.symm) hne12
      · exact hσ (by rw [hmatch s1 (hs_fix s1 (by simp [S6])) (e0.trans hs_eval.1.1.symm)
          (e1.trans hs_eval.1.2.1.symm) (e2.trans hs_eval.1.2.2.symm)]; simp [S6])
      · exact hσ (by rw [hmatch s2 (hs_fix s2 (by simp [S6])) (e0.trans hs_eval.2.1.1.symm)
          (e1.trans hs_eval.2.1.2.1.symm) (e2.trans hs_eval.2.1.2.2.symm)]; simp [S6])
      · exact hσ (by rw [hmatch s3 (hs_fix s3 (by simp [S6])) (e0.trans hs_eval.2.2.1.1.symm)
          (e1.trans hs_eval.2.2.1.2.1.symm) (e2.trans hs_eval.2.2.1.2.2.symm)]; simp [S6])
      · exact hσ (by rw [hmatch s4 (hs_fix s4 (by simp [S6])) (e0.trans hs_eval.2.2.2.1.1.symm)
          (e1.trans hs_eval.2.2.2.1.2.1.symm) (e2.trans hs_eval.2.2.2.1.2.2.symm)]; simp [S6])
      · exact hσ (by rw [hmatch s5 (hs_fix s5 (by simp [S6])) (e0.trans hs_eval.2.2.2.2.1.1.symm)
          (e1.trans hs_eval.2.2.2.2.1.2.1.symm) (e2.trans hs_eval.2.2.2.2.1.2.2.symm)]; simp [S6])
      · exact hσ (by rw [hmatch s6 (hs_fix s6 (by simp [S6])) (e0.trans hs_eval.2.2.2.2.2.1.symm)
          (e1.trans hs_eval.2.2.2.2.2.2.1.symm) (e2.trans hs_eval.2.2.2.2.2.2.2.symm)]; simp [S6])
    rw [← 𝔴                 (𝔃                  S6) (fun σ _ hnot => hsupp σ hnot)]
    -- Prove the 6 permutations are pairwise distinct via their values on j0, j1
    have hd12 : s1 ≠ s2 := fun h => h12 (hs_eval.1.2.1.symm.trans ((congr_arg (· j1) h).trans hs_eval.2.1.2.1))
    have hd13 : s1 ≠ s3 := fun h => h01 (hs_eval.1.1.symm.trans ((congr_arg (· j0) h).trans hs_eval.2.2.1.1))
    have hd14 : s1 ≠ s4 := fun h => h01 (hs_eval.1.1.symm.trans ((congr_arg (· j0) h).trans hs_eval.2.2.2.1.1))
    have hd15 : s1 ≠ s5 := fun h => h02 (hs_eval.1.1.symm.trans ((congr_arg (· j0) h).trans hs_eval.2.2.2.2.1.1))
    have hd16 : s1 ≠ s6 := fun h => h02 (hs_eval.1.1.symm.trans ((congr_arg (· j0) h).trans hs_eval.2.2.2.2.2.1))
    have hd23 : s2 ≠ s3 := fun h => h01 (hs_eval.2.1.1.symm.trans ((congr_arg (· j0) h).trans hs_eval.2.2.1.1))
    have hd24 : s2 ≠ s4 := fun h => h01 (hs_eval.2.1.1.symm.trans ((congr_arg (· j0) h).trans hs_eval.2.2.2.1.1))
    have hd25 : s2 ≠ s5 := fun h => h02 (hs_eval.2.1.1.symm.trans ((congr_arg (· j0) h).trans hs_eval.2.2.2.2.1.1))
    have hd26 : s2 ≠ s6 := fun h => h02 (hs_eval.2.1.1.symm.trans ((congr_arg (· j0) h).trans hs_eval.2.2.2.2.2.1))
    have hd34 : s3 ≠ s4 := fun h => h02 (hs_eval.2.2.1.2.1.symm.trans ((congr_arg (· j1) h).trans hs_eval.2.2.2.1.2.1))
    have hd35 : s3 ≠ s5 := fun h => h12 (hs_eval.2.2.1.1.symm.trans ((congr_arg (· j0) h).trans hs_eval.2.2.2.2.1.1))
    have hd36 : s3 ≠ s6 := fun h => h12 (hs_eval.2.2.1.1.symm.trans ((congr_arg (· j0) h).trans hs_eval.2.2.2.2.2.1))
    have hd45 : s4 ≠ s5 := fun h => h12 (hs_eval.2.2.2.1.1.symm.trans ((congr_arg (· j0) h).trans hs_eval.2.2.2.2.1.1))
    have hd46 : s4 ≠ s6 := fun h => h12 (hs_eval.2.2.2.1.1.symm.trans ((congr_arg (· j0) h).trans hs_eval.2.2.2.2.2.1))
    have hd56 : s5 ≠ s6 := fun h => h01 (hs_eval.2.2.2.2.1.2.1.symm.trans ((congr_arg (· j1) h).trans hs_eval.2.2.2.2.2.2.1))
    have hsum6 : (∑ σ ∈ S6, Equiv.Perm.sign σ • ∏ c : Fin n, B (σ c) c) =
        (Equiv.Perm.sign s1 • ∏ c, B (s1 c) c) + (Equiv.Perm.sign s2 • ∏ c, B (s2 c) c) +
        (Equiv.Perm.sign s3 • ∏ c, B (s3 c) c) + (Equiv.Perm.sign s4 • ∏ c, B (s4 c) c) +
        (Equiv.Perm.sign s5 • ∏ c, B (s5 c) c) + (Equiv.Perm.sign s6 • ∏ c, B (s6 c) c) := by
      simp only [S6]
      rw [𝓧                 (by simp [hd12, hd13, hd14, hd15, hd16])]
      rw [𝓧                 (by simp [hd23, hd24, hd25, hd26])]
      rw [𝓧                 (by simp [hd34, hd35, hd36])]
      rw [𝓧                 (by simp [hd45, hd46])]
      rw [𝓧                 (by simp [hd56])]
      rw [𝔵                   ]
      ring
    rw [hsum6]
    have hprod_eval : ∀ σ : Equiv.Perm (Fin n),
        (∀ c, c ≠ j0 → c ≠ j1 → c ≠ j2 → σ c = c) →
        (∏ c : Fin n, B (σ c) c) = B (σ j0) j0 * B (σ j1) j1 * B (σ j2) j2 := by
      intro σ hfix
      have hsub : (∏ c : Fin n, B (σ c) c) =
          ∏ c ∈ ({j0, j1, j2} : Finset (Fin n)), B (σ c) c := by
        symm
        refine 𝔷                  (𝔃                  _) fun c _ hc => ?_
        simp only [𝔈                , 𝓿                   , not_or] at hc
        rw [hB_other (σ c) c hc.1 hc.2.1 hc.2.2, if_pos (hfix c hc.1 hc.2.1 hc.2.2)]
      rw [hsub, 𝔹                  (by simp [h01, h02]), 𝔸                h12]
      ring
    rw [hprod_eval s1 (fun _ _ _ _ => rfl),
      hprod_eval s2 (fun c _ hc1 hc2 => Equiv.swap_apply_of_ne_of_ne hc1 hc2),
      hprod_eval s3 (fun c hc0 hc1 _ => Equiv.swap_apply_of_ne_of_ne hc0 hc1),
      hprod_eval s4 (fun c hc0 hc1 hc2 => by
        simp only [s4, Equiv.Perm.coe_mul, 𝓑                  ,
          Equiv.swap_apply_of_ne_of_ne hc1 hc2, Equiv.swap_apply_of_ne_of_ne hc0 hc1]),
      hprod_eval s5 (fun c hc0 hc1 hc2 => by
        simp only [s5, Equiv.Perm.coe_mul, 𝓑                  ,
          Equiv.swap_apply_of_ne_of_ne hc0 hc1, Equiv.swap_apply_of_ne_of_ne hc1 hc2]),
      hprod_eval s6 (fun c hc0 _ hc2 => Equiv.swap_apply_of_ne_of_ne hc0 hc2)]
    simp only [unit_smul_complex, hs_eval.1.1, hs_eval.1.2.1, hs_eval.1.2.2,
      hs_eval.2.1.1, hs_eval.2.1.2.1, hs_eval.2.1.2.2,
      hs_eval.2.2.1.1, hs_eval.2.2.1.2.1, hs_eval.2.2.1.2.2,
      hs_eval.2.2.2.1.1, hs_eval.2.2.2.1.2.1, hs_eval.2.2.2.1.2.2,
      hs_eval.2.2.2.2.1.1, hs_eval.2.2.2.2.1.2.1, hs_eval.2.2.2.2.1.2.2,
      hs_eval.2.2.2.2.2.1, hs_eval.2.2.2.2.2.2.1, hs_eval.2.2.2.2.2.2.2,
      s1, s2, s3, s4, s5, s6, map_one, map_mul, Equiv.Perm.sign_swap h01,
      Equiv.Perm.sign_swap h02, Equiv.Perm.sign_swap h12,
      Units.val_one, Units.val_mul, Units.val_neg, mul_neg, neg_mul, neg_neg, mul_one,
      Int.cast_one, Int.cast_neg, hB_j0, hB_j1, hB_j2, det3, star_add, star_sub, star_mul']
    ring
  have hBM : star U.det * M.det = B.det := by
    simp only [B, 𝔒             , 𝓻                       ]
  have hUdet : U.det * star U.det = 1 := by
    rw [mul_star_self_eq, normSq_det_of_unitary hU]; simp
  calc (∑ σ : Equiv.Perm (Fin n), if σ j0 = p ∧ σ j1 = q ∧ σ j2 = r then sCoeff U σ else 0)
      = M.det := hM_det.symm
    _ = (U.det * star U.det) * M.det := by rw [hUdet, one_mul]
    _ = U.det * (star U.det * M.det) := by ring
    _ = U.det * B.det := by rw [hBM]
    _ = U.det * (U p j0 * U q j1 * U r j2 *
        star (det3 (fun k => U k j0) (fun k => U k j1) (fun k => U k j2) p q r)) := by rw [hB_det]

private lemma perm_sum3 {n : ℕ} {U : Matrix (Fin n) (Fin n) ℂ} (hU : U.conjTranspose * U = 1)
    {j0 j1 j2 : Fin n} (h01 : j0 ≠ j1) (h02 : j0 ≠ j2) (h12 : j1 ≠ j2)
    (f : Fin n → Fin n → Fin n → ℂ) :
    ∑ σ : Equiv.Perm (Fin n), sCoeff U σ * f (σ j0) (σ j1) (σ j2) =
      ∑ p, ∑ q, ∑ r, f p q r * (U.det * (U p j0 * U q j1 * U r j2 *
        star (det3 (fun k => U k j0) (fun k => U k j1) (fun k => U k j2) p q r))) := by
  simp_rw [← restricted_sum_three hU h01 h02 h12, 𝒥             , mul_ite, mul_zero]
  simp_rw [𝓇               (s := (𝔗           : Finset (Fin n)))
    (t := (𝔗           : Finset (Equiv.Perm (Fin n))))]
  refine 𝒞                rfl fun σ _ => ?_
  simp [ite_and, mul_comm]

private lemma Xa_eq {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ} (hA : ∀ i j, A i j = A j i)
    (a b : Fin n → ℂ) : (XaVal A a b : ℂ) =
      ∑ p, ∑ q, ((A p q ^ 2 : ℝ) : ℂ) * (a p * b q * star (a p * b q - a q * b p)) := by
  have h : ∑ p, ∑ q, ((A p q ^ 2 : ℝ) : ℂ) * (a q * b p * star (a p * b q - a q * b p)) =
      -∑ p, ∑ q, ((A p q ^ 2 : ℝ) : ℂ) * (a p * b q * star (a p * b q - a q * b p)) := by
    rw [𝓇              , ← 𝓨                     ]
    refine 𝒞                rfl fun p _ => ?_
    rw [← 𝓨                     ]
    refine 𝒞                rfl fun q _ => ?_
    rw [hA]; simp only [star_sub]; ring
  have e : ∑ p, ∑ q, ((A p q ^ 2 : ℝ) : ℂ) * ((a p * b q - a q * b p) * star (a p * b q - a q * b p)) =
      ∑ p, ∑ q, ((A p q ^ 2 : ℝ) : ℂ) * (a p * b q * star (a p * b q - a q * b p)) -
      ∑ p, ∑ q, ((A p q ^ 2 : ℝ) : ℂ) * (a q * b p * star (a p * b q - a q * b p)) := by
    simp_rw [← 𝒿                     , ← mul_sub, ← sub_mul]
  simp only [XaVal, mul_star_self_eq, 𝒰                 , 𝓍                 ] at e ⊢
  push_cast at e h ⊢
  linear_combination (1 / 2 : ℂ) * e - (1 / 2 : ℂ) * h

private lemma F_eq {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ} {U : Matrix (Fin n) (Fin n) ℂ}
    (hU : U.conjTranspose * U = 1) (hA : ∀ i j, A i j = A j i)
    {j0 j1 j2 : Fin n} (h01 : j0 ≠ j1) (h02 : j0 ≠ j2) (h12 : j1 ≠ j2) :
    ∑ σ : Equiv.Perm (Fin n), sCoeff U σ * ((A (σ j0) (σ j1) ^ 2 : ℝ) : ℂ) =
      U.det * (XaVal A (fun k => U k j0) (fun k => U k j1) : ℂ) := by
  have ho : ∀ i j, ∑ k, U k j * star (U k i) = if i = j then 1 else 0 := by
    intro i j; rw [← 𝓩               , ← hU]; simp [𝓅               , mul_comm]
  rw [perm_sum3 hU h01 h02 h12 (fun p q _ => ((A p q ^ 2 : ℝ) : ℂ)), Xa_eq hA, 𝒥             ]
  refine 𝒞                rfl fun p _ => ?_
  rw [𝒥             ]
  refine 𝒞                rfl fun q _ => ?_
  have h : ∀ r, U r j2 * star (det3 (fun k => U k j0) (fun k => U k j1) (fun k => U k j2) p q r) =
      star (U p j0 * U q j1 - U q j0 * U p j1) * (U r j2 * star (U r j2)) +
      (star (U q j0) * star (U p j2) - star (U p j0) * star (U q j2)) * (U r j2 * star (U r j1)) +
      (star (U p j1) * star (U q j2) - star (U q j1) * star (U p j2)) * (U r j2 * star (U r j0)) :=
    fun r => by simp only [det3, star_sub, star_add, star_mul']; ring
  simp_rw [mul_left_comm _ (𝔭          U), mul_assoc (U p j0 * U q j1), ← 𝒥             , h, 𝒦                     ,
    ← 𝒥             , ho]
  simp [h02, h12]

private lemma main_proof (n : ℕ) (hn : 3 ≤ n)
    (A : Matrix (Fin n) (Fin n) ℝ)
    (hA : ∀ i j, A i j = A j i)
    (U : Matrix (Fin n) (Fin n) ℂ)
    (hU : U.conjTranspose * U = 1) :
    0 ≤ (∑ σ : Equiv.Perm (Fin n), ∑ ρ : Equiv.Perm (Fin n),
      star (productCoeff U σ) * (formEntry hn A σ ρ : ℂ) * productCoeff U ρ).re := by
  let i0 : Fin n := ⟨0, by omega⟩
  let i1 : Fin n := ⟨1, by omega⟩
  let i2 : Fin n := ⟨2, by omega⟩
  have h01 : i0 ≠ i1 := by simp [i0, i1, Fin.ext_iff]
  have h02 : i0 ≠ i2 := by simp [i0, i2, Fin.ext_iff]
  have h12 : i1 ≠ i2 := by simp [i1, i2, Fin.ext_iff]
  let u : Fin n → ℂ := fun p => U p i0
  let v : Fin n → ℂ := fun p => U p i1
  let w : Fin n → ℂ := fun p => U p i2
  have hu_norm : ∑ p : Fin n, 𝒜              (u p) = 1 := by
    have h := congr_fun (congr_fun hU i0) i0
    simp only [𝓅               , 𝒩                         , 𝓴                  ] at h
    have hre := congr_arg 𝓸          h
    simp only [𝓈             , 𝔍             , ← normSq_eq_re_star_mul] at hre
    exact hre
  have hw_norm : ∑ p : Fin n, 𝒜              (w p) = 1 := by
    have h := congr_fun (congr_fun hU i2) i2
    simp only [𝓅               , 𝒩                         , 𝓴                  ] at h
    have hre := congr_arg 𝓸          h
    simp only [𝓈             , 𝔍             , ← normSq_eq_re_star_mul] at hre
    exact hre
  let Fa : ℂ := ∑ σ : Equiv.Perm (Fin n), sCoeff U σ * ((A (σ i0) (σ i1) ^ 2 : ℝ) : ℂ)
  let Fb : ℂ := ∑ σ : Equiv.Perm (Fin n), sCoeff U σ * ((A (σ i1) (σ i2) ^ 2 : ℝ) : ℂ)
  let G : ℂ := ∑ σ : Equiv.Perm (Fin n),
    sCoeff U σ * ((A (σ i0) (σ i1) * A (σ i1) (σ i2) : ℝ) : ℂ)
  -- Express double sum in terms of Fa, Fb, G
  have hdouble_re :
      (∑ σ : Equiv.Perm (Fin n), ∑ ρ : Equiv.Perm (Fin n),
        star (productCoeff U σ) * (formEntry hn A σ ρ : ℂ) * productCoeff U ρ).re =
      2 * (star Fa * Fb).re - 2 * 𝒜              G := by
    have hsum_eq :
        (∑ σ : Equiv.Perm (Fin n), ∑ ρ : Equiv.Perm (Fin n),
          star (productCoeff U σ) * (formEntry hn A σ ρ : ℂ) * productCoeff U ρ) =
        star Fa * Fb + star Fb * Fa - 2 * (star G * G) := by
      have hterm : ∀ σ ρ : Equiv.Perm (Fin n),
          star (productCoeff U σ) * (formEntry hn A σ ρ : ℂ) * productCoeff U ρ =
          (star (sCoeff U σ) * ((A (σ i0) (σ i1) ^ 2 : ℝ) : ℂ)) *
            (sCoeff U ρ * ((A (ρ i1) (ρ i2) ^ 2 : ℝ) : ℂ)) +
          (star (sCoeff U σ) * ((A (σ i1) (σ i2) ^ 2 : ℝ) : ℂ)) *
            (sCoeff U ρ * ((A (ρ i0) (ρ i1) ^ 2 : ℝ) : ℂ)) -
          2 * ((star (sCoeff U σ) * ((A (σ i0) (σ i1) * A (σ i1) (σ i2) : ℝ) : ℂ)) *
            (sCoeff U ρ * ((A (ρ i0) (ρ i1) * A (ρ i1) (ρ i2) : ℝ) : ℂ))) := by
        intro σ ρ
        simp only [formEntry, sCoeff, i0, i1, i2, map_mul, Units.val_mul, Int.cast_mul,
          𝒰                 , 𝔛                 , 𝔀                 , 𝔞                     ,
          star_mul', 𝒪               , map_intCast]
        ring
      simp_rw [hterm, 𝒿                     , 𝒦                     , ← 𝒥             ]
      have hstar_sum : ∀ f : Equiv.Perm (Fin n) → ℝ,
          star (∑ σ : Equiv.Perm (Fin n), sCoeff U σ * (f σ : ℂ)) =
          ∑ σ : Equiv.Perm (Fin n), star (sCoeff U σ) * (f σ : ℂ) := by
        intro f
        simp only [star_sum, star_mul', 𝒪               , 𝒴                  , mul_comm]
      simp only [Fa, Fb, G]
      rw [hstar_sum (fun σ => A (σ i0) (σ i1) ^ 2),
        hstar_sum (fun σ => A (σ i1) (σ i2) ^ 2),
        hstar_sum (fun σ => A (σ i0) (σ i1) * A (σ i1) (σ i2))]
      simp_rw [𝓀             ]
    rw [hsum_eq, 𝓃             , 𝓒             , star_mul_self_eq]
    have hconj : (star Fb * Fa).re = (star Fa * Fb).re := by
      have : star (star Fa * Fb) = star Fb * Fa := by simp [star_mul', mul_comm]
      rw [← this, 𝒪               , 𝓚              ]
    rw [hconj, show (2 * (𝒜              G : ℂ)).re = 2 * 𝒜              G by
      rw [show (2 : ℂ) = ((2 : ℝ) : ℂ) from by norm_num, ← 𝒰                 , 𝒳                ]]
    ring
  have hFa_eq : Fa = U.det * (XaVal A u v : ℂ) := F_eq hU hA h01 h02 h12
  have hFb_eq : Fb = U.det * (XaVal A v w : ℂ) := F_eq hU hA h12 h01.symm h02.symm
  have hG_eq : G = U.det * ZVal A u v w := by
    rw [show G = _ from perm_sum3 hU h01 h02 h12 fun p q r => ((A p q * A q r : ℝ) : ℂ)]
    simp only [ZVal, 𝒥             ]
    refine 𝒞                rfl fun p _ => 𝒞                rfl fun q _ =>
      𝒞                rfl fun r _ => by ring
  have hdet_ns : 𝒜              U.det = 1 := normSq_det_of_unitary hU
  have hFaFb : (star Fa * Fb).re = XaVal A u v * XaVal A v w := by
    have h1 : star Fa * Fb = ((XaVal A u v * XaVal A v w : ℝ) : ℂ) := by
      rw [hFa_eq, hFb_eq, star_mul']
      have hre : star (XaVal A u v : ℂ) = (XaVal A u v : ℂ) := by simp
      rw [hre]
      calc star U.det * (XaVal A u v : ℂ) * (U.det * (XaVal A v w : ℂ))
          = (star U.det * U.det) * ((XaVal A u v : ℂ) * (XaVal A v w : ℂ)) := by ring
        _ = ((XaVal A u v * XaVal A v w : ℝ) : ℂ) := by
            rw [star_mul_self_eq, hdet_ns]; simp
    rw [h1, 𝒳                ]
  have hG_ns : 𝒜              G = 𝒜              (ZVal A u v w) := by
    rw [hG_eq, map_mul, hdet_ns, one_mul]
  rw [hdouble_re, hFaFb, hG_ns]
  linarith [normSq_Z_le_Xa_Xb hA u v w hu_norm hw_norm]

end MO485529

theorem OMA.solution : type_of% @OMA.S_mo_485529.main :=
  MO485529.main_proof
