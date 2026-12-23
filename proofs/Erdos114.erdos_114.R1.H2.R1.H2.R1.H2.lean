import OMAReductions.R_Erdos114_erdos_114_R1_H2_R1_H2_R1
import Mathlib
open Complex renaming exp → 𝒴,sinh → 𝓂,normSq_apply → 𝓅,measurableEquivRealProd → 𝓏,div_ofNat_re → 𝓒,div_ofNat_im → 𝓓,sq_norm → 𝓖,cosh → 𝓙,mul_im → 𝓚,add_re → 𝓛,add_im → 𝓜,norm_real → 𝓢,mul_re → 𝓩,basisOneI → 𝓮,exp_add → 𝓲,one_re → 𝓷,one_im → 𝓸,sinh_ofReal_re → 𝓿,sinh_ofReal_im → 𝔀,cosh_ofReal_re → 𝔁,cosh_ofReal_im → 𝔂,sin_ofReal_re → 𝔅,sin_ofReal_im → 𝔇,cos_ofReal_re → 𝔈,cos_ofReal_im → 𝔉,continuous_im → 𝔊,coe_basisOneI → 𝔍,sinh_mul_I → 𝔒,cosh_mul_I → 𝔓,ofReal_re → 𝔖,ofReal_im → 𝔗,exp_zero → 𝔘,sub_re → 𝔛,sub_im → 𝔜,I_re → 𝔥,I_im → 𝔦,volume_preserving_equiv_real_prod → 𝔸,sinh_add → 𝔹,re_add_im → 𝔾,norm_natCast → 𝕁,norm_exp → 𝕂,neg_re → 𝕃,im → 𝕄,hasDerivAt_cosh → 𝕆,exp_eq_exp_iff_exists_int → 𝕊,cosh_add → 𝕌,continuous_re → 𝕍,coe_basisOneI_repr → 𝕎
open ENNReal renaming ofReal → 𝒜,ofReal_mul → 𝒪,ofReal_sum_of_nonneg → 𝒱,ofReal_le_ofReal → 𝒲,ofReal_inv_of_pos → 𝓺,toReal_ofReal → 𝔄,toReal_mono → 𝔏,ofReal_add → 𝔑,toReal_mul → 𝔵,mul_ne_top → 𝔶,continuous_ofReal → 𝔷
open Filter renaming Tendsto → 𝓆,atTop → 𝓋,tendsto_neg_atTop_atBot → 𝕛,tendsto_atTop_add_const_right → 𝕜,eventually_atTop → 𝕝
open Filter.Eventually renaming of_forall → 𝒸
open Finset renaming range → 𝒩,sum_congr → 𝒯,mul_sum → 𝒻,mem_range → 𝒿,sum_le_sum → 𝓃,sum_const → 𝓇,sum_nonneg → 𝓌,sum_sub_distrib → 𝓍,sum_add_distrib → 𝓎,measurable_sum → 𝓐,mem_erase → 𝓑,univ → 𝓔,sum_insert → 𝓣,card_univ → 𝓦,mem_product → 𝓬,mem_filter → 𝓯,mem_univ → 𝓵,sum_mul → 𝓹,card_erase_of_mem → 𝓼,sum_range_succ' → 𝔃,sum_div → 𝔡,sum_range → 𝕓,sum_product' → 𝕔,sum_mul_sum → 𝕕,sum_filter_add_sum_filter_not → 𝕖,sum_fiberwise_of_maps_to → 𝕗,sum_eq_zero → 𝕘,sum_bij → 𝕙,mem_insert → 𝕚
open Fintype renaming card_fin → 𝓥
open MeasureTheory renaming lintegral_const_mul → 𝒰,setLIntegral_congr_fun → 𝒳,ofReal_integral_eq_lintegral_ofReal → 𝒵,lintegral_finsetSum → 𝒷,setLIntegral_mono' → 𝓀,integral_Ioc_eq_integral_Ioo → 𝓁,lintegral_image_eq_lintegral_abs_det_fderiv_mul → 𝓉,lintegral_mono_set → 𝓪,lintegral_mono → 𝓫,setLIntegral_prod → 𝔰,setLIntegral_le_lintegral → 𝔱,lintegral_image_eq_lintegral_abs_deriv_mul → 𝔲,lintegral_add_left → 𝔳
open Nat renaming succ_ne_zero → 𝓶,lt_succ_iff → 𝓻,add_sub_of_le → 𝔟,cast_zero → 𝔬,cast_sum → 𝔯,cast_le → 𝔴
open Rat renaming cast_mul → 𝓱,cast_ofNat → 𝓾,cast_div → 𝔐,cast_natCast → 𝔤,cast_sum → 𝔭,cast_add → 𝔮
open Real renaming cos → 𝒞,sqrt → 𝒢,cosh → 𝒥,sin → 𝒦,exp → 𝒬,sin_sq_add_cos_sq → 𝒶,sinh → 𝒹,log → 𝒾,abs_cos_le_one → 𝓈,cosh_sq_sub_sinh_sq → 𝓊,tan → 𝓗,pi_pos → 𝓘,norm_of_nonneg → 𝓠,sin_two_pi → 𝓨,sin_zero → 𝓭,sinh_pos_iff → 𝓰,sqrt_nonneg → 𝓳,one_le_cosh → 𝓴,sqrt_sq → 𝔎,arsinh → 𝔔,mul_self_sqrt → 𝔙,sqrt_le_left → 𝔚,sinh_arsinh → 𝔞,cos_two_pi → 𝔣,sqrt_pos → 𝔩,exp_zero → 𝔪,sq_sqrt → 𝔫,tendsto_exp_atBot → 𝕞,tan_pos_of_pos_of_lt_pi_div_two → 𝕟,tan_eq_sin_div_cos → 𝕠,strictMonoOn_tan → 𝕡,sqrt_mul → 𝕢,sinh_zero → 𝕣,sinh_strictMono → 𝕤,sin_sub → 𝕥,sin_sq_le_one → 𝕦,sin_pi → 𝕧,pi_gt_d6 → 𝕨,log_div → 𝕩,hasDerivAt_tan → 𝕪,hasDerivAt_sin → 𝕫,hasDerivAt_cos → 𝕬,hasDerivAt_arsinh → 𝕭,hasDerivAt_arctan → 𝕮,exp_lt_one_iff → 𝕯,exp_add → 𝕰,cosh_pos → 𝕱,cosh_arsinh → 𝕲,cosh_add_sinh → 𝕳,cos_sub → 𝕴,cos_pos_of_mem_Ioo → 𝕵,cos_pi_div_two → 𝕶,arctan → 𝕷
open Set renaming Ioo_subset_Icc_self → 𝓧,univ → 𝓽,InjOn → 𝔢,uIcc → 𝔧,uIcc_of_le → 𝔨


/-!
# Proof of `Erdos114.erdos_114.R1.H2.R1.H2.R1.H2`

Pairwise distance and `ℓ¹` sum lower bounds for the planar root-triangle energy of centered
complex tuples (Teng Zhang, Section 4):
for `m ≥ 3` and `ξ : Fin m → ℂ` with `∑ j, ξ j = 0` and finite energy
`E = π⁻¹ * ∫⁻ z : ℂ, ENNReal.ofReal ((∑ j, ‖1 / (z - ξ j)‖) - ‖∑ j, 1 / (z - ξ j)‖)`:
1. For all `i j : Fin m`, `(2 * t / (1 + t + √t)) * ‖ξ i - ξ j‖ ≤ E.toReal` where `t = (m - 2) / 2`.
2. `(913 / 1000) * ∑ j, ‖ξ j‖ ≤ 2 * E.toReal`.

Proof outline:
1. By convexity of `‖·‖`, both inequalities reduce to the 2-point planar energy `E2 t a b`,
   which satisfies exact affine similarity invariance `E2 t a b = ‖b - a‖ * E2 t 0 1`.
2. Pulling `E2 t 0 1` back along the elliptic map `Φ(u + iv) = (1 + cosh (u + iv)) / 2` on
   `(0, ∞) × (0, 2π)` cancels the singularity `|z (z - 1)|` identically via `|det DΦ| = |sinh w / 2|²`.
3. For Part 1 (`t > 0`), the elementary identity `(|z - 1| + t|z|)² - |(z - 1) + tz|² = t sin² v`
   reduces to the exact Poisson integral `∫_0^{2π} sin² v / (A + B cos v) dv = 2π / (A + √(A² - B²))`
   and the elementary exponential integral `∫_0^∞ 2t / ((1 + t) e^u + 2√t) du = √t log (1 + 2√t / (1 + t))`,
   followed by `log (1 + x) ≥ 2x / (2 + x)`.
4. For Part 2 (`t = 1`), the Catalan square identity yields the finite lower bound
   `1 - √(1 - x) ≥ ∑_{k=0}^{37} c_k x^{k+1}` on `[0, 1]`, whose termwise Wallis integral over
   `(0, ∞) × (0, 2π)` equals `π * ∑_{k=0}^{37} c_k w_k v_k ≥ 913 / 1000`.
-/

namespace Erdos114H2Proof

open MeasureTheory Filter Set Complex
open scoped Topology ENNReal

section AffineInvariance

private lemma det_complex_smul (c : ℂ) :
    ((c • ContinuousLinearMap.id ℂ ℂ).restrictScalars ℝ : ℂ →L[ℝ] ℂ).det = ‖c‖ ^ 2 := by
  change LinearMap.det (((c • ContinuousLinearMap.id ℂ ℂ).restrictScalars ℝ : ℂ →L[ℝ] ℂ) :
    ℂ →ₗ[ℝ] ℂ) = ‖c‖ ^ 2
  rw [← LinearMap.det_toMatrix 𝓮                , Matrix.det_fin_two]
  have h0 : (((c • ContinuousLinearMap.id ℂ ℂ).restrictScalars ℝ : ℂ →L[ℝ] ℂ) : ℂ →ₗ[ℝ] ℂ)
      (𝓮                 0) = c := by
    simp [𝔍                    ]
  have h1 : (((c • ContinuousLinearMap.id ℂ ℂ).restrictScalars ℝ : ℂ →L[ℝ] ℂ) : ℂ →ₗ[ℝ] ℂ)
      (𝓮                 1) = c * Complex.I := by
    simp [𝔍                    ]
  simp only [LinearMap.toMatrix_apply, h0, h1, 𝕎                         ,
    Matrix.cons_val_zero, Matrix.cons_val_one,
    𝓩             , 𝓚             , 𝔥           , 𝔦           ]
  rw [𝓖              , 𝓅                   ]
  ring

private noncomputable def f2 (t : ℝ) (a b z : ℂ) : ℝ :=
  ‖1 / (z - a)‖ + t * ‖1 / (z - b)‖ - ‖1 / (z - a) + (t : ℂ) * (1 / (z - b))‖

private lemma f2_nonneg {t : ℝ} (ht : 0 ≤ t) (a b z : ℂ) : 0 ≤ f2 t a b z := by
  unfold f2
  have htri := norm_add_le (1 / (z - a)) ((t : ℂ) * (1 / (z - b)))
  rw [norm_mul, 𝓢                , 𝓠                   ht] at htri
  linarith

private lemma measurable_f2 (t : ℝ) (a b : ℂ) : Measurable (fun z : ℂ => f2 t a b z) := by
  unfold f2
  fun_prop

private noncomputable def E2 (t : ℝ) (a b : ℂ) : ℝ≥0∞ :=
  (𝒜              Real.pi)⁻¹ * ∫⁻ z : ℂ, 𝒜              (f2 t a b z)

private lemma E2_self {t : ℝ} (ht : 0 ≤ t) (a : ℂ) : E2 t a a = 0 := by
  unfold E2
  have hf : ∀ z : ℂ, f2 t a a z = 0 := by
    intro z
    unfold f2
    have h1 : (1 : ℂ) / (z - a) + (t : ℂ) * (1 / (z - a)) = ((1 + t : ℝ) : ℂ) * (1 / (z - a)) := by
      push_cast; ring
    rw [h1, norm_mul, 𝓢                , 𝓠                   (by linarith)]
    ring
  simp [hf]

private lemma hasFDerivAt_of_hasDerivAt_complex {f : ℂ → ℂ} {c z : ℂ}
    (hf : HasDerivAt f c z) :
    HasFDerivAt f ((c • ContinuousLinearMap.id ℂ ℂ).restrictScalars ℝ) z := by
  have h1 : HasFDerivAt f (ContinuousLinearMap.smulRight (1 : ℂ →L[ℂ] ℂ) c) z := hf.hasFDerivAt
  have heq : (ContinuousLinearMap.smulRight (1 : ℂ →L[ℂ] ℂ) c) =
      c • ContinuousLinearMap.id ℂ ℂ := by
    ext
    simp [mul_comm]
  rw [heq] at h1
  exact h1.restrictScalars ℝ

private lemma E2_scale {t : ℝ} (ht : 0 ≤ t) (a b : ℂ) :
    E2 t a b = 𝒜              ‖b - a‖ * E2 t 0 1 := by
  by_cases hab : b = a
  · subst hab
    simp [E2_self ht]
  · set c : ℂ := b - a
    have hc : c ≠ 0 := sub_ne_zero.mpr hab
    have hc_norm : 0 < ‖c‖ := norm_pos_iff.mpr hc
    let T : ℂ → ℂ := fun w => a + c * w
    have hT_img : T '' 𝓽        = 𝓽        := by
      ext z
      simp only [Set.mem_image, Set.mem_univ, true_and, iff_true]
      refine ⟨c⁻¹ * (z - a), ?_⟩
      dsimp [T]
      rw [← mul_assoc, mul_inv_cancel₀ hc, one_mul, add_sub_cancel]
    have hT_inj : 𝔢         T 𝓽        := by
      intro x _ y _ hxy
      dsimp [T] at hxy
      exact mul_left_cancel₀ hc (add_left_cancel hxy)
    have hT_deriv : ∀ w ∈ (𝓽        : Set ℂ),
        HasFDerivWithinAt T ((c • ContinuousLinearMap.id ℂ ℂ).restrictScalars ℝ) 𝓽        w := by
      intro w _
      have hd : HasDerivAt T c w := by
        simpa [T, mul_one] using ((hasDerivAt_id w).const_mul c).const_add a
      exact (hasFDerivAt_of_hasDerivAt_complex hd).hasFDerivWithinAt
    have hcov := 𝓉                                                            
      (μ := (volume : Measure ℂ)) MeasurableSet.univ hT_deriv hT_inj
      (fun z => 𝒜              (f2 t a b z))
    rw [hT_img, Measure.restrict_univ] at hcov
    have hpt : ∀ w : ℂ,
        𝒜              |((c • ContinuousLinearMap.id ℂ ℂ).restrictScalars ℝ : ℂ →L[ℝ] ℂ).det| *
          𝒜              (f2 t a b (T w)) =
        𝒜              ‖c‖ * 𝒜              (f2 t 0 1 w) := by
      intro w
      rw [det_complex_smul, abs_of_nonneg (sq_nonneg ‖c‖),
        ← 𝒪                  (sq_nonneg ‖c‖), ← 𝒪                  hc_norm.le]
      congr 1
      have h1 : T w - a = c * w := by dsimp [T]; ring
      have h2 : T w - b = c * (w - 1) := by dsimp [T, c]; ring
      have hdiv1 : (1 : ℂ) / (T w - a) = c⁻¹ * (1 / (w - 0)) := by
        rw [h1, sub_zero, one_div, mul_inv, one_div, mul_comm]
      have hdiv2 : (1 : ℂ) / (T w - b) = c⁻¹ * (1 / (w - 1)) := by
        rw [h2, one_div, mul_inv, one_div, mul_comm]
      unfold f2
      rw [hdiv1, hdiv2]
      have hcomb : c⁻¹ * (1 / (w - 0)) + (t : ℂ) * (c⁻¹ * (1 / (w - 1))) =
          c⁻¹ * (1 / (w - 0) + (t : ℂ) * (1 / (w - 1))) := by ring
      rw [hcomb, norm_mul, norm_mul, norm_mul, norm_inv]
      have hnorm0 : ‖c‖ ≠ 0 := hc_norm.ne'
      field_simp
    unfold E2
    rw [hcov]
    simp_rw [hpt]
    rw [𝒰                                 _ ((measurable_f2 t 0 1).ennreal_ofReal)]
    ring

end AffineInvariance

section EllipticPullback

private noncomputable def Phi (w : ℂ) : ℂ := (1 + 𝓙            w) / 2

private def strip : Set ℂ := {w : ℂ | 0 < w.re ∧ 0 < w.im ∧ w.im < 2 * Real.pi}

private lemma measurableSet_strip : MeasurableSet strip := by
  have h1 : MeasurableSet {w : ℂ | (0 : ℝ) < w.re} :=
    isOpen_lt continuous_const 𝕍                     |>.measurableSet
  have h2 : MeasurableSet {w : ℂ | (0 : ℝ) < w.im} :=
    isOpen_lt continuous_const 𝔊                     |>.measurableSet
  have h3 : MeasurableSet {w : ℂ | w.im < 2 * Real.pi} :=
    isOpen_lt 𝔊                     continuous_const |>.measurableSet
  exact h1.inter (h2.inter h3)

private lemma injOn_Phi_strip : 𝔢         Phi strip := by
  intro w₁ hw₁ w₂ hw₂ heq
  have hcosh : 𝓙            w₁ = 𝓙            w₂ := by
    unfold Phi at heq
    have h2 : (2 : ℂ) ≠ 0 := by norm_num
    have := congrArg (fun z : ℂ => 2 * z - 1) heq
    simpa [mul_div_cancel₀ _ h2] using this
  have hexp_eq : 𝒴           w₁ + 𝒴           (-w₁) = 𝒴           w₂ + 𝒴           (-w₂) := by
    unfold 𝓙            at hcosh
    have h2 : (2 : ℂ) ≠ 0 := by norm_num
    have := congrArg (fun z : ℂ => 2 * z) hcosh
    simpa [mul_div_cancel₀ _ h2] using this
  have hfac : (𝒴           w₁ - 𝒴           w₂) *
      (1 - 𝒴           (-(w₁ + w₂))) = 0 := by
    have ha : 𝒴           (-(w₁ + w₂)) = 𝒴           (-w₁) * 𝒴           (-w₂) := by
      rw [neg_add, 𝓲              ]
    rw [ha]
    have h1 : 𝒴           w₁ * 𝒴           (-w₁) = 1 := by
      rw [← 𝓲              , add_neg_cancel, 𝔘               ]
    have h2 : 𝒴           w₂ * 𝒴           (-w₂) = 1 := by
      rw [← 𝓲              , add_neg_cancel, 𝔘               ]
    linear_combination hexp_eq - 𝒴           (-w₂) * h1 + 𝒴           (-w₁) * h2
  have hne : 1 - 𝒴           (-(w₁ + w₂)) ≠ 0 := by
    intro h0
    have he1 : 𝒴           (-(w₁ + w₂)) = 1 := (sub_eq_zero.mp h0).symm
    have hnorm := congrArg norm he1
    rw [𝕂               , norm_one] at hnorm
    have hneg : (-(w₁ + w₂)).re < 0 := by
      simp only [𝕃             , 𝓛             ]
      linarith [hw₁.1, hw₂.1]
    have hlt : 𝒬        (-(w₁ + w₂)).re < 1 := 𝕯.mpr                   hneg
    linarith
  have he : 𝒴           w₁ = 𝒴           w₂ :=
    sub_eq_zero.mp ((mul_eq_zero.mp hfac).resolve_right hne)
  obtain ⟨n, hn⟩ := 𝕊.mp                                 he
  have him : w₁.im = w₂.im + (n : ℝ) * (2 * Real.pi) := by
    have := congrArg 𝕄          hn
    simpa [𝓜             , 𝓚             , 𝔦           , 𝔥           ] using this
  have hpi : 0 < 2 * Real.pi := by positivity
  have hn_lt : (n : ℝ) < 1 := by nlinarith [hw₁.2.1, hw₁.2.2, hw₂.2.1, hw₂.2.2]
  have hn_gt : (-1 : ℝ) < (n : ℝ) := by nlinarith [hw₁.2.1, hw₁.2.2, hw₂.2.1, hw₂.2.2]
  have hn0 : n = 0 := by
    have h1 : n < 1 := by exact_mod_cast hn_lt
    have h2 : -1 < n := by exact_mod_cast hn_gt
    omega
  simpa [hn0] using hn

private lemma cosh_re_im (u v : ℝ) :
    (𝓙            ((u : ℂ) + (v : ℂ) * Complex.I)).re = 𝒥         u * 𝒞        v ∧
    (𝓙            ((u : ℂ) + (v : ℂ) * Complex.I)).im = 𝒹         u * 𝒦        v := by
  rw [𝕌               , 𝔓                 , 𝔒                 ]
  constructor <;>
    simp [𝓛             , 𝓜             , 𝓩             , 𝓚             ,
      𝔁                     , 𝔂                     , 𝓿                     ,
      𝔀                     , 𝔈                    , 𝔉                    ,
      𝔅                    , 𝔇                    ]

private lemma sinh_re_im (u v : ℝ) :
    (𝓂            ((u : ℂ) + (v : ℂ) * Complex.I)).re = 𝒹         u * 𝒞        v ∧
    (𝓂            ((u : ℂ) + (v : ℂ) * Complex.I)).im = 𝒥         u * 𝒦        v := by
  rw [𝔹               , 𝔓                 , 𝔒                 ]
  constructor <;>
    simp [𝓛             , 𝓜             , 𝓩             , 𝓚             ,
      𝔁                     , 𝔂                     , 𝓿                     ,
      𝔀                     , 𝔈                    , 𝔉                    ,
      𝔅                    , 𝔇                    ]

private lemma elliptic_identities {u v : ℝ} (hu : 0 < u) :
    let w : ℂ := (u : ℂ) + (v : ℂ) * Complex.I
    ‖Phi w‖ = (𝒥         u + 𝒞        v) / 2 ∧
    ‖Phi w - 1‖ = (𝒥         u - 𝒞        v) / 2 ∧
    ‖𝓂            w / 2‖ ^ 2 = ‖Phi w‖ * ‖Phi w - 1‖ ∧
    Phi w ≠ 0 ∧ Phi w - 1 ≠ 0 := by
  intro w
  obtain ⟨hcre, hcim⟩ := cosh_re_im u v
  obtain ⟨hsre, hsim⟩ := sinh_re_im u v
  have hcs : 𝒥         u ^ 2 - 𝒹         u ^ 2 = 1 := 𝓊                        u
  have hsc : 𝒦        v ^ 2 + 𝒞        v ^ 2 = 1 := 𝒶                      v
  have hcosh_gt : 1 < 𝒥         u := by
    have h1 := 𝓴                u
    have hsh : 0 < 𝒹         u := 𝓰.mpr                 hu
    nlinarith [hcs, hsh]
  have hcos_bounds : -1 ≤ 𝒞        v ∧ 𝒞        v ≤ 1 := abs_le.mp (𝓈                   v)
  have hpos1 : 0 < (𝒥         u + 𝒞        v) / 2 := by linarith
  have hpos2 : 0 < (𝒥         u - 𝒞        v) / 2 := by linarith
  have hPre : (Phi w).re = (1 + 𝒥         u * 𝒞        v) / 2 := by
    dsimp only [w, Phi]
    simp only [𝓒                   , 𝓛             , 𝓷             , hcre]
  have hPim : (Phi w).im = (𝒹         u * 𝒦        v) / 2 := by
    dsimp only [w, Phi]
    simp only [𝓓                   , 𝓜             , 𝓸             , zero_add, hcim]
  have hn1_sq : ‖Phi w‖ ^ 2 = ((𝒥         u + 𝒞        v) / 2) ^ 2 := by
    rw [𝓖              , 𝓅                   , hPre, hPim]
    linear_combination (-𝒦        v ^ 2 / 4) * hcs + ((𝒥         u ^ 2 - 1) / 4) * hsc
  have hn2_sq : ‖Phi w - 1‖ ^ 2 = ((𝒥         u - 𝒞        v) / 2) ^ 2 := by
    rw [𝓖              , 𝓅                   ]
    simp only [𝔛             , 𝔜             , 𝓷             , 𝓸             , hPre, hPim]
    linear_combination (-𝒦        v ^ 2 / 4) * hcs + ((𝒥         u ^ 2 - 1) / 4) * hsc
  have hn1 : ‖Phi w‖ = (𝒥         u + 𝒞        v) / 2 := by
    nlinarith [norm_nonneg (Phi w), hpos1, hn1_sq]
  have hn2 : ‖Phi w - 1‖ = (𝒥         u - 𝒞        v) / 2 := by
    nlinarith [norm_nonneg (Phi w - 1), hpos2, hn2_sq]
  have hdet : ‖𝓂            w / 2‖ ^ 2 = ‖Phi w‖ * ‖Phi w - 1‖ := by
    rw [hn1, hn2, 𝓖              , 𝓅                   ]
    dsimp only [w]
    simp only [𝓒                   , 𝓓                   , hsre, hsim]
    linear_combination (-𝒞        v ^ 2 / 4) * hcs + (𝒥         u ^ 2 / 4) * hsc
  have hne1 : Phi w ≠ 0 := norm_pos_iff.mp (by rw [hn1]; exact hpos1)
  have hne2 : Phi w - 1 ≠ 0 := norm_pos_iff.mp (by rw [hn2]; exact hpos2)
  exact ⟨hn1, hn2, hdet, hne1, hne2⟩

private lemma elliptic_sq_diff (t u v : ℝ) :
    let w : ℂ := (u : ℂ) + (v : ℂ) * Complex.I
    (((1 + t) * 𝒥         u + (t - 1) * 𝒞        v) / 2) ^ 2 -
      ‖(Phi w - 1) + (t : ℂ) * Phi w‖ ^ 2 = t * 𝒦        v ^ 2 := by
  intro w
  obtain ⟨hcre, hcim⟩ := cosh_re_im u v
  have hcs : 𝒥         u ^ 2 - 𝒹         u ^ 2 = 1 := 𝓊                        u
  have hsc : 𝒦        v ^ 2 + 𝒞        v ^ 2 = 1 := 𝒶                      v
  have hre : ((Phi w - 1) + (t : ℂ) * Phi w).re =
      ((1 + t) * 𝒥         u * 𝒞        v + (t - 1)) / 2 := by
    dsimp only [w, Phi]
    simp only [𝓛             , 𝔛             , 𝓷             , 𝓩             ,
      𝔖                , 𝔗                , 𝓒                   , 𝓓                   , hcre]
    ring
  have him : ((Phi w - 1) + (t : ℂ) * Phi w).im = ((1 + t) * 𝒹         u * 𝒦        v) / 2 := by
    dsimp only [w, Phi]
    simp only [𝓜             , 𝔜             , 𝓸             , 𝓚             ,
      𝔖                , 𝔗                , 𝓒                   , 𝓓                   , hcim]
    ring
  rw [𝓖              , 𝓅                   , hre, him]
  have haux : ((1 + t) * 𝒥         u * 𝒞        v + (t - 1)) ^ 2 +
      ((1 + t) * 𝒹         u * 𝒦        v) ^ 2 =
      ((1 + t) * 𝒥         u + (t - 1) * 𝒞        v) ^ 2 - 4 * t * 𝒦        v ^ 2 := by
    linear_combination -((1 + t) ^ 2 * 𝒦        v ^ 2) * hcs +
      ((1 + t) ^ 2 * 𝒥         u ^ 2 - (t - 1) ^ 2) * hsc
  linarith

private noncomputable def gEll (t u v : ℝ) : ℝ :=
  ((1 + t) * 𝒥         u + (t - 1) * 𝒞        v) / 2 -
    ‖(Phi ((u : ℂ) + (v : ℂ) * Complex.I) - 1) + (t : ℂ) * Phi ((u : ℂ) + (v : ℂ) * Complex.I)‖

private lemma E2_ge_elliptic {t : ℝ} (_ht : 0 ≤ t) :
    (𝒜              Real.pi)⁻¹ *
      ∫⁻ u in Set.Ioi (0 : ℝ), ∫⁻ v in Set.Ioo (0 : ℝ) (2 * Real.pi),
        𝒜              (gEll t u v) ≤ E2 t 0 1 := by
  have hderiv : ∀ w ∈ strip,
      HasFDerivWithinAt Phi
        (((𝓂            w / 2) • ContinuousLinearMap.id ℂ ℂ).restrictScalars ℝ) strip w := by
    intro w _
    have hd : HasDerivAt Phi (𝓂            w / 2) w := by
      unfold Phi
      simpa using ((𝕆                       w).const_add (1 : ℂ)).div_const (2 : ℂ)
    exact (hasFDerivAt_of_hasDerivAt_complex hd).hasFDerivWithinAt
  have hcov := 𝓉                                                            
    (μ := (volume : Measure ℂ)) measurableSet_strip hderiv injOn_Phi_strip
    (fun z => 𝒜              (f2 t 0 1 z))
  have hle : ∫⁻ w in strip,
      𝒜              |(((𝓂            w / 2) • ContinuousLinearMap.id ℂ ℂ).restrictScalars ℝ :
        ℂ →L[ℝ] ℂ).det| * 𝒜              (f2 t 0 1 (Phi w)) ≤
      ∫⁻ z : ℂ, 𝒜              (f2 t 0 1 z) := by
    rw [← hcov]
    exact 𝔱                                       _ _
  have hval : ∀ w ∈ strip,
      𝒜              |(((𝓂            w / 2) • ContinuousLinearMap.id ℂ ℂ).restrictScalars ℝ :
        ℂ →L[ℝ] ℂ).det| * 𝒜              (f2 t 0 1 (Phi w)) =
      𝒜              (gEll t w.re w.im) := by
    intro w hw
    have hw_eq : (w.re : ℂ) + (w.im : ℂ) * Complex.I = w := 𝔾                 w
    obtain ⟨hn1, hn2, hdet, hne1, hne2⟩ := elliptic_identities (u := w.re) (v := w.im) hw.1
    rw [hw_eq] at hn1 hn2 hdet hne1 hne2
    rw [det_complex_smul, abs_of_nonneg (sq_nonneg _), ← 𝒪                  (sq_nonneg _)]
    congr 1
    rw [hdet]
    unfold f2 gEll
    rw [hw_eq, sub_zero]
    have hcomb : (1 : ℂ) / Phi w + (t : ℂ) * (1 / (Phi w - 1)) =
        ((Phi w - 1) + (t : ℂ) * Phi w) / (Phi w * (Phi w - 1)) := by
      field_simp [hne1, hne2]
    rw [hcomb]
    simp only [norm_div, norm_mul, norm_one]
    have hn1_pos : ‖Phi w‖ ≠ 0 := norm_ne_zero_iff.mpr hne1
    have hn2_pos : ‖Phi w - 1‖ ≠ 0 := norm_ne_zero_iff.mpr hne2
    have hring : ‖Phi w‖ * ‖Phi w - 1‖ *
        (1 / ‖Phi w‖ + t * (1 / ‖Phi w - 1‖) -
          ‖Phi w - 1 + (t : ℂ) * Phi w‖ / (‖Phi w‖ * ‖Phi w - 1‖)) =
        ‖Phi w - 1‖ + t * ‖Phi w‖ - ‖Phi w - 1 + (t : ℂ) * Phi w‖ := by
      field_simp [hn1_pos, hn2_pos]
    rw [hring, hn1, hn2]
    ring
  have hstrip_eq : ∫⁻ w in strip, 𝒜              (gEll t w.re w.im) =
      ∫⁻ u in Set.Ioi (0 : ℝ), ∫⁻ v in Set.Ioo (0 : ℝ) (2 * Real.pi),
        𝒜              (gEll t u v) := by
    have mp := 𝔸                                        
    have hmeq : ∀ w : ℂ, 𝓏                               w = (w.re, w.im) := fun _ => rfl
    have hpre : 𝓏                               ⁻¹'
        (Set.Ioi (0 : ℝ) ×ˢ Set.Ioo (0 : ℝ) (2 * Real.pi)) = strip := by
      ext w
      simp only [Set.mem_preimage, Set.mem_prod, Set.mem_Ioi, Set.mem_Ioo, hmeq]
      rfl
    have h1 : ∫⁻ p in Set.Ioi (0 : ℝ) ×ˢ Set.Ioo (0 : ℝ) (2 * Real.pi),
        𝒜              (gEll t p.1 p.2) =
        ∫⁻ w in strip, 𝒜              (gEll t w.re w.im) := by
      rw [← hpre]
      exact (mp.setLIntegral_comp_preimage_emb 𝓏.measurableEmbedding                              
        (fun p : ℝ × ℝ => 𝒜              (gEll t p.1 p.2))
        (Set.Ioi (0 : ℝ) ×ˢ Set.Ioo (0 : ℝ) (2 * Real.pi))).symm
    rw [← h1]
    have hmeas : Measurable (fun p : ℝ × ℝ => 𝒜              (gEll t p.1 p.2)) := by
      unfold gEll Phi
      fun_prop
    exact 𝔰                               (fun p : ℝ × ℝ => 𝒜              (gEll t p.1 p.2))
      hmeas.aemeasurable
  unfold E2
  gcongr
  calc ∫⁻ u in Set.Ioi (0 : ℝ), ∫⁻ v in Set.Ioo (0 : ℝ) (2 * Real.pi),
          𝒜              (gEll t u v)
      = ∫⁻ w in strip, 𝒜              (gEll t w.re w.im) := hstrip_eq.symm
    _ = ∫⁻ w in strip,
          𝒜              |(((𝓂            w / 2) • ContinuousLinearMap.id ℂ ℂ).restrictScalars ℝ :
            ℂ →L[ℝ] ℂ).det| * 𝒜              (f2 t 0 1 (Phi w)) :=
        𝒳                                    measurableSet_strip (fun w hw => (hval w hw).symm)
    _ ≤ ∫⁻ z : ℂ, 𝒜              (f2 t 0 1 z) := hle

end EllipticPullback

section PartOneLowerBound

private lemma poisson_integral {r : ℝ} (hr : |r| < 1) :
    ∫ v in (0 : ℝ)..Real.pi, (1 - r ^ 2) / (1 + 2 * r * 𝒞        v + r ^ 2) = Real.pi := by
  have hden1 : ∀ v : ℝ, 0 < 1 + r * 𝒞        v := by
    intro v
    have h1 : |r * 𝒞        v| ≤ |r| := by
      rw [abs_mul]
      exact mul_le_of_le_one_right (abs_nonneg r) (𝓈                   v)
    have h2 : -|r| ≤ r * 𝒞        v := (abs_le.mp h1).1
    linarith
  have hden2 : ∀ v : ℝ, 0 < 1 + 2 * r * 𝒞        v + r ^ 2 := by
    intro v
    have h1 : 1 + 2 * r * 𝒞        v + r ^ 2 = (1 + r * 𝒞        v) ^ 2 + (r * 𝒦        v) ^ 2 := by
      nlinarith [𝒶                      v]
    rw [h1]
    have hp := hden1 v
    positivity
  let F : ℝ → ℝ := fun v => v - 2 * 𝕷           (r * 𝒦        v / (1 + r * 𝒞        v))
  have hderiv : ∀ v ∈ 𝔧        (0 : ℝ) Real.pi,
      HasDerivAt F ((1 - r ^ 2) / (1 + 2 * r * 𝒞        v + r ^ 2)) v := by
    intro v _
    have hd1 : 1 + r * 𝒞        v ≠ 0 := (hden1 v).ne'
    have hd2 : 1 + 2 * r * 𝒞        v + r ^ 2 ≠ 0 := (hden2 v).ne'
    have hnum : HasDerivAt (fun x => r * 𝒦        x) (r * 𝒞        v) v :=
      (𝕫                   v).const_mul r
    have hden : HasDerivAt (fun x => 1 + r * 𝒞        x) (-(r * 𝒦        v)) v := by
      simpa [mul_neg] using ((𝕬                   v).const_mul r).const_add 1
    have hq := hnum.div hden hd1
    have hq_val : (r * 𝒞        v * (1 + r * 𝒞        v) - r * 𝒦        v * -(r * 𝒦        v)) /
        (1 + r * 𝒞        v) ^ 2 = (r * 𝒞        v + r ^ 2) / (1 + r * 𝒞        v) ^ 2 := by
      congr 1
      nlinarith [𝒶                      v]
    rw [hq_val] at hq
    have hatan := (𝕮                      (r * 𝒦        v / (1 + r * 𝒞        v))).comp v hq
    have hF := (hasDerivAt_id v).sub (hatan.const_mul 2)
    have hsimp : 1 - 2 * (1 / (1 + (r * 𝒦        v / (1 + r * 𝒞        v)) ^ 2) *
        ((r * 𝒞        v + r ^ 2) / (1 + r * 𝒞        v) ^ 2)) =
        (1 - r ^ 2) / (1 + 2 * r * 𝒞        v + r ^ 2) := by
      have hsq : 1 + (r * 𝒦        v / (1 + r * 𝒞        v)) ^ 2 =
          (1 + 2 * r * 𝒞        v + r ^ 2) / (1 + r * 𝒞        v) ^ 2 := by
        field_simp [hd1]
        nlinarith [𝒶                      v]
      rw [hsq]
      field_simp [hd1, hd2]
      ring
    exact hF.congr_deriv hsimp
  have hint : IntervalIntegrable (fun v => (1 - r ^ 2) / (1 + 2 * r * 𝒞        v + r ^ 2))
      volume 0 Real.pi := by
    apply Continuous.intervalIntegrable
    exact continuous_const.div (by fun_prop) (fun v => (hden2 v).ne')
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
  simp [F]

private lemma sin_sq_div_poisson {r : ℝ} (hr : |r| < 1) :
    ∫ v in (0 : ℝ)..Real.pi, 𝒦        v ^ 2 / (1 + 2 * r * 𝒞        v + r ^ 2) = Real.pi / 2 := by
  by_cases hr0 : r = 0
  · subst hr0
    simp only [mul_zero, zero_mul, add_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
      zero_pow, div_one]
    have h := integral_sin_pow (a := (0 : ℝ)) (b := Real.pi) 0
    simp only [𝔬            , zero_add, pow_zero, intervalIntegral.integral_const, smul_eq_mul,
      mul_one, 𝓭            , 𝕧          , pow_one, zero_mul, sub_self, zero_div] at h
    linarith
  · have hden2 : ∀ v : ℝ, 0 < 1 + 2 * r * 𝒞        v + r ^ 2 := by
      intro v
      have h1 : |r * 𝒞        v| ≤ |r| := by
        rw [abs_mul]
        exact mul_le_of_le_one_right (abs_nonneg r) (𝓈                   v)
      have h2 : -|r| ≤ r * 𝒞        v := (abs_le.mp h1).1
      have hpos : 0 < 1 + r * 𝒞        v := by linarith
      have hsq : 1 + 2 * r * 𝒞        v + r ^ 2 = (1 + r * 𝒞        v) ^ 2 + (r * 𝒦        v) ^ 2 := by
        nlinarith [𝒶                      v]
      rw [hsq]; positivity
    have hrew : ∀ v : ℝ,
        𝒦        v ^ 2 / (1 + 2 * r * 𝒞        v + r ^ 2) =
        (1 / (4 * r ^ 2)) *
          ((1 + r ^ 2 - 2 * r * 𝒞        v) -
            (1 - r ^ 2) * ((1 - r ^ 2) / (1 + 2 * r * 𝒞        v + r ^ 2))) := by
      intro v
      have hd := (hden2 v).ne'
      have h4r : 4 * r ^ 2 ≠ 0 := by positivity
      field_simp [hd, h4r]
      nlinarith [𝒶                      v]
    simp_rw [hrew]
    rw [intervalIntegral.integral_const_mul]
    have hi1 : IntervalIntegrable (fun v => 1 + r ^ 2 - 2 * r * 𝒞        v) volume 0 Real.pi :=
      (by fun_prop : Continuous _).intervalIntegrable _ _
    have hi2 : IntervalIntegrable
        (fun v => (1 - r ^ 2) * ((1 - r ^ 2) / (1 + 2 * r * 𝒞        v + r ^ 2))) volume 0 Real.pi := by
      apply Continuous.intervalIntegrable
      exact continuous_const.mul (continuous_const.div (by fun_prop) (fun v => (hden2 v).ne'))
    rw [intervalIntegral.integral_sub hi1 hi2, intervalIntegral.integral_const_mul, poisson_integral hr]
    have hcos : ∫ v in (0 : ℝ)..Real.pi, (1 + r ^ 2 - 2 * r * 𝒞        v) =
        (1 + r ^ 2) * Real.pi := by
      rw [intervalIntegral.integral_sub (continuous_const.intervalIntegrable _ _)
        ((by fun_prop : Continuous _).intervalIntegrable _ _),
        intervalIntegral.integral_const, intervalIntegral.integral_const_mul,
        integral_cos]
      simp [sub_zero, mul_comm]
    rw [hcos]
    field_simp [hr0]
    ring

private lemma integral_sin_sq_div_add_cos {A B : ℝ} (hAB : |B| < A) :
    ∫ v in (0 : ℝ)..(2 * Real.pi), 𝒦        v ^ 2 / (A + B * 𝒞        v) =
      2 * Real.pi / (A + 𝒢         (A ^ 2 - B ^ 2)) := by
  have hA0 : 0 < A := lt_of_le_of_lt (abs_nonneg B) hAB
  have hA2B2 : 0 < A ^ 2 - B ^ 2 := by
    have : B ^ 2 < A ^ 2 := sq_lt_sq.mpr (by rwa [abs_of_pos hA0])
    linarith
  have hden : ∀ v : ℝ, 0 < A + B * 𝒞        v := by
    intro v
    have h1 : |B * 𝒞        v| ≤ |B| := by
      rw [abs_mul]
      exact mul_le_of_le_one_right (abs_nonneg B) (𝓈                   v)
    have h2 : -|B| ≤ B * 𝒞        v := (abs_le.mp h1).1
    linarith
  have hcont : Continuous (fun v => 𝒦        v ^ 2 / (A + B * 𝒞        v)) :=
    (by fun_prop : Continuous _).div (by fun_prop) (fun v => (hden v).ne')
  have hsplit := intervalIntegral.integral_add_adjacent_intervals
    (hcont.intervalIntegrable (μ := volume) 0 Real.pi)
    (hcont.intervalIntegrable (μ := volume) Real.pi (2 * Real.pi))
  have hsym : ∫ v in Real.pi..(2 * Real.pi), 𝒦        v ^ 2 / (A + B * 𝒞        v) =
      ∫ v in (0 : ℝ)..Real.pi, 𝒦        v ^ 2 / (A + B * 𝒞        v) := by
    have hcomp := intervalIntegral.integral_comp_sub_left
      (fun v => 𝒦        v ^ 2 / (A + B * 𝒞        v)) (2 * Real.pi)
      (a := (0 : ℝ)) (b := Real.pi)
    simp only [sub_zero, show 2 * Real.pi - Real.pi = Real.pi by ring] at hcomp
    rw [← hcomp]
    apply intervalIntegral.integral_congr
    intro v _
    have h1 : 𝒦        (2 * Real.pi - v) = -𝒦        v := by
      rw [𝕥           , 𝓨              , 𝔣              ]; ring
    have h2 : 𝒞        (2 * Real.pi - v) = 𝒞        v := by
      rw [𝕴           , 𝓨              , 𝔣              ]; ring
    dsimp only
    rw [h1, h2, neg_sq]
  rw [← hsplit, hsym, ← two_mul]
  let D : ℝ := A + 𝒢         (A ^ 2 - B ^ 2)
  have hD0 : 0 < D := by dsimp [D]; positivity
  let r : ℝ := B / D
  have hr_abs : |r| < 1 := by
    dsimp [r, D]
    rw [abs_div, abs_of_pos hD0, div_lt_one hD0]
    linarith [𝔩.mpr             hA2B2]
  have hrel : ∀ v : ℝ,
      A + B * 𝒞        v = (D / 2) * (1 + 2 * r * 𝒞        v + r ^ 2) := by
    intro v
    have hsq : 𝒢         (A ^ 2 - B ^ 2) ^ 2 = A ^ 2 - B ^ 2 := 𝔫            hA2B2.le
    dsimp [r]
    have hDne : D ≠ 0 := hD0.ne'
    field_simp [hDne]
    dsimp [D]
    nlinarith [hsq]
  have hrew : ∀ v : ℝ, 𝒦        v ^ 2 / (A + B * 𝒞        v) =
      (2 / D) * (𝒦        v ^ 2 / (1 + 2 * r * 𝒞        v + r ^ 2)) := by
    intro v
    rw [hrel v]
    have hDne : D ≠ 0 := hD0.ne'
    field_simp [hDne]
  simp_rw [hrew]
  rw [intervalIntegral.integral_const_mul, sin_sq_div_poisson hr_abs]
  dsimp [D]
  field_simp [hD0.ne']

private lemma log_one_add_ge (x : ℝ) (hx : 0 ≤ x) :
    2 * x / (2 + x) ≤ 𝒾        (1 + x) := by
  let h : ℝ → ℝ := fun s => 𝒾        (1 + s) - 2 * s / (2 + s)
  have hderiv : ∀ s ∈ 𝔧        (0 : ℝ) x,
      HasDerivAt h (s ^ 2 / ((1 + s) * (2 + s) ^ 2)) s := by
    intro s hs
    have hs0 : 0 ≤ s := by
      rw [𝔨              hx] at hs
      exact hs.1
    have h1 : 1 + s ≠ 0 := by linarith
    have h2 : 2 + s ≠ 0 := by linarith
    have hd1 : HasDerivAt (fun u => 𝒾        (1 + u)) (1 / (1 + s)) s := by
      simpa using ((hasDerivAt_id s).const_add 1).log h1
    have hd2 : HasDerivAt (fun u => 2 * u / (2 + u)) (4 / (2 + s) ^ 2) s := by
      have ha : HasDerivAt (fun u => 2 * u) 2 s := by simpa using (hasDerivAt_id s).const_mul 2
      have hb : HasDerivAt (fun u => 2 + u) 1 s := by simpa using (hasDerivAt_id s).const_add 2
      have hq := ha.div hb h2
      have hsimp : (2 * (2 + s) - 2 * s * 1) / (2 + s) ^ 2 = 4 / (2 + s) ^ 2 := by ring
      exact hq.congr_deriv hsimp
    have hsub := hd1.sub hd2
    have hsimp : 1 / (1 + s) - 4 / (2 + s) ^ 2 = s ^ 2 / ((1 + s) * (2 + s) ^ 2) := by
      field_simp [h1, h2]
      ring
    exact hsub.congr_deriv hsimp
  have hint : IntervalIntegrable (fun s => s ^ 2 / ((1 + s) * (2 + s) ^ 2)) volume 0 x := by
    apply ContinuousOn.intervalIntegrable
    rw [𝔨              hx]
    refine ContinuousOn.div (by fun_prop) (by fun_prop) (fun s hs => ?_)
    have hs0 : 0 ≤ s := hs.1
    positivity
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint
  have hnn : 0 ≤ ∫ s in (0 : ℝ)..x, s ^ 2 / ((1 + s) * (2 + s) ^ 2) := by
    apply intervalIntegral.integral_nonneg hx
    intro s hs
    have hs0 : 0 ≤ s := hs.1
    positivity
  have h0 : h 0 = 0 := by simp [h]
  linarith [hftc, hnn, h0]

private lemma lintegral_Ioi_inv_exp_add_ge {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    𝒜              (𝒾        (1 + b / a) / b) ≤
      ∫⁻ u in Set.Ioi (0 : ℝ), 𝒜              (1 / (a * 𝒬        u + b)) := by
  have hforM : ∀ M : ℝ, 0 < M →
      𝒜              (𝒾        ((a + b) / (a + b * 𝒬        (-M))) / b) ≤
        ∫⁻ u in Set.Ioi (0 : ℝ), 𝒜              (1 / (a * 𝒬        u + b)) := by
    intro M hM
    let G : ℝ → ℝ := fun u => -𝒾        (a + b * 𝒬        (-u)) / b
    have hderiv : ∀ u ∈ 𝔧        (0 : ℝ) M, HasDerivAt G (1 / (a * 𝒬        u + b)) u := by
      intro u _
      have hpos : 0 < a + b * 𝒬        (-u) := by positivity
      have hd1 : HasDerivAt (fun x => a + b * 𝒬        (-x)) (-(b * 𝒬        (-u))) u := by
        have := ((hasDerivAt_id u).neg.exp.const_mul b).const_add a
        simpa [mul_neg] using this
      have hd2 := (hd1.log hpos.ne').neg.div_const b
      have hsimp : -(-(b * 𝒬        (-u)) / (a + b * 𝒬        (-u))) / b =
          1 / (a * 𝒬        u + b) := by
        have hpos2 : 0 < a * 𝒬        u + b := by positivity
        have hexp : 𝒬        (-u) * 𝒬        u = 1 := by
          rw [← 𝕰           , neg_add_cancel, 𝔪            ]
        simp only [neg_div, neg_neg]
        rw [div_div, mul_comm (a + b * 𝒬        (-u)) b, ← div_div,
          mul_div_cancel_left₀ _ hb.ne']
        field_simp [hpos.ne', hpos2.ne']
        linear_combination a * hexp
      exact hd2.congr_deriv hsimp
    have hcont : Continuous (fun u : ℝ => 1 / (a * 𝒬        u + b)) :=
      continuous_const.div (by fun_prop) (fun u => (by positivity : 0 < a * 𝒬        u + b).ne')
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv (hcont.intervalIntegrable 0 M)
    have hval : G M - G 0 = 𝒾        ((a + b) / (a + b * 𝒬        (-M))) / b := by
      dsimp [G]
      rw [neg_zero, 𝔪            , mul_one,
        𝕩            (by positivity) (by positivity)]
      ring
    rw [hval] at hftc
    have hnn : 0 ≤ᵐ[volume.restrict (Set.Ioc (0 : ℝ) M)] fun u => 1 / (a * 𝒬        u + b) :=
      𝒸                           (fun u => by dsimp only; positivity)
    have hint : IntegrableOn (fun u => 1 / (a * 𝒬        u + b)) (Set.Ioc 0 M) volume :=
      (hcont.integrableOn_Icc).mono_set Set.Ioc_subset_Icc_self
    have heq_int : ∫ u in (0 : ℝ)..M, 1 / (a * 𝒬        u + b) =
        ∫ u in Set.Ioc (0 : ℝ) M, 1 / (a * 𝒬        u + b) :=
      intervalIntegral.integral_of_le hM.le
    calc 𝒜              (𝒾        ((a + b) / (a + b * 𝒬        (-M))) / b)
        = 𝒜              (∫ u in Set.Ioc (0 : ℝ) M, 1 / (a * 𝒬        u + b)) := by
          rw [← heq_int, hftc]
      _ = ∫⁻ u in Set.Ioc (0 : ℝ) M, 𝒜              (1 / (a * 𝒬        u + b)) :=
          𝒵                                                 hint hnn
      _ ≤ ∫⁻ u in Set.Ioi (0 : ℝ), 𝒜              (1 / (a * 𝒬        u + b)) :=
          𝓪                                Set.Ioc_subset_Ioi_self
  have htend : 𝓆             
      (fun M : ℝ => 𝒜              (𝒾        ((a + b) / (a + b * 𝒬        (-M))) / b))
      𝓋            (𝓝 (𝒜              (𝒾        (1 + b / a) / b))) := by
    apply 𝔷.continuousAt.tendsto.comp                        
    have hlim : (a + b) / a = 1 + b / a := by field_simp [ha.ne']
    rw [← hlim]
    have h1 : 𝓆              (fun M : ℝ => 𝒬        (-M)) 𝓋            (𝓝 0) :=
      𝕞.comp                      𝕛                             
    have h2 : 𝓆              (fun M : ℝ => a + b * 𝒬        (-M)) 𝓋            (𝓝 a) := by
      simpa using tendsto_const_nhds.add (tendsto_const_nhds.mul h1)
    have h3 : 𝓆              (fun M : ℝ => (a + b) / (a + b * 𝒬        (-M)))
        𝓋            (𝓝 ((a + b) / a)) :=
      tendsto_const_nhds.div h2 ha.ne'
    exact ((h3.log (by positivity)).div_const b)
  exact le_of_tendsto htend (𝕝.mpr                       ⟨1, fun M hM => hforM M (by linarith)⟩)

private lemma E2_ge_formula {t : ℝ} (ht : 0 < t) :
    𝒜              (2 * t / (1 + t + 𝒢         t)) ≤ E2 t 0 1 := by
  have hinner : ∀ u : ℝ, 0 < u →
      𝒜              (2 * Real.pi * t / ((1 + t) * 𝒬        u + 2 * 𝒢         t)) ≤
        ∫⁻ v in Set.Ioo (0 : ℝ) (2 * Real.pi), 𝒜              (gEll t u v) := by
    intro u hu
    let A : ℝ := (1 + t) * 𝒥         u
    let B : ℝ := t - 1
    have hcosh_gt : 1 < 𝒥         u := by
      have h1 := 𝓴                u
      have hsh : 0 < 𝒹         u := 𝓰.mpr                 hu
      nlinarith [𝓊                        u, hsh]
    have hAB : |B| < A := by
      dsimp [A, B]
      rw [abs_lt]
      constructor <;> nlinarith
    have hden_pos : ∀ v : ℝ, 0 < A + B * 𝒞        v := by
      intro v
      have h1 : |B * 𝒞        v| ≤ |B| := by
        rw [abs_mul]
        exact mul_le_of_le_one_right (abs_nonneg B) (𝓈                   v)
      have h2 : -|B| ≤ B * 𝒞        v := (abs_le.mp h1).1
      linarith
    have hpt : ∀ v : ℝ, t * 𝒦        v ^ 2 / (A + B * 𝒞        v) ≤ gEll t u v := by
      intro v
      let S : ℝ := (A + B * 𝒞        v) / 2
      let R : ℝ := ‖(Phi ((u : ℂ) + (v : ℂ) * Complex.I) - 1) +
        (t : ℂ) * Phi ((u : ℂ) + (v : ℂ) * Complex.I)‖
      have hS0 : 0 < S := by dsimp [S]; linarith [hden_pos v]
      have hR0 : 0 ≤ R := norm_nonneg _
      have hdiff : S ^ 2 - R ^ 2 = t * 𝒦        v ^ 2 := by
        dsimp [S, R, A, B]
        exact elliptic_sq_diff t u v
      have hRleS : R ≤ S := by nlinarith [sq_nonneg (𝒦        v)]
      have hSR_pos : 0 < S + R := by linarith
      have hSR_le : S + R ≤ A + B * 𝒞        v := by dsimp [S] at hRleS ⊢; linarith
      change t * 𝒦        v ^ 2 / (A + B * 𝒞        v) ≤ S - R
      rw [div_le_iff₀ (hden_pos v)]
      nlinarith
    have hcont : Continuous (fun v : ℝ => t * 𝒦        v ^ 2 / (A + B * 𝒞        v)) :=
      (continuous_const.mul (by fun_prop)).div (by fun_prop) (fun v => (hden_pos v).ne')
    have hle_int : ∫⁻ v in Set.Ioo (0 : ℝ) (2 * Real.pi),
        𝒜              (t * 𝒦        v ^ 2 / (A + B * 𝒞        v)) ≤
        ∫⁻ v in Set.Ioo (0 : ℝ) (2 * Real.pi), 𝒜              (gEll t u v) :=
      𝓀                                measurableSet_Ioo (fun v _ => 𝒲                        (hpt v))
    have hint_oo : IntegrableOn (fun v : ℝ => t * 𝒦        v ^ 2 / (A + B * 𝒞        v))
        (Set.Ioo 0 (2 * Real.pi)) volume :=
      (hcont.integrableOn_Icc).mono_set 𝓧                      
    have hnn_oo : 0 ≤ᵐ[volume.restrict (Set.Ioo (0 : ℝ) (2 * Real.pi))]
        fun v => t * 𝒦        v ^ 2 / (A + B * 𝒞        v) :=
      𝒸                           (fun v => by
        dsimp only
        exact div_nonneg (mul_nonneg ht.le (sq_nonneg _)) (hden_pos v).le)
    have hcalc : ∫ v in Set.Ioo (0 : ℝ) (2 * Real.pi), t * 𝒦        v ^ 2 / (A + B * 𝒞        v) =
        2 * Real.pi * t / (A + 𝒢         (A ^ 2 - B ^ 2)) := by
      rw [← 𝓁                                         ,
        ← intervalIntegral.integral_of_le (by positivity : (0 : ℝ) ≤ 2 * Real.pi)]
      simp_rw [mul_div_assoc]
      rw [intervalIntegral.integral_const_mul, integral_sin_sq_div_add_cos hAB]
      ring
    have hA_exp : A + 𝒢         (A ^ 2 - B ^ 2) ≤ (1 + t) * 𝒬        u + 2 * 𝒢         t := by
      have hsh : 0 ≤ 𝒹         u := (𝓰.mpr                 hu).le
      have hsq : A ^ 2 - B ^ 2 = (1 + t) ^ 2 * 𝒹         u ^ 2 + 4 * t := by
        dsimp [A, B]
        nlinarith [𝓊                        u]
      have hrt : 𝒢         (A ^ 2 - B ^ 2) ≤ (1 + t) * 𝒹         u + 2 * 𝒢         t := by
        rw [𝔚                 (by positivity)]
        rw [hsq]
        have hst : 𝒢         t ^ 2 = t := 𝔫            ht.le
        have hcross : 0 ≤ (1 + t) * 𝒹         u * 𝒢         t := by positivity
        nlinarith [hst, hcross]
      have hcs_exp : 𝒥         u + 𝒹         u = 𝒬        u := 𝕳                  u
      dsimp [A]
      nlinarith
    have hfrac : 2 * Real.pi * t / ((1 + t) * 𝒬        u + 2 * 𝒢         t) ≤
        2 * Real.pi * t / (A + 𝒢         (A ^ 2 - B ^ 2)) := by
      apply div_le_div_of_nonneg_left (by positivity)
      · have : 0 ≤ 𝒢         (A ^ 2 - B ^ 2) := 𝓳                _
        have : 0 < A := lt_of_le_of_lt (abs_nonneg B) hAB
        linarith
      · exact hA_exp
    calc 𝒜              (2 * Real.pi * t / ((1 + t) * 𝒬        u + 2 * 𝒢         t))
        ≤ 𝒜              (2 * Real.pi * t / (A + 𝒢         (A ^ 2 - B ^ 2))) :=
          𝒲                        hfrac
      _ = 𝒜              (∫ v in Set.Ioo (0 : ℝ) (2 * Real.pi),
            t * 𝒦        v ^ 2 / (A + B * 𝒞        v)) := by rw [hcalc]
      _ = ∫⁻ v in Set.Ioo (0 : ℝ) (2 * Real.pi),
            𝒜              (t * 𝒦        v ^ 2 / (A + B * 𝒞        v)) :=
          𝒵                                                 hint_oo hnn_oo
      _ ≤ ∫⁻ v in Set.Ioo (0 : ℝ) (2 * Real.pi), 𝒜              (gEll t u v) := hle_int
  have houter : 𝒜              (2 * Real.pi * t) *
      𝒜              (𝒾        (1 + 2 * 𝒢         t / (1 + t)) / (2 * 𝒢         t)) ≤
      ∫⁻ u in Set.Ioi (0 : ℝ), ∫⁻ v in Set.Ioo (0 : ℝ) (2 * Real.pi),
        𝒜              (gEll t u v) := by
    calc 𝒜              (2 * Real.pi * t) *
          𝒜              (𝒾        (1 + 2 * 𝒢         t / (1 + t)) / (2 * 𝒢         t))
        ≤ 𝒜              (2 * Real.pi * t) *
          ∫⁻ u in Set.Ioi (0 : ℝ),
            𝒜              (1 / ((1 + t) * 𝒬        u + 2 * 𝒢         t)) := by
          gcongr
          exact lintegral_Ioi_inv_exp_add_ge (by positivity) (by positivity)
      _ = ∫⁻ u in Set.Ioi (0 : ℝ),
            𝒜              (2 * Real.pi * t) *
              𝒜              (1 / ((1 + t) * 𝒬        u + 2 * 𝒢         t)) := by
          rw [𝒰                                ]
          fun_prop
      _ = ∫⁻ u in Set.Ioi (0 : ℝ),
            𝒜              (2 * Real.pi * t / ((1 + t) * 𝒬        u + 2 * 𝒢         t)) := by
          refine 𝒳                                    measurableSet_Ioi (fun u _ => ?_)
          rw [← 𝒪                  (by positivity)]
          congr 1; ring
      _ ≤ ∫⁻ u in Set.Ioi (0 : ℝ), ∫⁻ v in Set.Ioo (0 : ℝ) (2 * Real.pi),
            𝒜              (gEll t u v) :=
          𝓀                                measurableSet_Ioi hinner
  have hlog : 2 * t / (1 + t + 𝒢         t) ≤
      𝒢         t * 𝒾        (1 + 2 * 𝒢         t / (1 + t)) := by
    have hx0 : 0 ≤ 2 * 𝒢         t / (1 + t) := by positivity
    have hl := log_one_add_ge (2 * 𝒢         t / (1 + t)) hx0
    have hmul := mul_le_mul_of_nonneg_left hl (𝓳                t)
    have hsimp : 𝒢         t * (2 * (2 * 𝒢         t / (1 + t)) / (2 + 2 * 𝒢         t / (1 + t))) =
        2 * t / (1 + t + 𝒢         t) := by
      have hst : 𝒢         t * 𝒢         t = t := 𝔙                  ht.le
      have hd1 : 1 + t ≠ 0 := by positivity
      have hd2 : 1 + t + 𝒢         t ≠ 0 := by positivity
      have hd3 : 2 + 2 * 𝒢         t / (1 + t) ≠ 0 := by positivity
      field_simp [hd1, hd2, hd3]
      nlinarith [hst]
    linarith
  have hprod : (𝒜              Real.pi)⁻¹ *
      (𝒜              (2 * Real.pi * t) *
        𝒜              (𝒾        (1 + 2 * 𝒢         t / (1 + t)) / (2 * 𝒢         t))) =
      𝒜              (𝒢         t * 𝒾        (1 + 2 * 𝒢         t / (1 + t))) := by
    set L : ℝ := 𝒾        (1 + 2 * 𝒢         t / (1 + t))
    rw [← 𝒪                  (by positivity), ← 𝓺                         𝓘          ,
      ← 𝒪                  (by positivity)]
    congr 1
    have hpi : Real.pi ≠ 0 := 𝓘.ne'          
    have hst : 𝒢         t ≠ 0 := (𝔩.mpr             ht).ne'
    have hst2 : 𝒢         t * 𝒢         t = t := 𝔙                  ht.le
    field_simp [hpi, hst]
    linear_combination L * hst2.symm
  calc 𝒜              (2 * t / (1 + t + 𝒢         t))
      ≤ 𝒜              (𝒢         t * 𝒾        (1 + 2 * 𝒢         t / (1 + t))) :=
        𝒲                        hlog
    _ = (𝒜              Real.pi)⁻¹ *
          (𝒜              (2 * Real.pi * t) *
            𝒜              (𝒾        (1 + 2 * 𝒢         t / (1 + t)) / (2 * 𝒢         t))) :=
        hprod.symm
    _ ≤ (𝒜              Real.pi)⁻¹ *
          ∫⁻ u in Set.Ioi (0 : ℝ), ∫⁻ v in Set.Ioo (0 : ℝ) (2 * Real.pi),
            𝒜              (gEll t u v) := by gcongr
    _ ≤ E2 t 0 1 := E2_ge_elliptic ht.le

end PartOneLowerBound

section PartTwoLowerBound

private def cQ : ℕ → ℚ
  | 0 => 1 / 2
  | k + 1 => cQ k * (2 * k + 1) / (2 * k + 4)

private def wQ : ℕ → ℚ
  | 0 => 1 / 2
  | k + 1 => wQ k * (2 * k + 3) / (2 * k + 4)

private def vQ : ℕ → ℚ
  | 0 => 1
  | k + 1 => vQ k * (2 * k + 1) / (2 * k + 2)

private lemma cQ_nonneg (k : ℕ) : 0 ≤ cQ k := by
  induction k with
  | zero => norm_num [cQ]
  | succ k ih =>
    unfold cQ
    exact div_nonneg (mul_nonneg ih (by positivity)) (by positivity)

private lemma wQ_nonneg (k : ℕ) : 0 ≤ wQ k := by
  induction k with
  | zero => norm_num [wQ]
  | succ k ih =>
    unfold wQ
    exact div_nonneg (mul_nonneg ih (by positivity)) (by positivity)

private lemma vQ_nonneg (k : ℕ) : 0 ≤ vQ k := by
  induction k with
  | zero => norm_num [vQ]
  | succ k ih =>
    unfold vQ
    exact div_nonneg (mul_nonneg ih (by positivity)) (by positivity)

private lemma cQ_eq_catalan (k : ℕ) : cQ k = (catalan k : ℚ) / (2 * 4 ^ k) := by
  induction k with
  | zero => simp [cQ]
  | succ k ih =>
    rw [cQ, ih]
    have hcb : ((k + 1 : ℕ) : ℚ) * ((k + 1).centralBinom : ℚ) =
        2 * (2 * (k : ℚ) + 1) * (k.centralBinom : ℚ) := by
      exact_mod_cast Nat.succ_mul_centralBinom_succ k
    have hc1 : ((k + 1 : ℕ) : ℚ) * (catalan k : ℚ) = (k.centralBinom : ℚ) := by
      exact_mod_cast succ_mul_catalan_eq_centralBinom k
    have hc2 : ((k + 2 : ℕ) : ℚ) * (catalan (k + 1) : ℚ) = ((k + 1).centralBinom : ℚ) := by
      exact_mod_cast succ_mul_catalan_eq_centralBinom (k + 1)
    have hrec : ((k : ℚ) + 2) * (catalan (k + 1) : ℚ) = (4 * (k : ℚ) + 2) * (catalan k : ℚ) := by
      have hk1 : ((k : ℚ) + 1) ≠ 0 := by positivity
      apply mul_left_cancel₀ hk1
      push_cast at hcb hc1 hc2
      linear_combination (k + 1 : ℚ) * hc2 + hcb - 2 * (2 * k + 1) * hc1
    have hd1 : (2 * (k : ℚ) + 4) ≠ 0 := by positivity
    have hd2 : (4 : ℚ) ^ k ≠ 0 := by positivity
    rw [pow_succ]
    field_simp [hd1, hd2]
    linear_combination -2 * hrec

private lemma cQ_conv (n : ℕ) :
    ∑ i ∈ 𝒩            (n + 1), cQ i * cQ (n - i) = 2 * cQ (n + 1) := by
  have h1 : ∀ i ∈ 𝒩            (n + 1),
      cQ i * cQ (n - i) = ((catalan i * catalan (n - i) : ℕ) : ℚ) / (4 * 4 ^ n) := by
    intro i hi
    have hle : i ≤ n := 𝓻.mp               (𝒿.mp                hi)
    rw [cQ_eq_catalan, cQ_eq_catalan, Nat.cast_mul, div_mul_div_comm]
    congr 1
    calc (2 * (4 : ℚ) ^ i) * (2 * 4 ^ (n - i))
        = 4 * (4 ^ i * 4 ^ (n - i)) := by ring
      _ = 4 * 4 ^ (i + (n - i)) := by rw [← pow_add]
      _ = 4 * 4 ^ n := by rw [𝔟                 hle]
  have hcat : (∑ i ∈ 𝒩            (n + 1), catalan i * catalan (n - i)) = catalan (n + 1) := by
    rw [catalan_succ, 𝕓               ]
  rw [𝒯                rfl h1, ← 𝔡             , ← 𝔯           , hcat,
    cQ_eq_catalan, pow_succ]
  have hd : (4 : ℚ) ^ n ≠ 0 := by positivity
  field_simp [hd]

private lemma catalan_poly_le_one_sub_sqrt (N : ℕ) (hN : 1 ≤ N) (x : ℝ)
    (hx0 : 0 ≤ x) (hx1 : x ≤ 1) :
    ∑ k ∈ 𝒩            N, (cQ k : ℝ) * x ^ (k + 1) ≤ 1 - 𝒢         (1 - x) := by
  let P : ℝ → ℝ := fun y => ∑ k ∈ 𝒩            N, (cQ k : ℝ) * y ^ (k + 1)
  have hsq_ge : ∀ y : ℝ, 0 ≤ y → 1 - y ≤ (1 - P y) ^ 2 := by
    intro y hy
    have hsq : (P y) ^ 2 =
        ∑ p ∈ 𝒩            N ×ˢ 𝒩            N,
          ((cQ p.1 : ℝ) * (cQ p.2 : ℝ)) * y ^ (p.1 + p.2 + 2) := by
      rw [sq, 𝕕                 , ← 𝕔                  ]
      apply 𝒯                rfl
      intro p _
      rw [pow_add, pow_add]
      ring
    let lo := (𝒩            N ×ˢ 𝒩            N).filter (fun p => p.1 + p.2 + 1 < N)
    let hi := (𝒩            N ×ˢ 𝒩            N).filter (fun p => ¬ (p.1 + p.2 + 1 < N))
    have hsplit : (P y) ^ 2 =
        (∑ p ∈ lo, ((cQ p.1 : ℝ) * (cQ p.2 : ℝ)) * y ^ (p.1 + p.2 + 2)) +
        (∑ p ∈ hi, ((cQ p.1 : ℝ) * (cQ p.2 : ℝ)) * y ^ (p.1 + p.2 + 2)) := by
      rw [hsq, 𝕖                                   ]
    have hhi_nn : 0 ≤ ∑ p ∈ hi, ((cQ p.1 : ℝ) * (cQ p.2 : ℝ)) * y ^ (p.1 + p.2 + 2) := by
      apply 𝓌                
      intro p _
      have h1 : (0 : ℝ) ≤ (cQ p.1 : ℝ) := by exact_mod_cast cQ_nonneg p.1
      have h2 : (0 : ℝ) ≤ (cQ p.2 : ℝ) := by exact_mod_cast cQ_nonneg p.2
      positivity
    have hlo_eq : (∑ p ∈ lo, ((cQ p.1 : ℝ) * (cQ p.2 : ℝ)) * y ^ (p.1 + p.2 + 2)) =
        2 * P y - y := by
      have hfiber : (∑ p ∈ lo, ((cQ p.1 : ℝ) * (cQ p.2 : ℝ)) * y ^ (p.1 + p.2 + 2)) =
          ∑ n ∈ 𝒩            (N - 1),
            ∑ p ∈ lo.filter (fun p => p.1 + p.2 = n),
              ((cQ p.1 : ℝ) * (cQ p.2 : ℝ)) * y ^ (p.1 + p.2 + 2) := by
        rw [← 𝕗                               (g := fun p : ℕ × ℕ => p.1 + p.2)]
        intro p hp
        simp only [lo, 𝓯                , 𝓬                 , 𝒿               ] at hp ⊢
        omega
      rw [hfiber]
      have hterm : ∀ n ∈ 𝒩            (N - 1),
          (∑ p ∈ lo.filter (fun p => p.1 + p.2 = n),
            ((cQ p.1 : ℝ) * (cQ p.2 : ℝ)) * y ^ (p.1 + p.2 + 2)) =
          2 * (cQ (n + 1) : ℝ) * y ^ (n + 2) := by
        intro n hn
        have hnlt : n < N - 1 := 𝒿.mp                hn
        have hbij : (∑ p ∈ lo.filter (fun p => p.1 + p.2 = n),
            ((cQ p.1 : ℝ) * (cQ p.2 : ℝ)) * y ^ (p.1 + p.2 + 2)) =
            ∑ i ∈ 𝒩            (n + 1), ((cQ i * cQ (n - i) : ℚ) : ℝ) * y ^ (n + 2) := by
          symm
          refine 𝕙              (fun i _ => (i, n - i)) ?_ ?_ ?_ ?_
          · intro i hi
            have hi' : i ≤ n := 𝓻.mp               (𝒿.mp                hi)
            simp only [lo, 𝓯                , 𝓬                 , 𝒿               ]
            exact ⟨⟨⟨by omega, by omega⟩, by omega⟩, by omega⟩
          · intro i₁ _ i₂ _ h
            exact congrArg Prod.fst h
          · intro p hp
            simp only [lo, 𝓯                , 𝓬                 , 𝒿               ] at hp
            refine ⟨p.1, 𝒿.mpr                (by omega), ?_⟩
            ext
            · rfl
            · dsimp only; omega
          · intro i hi
            have hi' : i ≤ n := 𝓻.mp               (𝒿.mp                hi)
            rw [𝔟                 hi', 𝓱           ]
        rw [hbij, ← 𝓹             , ← 𝔭           , cQ_conv n]
        push_cast; ring
      rw [𝒯                rfl hterm]
      have hP_split : P y = (cQ 0 : ℝ) * y ^ 1 +
          ∑ n ∈ 𝒩            (N - 1), (cQ (n + 1) : ℝ) * y ^ (n + 2) := by
        dsimp [P]
        conv_lhs => rw [show N = (N - 1) + 1 by omega]
        rw [𝔃                     ]
        rw [add_comm]
      have hc0 : (cQ 0 : ℝ) = 1 / 2 := by norm_num [cQ]
      rw [hP_split, hc0, mul_add, 𝒻             ]
      simp_rw [← mul_assoc]
      ring
    nlinarith [hsplit, hhi_nn, hlo_eq]
  have hP_le1 : ∀ y : ℝ, 0 ≤ y → y < 1 → P y ≤ 1 := by
    intro y hy0 hy1
    by_contra! hgt
    have hcont : ContinuousOn (fun s => 1 - P s) (Set.Icc 0 y) := by
      dsimp [P]
      fun_prop
    have hmem : (0 : ℝ) ∈ Set.Icc (1 - P y) (1 - P 0) := by
      have hP0 : P 0 = 0 := by
        dsimp [P]
        apply 𝕘                 
        intro k _
        simp [zero_pow (𝓶                k)]
      exact ⟨by linarith, by linarith⟩
    obtain ⟨z, hz, hz0⟩ := intermediate_value_Icc' hy0 hcont hmem
    dsimp only at hz0
    have hbad := hsq_ge z hz.1
    rw [hz0] at hbad
    linarith [hz.2]
  have hPx_le1 : P x ≤ 1 := by
    rcases eq_or_lt_of_le hx1 with rfl | hlt
    · have hcont : Continuous P := by dsimp [P]; fun_prop
      have htend : 𝓆              (fun n : ℕ => P (1 - 1 / ((n : ℝ) + 2)))
          𝓋            (𝓝 (P 1)) := by
        have h1 : 𝓆              (fun n : ℕ => (1 : ℝ) - 1 / ((n : ℝ) + 2))
            𝓋            (𝓝 1) := by
          have ha : 𝓆              (fun n : ℕ => (1 : ℝ) / ((n : ℝ) + 2)) 𝓋            (𝓝 0) :=
            tendsto_const_nhds.div_atTop
              (𝕜                                    _ 2 tendsto_natCast_atTop_atTop)
          simpa using tendsto_const_nhds.sub ha
        exact hcont.continuousAt.tendsto.comp h1
      exact le_of_tendsto htend (𝒸                           fun n => by
        apply hP_le1
        · have : (0 : ℝ) < (n : ℝ) + 2 := by positivity
          have : (1 : ℝ) / ((n : ℝ) + 2) ≤ 1 := by
            rw [div_le_one this]; linarith
          linarith
        · have : (0 : ℝ) < 1 / ((n : ℝ) + 2) := by positivity
          linarith)
    · exact hP_le1 x hx0 hlt
  have hrt : 𝒢         (1 - x) ≤ 1 - P x := by
    rw [𝔚                 (by linarith)]
    exact hsq_ge x hx0
  linarith

private lemma integral_sin_even (k : ℕ) :
    ∫ v in (0 : ℝ)..(2 * Real.pi), 𝒦        v ^ (2 * (k + 1)) = 2 * Real.pi * (wQ k : ℝ) := by
  induction k with
  | zero =>
    have h := integral_sin_pow (a := (0 : ℝ)) (b := 2 * Real.pi) 0
    simp only [𝔬            , zero_add, pow_zero, intervalIntegral.integral_const, smul_eq_mul,
      mul_one, 𝓭            , 𝓨              , pow_one, zero_mul, sub_self, zero_div] at h
    norm_num [wQ]
    linarith
  | succ k ih =>
    have h := integral_sin_pow (a := (0 : ℝ)) (b := 2 * Real.pi) (2 * (k + 1))
    rw [show 2 * (k + 1) + 2 = 2 * (k + 1 + 1) by omega] at h
    rw [h, ih]
    simp only [𝓭            , 𝓨              , zero_pow (𝓶                _), zero_mul, sub_self,
      zero_div, zero_add, wQ, 𝔐           , 𝓱           , 𝔮           , 𝓾             ,
      𝔤               ]
    push_cast
    ring

private lemma integral_cos_even (k : ℕ) :
    ∫ θ in (0 : ℝ)..(Real.pi / 2), 𝒞        θ ^ (2 * k) = (Real.pi / 2) * (vQ k : ℝ) := by
  induction k with
  | zero =>
    simp [vQ]
  | succ k ih =>
    have h := integral_cos_pow (a := (0 : ℝ)) (b := Real.pi / 2) (2 * k)
    rw [show 2 * k + 2 = 2 * (k + 1) by omega] at h
    rw [h, ih]
    simp only [𝕶                  , 𝓭            , zero_pow (𝓶                _), zero_mul,
      mul_zero, sub_self, zero_div, zero_add, vQ, 𝔐           , 𝓱           , 𝔮           ,
      𝓾             , 𝔤               ]
    push_cast
    ring

private lemma lintegral_inv_cosh_odd_ge (k : ℕ) :
    𝒜              ((Real.pi / 2) * (vQ k : ℝ)) ≤
      ∫⁻ u in Set.Ioi (0 : ℝ), 𝒜              (((𝒥         u) ^ (2 * k + 1))⁻¹) := by
  let f : ℝ → ℝ := fun θ => 𝔔           (𝓗        θ)
  have hsub : f '' Set.Ioo (0 : ℝ) (Real.pi / 2) ⊆ Set.Ioi (0 : ℝ) := by
    rintro u ⟨θ, hθ, rfl⟩
    dsimp [f]
    have htan : 0 < 𝓗        θ := 𝕟                                    hθ.1 hθ.2
    have hsh : 𝒹         0 < 𝒹         (𝔔           (𝓗        θ)) := by
      rw [𝕣             , 𝔞               ]; exact htan
    exact 𝕤.lt_iff_lt.mp                    hsh
  have hinj : 𝔢         f (Set.Ioo (0 : ℝ) (Real.pi / 2)) := by
    intro a ha b hb hab
    have htan : 𝓗        a = 𝓗        b := by
      have := congrArg 𝒹         hab
      simpa [f, 𝔞               ] using this
    exact 𝕡.injOn                    
      ⟨by linarith [𝓘          , ha.1], ha.2⟩
      ⟨by linarith [𝓘          , hb.1], hb.2⟩ htan
  have hcos_pos : ∀ θ ∈ Set.Ioo (0 : ℝ) (Real.pi / 2), 0 < 𝒞        θ := fun θ hθ =>
    𝕵                       ⟨by linarith [𝓘          , hθ.1], hθ.2⟩
  have hrt_cos : ∀ θ ∈ Set.Ioo (0 : ℝ) (Real.pi / 2),
      𝒢         (1 + 𝓗        θ ^ 2) = (𝒞        θ)⁻¹ := by
    intro θ hθ
    have hc := hcos_pos θ hθ
    rw [𝕠                      ]
    have h1 : 1 + (𝒦        θ / 𝒞        θ) ^ 2 = ((𝒞        θ)⁻¹) ^ 2 := by
      field_simp [hc.ne']
      nlinarith [𝒶                      θ]
    rw [h1, 𝔎            (by positivity)]
  have hderiv : ∀ θ ∈ Set.Ioo (0 : ℝ) (Real.pi / 2),
      HasDerivWithinAt f (𝒞        θ)⁻¹ (Set.Ioo (0 : ℝ) (Real.pi / 2)) θ := by
    intro θ hθ
    have hc := hcos_pos θ hθ
    have h1 : HasDerivAt 𝓗        (𝒞        θ ^ 2)⁻¹ θ := by
      simpa [one_div] using 𝕪                   hc.ne'
    have h2 : HasDerivAt 𝔔           (𝒢         (1 + 𝓗        θ ^ 2))⁻¹ (𝓗        θ) :=
      𝕭                      (𝓗        θ)
    have h3 := h2.comp θ h1
    rw [hrt_cos θ hθ, inv_inv] at h3
    have hsimp : 𝒞        θ * (𝒞        θ ^ 2)⁻¹ = (𝒞        θ)⁻¹ := by
      field_simp [hc.ne']
    rw [hsimp] at h3
    exact h3.hasDerivWithinAt
  have hcov := 𝔲                                                       
    measurableSet_Ioo hderiv hinj
    (fun u => 𝒜              (((𝒥         u) ^ (2 * k + 1))⁻¹))
  have hpt : ∀ θ ∈ Set.Ioo (0 : ℝ) (Real.pi / 2),
      𝒜              |(𝒞        θ)⁻¹| * 𝒜              (((𝒥         (f θ)) ^ (2 * k + 1))⁻¹) =
        𝒜              (𝒞        θ ^ (2 * k)) := by
    intro θ hθ
    have hc := hcos_pos θ hθ
    rw [abs_of_pos (inv_pos.mpr hc), ← 𝒪                  (by positivity)]
    congr 1
    dsimp [f]
    rw [𝕲               , hrt_cos θ hθ, inv_pow, inv_inv, pow_succ]
    field_simp [hc.ne']
  have hint_oo : IntegrableOn (fun θ => 𝒞        θ ^ (2 * k)) (Set.Ioo 0 (Real.pi / 2)) volume :=
    ((by fun_prop : Continuous _).integrableOn_Icc).mono_set 𝓧                      
  have hnn_oo : 0 ≤ᵐ[volume.restrict (Set.Ioo (0 : ℝ) (Real.pi / 2))]
      fun θ => 𝒞        θ ^ (2 * k) :=
    𝒸                           (fun θ => by
      dsimp only; rw [pow_mul]; exact pow_nonneg (sq_nonneg _) k)
  calc 𝒜              ((Real.pi / 2) * (vQ k : ℝ))
      = 𝒜              (∫ θ in (0 : ℝ)..(Real.pi / 2), 𝒞        θ ^ (2 * k)) := by
        rw [integral_cos_even k]
    _ = 𝒜              (∫ θ in Set.Ioo (0 : ℝ) (Real.pi / 2), 𝒞        θ ^ (2 * k)) := by
        rw [intervalIntegral.integral_of_le (by positivity), 𝓁                                         ]
    _ = ∫⁻ θ in Set.Ioo (0 : ℝ) (Real.pi / 2), 𝒜              (𝒞        θ ^ (2 * k)) :=
        𝒵                                                 hint_oo hnn_oo
    _ = ∫⁻ θ in Set.Ioo (0 : ℝ) (Real.pi / 2),
          𝒜              |(𝒞        θ)⁻¹| * 𝒜              (((𝒥         (f θ)) ^ (2 * k + 1))⁻¹) :=
        𝒳                                    measurableSet_Ioo (fun θ hθ => (hpt θ hθ).symm)
    _ = ∫⁻ u in f '' Set.Ioo (0 : ℝ) (Real.pi / 2),
          𝒜              (((𝒥         u) ^ (2 * k + 1))⁻¹) := hcov.symm
    _ ≤ ∫⁻ u in Set.Ioi (0 : ℝ), 𝒜              (((𝒥         u) ^ (2 * k + 1))⁻¹) :=
        𝓪                                hsub

def aNat : ℕ → ℕ
  | 0 => 250000000
  | k + 1 => (aNat k * (2 * k + 1) * (2 * k + 3) * (2 * k + 1)) /
      ((2 * k + 4) * (2 * k + 4) * (2 * k + 2))

def sumNat : ℕ → ℕ → ℕ → ℕ
  | 0, _, acc => acc
  | n + 1, a, acc =>
    let k := 38 - (n + 1)
    sumNat n ((a * (2 * k + 1) * (2 * k + 3) * (2 * k + 1)) /
      ((2 * k + 4) * (2 * k + 4) * (2 * k + 2))) (acc + a)

private lemma aNat_le_term (k : ℕ) :
    (aNat k : ℚ) / 1000000000 ≤ cQ k * wQ k * vQ k := by
  induction k with
  | zero => norm_num [aNat, cQ, wQ, vQ]
  | succ k ih =>
    have hdiv : ((aNat (k + 1) : ℕ) : ℚ) *
        (((2 * k + 4) * (2 * k + 4) * (2 * k + 2) : ℕ) : ℚ) ≤
        ((aNat k * (2 * k + 1) * (2 * k + 3) * (2 * k + 1) : ℕ) : ℚ) := by
      exact_mod_cast Nat.div_mul_le_self (aNat k * (2 * k + 1) * (2 * k + 3) * (2 * k + 1))
        ((2 * k + 4) * (2 * k + 4) * (2 * k + 2))
    have hden_pos : (0 : ℚ) < ((2 * k + 4) * (2 * k + 4) * (2 * k + 2) : ℕ) := by positivity
    have hstep : (aNat (k + 1) : ℚ) / 1000000000 ≤
        ((aNat k : ℚ) / 1000000000) *
          (((2 * (k : ℚ) + 1) * (2 * (k : ℚ) + 3) * (2 * (k : ℚ) + 1)) /
            ((2 * (k : ℚ) + 4) * (2 * (k : ℚ) + 4) * (2 * (k : ℚ) + 2))) := by
      push_cast at hdiv hden_pos
      have h1 : (aNat (k + 1) : ℚ) ≤
          ((aNat k : ℚ) * (2 * (k : ℚ) + 1) * (2 * (k : ℚ) + 3) * (2 * (k : ℚ) + 1)) /
            ((2 * (k : ℚ) + 4) * (2 * (k : ℚ) + 4) * (2 * (k : ℚ) + 2)) :=
        (le_div_iff₀ hden_pos).mpr hdiv
      have h2 := div_le_div_of_nonneg_right h1 (by norm_num : (0 : ℚ) ≤ 1000000000)
      linarith [show ((aNat k : ℚ) * (2 * (k : ℚ) + 1) * (2 * (k : ℚ) + 3) * (2 * (k : ℚ) + 1)) /
            ((2 * (k : ℚ) + 4) * (2 * (k : ℚ) + 4) * (2 * (k : ℚ) + 2)) / 1000000000 =
          ((aNat k : ℚ) / 1000000000) *
            (((2 * (k : ℚ) + 1) * (2 * (k : ℚ) + 3) * (2 * (k : ℚ) + 1)) /
              ((2 * (k : ℚ) + 4) * (2 * (k : ℚ) + 4) * (2 * (k : ℚ) + 2))) by ring]
    have hfac_nn : (0 : ℚ) ≤
        ((2 * (k : ℚ) + 1) * (2 * (k : ℚ) + 3) * (2 * (k : ℚ) + 1)) /
          ((2 * (k : ℚ) + 4) * (2 * (k : ℚ) + 4) * (2 * (k : ℚ) + 2)) := by positivity
    have hmul := mul_le_mul_of_nonneg_right ih hfac_nn
    have hrhs : cQ (k + 1) * wQ (k + 1) * vQ (k + 1) =
        (cQ k * wQ k * vQ k) *
          (((2 * (k : ℚ) + 1) * (2 * (k : ℚ) + 3) * (2 * (k : ℚ) + 1)) /
            ((2 * (k : ℚ) + 4) * (2 * (k : ℚ) + 4) * (2 * (k : ℚ) + 2))) := by
      rw [cQ, wQ, vQ]
      have hd1 : (2 * (k : ℚ) + 4) ≠ 0 := by positivity
      have hd2 : (2 * (k : ℚ) + 2) ≠ 0 := by positivity
      field_simp [hd1, hd2]
    linarith

private lemma sumNat_eq (n : ℕ) (hn : n ≤ 38) (acc : ℕ) :
    sumNat n (aNat (38 - n)) acc = acc + ∑ j ∈ 𝒩            n, aNat (38 - n + j) := by
  induction n generalizing acc with
  | zero => simp [sumNat]
  | succ n ih =>
    have hn' : n ≤ 38 := by omega
    have hk : 38 - (n + 1) + 1 = 38 - n := by omega
    unfold sumNat
    dsimp only
    have ha : (aNat (38 - (n + 1)) * (2 * (38 - (n + 1)) + 1) * (2 * (38 - (n + 1)) + 3) *
        (2 * (38 - (n + 1)) + 1)) /
        ((2 * (38 - (n + 1)) + 4) * (2 * (38 - (n + 1)) + 4) * (2 * (38 - (n + 1)) + 2)) =
        aNat (38 - n) := by
      rw [← hk, aNat]
    rw [ha, ih hn', 𝔃                     ]
    have hidx : ∀ j : ℕ, 38 - n + j = 38 - (n + 1) + (j + 1) := fun j => by omega
    simp_rw [hidx, Nat.add_zero]
    omega

private lemma nat_sum38_ge : 91300000000000 ≤ 314159 * sumNat 38 250000000 0 := by decide

private lemma rational_sum38_ge :
    (913 / 1000 : ℚ) ≤ (314159 / 100000 : ℚ) * ∑ k ∈ 𝒩            38, cQ k * wQ k * vQ k := by
  have heq : ∑ k ∈ 𝒩            38, aNat k = sumNat 38 250000000 0 := by
    have h := sumNat_eq 38 le_rfl 0
    simpa [aNat] using h.symm
  have hle : ((∑ k ∈ 𝒩            38, aNat k : ℕ) : ℚ) / 1000000000 ≤
      ∑ k ∈ 𝒩            38, cQ k * wQ k * vQ k := by
    rw [𝔯           , 𝔡             ]
    exact 𝓃                 (fun k _ => aNat_le_term k)
  have hnat : (91300000000000 : ℚ) ≤ 314159 * ((∑ k ∈ 𝒩            38, aNat k : ℕ) : ℚ) := by
    rw [heq]
    exact_mod_cast nat_sum38_ge
  linarith

private lemma E2_one_ge_913 : 𝒜              (913 / 1000 : ℝ) ≤ E2 1 0 1 := by
  have hg1 : ∀ u v : ℝ, 0 < u →
      ∑ k ∈ 𝒩            38,
        (cQ k : ℝ) * 𝒦        v ^ (2 * (k + 1)) * ((𝒥         u) ^ (2 * k + 1))⁻¹ ≤
        gEll 1 u v := by
    intro u v hu
    have hcosh_pos : 0 < 𝒥         u := 𝕱             u
    have hcosh_ge1 : 1 ≤ 𝒥         u := 𝓴                u
    have hR_sq : ‖Phi ((u : ℂ) + (v : ℂ) * Complex.I) - 1 +
        Phi ((u : ℂ) + (v : ℂ) * Complex.I)‖ ^ 2 =
        𝒥         u ^ 2 - 𝒦        v ^ 2 := by
      have hd := elliptic_sq_diff 1 u v
      norm_num at hd
      linarith
    have hR : ‖Phi ((u : ℂ) + (v : ℂ) * Complex.I) - 1 +
        Phi ((u : ℂ) + (v : ℂ) * Complex.I)‖ =
        𝒢         (𝒥         u ^ 2 - 𝒦        v ^ 2) := by
      rw [← hR_sq, 𝔎            (norm_nonneg _)]
    have hg_eq : gEll 1 u v = 𝒥         u * (1 - 𝒢         (1 - 𝒦        v ^ 2 / 𝒥         u ^ 2)) := by
      unfold gEll
      norm_num
      rw [hR]
      have hfactor : 𝒥         u ^ 2 - 𝒦        v ^ 2 =
          𝒥         u ^ 2 * (1 - 𝒦        v ^ 2 / 𝒥         u ^ 2) := by
        field_simp [hcosh_pos.ne']
      rw [hfactor, 𝕢             (sq_nonneg _), 𝔎            hcosh_pos.le]
      ring
    rw [hg_eq]
    have hx0 : 0 ≤ 𝒦        v ^ 2 / 𝒥         u ^ 2 := by positivity
    have hx1 : 𝒦        v ^ 2 / 𝒥         u ^ 2 ≤ 1 := by
      rw [div_le_one (by positivity)]
      have hs : 𝒦        v ^ 2 ≤ 1 := 𝕦                  v
      nlinarith [hcosh_ge1, hs]
    have hpoly := catalan_poly_le_one_sub_sqrt 38 (by omega)
      (𝒦        v ^ 2 / 𝒥         u ^ 2) hx0 hx1
    have hmul := mul_le_mul_of_nonneg_left hpoly hcosh_pos.le
    rw [𝒻             ] at hmul
    refine le_trans ?_ hmul
    apply le_of_eq
    apply 𝒯                rfl
    intro k _
    rw [div_pow, ← pow_mul, ← pow_mul]
    have hpow : 𝒥         u * (𝒥         u ^ (2 * (k + 1)))⁻¹ =
        (𝒥         u ^ (2 * k + 1))⁻¹ := by
      rw [show 2 * (k + 1) = (2 * k + 1) + 1 by omega, pow_succ, mul_inv]
      field_simp [hcosh_pos.ne']
    have hring : (cQ k : ℝ) * 𝒦        v ^ (2 * (k + 1)) * (𝒥         u ^ (2 * k + 1))⁻¹ =
        𝒥         u * ((cQ k : ℝ) * (𝒦        v ^ (2 * (k + 1)) / 𝒥         u ^ (2 * (k + 1)))) := by
      rw [div_eq_mul_inv]
      linear_combination (cQ k : ℝ) * 𝒦        v ^ (2 * (k + 1)) * hpow.symm
    exact hring
  have hterm_int : ∀ k : ℕ,
      𝒜              (Real.pi ^ 2 * (cQ k * wQ k * vQ k : ℚ)) ≤
        ∫⁻ u in Set.Ioi (0 : ℝ), ∫⁻ v in Set.Ioo (0 : ℝ) (2 * Real.pi),
          𝒜              ((cQ k : ℝ) * 𝒦        v ^ (2 * (k + 1)) * ((𝒥         u) ^ (2 * k + 1))⁻¹) := by
    intro k
    have hc_nn : (0 : ℝ) ≤ (cQ k : ℝ) := by exact_mod_cast cQ_nonneg k
    have hpt : ∀ u v : ℝ,
        𝒜              ((cQ k : ℝ) * 𝒦        v ^ (2 * (k + 1)) * ((𝒥         u) ^ (2 * k + 1))⁻¹) =
        𝒜              (cQ k : ℝ) * 𝒜              (((𝒥         u) ^ (2 * k + 1))⁻¹) *
          𝒜              (𝒦        v ^ (2 * (k + 1))) := by
      intro u v
      have hs_nn : 0 ≤ 𝒦        v ^ (2 * (k + 1)) := by
        rw [pow_mul]; exact pow_nonneg (sq_nonneg _) _
      have hc_pos : 0 ≤ ((𝒥         u) ^ (2 * k + 1))⁻¹ := by positivity
      rw [← 𝒪                  hc_nn, ← 𝒪                  (mul_nonneg hc_nn hc_pos)]
      congr 1; ring
    simp_rw [hpt]
    have hsin_eq : ∫⁻ v in Set.Ioo (0 : ℝ) (2 * Real.pi),
        𝒜              (𝒦        v ^ (2 * (k + 1))) =
        𝒜              (2 * Real.pi * (wQ k : ℝ)) := by
      have hint : IntegrableOn (fun v => 𝒦        v ^ (2 * (k + 1)))
          (Set.Ioo 0 (2 * Real.pi)) volume :=
        ((by fun_prop : Continuous _).integrableOn_Icc).mono_set 𝓧                      
      have hnn : 0 ≤ᵐ[volume.restrict (Set.Ioo (0 : ℝ) (2 * Real.pi))]
          fun v => 𝒦        v ^ (2 * (k + 1)) :=
        𝒸                           fun v => by dsimp only; rw [pow_mul]; exact pow_nonneg (sq_nonneg _) _
      rw [← 𝒵                                                 hint hnn,
        ← 𝓁                                         ,
        ← intervalIntegral.integral_of_le (by positivity), integral_sin_even k]
    have hpull : ∀ u : ℝ,
        ∫⁻ v in Set.Ioo (0 : ℝ) (2 * Real.pi),
          𝒜              (cQ k : ℝ) * 𝒜              (((𝒥         u) ^ (2 * k + 1))⁻¹) *
            𝒜              (𝒦        v ^ (2 * (k + 1))) =
        (𝒜              (cQ k : ℝ) * 𝒜              (2 * Real.pi * (wQ k : ℝ))) *
          𝒜              (((𝒥         u) ^ (2 * k + 1))⁻¹) := by
      intro u
      rw [𝒰                                 _ (by fun_prop), hsin_eq]
      ring
    simp_rw [hpull]
    rw [𝒰                                 _ (by fun_prop)]
    have hw_nn : (0 : ℝ) ≤ (wQ k : ℝ) := by exact_mod_cast wQ_nonneg k
    have hv_nn : (0 : ℝ) ≤ (vQ k : ℝ) := by exact_mod_cast vQ_nonneg k
    have hprod_eq : 𝒜              (Real.pi ^ 2 * (cQ k * wQ k * vQ k : ℚ)) =
        (𝒜              (cQ k : ℝ) * 𝒜              (2 * Real.pi * (wQ k : ℝ))) *
          𝒜              ((Real.pi / 2) * (vQ k : ℝ)) := by
      rw [← 𝒪                  hc_nn,
        ← 𝒪                  (mul_nonneg hc_nn (by positivity))]
      congr 1
      push_cast
      ring
    rw [hprod_eq]
    gcongr
    exact lintegral_inv_cosh_odd_ge k
  have hsum_le : 𝒜              (Real.pi ^ 2 * (∑ k ∈ 𝒩            38, cQ k * wQ k * vQ k : ℚ)) ≤
      ∫⁻ u in Set.Ioi (0 : ℝ), ∫⁻ v in Set.Ioo (0 : ℝ) (2 * Real.pi),
        𝒜              (gEll 1 u v) := by
    have hcast : 𝒜              (Real.pi ^ 2 * (∑ k ∈ 𝒩            38, cQ k * wQ k * vQ k : ℚ)) =
        ∑ k ∈ 𝒩            38, 𝒜              (Real.pi ^ 2 * (cQ k * wQ k * vQ k : ℚ)) := by
      rw [𝔭           , 𝒻             , 𝒱                           ]
      intro k _
      have hqnn : 0 ≤ cQ k * wQ k * vQ k :=
        mul_nonneg (mul_nonneg (cQ_nonneg k) (wQ_nonneg k)) (vQ_nonneg k)
      have hR : (0 : ℝ) ≤ (cQ k * wQ k * vQ k : ℚ) := by exact_mod_cast hqnn
      positivity
    rw [hcast]
    calc ∑ k ∈ 𝒩            38, 𝒜              (Real.pi ^ 2 * (cQ k * wQ k * vQ k : ℚ))
        ≤ ∑ k ∈ 𝒩            38,
            ∫⁻ u in Set.Ioi (0 : ℝ), ∫⁻ v in Set.Ioo (0 : ℝ) (2 * Real.pi),
              𝒜              ((cQ k : ℝ) * 𝒦        v ^ (2 * (k + 1)) *
                ((𝒥         u) ^ (2 * k + 1))⁻¹) :=
          𝓃                 (fun k _ => hterm_int k)
      _ = ∫⁻ u in Set.Ioi (0 : ℝ), ∑ k ∈ 𝒩            38,
            ∫⁻ v in Set.Ioo (0 : ℝ) (2 * Real.pi),
              𝒜              ((cQ k : ℝ) * 𝒦        v ^ (2 * (k + 1)) *
                ((𝒥         u) ^ (2 * k + 1))⁻¹) := by
          rw [𝒷                                ]
          intro k _
          have hm : Measurable (fun p : ℝ × ℝ =>
              𝒜              ((cQ k : ℝ) * 𝒦        p.2 ^ (2 * (k + 1)) *
                ((𝒥         p.1) ^ (2 * k + 1))⁻¹)) := by fun_prop
          exact hm.lintegral_prod_right'
      _ = ∫⁻ u in Set.Ioi (0 : ℝ), ∫⁻ v in Set.Ioo (0 : ℝ) (2 * Real.pi),
            ∑ k ∈ 𝒩            38,
              𝒜              ((cQ k : ℝ) * 𝒦        v ^ (2 * (k + 1)) *
                ((𝒥         u) ^ (2 * k + 1))⁻¹) := by
          refine 𝒳                                    measurableSet_Ioi (fun u _ => ?_)
          rw [𝒷                                ]
          intro k _; fun_prop
      _ = ∫⁻ u in Set.Ioi (0 : ℝ), ∫⁻ v in Set.Ioo (0 : ℝ) (2 * Real.pi),
            𝒜              (∑ k ∈ 𝒩            38,
              (cQ k : ℝ) * 𝒦        v ^ (2 * (k + 1)) * ((𝒥         u) ^ (2 * k + 1))⁻¹) := by
          refine 𝒳                                    measurableSet_Ioi (fun u _ => ?_)
          refine 𝒳                                    measurableSet_Ioo (fun v _ => ?_)
          rw [𝒱                           ]
          intro k _
          have h1 : (0 : ℝ) ≤ (cQ k : ℝ) := by exact_mod_cast cQ_nonneg k
          have h2 : 0 ≤ 𝒦        v ^ (2 * (k + 1)) := by
            rw [pow_mul]; exact pow_nonneg (sq_nonneg _) _
          have h3 : 0 ≤ ((𝒥         u) ^ (2 * k + 1))⁻¹ := by positivity
          positivity
      _ ≤ ∫⁻ u in Set.Ioi (0 : ℝ), ∫⁻ v in Set.Ioo (0 : ℝ) (2 * Real.pi),
            𝒜              (gEll 1 u v) := by
          refine 𝓀                                measurableSet_Ioi (fun u hu => ?_)
          exact 𝓀                                measurableSet_Ioo
            (fun v _ => 𝒲                        (hg1 u v hu))
  have hpi_bound : (913 / 1000 : ℝ) ≤ Real.pi * (∑ k ∈ 𝒩            38, cQ k * wQ k * vQ k : ℚ) := by
    have hq : (913 / 1000 : ℝ) ≤ (314159 / 100000 : ℝ) *
        ((∑ k ∈ 𝒩            38, cQ k * wQ k * vQ k : ℚ) : ℝ) := by
      have h := Rat.cast_le (K := ℝ).mpr rational_sum38_ge
      simpa only [𝓱           , 𝔐           , 𝓾             ] using h
    have hpi : (314159 / 100000 : ℝ) ≤ Real.pi := by linarith [𝕨            ]
    have hsum_nn : (0 : ℝ) ≤ ((∑ k ∈ 𝒩            38, cQ k * wQ k * vQ k : ℚ) : ℝ) := by
      have : 0 ≤ (314159 / 100000 : ℝ) * ((∑ k ∈ 𝒩            38, cQ k * wQ k * vQ k : ℚ) : ℝ) := by
        linarith
      nlinarith
    exact hq.trans (mul_le_mul_of_nonneg_right hpi hsum_nn)
  have hdiv_pi : 𝒜              (Real.pi * (∑ k ∈ 𝒩            38, cQ k * wQ k * vQ k : ℚ)) =
      (𝒜              Real.pi)⁻¹ *
        𝒜              (Real.pi ^ 2 * (∑ k ∈ 𝒩            38, cQ k * wQ k * vQ k : ℚ)) := by
    rw [← 𝓺                         𝓘          , ← 𝒪                  (by positivity)]
    congr 1
    field_simp [𝓘.ne'          ]
  calc 𝒜              (913 / 1000 : ℝ)
      ≤ 𝒜              (Real.pi * (∑ k ∈ 𝒩            38, cQ k * wQ k * vQ k : ℚ)) :=
        𝒲                        hpi_bound
    _ = (𝒜              Real.pi)⁻¹ *
          𝒜              (Real.pi ^ 2 * (∑ k ∈ 𝒩            38, cQ k * wQ k * vQ k : ℚ)) :=
        hdiv_pi
    _ ≤ (𝒜              Real.pi)⁻¹ *
          ∫⁻ u in Set.Ioi (0 : ℝ), ∫⁻ v in Set.Ioo (0 : ℝ) (2 * Real.pi),
            𝒜              (gEll 1 u v) := by gcongr
    _ ≤ E2 1 0 1 := E2_ge_elliptic (by norm_num)

end PartTwoLowerBound

section MainAssembly

private lemma pairwise_energy_le {m : ℕ} (hm : 3 ≤ m) (ξ : Fin m → ℂ) (i j : Fin m) :
    let t : ℝ := ((m : ℝ) - 2) / 2
    𝒜              ((2 * t / (1 + t + 𝒢         t)) * ‖ξ i - ξ j‖) ≤
      (𝒜              Real.pi)⁻¹ * ∫⁻ z : ℂ, 𝒜             
        ((∑ k : Fin m, ‖1 / (z - ξ k)‖) - ‖∑ k : Fin m, 1 / (z - ξ k)‖) := by
  intro t
  by_cases hij : i = j
  · subst hij
    simp
  · have hmR : (0 : ℝ) < (m : ℝ) - 2 := by
      have : (3 : ℝ) ≤ m := 𝔴.mpr           hm
      linarith
    have ht : 0 < t := by dsimp [t]; linarith
    let S : Finset (Fin m) := (𝓔.erase           i).erase j
    have hi_not : i ∉ S := fun h => (𝓑.mp                (𝓑.mp                h).2).1 rfl
    have hj_not : j ∉ S := fun h => (𝓑.mp                h).1 rfl
    have hS_card : S.card = m - 2 := by
      dsimp [S]
      rw [𝓼                        (𝓑.mpr                ⟨Ne.symm hij, 𝓵               j⟩),
        𝓼                        (𝓵               i), 𝓦               , 𝓥               ]
      omega
    have hS_cardR : (S.card : ℝ) = (m : ℝ) - 2 := by
      rw [hS_card, Nat.cast_sub (by omega)]
      norm_num
    have huniv_eq : (𝓔           : Finset (Fin m)) = insert i (insert j S) := by
      ext k
      simp only [S, 𝓵              , 𝕚                , 𝓑               , true_iff]
      tauto
    have hpt : ∀ z : ℂ,
        (((m : ℝ) - 2)⁻¹ * ∑ k ∈ S, (f2 t (ξ i) (ξ k) z + f2 t (ξ j) (ξ k) z)) ≤
          (∑ k : Fin m, ‖1 / (z - ξ k)‖) - ‖∑ k : Fin m, 1 / (z - ξ k)‖ := by
      intro z
      let w : Fin m → ℂ := fun k => 1 / (z - ξ k)
      have hsum_w : (∑ k : Fin m, w k) =
          (((m : ℝ) - 2 : ℝ)⁻¹ : ℂ) * ∑ k ∈ S, ((w i + (t : ℂ) * w k) + (w j + (t : ℂ) * w k)) := by
        have h1 : (∑ k : Fin m, w k) = w i + w j + ∑ k ∈ S, w k := by
          rw [huniv_eq, 𝓣                 (by simp [hij, hi_not]), 𝓣                 hj_not]
          ring
        have h2 : (∑ k ∈ S, ((w i + (t : ℂ) * w k) + (w j + (t : ℂ) * w k))) =
            ((S.card : ℂ)) * (w i + w j) + (2 * (t : ℂ)) * ∑ k ∈ S, w k := by
          have : ∀ k ∈ S, (w i + (t : ℂ) * w k) + (w j + (t : ℂ) * w k) =
              (w i + w j) + (2 * (t : ℂ)) * w k := fun k _ => by ring
          rw [𝒯                rfl this, 𝓎                     , 𝓇               , nsmul_eq_mul,
            ← 𝒻             ]
        have hSC : (S.card : ℂ) = ((m : ℝ) - 2 : ℝ) := by exact_mod_cast hS_cardR
        have h2t : (2 * (t : ℂ)) = ((m : ℝ) - 2 : ℝ) := by
          dsimp [t]; push_cast; ring
        have hmC : (((m : ℝ) - 2 : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hmR.ne'
        rw [h1, h2, hSC, h2t]
        field_simp [hmC]
      have hnorm_le : ‖∑ k : Fin m, w k‖ ≤
          ((m : ℝ) - 2)⁻¹ * ∑ k ∈ S, (‖w i + (t : ℂ) * w k‖ + ‖w j + (t : ℂ) * w k‖) := by
        rw [hsum_w, norm_mul, norm_inv, 𝓢                , 𝓠                   hmR.le]
        apply mul_le_mul_of_nonneg_left _ (inv_nonneg.mpr hmR.le)
        calc ‖∑ k ∈ S, ((w i + (t : ℂ) * w k) + (w j + (t : ℂ) * w k))‖
            ≤ ∑ k ∈ S, ‖(w i + (t : ℂ) * w k) + (w j + (t : ℂ) * w k)‖ := norm_sum_le _ _
          _ ≤ ∑ k ∈ S, (‖w i + (t : ℂ) * w k‖ + ‖w j + (t : ℂ) * w k‖) :=
              𝓃                 (fun k _ => norm_add_le _ _)
      have hsum_norm : (∑ k : Fin m, ‖w k‖) =
          ((m : ℝ) - 2)⁻¹ * ∑ k ∈ S, ((‖w i‖ + t * ‖w k‖) + (‖w j‖ + t * ‖w k‖)) := by
        have h1 : (∑ k : Fin m, ‖w k‖) = ‖w i‖ + ‖w j‖ + ∑ k ∈ S, ‖w k‖ := by
          rw [huniv_eq, 𝓣                 (by simp [hij, hi_not]), 𝓣                 hj_not]
          ring
        have h2 : (∑ k ∈ S, ((‖w i‖ + t * ‖w k‖) + (‖w j‖ + t * ‖w k‖))) =
            (S.card : ℝ) * (‖w i‖ + ‖w j‖) + (2 * t) * ∑ k ∈ S, ‖w k‖ := by
          have : ∀ k ∈ S, (‖w i‖ + t * ‖w k‖) + (‖w j‖ + t * ‖w k‖) =
              (‖w i‖ + ‖w j‖) + (2 * t) * ‖w k‖ := fun k _ => by ring
          rw [𝒯                rfl this, 𝓎                     , 𝓇               , nsmul_eq_mul,
            ← 𝒻             ]
        rw [h1, h2, hS_cardR]
        have h2t : 2 * t = (m : ℝ) - 2 := by dsimp [t]; ring
        rw [h2t]
        field_simp [hmR.ne']
      have hsub : ((m : ℝ) - 2)⁻¹ * ∑ k ∈ S, (f2 t (ξ i) (ξ k) z + f2 t (ξ j) (ξ k) z) =
          (∑ k : Fin m, ‖w k‖) -
            ((m : ℝ) - 2)⁻¹ * ∑ k ∈ S, (‖w i + (t : ℂ) * w k‖ + ‖w j + (t : ℂ) * w k‖) := by
        rw [hsum_norm, ← mul_sub, ← 𝓍                     ]
        congr 1
        apply 𝒯                rfl
        intro k _
        unfold f2; dsimp [w]; ring
      linarith
    have hint_le : 𝒜              ((m : ℝ) - 2)⁻¹ *
        ∑ k ∈ S, (E2 t (ξ i) (ξ k) + E2 t (ξ j) (ξ k)) ≤
        (𝒜              Real.pi)⁻¹ * ∫⁻ z : ℂ, 𝒜             
          ((∑ k : Fin m, ‖1 / (z - ξ k)‖) - ‖∑ k : Fin m, 1 / (z - ξ k)‖) := by
      have hpull : 𝒜              ((m : ℝ) - 2)⁻¹ *
          ∑ k ∈ S, (E2 t (ξ i) (ξ k) + E2 t (ξ j) (ξ k)) =
          (𝒜              Real.pi)⁻¹ * ∫⁻ z : ℂ, 𝒜             
            (((m : ℝ) - 2)⁻¹ * ∑ k ∈ S, (f2 t (ξ i) (ξ k) z + f2 t (ξ j) (ξ k) z)) := by
        have hsum_in : ∀ z : ℂ,
            𝒜              (((m : ℝ) - 2)⁻¹ * ∑ k ∈ S, (f2 t (ξ i) (ξ k) z + f2 t (ξ j) (ξ k) z)) =
            𝒜              ((m : ℝ) - 2)⁻¹ * ∑ k ∈ S,
              (𝒜              (f2 t (ξ i) (ξ k) z) + 𝒜              (f2 t (ξ j) (ξ k) z)) := by
          intro z
          rw [𝒪                  (inv_nonneg.mpr hmR.le),
            𝒱                            (fun k _ =>
              add_nonneg (f2_nonneg ht.le _ _ _) (f2_nonneg ht.le _ _ _))]
          congr 1
          apply 𝒯                rfl
          intro k _
          exact 𝔑                  (f2_nonneg ht.le _ _ _) (f2_nonneg ht.le _ _ _)
        simp_rw [hsum_in]
        have hmeas_sum : Measurable (fun z : ℂ =>
            ∑ k ∈ S, (𝒜              (f2 t (ξ i) (ξ k) z) + 𝒜              (f2 t (ξ j) (ξ k) z))) := by
          refine 𝓐                     S (fun k _ => ?_)
          exact ((measurable_f2 t (ξ i) (ξ k)).ennreal_ofReal).add
            ((measurable_f2 t (ξ j) (ξ k)).ennreal_ofReal)
        have hsum_int : ∫⁻ z : ℂ, ∑ k ∈ S,
            (𝒜              (f2 t (ξ i) (ξ k) z) + 𝒜              (f2 t (ξ j) (ξ k) z)) =
            ∑ k ∈ S, ∫⁻ z : ℂ,
              (𝒜              (f2 t (ξ i) (ξ k) z) + 𝒜              (f2 t (ξ j) (ξ k) z)) :=
          𝒷                                 S (fun k _ => by unfold f2; fun_prop)
        rw [𝒰                                 _ hmeas_sum, hsum_int]
        simp_rw [𝔳                                ((measurable_f2 t _ _).ennreal_ofReal)]
        unfold E2
        have hfactor : ∑ k ∈ S,
            (((𝒜              Real.pi)⁻¹ * ∫⁻ z : ℂ, 𝒜              (f2 t (ξ i) (ξ k) z)) +
             ((𝒜              Real.pi)⁻¹ * ∫⁻ z : ℂ, 𝒜              (f2 t (ξ j) (ξ k) z))) =
            (𝒜              Real.pi)⁻¹ * ∑ k ∈ S,
              ((∫⁻ z : ℂ, 𝒜              (f2 t (ξ i) (ξ k) z)) +
               (∫⁻ z : ℂ, 𝒜              (f2 t (ξ j) (ξ k) z))) := by
          rw [𝒻             ]
          apply 𝒯                rfl
          intro k _; ring
        rw [hfactor]
        ring
      rw [hpull]
      exact mul_le_mul' le_rfl (𝓫                            fun z => 𝒲                        (hpt z))
    have htri_sum : ‖ξ i - ξ j‖ ≤ ((m : ℝ) - 2)⁻¹ * ∑ k ∈ S, (‖ξ k - ξ i‖ + ‖ξ k - ξ j‖) := by
      have h1 : ∀ k ∈ S, ‖ξ i - ξ j‖ ≤ ‖ξ k - ξ i‖ + ‖ξ k - ξ j‖ := by
        intro k _
        calc ‖ξ i - ξ j‖ = ‖(ξ i - ξ k) + (ξ k - ξ j)‖ := by ring_nf
          _ ≤ ‖ξ i - ξ k‖ + ‖ξ k - ξ j‖ := norm_add_le _ _
          _ = ‖ξ k - ξ i‖ + ‖ξ k - ξ j‖ := by rw [norm_sub_rev]
      have h2 := 𝓃                 h1
      rw [𝓇               , nsmul_eq_mul, hS_cardR] at h2
      rw [le_inv_mul_iff₀ hmR]
      linarith
    have hchain : 𝒜              ((2 * t / (1 + t + 𝒢         t)) * ‖ξ i - ξ j‖) ≤
        𝒜              ((m : ℝ) - 2)⁻¹ * ∑ k ∈ S, (E2 t (ξ i) (ξ k) + E2 t (ξ j) (ξ k)) := by
      have hscale : ∑ k ∈ S, (E2 t (ξ i) (ξ k) + E2 t (ξ j) (ξ k)) =
          𝒜              (∑ k ∈ S, (‖ξ k - ξ i‖ + ‖ξ k - ξ j‖)) * E2 t 0 1 := by
        have hstep1 : ∑ k ∈ S, (E2 t (ξ i) (ξ k) + E2 t (ξ j) (ξ k)) =
            ∑ k ∈ S, (𝒜              (‖ξ k - ξ i‖ + ‖ξ k - ξ j‖) * E2 t 0 1) := by
          apply 𝒯                rfl
          intro k _
          rw [E2_scale ht.le (ξ i) (ξ k), E2_scale ht.le (ξ j) (ξ k), ← add_mul,
            ← 𝔑                  (norm_nonneg _) (norm_nonneg _)]
        rw [hstep1, ← 𝓹             ,
          𝒱                            (fun k _ => add_nonneg (norm_nonneg _) (norm_nonneg _))]
      rw [hscale, ← mul_assoc, ← 𝒪                  (inv_nonneg.mpr hmR.le)]
      calc 𝒜              ((2 * t / (1 + t + 𝒢         t)) * ‖ξ i - ξ j‖)
          = 𝒜              ‖ξ i - ξ j‖ * 𝒜              (2 * t / (1 + t + 𝒢         t)) := by
            rw [mul_comm, 𝒪                  (norm_nonneg _)]
        _ ≤ 𝒜              (((m : ℝ) - 2)⁻¹ * ∑ k ∈ S, (‖ξ k - ξ i‖ + ‖ξ k - ξ j‖)) *
              E2 t 0 1 :=
            mul_le_mul' (𝒲                        htri_sum) (E2_ge_formula ht)
    exact hchain.trans hint_le

private lemma l1_energy_le {m : ℕ} (hm : 3 ≤ m) (ξ : Fin m → ℂ) (hzero : (∑ j : Fin m, ξ j) = 0) :
    𝒜              ((913 / 1000 : ℝ) * ∑ j : Fin m, ‖ξ j‖) ≤
      2 * ((𝒜              Real.pi)⁻¹ * ∫⁻ z : ℂ, 𝒜             
        ((∑ j : Fin m, ‖1 / (z - ξ j)‖) - ‖∑ j : Fin m, 1 / (z - ξ j)‖)) := by
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (by omega)
  have hpt : ∀ z : ℂ,
      ((m : ℝ)⁻¹ * ∑ i : Fin m, ∑ j : Fin m, f2 1 (ξ i) (ξ j) z) ≤
        2 * ((∑ j : Fin m, ‖1 / (z - ξ j)‖) - ‖∑ j : Fin m, 1 / (z - ξ j)‖) := by
    intro z
    let w : Fin m → ℂ := fun k => 1 / (z - ξ k)
    have hsum_w : (∑ i : Fin m, ∑ j : Fin m, (w i + w j)) = (2 * (m : ℂ)) * ∑ k : Fin m, w k := by
      simp_rw [𝓎                     , 𝓇               , 𝓦               , 𝓥               ,
        nsmul_eq_mul]
      rw [← 𝒻             ]
      ring
    have hsum_norm : (∑ i : Fin m, ∑ j : Fin m, (‖w i‖ + ‖w j‖)) =
        (2 * (m : ℝ)) * ∑ k : Fin m, ‖w k‖ := by
      simp_rw [𝓎                     , 𝓇               , 𝓦               , 𝓥               ,
        nsmul_eq_mul]
      rw [← 𝒻             ]
      ring
    have hnorm_le : (2 * (m : ℝ)) * ‖∑ k : Fin m, w k‖ ≤
        ∑ i : Fin m, ∑ j : Fin m, ‖w i + w j‖ := by
      calc (2 * (m : ℝ)) * ‖∑ k : Fin m, w k‖
          = ‖(2 * (m : ℂ)) * ∑ k : Fin m, w k‖ := by
            rw [norm_mul, show (2 * (m : ℂ)) = ((2 * (m : ℝ) : ℝ) : ℂ) by push_cast; ring,
              𝓢                , 𝓠                   (by positivity)]
        _ = ‖∑ i : Fin m, ∑ j : Fin m, (w i + w j)‖ := by rw [hsum_w]
        _ ≤ ∑ i : Fin m, ‖∑ j : Fin m, (w i + w j)‖ := norm_sum_le _ _
        _ ≤ ∑ i : Fin m, ∑ j : Fin m, ‖w i + w j‖ :=
            𝓃                 (fun i _ => norm_sum_le _ _)
    have hsub : (∑ i : Fin m, ∑ j : Fin m, f2 1 (ξ i) (ξ j) z) =
        (2 * (m : ℝ)) * (∑ k : Fin m, ‖w k‖) - ∑ i : Fin m, ∑ j : Fin m, ‖w i + w j‖ := by
      rw [← hsum_norm, ← 𝓍                     ]
      apply 𝒯                rfl
      intro i _
      rw [← 𝓍                     ]
      apply 𝒯                rfl
      intro j _
      unfold f2; dsimp [w]; simp
    rw [hsub]
    have hmul : (m : ℝ)⁻¹ * ((2 * (m : ℝ)) * (∑ k : Fin m, ‖w k‖) -
        ∑ i : Fin m, ∑ j : Fin m, ‖w i + w j‖) ≤
        (m : ℝ)⁻¹ * ((2 * (m : ℝ)) * (∑ k : Fin m, ‖w k‖) -
          (2 * (m : ℝ)) * ‖∑ k : Fin m, w k‖) := by
      apply mul_le_mul_of_nonneg_left (by linarith) (inv_nonneg.mpr hm_pos.le)
    have hsimp : (m : ℝ)⁻¹ * ((2 * (m : ℝ)) * (∑ k : Fin m, ‖w k‖) -
        (2 * (m : ℝ)) * ‖∑ k : Fin m, w k‖) =
        2 * ((∑ k : Fin m, ‖w k‖) - ‖∑ k : Fin m, w k‖) := by
      field_simp [hm_pos.ne']
    linarith
  have hsum_dist : (m : ℝ) * ∑ i : Fin m, ‖ξ i‖ ≤ ∑ i : Fin m, ∑ j : Fin m, ‖ξ j - ξ i‖ := by
    rw [𝒻             ]
    apply 𝓃                
    intro i _
    calc (m : ℝ) * ‖ξ i‖ = ‖((m : ℂ)) * (-ξ i)‖ := by
          rw [norm_mul, norm_neg, 𝕁                   ]
      _ = ‖∑ j : Fin m, (ξ j - ξ i)‖ := by
          rw [𝓍                     , hzero, zero_sub, 𝓇               , 𝓦               ,
            𝓥               , nsmul_eq_mul]
          ring_nf
      _ ≤ ∑ j : Fin m, ‖ξ j - ξ i‖ := norm_sum_le _ _
  have hdist_div : (∑ i : Fin m, ‖ξ i‖) ≤ (m : ℝ)⁻¹ * ∑ i : Fin m, ∑ j : Fin m, ‖ξ j - ξ i‖ := by
    rw [le_inv_mul_iff₀ hm_pos]
    linarith
  have hpull : 𝒜              (m : ℝ)⁻¹ * ∑ i : Fin m, ∑ j : Fin m, E2 1 (ξ i) (ξ j) =
      (𝒜              Real.pi)⁻¹ * ∫⁻ z : ℂ, 𝒜             
        ((m : ℝ)⁻¹ * ∑ i : Fin m, ∑ j : Fin m, f2 1 (ξ i) (ξ j) z) := by
    have hsum_in : ∀ z : ℂ,
        𝒜              ((m : ℝ)⁻¹ * ∑ i : Fin m, ∑ j : Fin m, f2 1 (ξ i) (ξ j) z) =
        𝒜              (m : ℝ)⁻¹ * ∑ i : Fin m, ∑ j : Fin m, 𝒜              (f2 1 (ξ i) (ξ j) z) := by
      intro z
      rw [𝒪                  (inv_nonneg.mpr hm_pos.le),
        𝒱                            (fun i _ =>
          𝓌                 (fun j _ => f2_nonneg (by norm_num) _ _ _))]
      congr 1
      apply 𝒯                rfl
      intro i _
      exact 𝒱                            (fun j _ => f2_nonneg (by norm_num) _ _ _)
    simp_rw [hsum_in]
    rw [𝒰                                 _ (𝓐                     𝓔           fun i _ =>
        𝓐                     𝓔           fun j _ => (measurable_f2 1 (ξ i) (ξ j)).ennreal_ofReal),
      𝒷                                 𝓔           (fun i _ =>
        𝓐                     𝓔           fun j _ => (measurable_f2 1 (ξ i) (ξ j)).ennreal_ofReal)]
    simp_rw [𝒷                                 𝓔           (fun j _ =>
      (measurable_f2 1 _ _).ennreal_ofReal)]
    unfold E2
    simp_rw [← 𝒻             ]
    ring
  have hscale : 𝒜              (m : ℝ)⁻¹ * ∑ i : Fin m, ∑ j : Fin m, E2 1 (ξ i) (ξ j) =
      𝒜              ((m : ℝ)⁻¹ * ∑ i : Fin m, ∑ j : Fin m, ‖ξ j - ξ i‖) * E2 1 0 1 := by
    have hstep1 : ∑ i : Fin m, ∑ j : Fin m, E2 1 (ξ i) (ξ j) =
        ∑ i : Fin m, ∑ j : Fin m, (𝒜              ‖ξ j - ξ i‖ * E2 1 0 1) := by
      apply 𝒯                rfl
      intro i _
      apply 𝒯                rfl
      intro j _
      exact E2_scale (by norm_num) (ξ i) (ξ j)
    rw [hstep1]
    simp_rw [← 𝓹             ]
    rw [← mul_assoc]
    congr 1
    have hsum_ofReal : (∑ i : Fin m, ∑ j : Fin m, 𝒜              ‖ξ j - ξ i‖) =
        𝒜              (∑ i : Fin m, ∑ j : Fin m, ‖ξ j - ξ i‖) := by
      rw [𝒱                            (fun i _ =>
        𝓌                 (fun j _ => norm_nonneg _))]
      apply 𝒯                rfl
      intro i _
      exact (𝒱                            (fun j _ => norm_nonneg _)).symm
    rw [hsum_ofReal, ← 𝒪                  (inv_nonneg.mpr hm_pos.le)]
  have htwo : 2 * ((𝒜              Real.pi)⁻¹ * ∫⁻ z : ℂ, 𝒜             
        ((∑ j : Fin m, ‖1 / (z - ξ j)‖) - ‖∑ j : Fin m, 1 / (z - ξ j)‖)) =
      (𝒜              Real.pi)⁻¹ * ∫⁻ z : ℂ, 𝒜             
        (2 * ((∑ j : Fin m, ‖1 / (z - ξ j)‖) - ‖∑ j : Fin m, 1 / (z - ξ j)‖)) := by
    have h2eq : (2 : ℝ≥0∞) = 𝒜              (2 : ℝ) := by norm_num
    rw [h2eq, ← mul_assoc, mul_comm (𝒜              (2 : ℝ)), mul_assoc]
    congr 1
    rw [← 𝒰                                 _ (by
      apply Measurable.ennreal_ofReal
      fun_prop)]
    congr 1; funext z
    exact (𝒪                  (by norm_num : (0 : ℝ) ≤ 2)).symm
  calc 𝒜              ((913 / 1000 : ℝ) * ∑ j : Fin m, ‖ξ j‖)
      = 𝒜              (∑ j : Fin m, ‖ξ j‖) * 𝒜              (913 / 1000 : ℝ) := by
        rw [mul_comm, 𝒪                  (𝓌                 fun _ _ => norm_nonneg _)]
    _ ≤ 𝒜              ((m : ℝ)⁻¹ * ∑ i : Fin m, ∑ j : Fin m, ‖ξ j - ξ i‖) * E2 1 0 1 :=
        mul_le_mul' (𝒲                        hdist_div) E2_one_ge_913
    _ = (𝒜              Real.pi)⁻¹ * ∫⁻ z : ℂ, 𝒜             
          ((m : ℝ)⁻¹ * ∑ i : Fin m, ∑ j : Fin m, f2 1 (ξ i) (ξ j) z) := by
        rw [← hscale, hpull]
    _ ≤ (𝒜              Real.pi)⁻¹ * ∫⁻ z : ℂ, 𝒜             
          (2 * ((∑ j : Fin m, ‖1 / (z - ξ j)‖) - ‖∑ j : Fin m, 1 / (z - ξ j)‖)) :=
        mul_le_mul' le_rfl (𝓫                            fun z => 𝒲                        (hpt z))
    _ = 2 * ((𝒜              Real.pi)⁻¹ * ∫⁻ z : ℂ, 𝒜             
          ((∑ j : Fin m, ‖1 / (z - ξ j)‖) - ‖∑ j : Fin m, 1 / (z - ξ j)‖)) := htwo.symm

end MainAssembly

end Erdos114H2Proof

theorem OMA.solution : OMA.R_Erdos114_erdos_114_R1_H2_R1_H2_R1.H2 := by
  intro m hm ξ hzero hfin
  set E : ENNReal := (𝒜              Real.pi)⁻¹ * ∫⁻ z : ℂ, 𝒜             
    ((∑ j : Fin m, ‖1 / (z - ξ j)‖) - ‖∑ j : Fin m, 1 / (z - ξ j)‖)
  constructor
  · intro i j
    have h1 := Erdos114H2Proof.pairwise_energy_le hm ξ i j
    have hnn : 0 ≤ (2 * (((m : ℝ) - 2) / 2) /
        (1 + ((m : ℝ) - 2) / 2 + 𝒢         (((m : ℝ) - 2) / 2))) * ‖ξ i - ξ j‖ := by
      have hm3 : (3 : ℝ) ≤ m := 𝔴.mpr           hm
      have ht : 0 ≤ ((m : ℝ) - 2) / 2 := by linarith
      have hsr : 0 ≤ 𝒢         (((m : ℝ) - 2) / 2) := 𝓳                _
      have hden : 0 < 1 + ((m : ℝ) - 2) / 2 + 𝒢         (((m : ℝ) - 2) / 2) := by linarith
      exact mul_nonneg (div_nonneg (by linarith) hden.le) (norm_nonneg _)
    have hto := 𝔏                   hfin.ne h1
    rwa [𝔄                     hnn] at hto
  · have h2 := Erdos114H2Proof.l1_energy_le hm ξ hzero
    have h2fin : (2 : ENNReal) * E ≠ ⊤ := 𝔶                  (by norm_num) hfin.ne
    have hto := 𝔏                   h2fin h2
    have hnn : 0 ≤ (913 / 1000 : ℝ) * ∑ j : Fin m, ‖ξ j‖ :=
      mul_nonneg (by norm_num) (𝓌                 fun _ _ => norm_nonneg _)
    rw [𝔄                     hnn, 𝔵                 , show (2 : ENNReal).toReal = 2 by norm_num] at hto
    exact hto
