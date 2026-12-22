import OMAStatements.S_mo_513723
import Mathlib
open Complex renaming Gamma → 𝒯,exp → 𝒲,norm_real → 𝒶,cos → 𝒿,tan → 𝓉,normSq → 𝓌,mul_re → 𝓔,normSq_eq_norm_sq → 𝓗,mem_slitPlane_iff → 𝓘,ofRealCLM → 𝓙,log → 𝓢,ofReal_log → 𝓩,ofReal_re → 𝓭,ofReal_im → 𝓮,Gamma_ne_zero_of_re_pos → 𝓲,norm_exp → 𝓳,hasDerivAt_log → 𝓺,abs_re_le_norm → 𝓻,normSq_apply → 𝓿,ofReal_sub → 𝔄,ofReal_mul → 𝔅,zero_re → 𝔍,sub_re → 𝔏,neg_re → 𝔐,neg_im → 𝔑,zero_cpow → 𝔣,tan_ofReal_re → 𝔤,tan_eq_sin_div_cos → 𝔥,tan_arg → 𝔦,sub_im → 𝔧,sin → 𝔨,real_smul → 𝔩,reCLM → 𝔪,one_re → 𝔫,ofReal_tsum → 𝔬,ofReal_sum → 𝔭,ofReal_pow → 𝔮,ofReal_one → 𝔯,ofReal_neg → 𝔰,ofReal_natCast → 𝔲,ofReal_injective → 𝔳,ofReal_exp → 𝔴,ofReal_div → 𝔵,ofReal_cos → 𝔶,norm_natCast → 𝔷,norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le → 𝔸,norm_exp_sub_sum_le_norm_mul_exp → 𝔹,norm_def → 𝔾,norm_cpow_eq_rpow_re_of_pos → 𝕀,norm_I → 𝕁,neg_pi_lt_arg → 𝕂,log_re → 𝕃,log_im → 𝕄,isometry_ofReal → 𝕆,integral_cpow_mul_exp_neg_mul_Ioi → 𝕊,hasDerivAt_tan → 𝕌,hasDerivAt_cos → 𝕍,exp_add → 𝕎,differentiable_exp → 𝕏,cpow_def_of_ne_zero → 𝕐,continuous_re → 𝕒,continuous_ofReal_cpow_const → 𝕓,continuous_ofReal → 𝕔,arg_le_pi → 𝕕,analyticAt_cos → 𝕖,add_re → 𝕗,abs_arg_lt_pi_div_two_iff → 𝕘
open Finset renaming range → 𝒥,sum_congr → 𝒰,Ico → 𝒻,sum_range_succ → 𝓁,Icc → 𝓃,mul_sum → 𝓅,mem_Icc → 𝓆,mem_range → 𝓇,mem_Ico → 𝓖,abs_sum_le_sum_abs → 𝓚,sum_le_sum → 𝓛,sum_sub_distrib → 𝓜,sum_mul → 𝓣,sum_subset → 𝓰,sum_nonneg → 𝓱,sum_eq_zero → 𝔇,range_mono → 𝔉,sum_apply → 𝔊,sum_map → 𝕚,sum_const → 𝕛,sum_comm → 𝕝,sum_add_distrib → 𝕞,sum_Ico_consecutive → 𝕟,range_zero → 𝕠,prod_range_succ → 𝕡,prod_empty → 𝕢,prod_const → 𝕣,mem_map → 𝕤,measurable_sum → 𝕥,card_univ → 𝕦
open Function renaming Even → 𝓈,comp_apply → 𝓥,support → 𝓯,comp_def → 𝔃,Odd → 𝔒,mem_support → 𝔡
open Nat renaming add_sub_cancel_left → 𝔀,cast_add → 𝔁,mul_le_mul_right → 𝔈,cast_nonneg → 𝔗,cast_zero → 𝔟
open Real renaming norm_eq_abs → 𝒜,exp → 𝒞,sqrt → 𝒢,pi_pos → 𝒦,Gamma → 𝒩,rpow_natCast → 𝒪,cos → 𝒬,sqrt_pos → 𝒱,exp_pos → 𝒴,arctan → 𝒵,cos_pos_of_mem_Ioo → 𝒷,rpow_add → 𝒸,exp_le_exp → 𝒹,sq_sqrt → 𝒽,rpow_def_of_pos → 𝒾,exp_add → 𝓀,sqrt_eq_rpow → 𝓂,sin_nonneg_of_nonneg_of_le_pi → 𝓋,tan → 𝓍,sqrt_le_sqrt → 𝓎,strictAntiOn_cos → 𝓏,rpow_nonneg → 𝓐,rpow_one → 𝓑,sin → 𝓒,log → 𝓓,dist_eq → 𝓠,rpow_pos_of_pos → 𝓦,fourier_real_eq_integral_exp_smul → 𝓧,sinc → 𝓨,rpow_two → 𝓪,rpow_sub → 𝓫,rpow_neg → 𝓬,cos_neg → 𝓴,sqrt_nonneg → 𝓵,pow_div_factorial_le_exp → 𝓶,arctan_tan → 𝓷,log_le_sub_one_of_pos → 𝓸,arctan_lt_pi_div_two → 𝓹,sqrt_one → 𝓼,rpow_mul → 𝓽,exp_zero → 𝓾,Gamma_pos_of_pos → 𝔂,sqrt_lt_sqrt → 𝔎,exp_lt_exp → 𝔔,cos_le_one → 𝔖,sqrt_mul → 𝔘,mul_rpow → 𝔙,cos_zero → 𝔚,sqrt_sq → 𝔛,log_neg → 𝔜,log_inv → 𝔞,tsum_eq_tsum_fourier_of_rpow_decay_of_summable → 𝕨,tan_arctan → 𝕩,summable_abs_int_rpow → 𝕪,strictMonoOn_tan → 𝕫,sqrt_div → 𝕬,sinc_of_ne_zero → 𝕭,sinc_eq_dslope → 𝕮,sin_le → 𝕯,rpow_neg_one → 𝕰,rpow_neg_eq_inv_rpow → 𝕱,rpow_le_rpow_of_nonpos → 𝕲,rpow_le_one → 𝕳,rpow_add_one → 𝕴,one_sub_sq_div_two_le_cos → 𝕵,log_exp → 𝕶,hasSum_arctan → 𝕷,hasDerivAt_tan_of_mem_Ioo → 𝕸,hasDerivAt_sqrt → 𝕹,hasDerivAt_arctan → 𝕺,fourier_iteratedDeriv → 𝕻,fourierChar → 𝕼,exp_neg → 𝕽,exp_ne_zero → 𝕾,exp_log → 𝕿,exp_le_one_iff → 𝖀,cos_sq_arctan → 𝖁,cos_pi_div_two_sub → 𝖂,cos_le_one_sub_mul_cos_sq → 𝖃,cos_arctan → 𝖄,continuous_fourierChar → 𝖅,arctan_strictMono → 𝖆,arctan_pos → 𝖇,arctan_nonneg → 𝖈,arctan_mem_Ioo → 𝖉,analyticAt_sin → 𝖊,add_one_le_exp → 𝖋,abs_sin_le_abs → 𝖌,Gamma_mul_Gamma_add_half → 𝖍,Gamma_add_one → 𝖎


/-!
# All-order expansion of the trigonometric power sum

John C posed the problem on MathOverflow 513723. The exact statement is
strickvl's formulation in pull request 124557. The proof uses the Laplace
transform of the Gamma density, Parseval, and a cut-off Poisson estimate.
It derives the reciprocal-Gamma cosine integral internally and controls the
central and endpoint error terms at every requested order.
-/

open Filter Set MeasureTheory
open scoped Topology

namespace CosinePowerAsymptotics

private noncomputable def gammaLaplaceTerm (a z : ℂ) (t : ℝ) : ℂ :=
  (t : ℂ) ^ (a - 1) * 𝒲           (-z * (t : ℂ))

private noncomputable def gammaLaplace (a z : ℂ) : ℂ :=
  ∫ t in Ioi (0 : ℝ), gammaLaplaceTerm a z t

private theorem integrableRealGammaWeight {s b : ℝ} (hs : -1 < s) (hb : 0 < b) :
    IntegrableOn (fun t : ℝ => t ^ s * 𝒞        (-(b * t))) (Ioi 0) := by
  simpa only [𝓑            , neg_mul] using integrableOn_rpow_mul_exp_neg_mul_rpow hs zero_lt_one hb

private theorem normGammaLaplaceTerm (a z : ℂ) {t : ℝ} (ht : 0 < t) :
    ‖gammaLaplaceTerm a z t‖ = t ^ (a.re - 1) * 𝒞        (-(z.re * t)) := by
  simp [gammaLaplaceTerm, 𝕀                                   ht,
    𝓳               , 𝓔             ]

private theorem integrableGammaLaplaceTerm {a z : ℂ} (ha : 0 < a.re) (hz : 0 < z.re) :
    IntegrableOn (gammaLaplaceTerm a z) (Ioi 0) := by
  apply (integrableRealGammaWeight (s := a.re - 1) (by linarith) hz).mono'
  · exact (show Measurable (gammaLaplaceTerm a z) by unfold gammaLaplaceTerm; fun_prop).aestronglyMeasurable
  · filter_upwards [self_mem_ae_restrict measurableSet_Ioi] with t ht
    exact (normGammaLaplaceTerm a z ht).le

private theorem differentiableGammaLaplace {a z : ℂ} (ha : 0 < a.re) (hz : 0 < z.re) :
    DifferentiableAt ℂ (gammaLaplace a) z := by
  let F' (w : ℂ) (t : ℝ) : ℂ := -(t : ℂ) * gammaLaplaceTerm a w t
  have hmeas (w : ℂ) : Measurable (gammaLaplaceTerm a w) := by unfold gammaLaplaceTerm; fun_prop
  have hm' : Measurable (F' z) := by unfold F' gammaLaplaceTerm; fun_prop
  let b := z.re / 2
  have hb : 0 < b := div_pos hz two_pos
  have boundIntegrable : IntegrableOn (fun t : ℝ => t ^ a.re * 𝒞        (-(b * t))) (Ioi 0) :=
    integrableRealGammaWeight (by linarith) hb
  have h := (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (μ := volume.restrict (Ioi (0 : ℝ))) (F := gammaLaplaceTerm a) (F' := F')
    (bound := fun t => t ^ a.re * 𝒞        (-(b * t)))
    (Metric.ball_mem_nhds z hb) (Eventually.of_forall fun w => (hmeas w).aestronglyMeasurable)
    (integrableGammaLaplaceTerm ha hz) hm'.aestronglyMeasurable ?_ boundIntegrable ?_).2
  · exact h.differentiableAt
  · filter_upwards [self_mem_ae_restrict measurableSet_Ioi] with t ht
    intro w hw
    have ht' : 0 < t := ht
    have hnorm : ‖w - z‖ < b := by simpa [dist_eq_norm] using hw
    have hdiff : |w.re - z.re| < b := by
      simpa only [𝔏             ] using (𝓻                      (w - z)).trans_lt hnorm
    have hw' : b ≤ w.re := by dsimp [b] at hdiff ⊢; linarith [(abs_lt.mp hdiff).1]
    unfold F'
    rw [norm_mul, norm_neg, 𝒶                , 𝒜               , abs_of_pos ht', normGammaLaplaceTerm _ _ ht']
    rw [← mul_assoc, mul_comm t, ← 𝕴                 ht'.ne']
    have hsum : a.re - 1 + 1 = a.re := by ring
    rw [hsum]
    exact mul_le_mul_of_nonneg_left (𝒹.mpr               (by nlinarith [mul_le_mul_of_nonneg_right hw' ht'.le]))
      (𝓐                ht'.le _)
  · exact Eventually.of_forall fun t w _ => by
      have h := (((hasDerivAt_id w).neg.mul_const (t : ℂ)).cexp).const_mul ((t : ℂ) ^ (a - 1))
      change HasDerivAt (fun w => gammaLaplaceTerm a w t)
        ((t : ℂ) ^ (a - 1) * (𝒲           (-w * (t : ℂ)) * (-1 * (t : ℂ)))) w at h
      change HasDerivAt (fun w => gammaLaplaceTerm a w t)
        (-(t : ℂ) * ((t : ℂ) ^ (a - 1) * 𝒲           (-w * (t : ℂ)))) w
      convert h using 1
      ring

theorem gamma_laplace_right_halfPlane {a z : ℂ} (ha : 0 < a.re) (hz : 0 < z.re) :
    gammaLaplace a z = 𝒲           (-a * 𝓢           z) * 𝒯             a := by
  let U := {w : ℂ | 0 < w.re}
  let G (w : ℂ) := 𝒲           (-a * 𝓢           w) * 𝒯             a
  have hU : IsOpen U := isOpen_lt continuous_const 𝕒                    
  have hconv : Convex ℝ U := convex_halfSpace_gt 𝔪.isLinear             0
  have haF : AnalyticOnNhd ℂ (gammaLaplace a) U :=
    (show DifferentiableOn ℂ (gammaLaplace a) U from fun w hw =>
      (differentiableGammaLaplace ha hw).differentiableWithinAt).analyticOnNhd hU
  have haG : AnalyticOnNhd ℂ G U := by
    apply DifferentiableOn.analyticOnNhd _ hU
    intro w hw
    have hlog := (𝓺                      (𝓘.mpr                         (Or.inl hw)))
    exact ((hlog.const_mul (-a)).cexp.mul_const (𝒯             a)).differentiableAt.differentiableWithinAt
  have heq (r : ℝ) (hr : 0 < r) : gammaLaplace a (r : ℂ) = G (r : ℂ) := by
    unfold gammaLaplace G
    have hh := 𝕊                                         ha hr
    rw [show (∫ t in Ioi (0 : ℝ), gammaLaplaceTerm a (r : ℂ) t) =
      ∫ t in Ioi (0 : ℝ), (t : ℂ) ^ (a - 1) * 𝒲           (-((r : ℂ) * (t : ℂ))) by
      simp [gammaLaplaceTerm, neg_mul]]
    rw [hh]
    congr 1
    have hcast : ((1 / r : ℝ) : ℂ) = 1 / (r : ℂ) := by push_cast; rfl
    rw [𝕐                           (one_div_ne_zero (Complex.ofReal_ne_zero.mpr hr.ne')),
      ← hcast, ← 𝓩                  (one_div_pos.mpr hr).le, one_div, 𝔞           ,
      𝔰                 , 𝓩                  hr.le]
    congr 1
    ring
  have hacc : (1 : ℂ) ∈ closure ({w | gammaLaplace a w = G w} \ {(1 : ℂ)}) := by
    rw [Metric.mem_closure_iff]
    intro e he
    let r : ℝ := 1 + e / 2
    have hr : 0 < r := by dsimp [r]; linarith
    have hr' : r ≠ 1 := by dsimp [r]; linarith
    refine ⟨(r : ℂ), ⟨heq r hr, ?_⟩, ?_⟩
    · simpa using hr'
    · show dist (1 : ℂ) (r : ℂ) < e
      rw [← 𝔯                 , 𝕆.dist_eq                      , 𝓠           ,
        abs_of_nonpos (by dsimp [r]; linarith)]
      dsimp [r]
      linarith
  exact haF.eqOn_of_preconnected_of_mem_closure haG hconv.isPreconnected
    (show (1 : ℂ) ∈ U by simp [U]) hacc hz

end CosinePowerAsymptotics
open scoped FourierTransform InnerProductSpace

namespace CosinePowerAsymptotics

private theorem parseval {f : ℝ → ℂ} (hc : Continuous f) (hf : Integrable f)
    (hh : Integrable (𝓕 f)) : (∫ x : ℝ, ‖𝓕 f x‖ ^ 2) = ∫ x : ℝ, ‖f x‖ ^ 2 := by
  have h := VectorFourier.integral_sesq_fourierIntegral_eq_neg_flip (innerSL ℂ)
    𝖅                           (innerSL ℝ).continuous₂ hf hh
  have hflip : (innerₛₗ ℝ : ℝ →ₗ[ℝ] ℝ →ₗ[ℝ] ℝ).flip = innerₛₗ ℝ := by
    apply LinearMap.ext₂
    intro x y
    exact real_inner_comm (x : ℝ) (y : ℝ)
  rw [hflip] at h
  change (∫ x : ℝ, ⟪𝓕 f x, 𝓕 f x⟫_ℂ) = ∫ x : ℝ, ⟪f x, 𝓕⁻ (𝓕 f) x⟫_ℂ at h
  rw [hc.fourierInv_fourier_eq hf hh] at h
  simp_rw [inner_self_eq_norm_sq_to_K, ← RCLike.ofReal_pow, integral_ofReal] at h
  exact 𝔳                        h

private noncomputable def gammaDensity (a : ℂ) : ℝ → ℂ :=
  (Ioi (0 : ℝ)).indicator (gammaLaplaceTerm a 1)

private theorem gammaDensity_continuous {a : ℂ} (ha : 1 < a.re) : Continuous (gammaDensity a) := by
  have ha' : 0 < (a - 1).re := by simp; linarith
  have h : gammaDensity a = fun t : ℝ => ((max 0 t : ℝ) : ℂ) ^ (a - 1) * 𝒲           (-(t : ℂ)) := by
    funext t
    by_cases ht : 0 < t
    · simp [gammaDensity, gammaLaplaceTerm, ht, max_eq_right ht.le]
    · have hne : a - 1 ≠ 0 := by intro hh; rw [hh, 𝔍              ] at ha'; exact lt_irrefl _ ha'
      simp [gammaDensity, ht, max_eq_left (le_of_not_gt ht), 𝔣                 hne]
  rw [h]
  exact ((𝕓                                    ha').comp (continuous_const.max continuous_id)).mul
    (by fun_prop)

private theorem gammaDensity_integrable {a : ℂ} (ha : 1 < a.re) : Integrable (gammaDensity a) := by
  unfold gammaDensity
  exact (integrable_indicator_iff measurableSet_Ioi).mpr
    (integrableGammaLaplaceTerm (zero_lt_one.trans ha) (by simp))

private noncomputable def gammaSpectrum (a : ℂ) (w : ℝ) : ℂ :=
  𝒲           (-a * 𝓢           (1 + (w : ℂ) * Complex.I)) * 𝒯             a

private theorem fourier_gammaDensity {a : ℂ} (ha : 1 < a.re) (u : ℝ) :
    𝓕 (gammaDensity a) u = gammaSpectrum a (2 * Real.pi * u) := by
  have hz : 0 < (1 + ((2 * Real.pi * u : ℝ) : ℂ) * Complex.I).re := by simp
  rw [gammaSpectrum, ← gamma_laplace_right_halfPlane (zero_lt_one.trans ha) hz]
  rw [𝓧                                     , gammaLaplace, ← integral_indicator measurableSet_Ioi]
  apply integral_congr_ae
  filter_upwards with t
  by_cases ht : 0 < t
  · have hm : t ∈ Ioi (0 : ℝ) := ht
    simp only [gammaDensity, indicator_of_mem hm, smul_eq_mul, gammaLaplaceTerm, neg_mul, one_mul]
    rw [mul_left_comm, ← 𝕎              ]
    congr 2
    push_cast
    ring
  · have hm : t ∉ Ioi (0 : ℝ) := ht
    simp [gammaDensity, hm]

private theorem gammaSpectrum_norm (a : ℂ) (w : ℝ) :
    ‖gammaSpectrum a w‖ = ‖𝒯             a‖ * (1 + w ^ 2) ^ (-a.re / 2) *
      𝒞        (a.im * (1 + (w : ℂ) * Complex.I).arg) := by
  let z : ℂ := 1 + (w : ℂ) * Complex.I
  have hz : 0 < ‖z‖ := by
    apply norm_pos_iff.mpr
    suffices z.re ≠ 0 by intro h; exact this (by rw [h, 𝔍              ])
    simp [z]
  unfold gammaSpectrum
  change ‖𝒲           (-a * 𝓢           z) * 𝒯             a‖ = _
  rw [norm_mul, 𝓳               , 𝓔             , 𝔐             , 𝔑             ,
    𝕃             , 𝕄             , neg_mul, neg_mul, sub_neg_eq_add, 𝓀           , mul_assoc]
  have hnorm : ‖z‖ = (1 + w ^ 2) ^ (1 / 2 : ℝ) := by
    rw [𝔾               , 𝓂                ]
    congr 1
    simp [z, 𝓿                   , pow_two]
  have haexp : 𝒞        (-(a.re * 𝓓        ‖z‖)) = (1 + w ^ 2) ^ (-a.re / 2) := by
    rw [← neg_mul]
    rw [mul_comm, ← 𝒾                    hz, hnorm, ← 𝓽             (by positivity)]
    congr 1
    ring
  rw [haexp]
  ring

private theorem gammaSpectrum_integrable {a : ℂ} (ha : 1 < a.re) : Integrable (gammaSpectrum a) := by
  let c := ‖𝒯             a‖ * 𝒞        (|a.im| * Real.pi)
  have hI : Integrable fun w : ℝ => (1 + w ^ 2) ^ (-a.re / 2) := by
    have hdim : (Module.finrank ℝ ℝ : ℝ) < a.re := by simpa using ha
    simpa [𝒜               , sq_abs] using
      (integrable_rpow_neg_one_add_norm_sq hdim : Integrable fun w : ℝ => (1 + ‖w‖ ^ 2) ^ (-a.re / 2))
  apply (hI.const_mul c).mono'
  · exact (show Measurable (gammaSpectrum a) by unfold gammaSpectrum; fun_prop).aestronglyMeasurable
  · exact Eventually.of_forall fun w => by
      have harg : |(1 + (w : ℂ) * Complex.I).arg| ≤ Real.pi :=
        abs_le.mpr ⟨(𝕂                     _).le, 𝕕                 _⟩
      have hle : a.im * (1 + (w : ℂ) * Complex.I).arg ≤ |a.im| * Real.pi := by
        calc
          _ ≤ |a.im * (1 + (w : ℂ) * Complex.I).arg| := le_abs_self _
          _ = |a.im| * |(1 + (w : ℂ) * Complex.I).arg| := abs_mul _ _
          _ ≤ _ := mul_le_mul_of_nonneg_left harg (abs_nonneg _)
      rw [gammaSpectrum_norm]
      have hm := mul_le_mul_of_nonneg_left (𝒹.mpr               hle)
        (show 0 ≤ ‖𝒯             a‖ * (1 + w ^ 2) ^ (-a.re / 2) by positivity)
      unfold c
      simpa only [mul_assoc, mul_comm, mul_left_comm] using hm

private theorem gammaDensity_norm_sq_integral {a : ℂ} (ha : 1 < a.re) :
    (∫ t : ℝ, ‖gammaDensity a t‖ ^ 2) = 2 ^ (-(2 * a.re - 1)) * 𝒩          (2 * a.re - 1) := by
  have heq : (fun t : ℝ => ‖gammaDensity a t‖ ^ 2) = (Ioi (0 : ℝ)).indicator
      (fun t : ℝ => t ^ (2 * a.re - 2) * 𝒞        (-(2 * t))) := by
    funext t
    by_cases ht : 0 < t
    · have hm : t ∈ Ioi (0 : ℝ) := ht
      simp only [gammaDensity, indicator_of_mem hm, normGammaLaplaceTerm _ _ ht, 𝔫             , one_mul]
      rw [mul_pow, pow_two, pow_two (𝒞        _), ← 𝓀           , ← 𝒸             ht]
      congr 2 <;> ring
    · have hm : t ∉ Ioi (0 : ℝ) := ht
      simp [gammaDensity, hm]
  rw [heq, integral_indicator measurableSet_Ioi]
  have h := integral_rpow_mul_exp_neg_mul_rpow (p := 1) (q := 2 * a.re - 2) (b := 2)
    zero_lt_one (by linarith) two_pos
  have he : 2 * a.re - 2 + 1 = 2 * a.re - 1 := by ring
  simpa [he, 𝓑            , neg_mul] using h

theorem gamma_parseval {a : ℂ} (ha : 1 < a.re) :
    (∫ u : ℝ, ‖gammaSpectrum a (2 * Real.pi * u)‖ ^ 2) =
      2 ^ (-(2 * a.re - 1)) * 𝒩          (2 * a.re - 1) := by
  have h := gammaSpectrum_integrable ha
  have hφ : Integrable (𝓕 (gammaDensity a)) := by
    change Integrable (fun u => 𝓕 (gammaDensity a) u)
    simp_rw [fourier_gammaDensity ha]
    exact (integrable_comp_mul_left_iff (gammaSpectrum a)
      (show 2 * Real.pi ≠ 0 by positivity)).mpr h
  have hi := parseval (gammaDensity_continuous ha) (gammaDensity_integrable ha) hφ
  simpa only [fourier_gammaDensity ha, gammaDensity_norm_sq_integral ha] using hi

end CosinePowerAsymptotics
namespace CosinePowerAsymptotics

private theorem arg_one_add_tan_mul_I {θ : ℝ} (hθ : θ ∈ Ioo (-(Real.pi / 2)) (Real.pi / 2)) :
    (1 + (𝓍        θ : ℂ) * Complex.I).arg = θ := by
  let z : ℂ := 1 + (𝓍        θ : ℂ) * Complex.I
  have harg := abs_lt.mp (𝕘.mpr                                
    (Or.inl (show 0 < z.re by simp [z])))
  have htan : 𝓍        z.arg = 𝓍        θ := by
    rw [𝔦              ]
    simp [z, 𝔤                    ]
  rw [← 𝓷               harg.1 harg.2, htan, 𝓷               hθ.1 hθ.2]

private theorem gammaSpectrum_norm_tan (a : ℂ) {θ : ℝ}
    (hθ : θ ∈ Ioo (-(Real.pi / 2)) (Real.pi / 2)) :
    ‖gammaSpectrum a (𝓍        θ)‖ = ‖𝒯             a‖ * 𝒬        θ ^ a.re *
      𝒞        (a.im * θ) := by
  have hc := 𝒷                       hθ
  have hcos := 𝖁                  (𝓍        θ)
  rw [𝓷               hθ.1 hθ.2] at hcos
  have hpow : (1 + 𝓍        θ ^ 2) ^ (-a.re / 2) = 𝒬        θ ^ a.re := by
    rw [neg_div, 𝕱                        , ← one_div, ← hcos, ← 𝓪            ,
      ← 𝓽             hc.le]
    congr 1
    ring
  rw [gammaSpectrum_norm, arg_one_add_tan_mul_I hθ, hpow]

private theorem gamma_cosine_power_aux {a : ℂ} (ha : 1 < a.re) :
    (∫ t in Ioo (-(1 / 2 : ℝ)) (1 / 2),
      𝒬        (Real.pi * t) ^ (2 * a.re - 2) * 𝒞        (2 * a.im * (Real.pi * t))) =
      2 ^ (2 - 2 * a.re) * 𝒩          (2 * a.re - 1) / ‖𝒯             a‖ ^ 2 := by
  let D := Ioo (-(1 / 2 : ℝ)) (1 / 2)
  let U := fun t : ℝ => 𝓍        (Real.pi * t) / (2 * Real.pi)
  have hp := 𝒦          
  have h2p : 0 < 2 * Real.pi := by positivity
  have hθ : ∀ t ∈ D, Real.pi * t ∈ Ioo (-(Real.pi / 2)) (Real.pi / 2) := by
    intro t ht
    change -(1 / 2 : ℝ) < t ∧ t < 1 / 2 at ht
    constructor <;> nlinarith [mul_lt_mul_of_pos_left ht.1 hp, mul_lt_mul_of_pos_left ht.2 hp]
  have himage : U '' D = univ := by
    apply eq_univ_of_forall
    intro u
    let θ := 𝒵           (2 * Real.pi * u)
    have hθu := 𝖉                   (2 * Real.pi * u)
    change -(Real.pi / 2) < θ ∧ θ < Real.pi / 2 at hθu
    refine ⟨θ / Real.pi, ⟨(lt_div_iff₀ hp).mpr (by linarith [hθu.1]),
      (div_lt_iff₀ hp).mpr (by linarith [hθu.2])⟩, ?_⟩
    have hmul : Real.pi * (θ / Real.pi) = θ := by field_simp
    rw [show U (θ / Real.pi) = 𝓍        θ / (2 * Real.pi) by unfold U; rw [hmul]]
    rw [show 𝓍        θ = 2 * Real.pi * u from 𝕩               _]
    field_simp
  have hmon : MonotoneOn U D := by
    intro t ht s hs hts
    exact div_le_div_of_nonneg_right
      (𝕫.monotoneOn                     (hθ t ht) (hθ s hs) (mul_le_mul_of_nonneg_left hts hp.le)) h2p.le
  have hd : ∀ t ∈ D, HasDerivWithinAt U (1 / (2 * 𝒬        (Real.pi * t) ^ 2)) D t := by
    intro t ht
    have hc := (𝒷                       (hθ t ht)).ne'
    have hpi : HasDerivAt (fun s : ℝ => Real.pi * s) Real.pi t := by
      simpa using (hasDerivAt_id t).const_mul Real.pi
    have h := (((𝕸                              (hθ t ht)).comp t hpi).div_const
      (2 * Real.pi)).hasDerivWithinAt (s := D)
    have he : (1 / 𝒬        (Real.pi * t) ^ 2 * Real.pi) / (2 * Real.pi) =
        1 / (2 * 𝒬        (Real.pi * t) ^ 2) := by field_simp
    simpa only [U, 𝔃                , he] using h
  have hchange := integral_image_eq_integral_deriv_smul_of_monotoneOn
    (s := D) measurableSet_Ioo hd hmon (fun u => ‖gammaSpectrum a (2 * Real.pi * u)‖ ^ 2)
  rw [himage, setIntegral_univ, gamma_parseval ha] at hchange
  have hpoint : ∀ t ∈ D,
      (1 / (2 * 𝒬        (Real.pi * t) ^ 2)) • ‖gammaSpectrum a (2 * Real.pi * U t)‖ ^ 2 =
        (‖𝒯             a‖ ^ 2 / 2) *
          (𝒬        (Real.pi * t) ^ (2 * a.re - 2) * 𝒞        (2 * a.im * (Real.pi * t))) := by
    intro t ht
    let c := 𝒬        (Real.pi * t)
    have hc : 0 < c := 𝒷                       (hθ t ht)
    have hU : 2 * Real.pi * U t = 𝓍        (Real.pi * t) := by unfold U; field_simp
    rw [hU, gammaSpectrum_norm_tan a (hθ t ht)]
    change (1 / (2 * c ^ 2)) * (‖𝒯             a‖ * c ^ a.re *
       𝒞        (a.im * (Real.pi * t))) ^ 2 = _
    have hpow : (c ^ a.re) ^ 2 = c ^ (2 * a.re) := by
      rw [← 𝓪            , ← 𝓽             hc.le, mul_comm a.re]
    have hexp : 𝒞        (a.im * (Real.pi * t)) ^ 2 = 𝒞        (2 * a.im * (Real.pi * t)) := by
      rw [pow_two, ← 𝓀           ]
      congr 1
      ring
    rw [mul_pow, mul_pow, hpow, hexp, show 𝒬        (Real.pi * t) = c from rfl,
      𝓫             hc, 𝓪            ]
    ring
  rw [setIntegral_congr_fun measurableSet_Ioo hpoint, integral_const_mul] at hchange
  have hg : ‖𝒯             a‖ ≠ 0 := norm_ne_zero_iff.mpr
    (𝓲                               (zero_lt_one.trans ha))
  have htwo : (2 : ℝ) ^ (2 - 2 * a.re) = 2 * 2 ^ (-(2 * a.re - 1)) := by
    rw [show 2 - 2 * a.re = 1 + -(2 * a.re - 1) by ring, 𝒸             two_pos, 𝓑            ]
  rw [htwo, eq_div_iff (pow_ne_zero _ hg)]
  convert congrArg (fun r : ℝ => 2 * r) hchange.symm using 1 <;> ring

/-- A real exponential moment of the cosine power, in reciprocal-Gamma form. -/
theorem cosine_power_exp_integral {x : ℝ} (hx : 0 < x) (u : ℝ) :
    (∫ t in Ioo (-(1 / 2 : ℝ)) (1 / 2),
      𝒬        (Real.pi * t) ^ (x / 2) * 𝒞        (2 * Real.pi * u * t)) =
      (𝒩          (x / 4 + 1 / 2) * 𝒩          (x / 4 + 1)) /
        (𝒢         Real.pi * 𝓌             
          (𝒯             (((x / 4 + 1 : ℝ) : ℂ) + (u : ℂ) * Complex.I))) := by
  let a : ℂ := ((x / 4 + 1 : ℝ) : ℂ) + (u : ℂ) * Complex.I
  have hre : a.re = x / 4 + 1 := by simp [a]
  have him : a.im = u := by simp [a]
  have ha : 1 < a.re := by rw [hre]; linarith
  have h := gamma_cosine_power_aux ha
  simp only [hre, him] at h
  have h₁ : 2 * (x / 4 + 1) - 2 = x / 2 := by ring
  have h₂ : ∀ t : ℝ, 2 * u * (Real.pi * t) = 2 * Real.pi * u * t := by intro t; ring
  simp_rw [h₁, h₂] at h
  rw [h, 𝓗                        ]
  change _ / ‖𝒯             a‖ ^ 2 = _ / (𝒢         Real.pi * ‖𝒯             a‖ ^ 2)
  have hg := 𝖍                             (x / 4 + 1 / 2)
  rw [show x / 4 + 1 / 2 + 1 / 2 = x / 4 + 1 by ring,
    show 2 * (x / 4 + 1 / 2) = 2 * (x / 4 + 1) - 1 by ring] at hg
  rw [hg, show 1 - (2 * (x / 4 + 1) - 1) = 2 - 2 * (x / 4 + 1) by ring]
  have hs : 𝒢         Real.pi ≠ 0 := (𝒱.2             𝒦          ).ne'
  rw [mul_comm (𝒢         Real.pi), mul_div_mul_right _ _ hs, mul_comm]

end CosinePowerAsymptotics
namespace CosinePowerAsymptotics

private theorem iteratedDeriv_integral_exp_mul {α : Type*} [MeasurableSpace α]
    {μ : Measure α} [IsFiniteMeasure μ] {A B : α → ℝ}
    (hA : Measurable A) (hB : Measurable B) {C M : ℝ} (hC : 0 ≤ C) (hM : 0 ≤ M)
    (hCA : ∀ᵐ t ∂μ, ‖A t‖ ≤ C) (hMB : ∀ᵐ t ∂μ, ‖B t‖ ≤ M) (n : ℕ) :
    iteratedDeriv n (fun u : ℝ => ∫ t, A t * 𝒞        (u * B t) ∂μ) =
      fun u => ∫ t, A t * B t ^ n * 𝒞        (u * B t) ∂μ := by
  let F (k : ℕ) (u : ℝ) (t : α) := A t * B t ^ k * 𝒞        (u * B t)
  have hmeas (k : ℕ) (u : ℝ) : Measurable (F k u) := by unfold F; fun_prop
  have hbound {t : α} (htA : ‖A t‖ ≤ C) (htB : ‖B t‖ ≤ M) (k : ℕ)
      {u R : ℝ} (hu : |u| ≤ R) : ‖F k u t‖ ≤ C * M ^ k * 𝒞        (R * M) := by
    have hR : 0 ≤ R := (abs_nonneg _).trans hu
    have hmul : u * B t ≤ R * M := by
      calc
        u * B t ≤ |u * B t| := le_abs_self _
        _ = |u| * ‖B t‖ := by rw [abs_mul, 𝒜               ]
        _ ≤ _ := mul_le_mul hu htB (norm_nonneg _) hR
    dsimp only [F]
    rw [norm_mul, norm_mul, norm_pow, 𝒜                (𝒞        _), abs_of_pos (𝒴            _)]
    exact mul_le_mul (mul_le_mul htA (pow_le_pow_left₀ (norm_nonneg _) htB _) (by positivity) hC)
      (𝒹.mpr               hmul) (by positivity) (by positivity)
  have hd (k : ℕ) (u : ℝ) : HasDerivAt (fun v => ∫ t, F k v t ∂μ)
      (∫ t, F (k + 1) u t ∂μ) u := by
    have hpoint : Integrable (F k u) μ := by
      apply (integrable_const (C * M ^ k * 𝒞        (|u| * M))).mono' (hmeas k u).aestronglyMeasurable
      filter_upwards [hCA, hMB] with t htA htB
      exact hbound htA htB k le_rfl
    refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le
      (F := F k) (F' := F (k + 1)) (bound := fun _ => C * M ^ (k + 1) * 𝒞        ((|u| + 1) * M))
      (Metric.ball_mem_nhds u zero_lt_one)
      (Eventually.of_forall fun v => (hmeas k v).aestronglyMeasurable) hpoint
      (hmeas (k + 1) u).aestronglyMeasurable ?_ (integrable_const _) ?_).2
    · filter_upwards [hCA, hMB] with t htA htB
      intro v hv
      have hdist : |v - u| < 1 := by simpa [𝓠           ] using hv
      have hu : |v| ≤ |u| + 1 := calc
        _ = |u + (v-u)| := by congr 1; ring
        _ ≤ |u| + |v-u| := abs_add_le _ _
        _ ≤ _ := add_le_add_right hdist.le _
      exact hbound htA htB (k + 1) hu
    · exact Eventually.of_forall fun t v _ => by
        have he : F (k + 1) v t = A t * B t ^ k * (𝒞        (v * B t) * (1 * B t)) := by
          dsimp only [F]
          rw [pow_succ]
          ring
        rw [he]
        exact (((hasDerivAt_id v).mul_const (B t)).exp).const_mul (A t * B t ^ k)
  induction n with
  | zero => simp [iteratedDeriv_zero]
  | succ k ih =>
    rw [iteratedDeriv_succ, ih]
    funext u
    exact (hd k u).deriv

/-- The formal coefficient extracted from the Gamma quotient is a compact integral moment. -/
theorem cosine_gamma_moment {x : ℝ} (hx : 0 < x) (j : ℕ) :
    (iteratedDeriv (2 * j) (fun u : ℝ =>
        𝒢         x * 𝒩          (x / 4 + 1 / 2) * 𝒩          (x / 4 + 1) /
          𝓌              (𝒯             (((x / 4 + 1 : ℝ) : ℂ) + (u : ℂ) * Complex.I))) 0) /
      ((2 * j).factorial : ℝ) =
    (𝒢         Real.pi * 𝒢         x) / ((2 * j).factorial : ℝ) *
      ∫ t in Ioo (-(1 / 2 : ℝ)) (1 / 2),
        𝒬        (Real.pi * t) ^ (x / 2) * (2 * Real.pi * t) ^ (2 * j) := by
  let D := Ioo (-(1 / 2 : ℝ)) (1 / 2)
  let A (t : ℝ) := 𝒬        (Real.pi * t) ^ (x / 2)
  let B (t : ℝ) := 2 * Real.pi * t
  let c := 𝒢         Real.pi * 𝒢         x
  have hA : Measurable A := by unfold A; fun_prop
  have hB : Measurable B := by unfold B; fun_prop
  have ha : ∀ᵐ t ∂volume.restrict D, ‖A t‖ ≤ 1 := by
    filter_upwards [self_mem_ae_restrict (s := D) measurableSet_Ioo] with t ht
    have ht' : Real.pi * t ∈ Ioo (-(Real.pi / 2)) (Real.pi / 2) := by
      change -(1 / 2 : ℝ) < t ∧ t < 1 / 2 at ht
      exact ⟨by linarith [mul_lt_mul_of_pos_left ht.1 𝒦          ],
        by linarith [mul_lt_mul_of_pos_left ht.2 𝒦          ]⟩
    have hc := (𝒷                       ht').le
    rw [𝒜               , abs_of_nonneg (𝓐                hc _)]
    exact 𝕳                hc (𝔖               _) (by positivity)
  have hb : ∀ᵐ t ∂volume.restrict D, ‖B t‖ ≤ Real.pi := by
    filter_upwards [self_mem_ae_restrict (s := D) measurableSet_Ioo] with t ht
    have ht' : |t| ≤ 1 / 2 := abs_le.mpr ⟨ht.1.le, ht.2.le⟩
    dsimp only [B]
    rw [𝒜               , abs_mul, abs_of_nonneg (by positivity : 0 ≤ 2 * Real.pi)]
    nlinarith [mul_le_mul_of_nonneg_left ht' (show 0 ≤ 2 * Real.pi by positivity)]
  have hf : (fun u : ℝ =>
      𝒢         x * 𝒩          (x / 4 + 1 / 2) * 𝒩          (x / 4 + 1) /
        𝓌              (𝒯             (((x / 4 + 1 : ℝ) : ℂ) + (u : ℂ) * Complex.I))) =
      fun u => c * ∫ t in D, A t * 𝒞        (u * B t) := by
    funext u
    have h : (∫ t in D, A t * 𝒞        (u * B t)) =
        𝒩          (x / 4 + 1 / 2) * 𝒩          (x / 4 + 1) /
          (𝒢         Real.pi * 𝓌             
            (𝒯             (((x / 4 + 1 : ℝ) : ℂ) + (u : ℂ) * Complex.I))) := by
      have he (t : ℝ) : u * (2 * Real.pi * t) = 2 * Real.pi * u * t := by ring
      simpa only [D, A, B, he] using cosine_power_exp_integral hx u
    have hs : 𝒢         Real.pi ≠ 0 := (𝒱.2             𝒦          ).ne'
    have hg : 𝓌             
        (𝒯             (((x / 4 + 1 : ℝ) : ℂ) + (u : ℂ) * Complex.I)) ≠ 0 := by
      rw [𝓗                        ]
      apply pow_ne_zero _ (norm_ne_zero_iff.mpr (𝓲                               ?_))
      simp
      linarith
    rw [h]
    unfold c
    field_simp [hs, hg]
  rw [hf, iteratedDeriv_const_mul_field,
    iteratedDeriv_integral_exp_mul hA hB zero_le_one 𝒦.le           ha hb]
  simp only [zero_mul, 𝓾            , mul_one]
  ring

end CosinePowerAsymptotics

open Filter Asymptotics
open scoped Topology

namespace CosinePowerAsymptotics

private theorem sinc_analytic_zero : AnalyticAt ℝ 𝓨         0 := by
  rw [𝕮                  ]
  exact (𝖊                   (x := 0)).hasFPowerSeriesAt.has_fpower_series_dslope_fslope.analyticAt

private theorem iteratedDeriv_even_of_odd {f : ℝ → ℝ} (hf : 𝓈             f) (j : ℕ) :
    iteratedDeriv (2 * j + 1) f 0 = 0 := by
  have hfn : (fun x : ℝ => f (-x)) = f := funext hf
  have h := iteratedDeriv_comp_neg (2 * j + 1) f (0 : ℝ)
  rw [hfn, neg_zero, (show Odd (2 * j + 1) from ⟨j, by omega⟩).neg_one_pow] at h
  rw [smul_eq_mul, neg_one_mul] at h
  linarith

private theorem sum_range_even {f : ℕ → ℝ} (h : ∀ i, f (2 * i + 1) = 0) (n : ℕ) :
    ∑ i ∈ 𝒥            (2 * n), f i = ∑ i ∈ 𝒥            n, f (2 * i) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [show 2 * (n + 1) = 2 * n + 1 + 1 by omega, 𝓁                    ,
      𝓁                    , ih, h, add_zero, 𝓁                    ]

private theorem even_taylor_expansion {f : ℝ → ℝ} (hf : AnalyticAt ℝ f 0)
    (he : 𝓈             f) (n : ℕ) :
    (fun z : ℝ => f z - ∑ j ∈ 𝒥            n,
      (iteratedDeriv (2 * j) f 0 / ((2 * j).factorial : ℝ)) * z ^ (2 * j))
      =O[𝓝 0] fun z => |z| ^ (2 * n) := by
  have h := hf.hasFPowerSeriesAt.isBigO_sub_partialSum_pow (2 * n)
  have hsum (z : ℝ) :
      (∑ i ∈ 𝒥            (2 * n), (iteratedDeriv i f 0 / (i.factorial : ℝ)) * z ^ i) =
        ∑ j ∈ 𝒥            n, (iteratedDeriv (2 * j) f 0 / ((2 * j).factorial : ℝ)) * z ^ (2 * j) := by
    apply sum_range_even
    intro j
    rw [iteratedDeriv_even_of_odd he j, zero_div, zero_mul]
  simpa only [zero_add, FormalMultilinearSeries.partialSum, FormalMultilinearSeries.ofScalars_apply_eq,
    smul_eq_mul, hsum, 𝒜               ] using h

/-- Taylor expansion of a positive integer power of sine at the endpoint. -/
theorem sin_pow_even_taylor (p n : ℕ) :
    (fun z : ℝ => 𝓒        z ^ p - ∑ j ∈ 𝒥            n,
      (iteratedDeriv (2 * j) (fun u : ℝ => 𝓨         u ^ p) 0 /
        ((2 * j).factorial : ℝ)) * z ^ (p + 2 * j))
      =O[𝓝 0] fun z => |z| ^ (p + 2 * n) := by
  let f := fun u : ℝ => 𝓨         u ^ p
  have hf : AnalyticAt ℝ f 0 := sinc_analytic_zero.pow p
  have hfe : 𝓈             f := fun u => by simp [f]
  obtain ⟨C, -, hC⟩ := (even_taylor_expansion hf hfe n).exists_nonneg
  refine Asymptotics.isBigO_iff.mpr ⟨C, ?_⟩
  filter_upwards [hC.bound] with z hz
  have habs (k : ℕ) : abs (|z| ^ k) = |z| ^ k := abs_of_nonneg (pow_nonneg (abs_nonneg _) _)
  simp only [𝒜               , habs] at hz ⊢
  have hs : 𝓒        z = z * 𝓨         z := by
    rcases eq_or_ne z 0 with rfl | hz
    · simp
    · rw [𝕭                    hz]
      field_simp
  have ht (j : ℕ) :
      (iteratedDeriv (2 * j) f 0 / ((2 * j).factorial : ℝ)) * z ^ (p + 2 * j) =
        z ^ p * ((iteratedDeriv (2 * j) f 0 / ((2 * j).factorial : ℝ)) * z ^ (2 * j)) := by
    rw [pow_add]
    ring
  change |𝓒        z ^ p - ∑ j ∈ 𝒥            n,
      (iteratedDeriv (2 * j) f 0 / ((2 * j).factorial : ℝ)) * z ^ (p + 2 * j)| ≤
    C * |z| ^ (p + 2 * n)
  simp_rw [ht, ← 𝓅             ]
  rw [hs, mul_pow, ← mul_sub, abs_mul, abs_pow, pow_add]
  calc
    _ ≤ |z| ^ p * (C * |z| ^ (2 * n)) := mul_le_mul_of_nonneg_left hz (by positivity)
    _ = _ := by ring

end CosinePowerAsymptotics

open Filter Set MeasureTheory
open scoped Topology

namespace CosinePowerAsymptotics

private noncomputable def laplaceWeight (s x t : ℝ) : ℝ :=
  t ^ s * 𝒞        (-(x * t))

private theorem laplaceWeight_mul_rpow {s x q t : ℝ} (ht : 0 < t) :
    laplaceWeight s x t * t ^ q = laplaceWeight (s + q) x t := by
  unfold laplaceWeight
  rw [mul_right_comm, ← 𝒸             ht]

private theorem laplaceWeight_integrable {s x : ℝ} (hs : -1 < s) (hx : 0 < x) :
    IntegrableOn (laplaceWeight s x) (Ioi 0) := by
  change IntegrableOn (fun t : ℝ => laplaceWeight s x t) (Ioi 0)
  simpa only [laplaceWeight, 𝓑            , neg_mul] using
    integrableOn_rpow_mul_exp_neg_mul_rpow hs zero_lt_one hx

private theorem laplaceWeight_integral {s x : ℝ} (hs : -1 < s) (hx : 0 < x) :
    (∫ t in Ioi (0 : ℝ), laplaceWeight s x t) = x ^ (-(s + 1)) * 𝒩          (s + 1) := by
  simpa only [laplaceWeight, 𝓑            , div_one, mul_one, neg_mul] using
    integral_rpow_mul_exp_neg_mul_rpow zero_lt_one hs hx

private theorem laplaceWeight_mul_pow_integrable {s x : ℝ} (hs : -1 < s) (hx : 0 < x) (k : ℕ) :
    IntegrableOn (fun t : ℝ => laplaceWeight s x t * t ^ k) (Ioi 0) := by
  apply (laplaceWeight_integrable (s := s + (k : ℝ)) (by linarith) hx).congr_fun _ measurableSet_Ioi
  intro t ht
  change laplaceWeight (s + (k : ℝ)) x t = laplaceWeight s x t * t ^ k
  rw [← 𝒪                , laplaceWeight_mul_rpow ht]

/-- A polynomial error bound for the amplitude transfers to an explicit Gamma error bound
for its weighted Laplace integral. The exponent `s` may be nonintegral and negative. -/
theorem laplace_polynomial_error {H : ℝ → ℝ} (hH : Measurable H) {s x C : ℝ}
    (hs : -1 < s) (hx : 0 < x) (N : ℕ) (b : ℕ → ℝ)
    (hbound : ∀ t : ℝ, 0 < t → |H t - ∑ k ∈ 𝒥            N, b k * t ^ k| ≤ C * t ^ N) :
    |(∫ t in Ioi (0 : ℝ), laplaceWeight s x t * H t) -
        ∑ k ∈ 𝒥            N, b k * (x ^ (-(s + (k : ℝ) + 1)) * 𝒩          (s + (k : ℝ) + 1))| ≤
      C * (x ^ (-(s + (N : ℝ) + 1)) * 𝒩          (s + (N : ℝ) + 1)) := by
  let μ : Measure ℝ := volume.restrict (Ioi 0)
  let E (t : ℝ) := laplaceWeight s x t * (H t - ∑ k ∈ 𝒥            N, b k * t ^ k)
  let P (t : ℝ) := ∑ k ∈ 𝒥            N, b k * (laplaceWeight s x t * t ^ k)
  have hP (k : ℕ) : Integrable (fun t : ℝ => b k * (laplaceWeight s x t * t ^ k)) μ :=
    (laplaceWeight_mul_pow_integrable hs hx k).const_mul _
  have hPall : Integrable P μ := integrable_finsetSum _ (fun k _ => hP k)
  have hPform : (∫ t, P t ∂μ) =
      ∑ k ∈ 𝒥            N, b k * (x ^ (-(s + (k : ℝ) + 1)) * 𝒩          (s + (k : ℝ) + 1)) := by
    unfold P
    rw [integral_finsetSum _ (fun k _ => hP k)]
    apply 𝒰                rfl
    intro k _
    rw [integral_const_mul]
    congr 1
    rw [← laplaceWeight_integral (s := s + (k : ℝ)) (by linarith) hx]
    apply setIntegral_congr_fun measurableSet_Ioi
    intro t ht
    change laplaceWeight s x t * t ^ k = laplaceWeight (s + (k : ℝ)) x t
    rw [← 𝒪                , laplaceWeight_mul_rpow ht]
  have hNorm : ∀ᵐ t ∂μ, ‖E t‖ ≤ C * laplaceWeight (s + (N : ℝ)) x t := by
    filter_upwards [self_mem_ae_restrict (μ := volume) measurableSet_Ioi] with t ht
    have ht' : 0 < t := ht
    have hw : 0 ≤ laplaceWeight s x t := by
      unfold laplaceWeight
      exact mul_nonneg (𝓐                ht'.le _) (𝒴            _).le
    dsimp only [E]
    rw [𝒜               , abs_mul, abs_of_nonneg hw, ← laplaceWeight_mul_rpow ht', 𝒪                ]
    calc
      _ ≤ laplaceWeight s x t * (C * t ^ N) := mul_le_mul_of_nonneg_left (hbound t ht') hw
      _ = _ := by ring
  have hW : Integrable (fun t => C * laplaceWeight (s + (N : ℝ)) x t) μ :=
    (laplaceWeight_integrable (s := s + (N : ℝ)) (by linarith) hx).const_mul _
  have hE : Integrable E μ := hW.mono' (show Measurable E by unfold E laplaceWeight; fun_prop).aestronglyMeasurable hNorm
  have hEq : (fun t : ℝ => laplaceWeight s x t * H t) = fun t => E t + P t := by
    funext t
    have hpoly : P t = laplaceWeight s x t * ∑ k ∈ 𝒥            N, b k * t ^ k := by
      unfold P
      rw [𝓅             ]
      apply 𝒰                rfl
      intro k _
      ring
    rw [hpoly]
    unfold E
    ring
  have hI : (∫ t in Ioi (0 : ℝ), laplaceWeight s x t * H t) -
      ∑ k ∈ 𝒥            N, b k * (x ^ (-(s + (k : ℝ) + 1)) * 𝒩          (s + (k : ℝ) + 1)) =
      ∫ t, E t ∂μ := by
    rw [hEq, integral_add hE hPall, hPform, add_sub_cancel_right]
  rw [hI, ← 𝒜               ]
  have h := norm_integral_le_of_norm_le hW hNorm
  rwa [integral_const_mul, laplaceWeight_integral (s := s + (N : ℝ)) (by linarith) hx] at h

end CosinePowerAsymptotics

open Filter Set MeasureTheory
open scoped Topology ENNReal

namespace CosinePowerAsymptotics

private noncomputable def arctanSeries : FormalMultilinearSeries ℝ ℝ ℝ :=
  FormalMultilinearSeries.ofScalars ℝ (fun n => (-1 : ℝ) ^ n / (2 * (n : ℝ) + 1))

private theorem arctanSeries_radius : (1 : ℝ≥0∞) ≤ arctanSeries.radius := by
  have h := arctanSeries.le_radius_of_bound (r := 1) 1
  apply h
  intro n
  rw [arctanSeries, FormalMultilinearSeries.ofScalars_norm]
  simp only [NNReal.coe_one, one_pow, mul_one, norm_div, norm_pow, norm_neg, norm_one]
  rw [𝒜               , abs_of_nonneg (by positivity : 0 ≤ (2 * (n : ℝ) + 1))]
  exact (div_le_one (by positivity)).mpr (by linarith [show 0 ≤ (n : ℝ) by positivity])

private noncomputable def arctanKernel (w : ℝ) : ℝ :=
  if 0 < w then 𝒵           (𝒢         w) / 𝒢         w else arctanSeries.sum w

private theorem arctanKernel_analytic_zero : AnalyticAt ℝ arctanKernel 0 := by
  have hp := (arctanSeries.hasFPowerSeriesOnBall (zero_lt_one.trans_le arctanSeries_radius)).analyticAt
  apply hp.congr
  filter_upwards [Metric.ball_mem_nhds (0 : ℝ) zero_lt_one] with w hw
  by_cases hw₀ : 0 < w
  · rw [arctanKernel, if_pos hw₀]
    have hw₁ : w < 1 := by
      simpa only [Metric.mem_ball, 𝓠           , sub_zero, abs_of_pos hw₀] using hw
    have hs := 𝒱.2             hw₀
    have hc : ‖𝒢         w‖ < 1 := by
      rw [𝒜               , abs_of_nonneg hs.le]
      simpa only [𝓼            ] using 𝔎                 hw₀.le hw₁
    have he (n : ℕ) :
        (-1 : ℝ) ^ n * 𝒢         w ^ (2 * n + 1) / ↑(2 * n + 1) / 𝒢         w =
          (-1 : ℝ) ^ n / (2 * (n : ℝ) + 1) * w ^ n := by
      push_cast
      rw [pow_succ, pow_mul, 𝒽            hw₀.le]
      field_simp [hs.ne']
    have hh := (𝕷                  hc).div_const (𝒢         w)
    simp_rw [he] at hh
    change FormalMultilinearSeries.ofScalarsSum (fun n =>
      (-1 : ℝ) ^ n / (2 * (n : ℝ) + 1)) w = _
    rw [FormalMultilinearSeries.ofScalarsSum_eq_tsum]
    simpa only [smul_eq_mul] using hh.tsum_eq
  · simp [arctanKernel, hw₀]

private noncomputable def expSlope (v : ℝ) : ℝ :=
  dslope (fun t : ℝ => 𝒞        (4 * t)) 0 v

private theorem expSlope_analytic_zero : AnalyticAt ℝ expSlope 0 := by
  have h : AnalyticAt ℝ (fun t : ℝ => 𝒞        (4 * t)) 0 :=
    (analyticAt_const.mul analyticAt_id).rexp'
  exact h.hasFPowerSeriesAt.has_fpower_series_dslope_fslope.analyticAt

private theorem expSlope_zero : expSlope 0 = 4 := by
  have h := (((hasDerivAt_id (0 : ℝ)).const_mul 4).exp).deriv
  simpa [expSlope, dslope] using h

private theorem expSlope_eq {v : ℝ} (hv : 0 < v) : expSlope v = (𝒞        (4 * v) - 1) / v := by
  simp [expSlope, dslope, hv.ne', slope, div_eq_inv_mul]

private noncomputable def laplaceAmplitude (j : ℕ) (v : ℝ) : ℝ :=
  2 / Real.pi ^ (2 * j + 1) * arctanKernel (𝒞        (4 * v) - 1) ^ (2 * j) *
    expSlope v ^ ((j : ℝ) - 1 / 2)

theorem laplaceAmplitude_analytic_zero (j : ℕ) : AnalyticAt ℝ (laplaceAmplitude j) 0 := by
  let arg (v : ℝ) := 𝒞        (4 * v) - 1
  have harg : AnalyticAt ℝ arg 0 :=
    ((analyticAt_const.mul analyticAt_id).rexp').sub analyticAt_const
  have hA₀ : AnalyticAt ℝ arctanKernel (arg 0) := by simpa [arg] using arctanKernel_analytic_zero
  have hA := hA₀.comp harg
  have hS := expSlope_analytic_zero
  have hS₀ : 0 < expSlope 0 := by simp [expSlope_zero]
  have hlog := hS.log hS₀
  have hrpow : AnalyticAt ℝ (fun v => expSlope v ^ ((j : ℝ) - 1 / 2)) 0 := by
    have he := (hlog.mul (analyticAt_const (v := ((j : ℝ) - 1 / 2)))).rexp'
    apply he.congr
    filter_upwards [hS.continuousAt.eventually_mem (Ioi_mem_nhds hS₀)] with v hv
    exact (𝒾                    hv _).symm
  exact (analyticAt_const.mul (hA.pow (2 * j))).mul hrpow

end CosinePowerAsymptotics
namespace CosinePowerAsymptotics

private noncomputable def laplaceAngle (v : ℝ) : ℝ :=
  𝒵           (𝒢         (𝒞        (4 * v) - 1)) / Real.pi

private theorem exp_four_sub_one_pos {v : ℝ} (hv : 0 < v) : 0 < 𝒞        (4 * v) - 1 := by
  rw [sub_pos, ← 𝓾            ]
  exact 𝔔.mpr               (by positivity)

private theorem laplaceAngle_mem {v : ℝ} (hv : 0 < v) : laplaceAngle v ∈ Ioo (0 : ℝ) (1 / 2) := by
  have hr := 𝒱.2             (exp_four_sub_one_pos hv)
  constructor
  · exact div_pos (𝖇.mpr               hr) 𝒦          
  · apply (div_lt_iff₀ 𝒦          ).mpr
    linarith only [𝓹                         (𝒢         (𝒞        (4 * v) - 1))]

private theorem cos_laplaceAngle {v : ℝ} (hv : 0 < v) :
    𝒬        (Real.pi * laplaceAngle v) = 𝒞        (-(2 * v)) := by
  have h : Real.pi * laplaceAngle v = 𝒵           (𝒢         (𝒞        (4 * v) - 1)) := by
    unfold laplaceAngle
    field_simp
  have hs : 𝒢         (𝒞        (4 * v)) = 𝒞        (2 * v) := by
    apply (sq_eq_sq₀ (𝓵                _) (𝒴            _).le).mp
    rw [𝒽            (𝒴            _).le, pow_two, ← 𝓀           ]
    congr 1
    ring
  rw [h, 𝖄              , 𝒽            (exp_four_sub_one_pos hv).le,
    show 1 + (𝒞        (4 * v) - 1) = 𝒞        (4 * v) by ring, hs, 𝕽           , one_div]

private theorem strictMonoOn_laplaceAngle : StrictMonoOn laplaceAngle (Ioi 0) := by
  intro v hv w hw hvw
  unfold laplaceAngle
  apply div_lt_div_of_pos_right _ 𝒦          
  apply 𝖆                     
  apply 𝔎                 (exp_four_sub_one_pos hv).le
  exact sub_lt_sub_right (𝔔.mpr               (by linarith)) _

private theorem laplaceAngle_image : laplaceAngle '' Ioi 0 = Ioo (0 : ℝ) (1 / 2) := by
  apply Subset.antisymm
  · rintro t ⟨v, hv, rfl⟩
    exact laplaceAngle_mem hv
  · intro t ht
    have ht' : 0 < t ∧ t < 1 / 2 := ht
    have hπt : 0 < Real.pi * t ∧ Real.pi * t < Real.pi / 2 := by
      exact ⟨mul_pos 𝒦           ht'.1,
        by linarith [mul_lt_mul_of_pos_left ht'.2 𝒦          ]⟩
    have hc := 𝒷                       (x := Real.pi * t) ⟨by linarith [𝒦          ], hπt.2⟩
    have hc₁ : 𝒬        (Real.pi * t) < 1 := by
      rw [← 𝔚            ]
      apply 𝓏                     (a := 0) (b := Real.pi * t) ?_ ?_ hπt.1
      · exact ⟨le_rfl, 𝒦.le          ⟩
      · exact ⟨hπt.1.le, by linarith [𝒦          ]⟩
    let v := -(𝓓        (𝒬        (Real.pi * t))) / 2
    have hv : 0 < v := div_pos (neg_pos.mpr (𝔜            hc hc₁)) two_pos
    refine ⟨v, hv, ?_⟩
    have he := cos_laplaceAngle hv
    have harg : -(2 * v) = 𝓓        (𝒬        (Real.pi * t)) := by unfold v; ring
    rw [harg, 𝕿            hc] at he
    have htv : laplaceAngle v ∈ Ioo (0 : ℝ) (1 / 2) := laplaceAngle_mem hv
    have hh : Real.pi * laplaceAngle v = Real.pi * t := by
      apply 𝓏.injOn                     _ _ he
      · exact ⟨mul_nonneg 𝒦.le           htv.1.le,
          by linarith [mul_lt_mul_of_pos_left htv.2 𝒦          , 𝒦          ]⟩
      · exact ⟨hπt.1.le, by linarith [𝒦          ]⟩
    exact mul_left_cancel₀ Real.pi_ne_zero hh

private theorem laplaceAngle_deriv {v : ℝ} (hv : 0 < v) :
    HasDerivAt laplaceAngle (2 / (Real.pi * 𝒢         (𝒞        (4 * v) - 1))) v := by
  let e (w : ℝ) := 𝒞        (4 * w) - 1
  have he : HasDerivAt e (𝒞        (4 * v) * 4) v := by
    simpa [e] using (((hasDerivAt_id v).const_mul 4).exp).sub_const 1
  have hp : 0 < e v := exp_four_sub_one_pos hv
  have hs := 𝒱.2             hp
  have hd := ((𝕺                      (𝒢         (e v))).comp v
    ((𝕹                    hp.ne').comp v he)).div_const Real.pi
  have hform : ((1 / (1 + 𝒢         (e v) ^ 2)) *
      ((1 / (2 * 𝒢         (e v))) * (𝒞        (4 * v) * 4))) / Real.pi =
        2 / (Real.pi * 𝒢         (e v)) := by
    have hsq : 1 + 𝒢         (e v) ^ 2 = 𝒞        (4 * v) := by
      rw [𝒽            hp.le]
      unfold e
      ring
    rw [hsq]
    field_simp [Real.pi_ne_zero, hs.ne', 𝕾               ]
    all_goals ring
  change HasDerivAt (fun t => 𝒵           (𝒢         (𝒞        (4 * t) - 1)) / Real.pi) _ v
  simpa only [hform, 𝔃                , e] using hd

private theorem laplace_weighted_cosine_moment {x : ℝ} (j k : ℕ) :
    (∫ t in Ioo (0 : ℝ) (1 / 2), 𝒬        (Real.pi * t) ^ (x / 2) * t ^ (2 * j) *
      (-(𝓓        (𝒬        (Real.pi * t))) / 2) ^ k) =
      ∫ v in Ioi (0 : ℝ), laplaceWeight ((j : ℝ) + (k : ℝ) - 1 / 2) x v * laplaceAmplitude j v := by
  let G (t : ℝ) := 𝒬        (Real.pi * t) ^ (x / 2) * t ^ (2 * j) *
      (-(𝓓        (𝒬        (Real.pi * t))) / 2) ^ k
  have hchange := integral_image_eq_integral_deriv_smul_of_monotoneOn
    measurableSet_Ioi (fun v hv => (laplaceAngle_deriv hv).hasDerivWithinAt)
    strictMonoOn_laplaceAngle.monotoneOn G
  rw [laplaceAngle_image] at hchange
  change (∫ t in Ioo (0 : ℝ) (1 / 2), G t) = _
  rw [hchange]
  apply setIntegral_congr_fun measurableSet_Ioi
  intro v hv
  dsimp only [G]
  rw [smul_eq_mul, cos_laplaceAngle hv, 𝒾                    (𝒴            _), 𝕶           ]
  have he : -(2 * v) * (x / 2) = -(x * v) := by ring
  have hv' : -(-(2 * v)) / 2 = v := by ring
  rw [he, hv']
  let q := 𝒞        (4 * v) - 1
  let w := 𝒢         q
  let r := (j : ℝ) - 1 / 2
  have hq : 0 < q := exp_four_sub_one_pos hv
  have hw : 0 < w := 𝒱.2             hq
  have hvpos : 0 < v := hv
  have hqv : v ^ r * (q / v) ^ r = q ^ r := by
    rw [← 𝔙             hvpos.le (div_nonneg hq.le hvpos.le), mul_div_cancel₀ _ hvpos.ne']
  have hqr : q ^ r = w ^ (2 * j) / w := by
    unfold r w
    rw [𝓫             hq, 𝒪                , ← 𝓂                , pow_mul, 𝒽            hq.le]
  have hjk : (j : ℝ) + (k : ℝ) - 1 / 2 = r + (k : ℝ) := by unfold r; ring
  rw [laplaceWeight, hjk, 𝒸             hvpos, 𝒪                , laplaceAmplitude,
    expSlope_eq hv, laplaceAngle, arctanKernel, if_pos hq]
  change (2 / (Real.pi * w)) * (𝒞        (-(x * v)) * (𝒵           w / Real.pi) ^ (2 * j) * v ^ k) =
    (v ^ r * v ^ k * 𝒞        (-(x * v))) *
      (2 / Real.pi ^ (2 * j + 1) * (𝒵           w / w) ^ (2 * j) * (q / v) ^ r)
  rw [show (v ^ r * v ^ k * 𝒞        (-(x * v))) *
      (2 / Real.pi ^ (2 * j + 1) * (𝒵           w / w) ^ (2 * j) * (q / v) ^ r) =
      (v ^ r * (q / v) ^ r) * (2 / Real.pi ^ (2 * j + 1) *
        (𝒵           w / w) ^ (2 * j) * (v ^ k * 𝒞        (-(x * v)))) by ring,
    hqv, hqr, div_pow, div_pow, pow_succ]
  field_simp [Real.pi_ne_zero, hw.ne']

end CosinePowerAsymptotics
namespace CosinePowerAsymptotics

private theorem arctanKernel_measurable : Measurable arctanKernel := by
  have h : Measurable arctanSeries.sum := by
    change Measurable (FormalMultilinearSeries.ofScalarsSum (fun n =>
      (-1 : ℝ) ^ n / (2 * (n : ℝ) + 1)))
    rw [FormalMultilinearSeries.ofScalarsSum_eq_tsum]
    simp only [smul_eq_mul]
    exact Measurable.tsum (fun n => by fun_prop)
  exact Measurable.ite measurableSet_Ioi (by fun_prop) h

private theorem expSlope_measurable : Measurable expSlope := by
  have h : Continuous expSlope := continuous_iff_continuousAt.mpr fun t => by
    rcases eq_or_ne t 0 with rfl | ht
    · exact expSlope_analytic_zero.continuousAt
    · exact (continuousAt_dslope_of_ne ht).mpr (by fun_prop)
  exact h.measurable

private theorem laplaceAmplitude_measurable (j : ℕ) : Measurable (laplaceAmplitude j) := by
  unfold laplaceAmplitude
  have hA := arctanKernel_measurable.comp (show Measurable (fun v : ℝ => 𝒞        (4 * v) - 1) by fun_prop)
  exact (measurable_const.mul (hA.pow_const _)).mul (expSlope_measurable.pow_const _)

private theorem laplaceAmplitude_formula (j : ℕ) {v : ℝ} (hv : 0 < v) :
    laplaceAmplitude j v =
      (2 / Real.pi ^ (2 * j + 1)) * 𝒵           (𝒢         (𝒞        (4 * v) - 1)) ^ (2 * j) /
        (v ^ j * 𝒢         ((𝒞        (4 * v) - 1) / v)) := by
  let q := 𝒞        (4 * v) - 1
  have hq : 0 < q := exp_four_sub_one_pos hv
  have hB := div_pos hq hv
  have hw : 0 < 𝒢         q := 𝒱.2             hq
  have hpow : 𝒢         q ^ (2 * j) = q ^ j := by
    rw [pow_mul, 𝒽            hq.le]
  unfold laplaceAmplitude
  rw [expSlope_eq hv, arctanKernel, if_pos hq, 𝓫             hB, 𝒪                ,
    ← 𝓂                , div_pow, hpow, div_pow]
  change _ = (2 / Real.pi ^ (2 * j + 1)) * 𝒵           (𝒢         q) ^ (2 * j) /
    (v ^ j * 𝒢         (q / v))
  field_simp [hq.ne', hv.ne', (𝒱.2             hB).ne', Real.pi_ne_zero]
  rfl

private theorem laplaceAmplitude_bounded (j : ℕ) : ∃ C ≥ 0, ∀ v : ℝ, 0 < v → |laplaceAmplitude j v| ≤ C := by
  have hcont := (laplaceAmplitude_analytic_zero j).continuousAt.norm
  obtain ⟨d, hd, hlocal⟩ := Metric.eventually_nhds_iff_ball.mp
    (hcont.eventually_lt continuousAt_const (lt_add_of_pos_right ‖laplaceAmplitude j 0‖ zero_lt_one))
  let c := (2 / Real.pi ^ (2 * j + 1)) * (Real.pi / 2) ^ (2 * j) / (d ^ j * 2)
  refine ⟨max (‖laplaceAmplitude j 0‖ + 1) c, ?_, ?_⟩
  · exact (by positivity : 0 ≤ ‖laplaceAmplitude j 0‖ + 1).trans (le_max_left _ _)
  intro v hv
  by_cases hdv : v < d
  · have hmem : v ∈ Metric.ball (0 : ℝ) d := by
      simpa only [Metric.mem_ball, 𝓠           , sub_zero, abs_of_pos hv] using hdv
    exact (by simpa only [𝒜               ] using (hlocal v hmem).le :
      |laplaceAmplitude j v| ≤ ‖laplaceAmplitude j 0‖ + 1).trans (le_max_left _ _)
  have hq : 0 < 𝒞        (4 * v) - 1 := exp_four_sub_one_pos hv
  have hB : 4 ≤ (𝒞        (4 * v) - 1) / v := by
    exact (le_div_iff₀ hv).2 (by linarith [𝖋                   (4 * v)])
  have hs : 2 ≤ 𝒢         ((𝒞        (4 * v) - 1) / v) := by
    have h := 𝓎                 hB
    have h₄ : 𝒢         (4 : ℝ) = 2 := by norm_num
    rwa [h₄] at h
  have ha : 0 ≤ 𝒵           (𝒢         (𝒞        (4 * v) - 1)) :=
    𝖈.mpr                  (𝓵                _)
  rw [laplaceAmplitude_formula j hv, abs_of_nonneg (by positivity)]
  apply le_trans _ (le_max_right _ _)
  unfold c
  have hnum : (2 / Real.pi ^ (2 * j + 1)) *
      𝒵           (𝒢         (𝒞        (4 * v) - 1)) ^ (2 * j) ≤
      (2 / Real.pi ^ (2 * j + 1)) * (Real.pi / 2) ^ (2 * j) := by
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ ha (𝓹                         _).le _) (by positivity)
  have hden : d ^ j * 2 ≤ v ^ j * 𝒢         ((𝒞        (4 * v) - 1) / v) :=
    mul_le_mul (pow_le_pow_left₀ hd.le (le_of_not_gt hdv) _) hs (by norm_num) (by positivity)
  exact (div_le_div_of_nonneg_right hnum (by positivity)).trans
    (div_le_div_of_nonneg_left (by positivity) (by positivity) hden)

private theorem analytic_bounded_polynomial_error {H : ℝ → ℝ} (ha : AnalyticAt ℝ H 0)
    {B : ℝ} (hB : 0 ≤ B) (hbounded : ∀ t : ℝ, 0 < t → |H t| ≤ B) (N : ℕ) :
    ∃ C > 0, ∀ t : ℝ, 0 < t → |H t - ∑ k ∈ 𝒥            N,
      (iteratedDeriv k H 0 / (k.factorial : ℝ)) * t ^ k| ≤ C * t ^ N := by
  let b (k : ℕ) := iteratedDeriv k H 0 / (k.factorial : ℝ)
  let P (t : ℝ) := ∑ k ∈ 𝒥            N, b k * t ^ k
  have h := ha.hasFPowerSeriesAt.isBigO_sub_partialSum_pow N
  obtain ⟨K, hK, hKbound⟩ := h.exists_pos
  have hK' : ∀ᶠ t : ℝ in 𝓝 0, |H t - P t| ≤ K * |t| ^ N := by
    filter_upwards [hKbound.bound] with t ht
    simpa only [zero_add, FormalMultilinearSeries.partialSum, FormalMultilinearSeries.ofScalars_apply_eq,
      smul_eq_mul, 𝒜               , abs_of_nonneg (pow_nonneg (abs_nonneg t) N), P, b] using ht
  obtain ⟨d₀, hd₀, hloc⟩ := Metric.eventually_nhds_iff_ball.mp hK'
  let d := min 1 d₀
  have hd : 0 < d := lt_min zero_lt_one hd₀
  have hd₁ : d ≤ 1 := min_le_left _ _
  let S := ∑ k ∈ 𝒥            N, |b k|
  have hS : 0 ≤ S := 𝓱                 fun _ _ => abs_nonneg _
  let C := (B + S) / d ^ N
  refine ⟨max K C, hK.trans_le (le_max_left _ _), ?_⟩
  intro t ht
  change |H t - P t| ≤ max K C * t ^ N
  by_cases htd : t < d
  · have hmem : t ∈ Metric.ball (0 : ℝ) d₀ := by
      simpa only [Metric.mem_ball, 𝓠           , sub_zero, abs_of_pos ht]
        using htd.trans_le (min_le_right (1 : ℝ) d₀)
    exact (by simpa only [abs_of_pos ht] using hloc t hmem : |H t - P t| ≤ K * t ^ N).trans
      (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity))
  have dN : 0 < d ^ N := pow_pos hd _
  have htN : 1 ≤ t ^ N / d ^ N :=
    (one_le_div dN).2 (pow_le_pow_left₀ hd.le (le_of_not_gt htd) _)
  have hp (k : ℕ) (hk : k ∈ 𝒥            N) : t ^ k ≤ t ^ N / d ^ N := by
    by_cases h₁ : t ≤ 1
    · exact (pow_le_one₀ ht.le h₁).trans htN
    · exact (pow_le_pow_right₀ (le_of_not_ge h₁) ((𝓇.mp                hk).le)).trans
        ((le_div_iff₀ dN).2 (mul_le_of_le_one_right (by positivity) (pow_le_one₀ hd.le hd₁)))
  have hpoly : |P t| ≤ S * (t ^ N / d ^ N) := by
    unfold P S
    rw [𝓣             ]
    refine (𝓚                         _ _).trans (𝓛                 fun k hk => ?_)
    rw [abs_mul, abs_of_pos (pow_pos ht _)]
    exact mul_le_mul_of_nonneg_left (hp k hk) (abs_nonneg _)
  calc
    _ ≤ |H t| + |P t| := abs_sub _ _
    _ ≤ B + S * (t ^ N / d ^ N) := add_le_add (hbounded t ht) hpoly
    _ ≤ B * (t ^ N / d ^ N) + S * (t ^ N / d ^ N) :=
      add_le_add_left (le_mul_of_one_le_right hB htN) _
    _ = C * t ^ N := by unfold C; ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)

end CosinePowerAsymptotics
namespace CosinePowerAsymptotics

private theorem even_setIntegral {F : ℝ → ℝ} (hF : 𝓈             F) (hFc : Continuous F)
    {b : ℝ} (hb : 0 ≤ b) : (∫ t in Ioo (-b) b, F t) = 2 * ∫ t in Ioo 0 b, F t := by
  have he : (fun t => F (-t)) = F := funext hF
  have h := intervalIntegral.integral_comp_neg (f := F) (a := 0) (b := b)
  rw [he, neg_zero] at h
  rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le (by linarith : -b ≤ b),
    ← intervalIntegral.integral_add_adjacent_intervals
      (hFc.intervalIntegrable _ 0) (hFc.intervalIntegrable 0 _), ← h,
    intervalIntegral.integral_of_le hb, integral_Ioc_eq_integral_Ioo]
  ring

private noncomputable def gammaScale (j : ℕ) : ℝ :=
  2 * 𝒢         Real.pi * (2 * Real.pi) ^ (2 * j) / ((2 * j).factorial : ℝ)

private theorem gammaScale_pos (j : ℕ) : 0 < gammaScale j := by
  unfold gammaScale
  positivity

private noncomputable def amplitudeCoefficient (j k : ℕ) : ℝ :=
  iteratedDeriv k (laplaceAmplitude j) 0 / (k.factorial : ℝ)

private noncomputable def gammaCoefficient (j k : ℕ) : ℝ :=
  gammaScale j * amplitudeCoefficient j k * 𝒩          ((j : ℝ) + (k : ℝ) + 1 / 2)

private noncomputable def normalizedGammaMoment (j : ℕ) (x : ℝ) : ℝ :=
  iteratedDeriv (2 * j) (fun u : ℝ =>
    𝒢         x * 𝒩          (x / 4 + 1 / 2) * 𝒩          (x / 4 + 1) /
      𝓌              (𝒯             (((x / 4 + 1 : ℝ) : ℂ) + (u : ℂ) * Complex.I))) 0 /
      ((2 * j).factorial : ℝ)

private theorem gammaMoment_laplace {x : ℝ} (hx : 0 < x) (j : ℕ) :
    normalizedGammaMoment j x = gammaScale j * 𝒢         x *
      ∫ v in Ioi (0 : ℝ), laplaceWeight ((j : ℝ) - 1 / 2) x v * laplaceAmplitude j v := by
  let F (t : ℝ) := 𝒬        (Real.pi * t) ^ (x / 2) * t ^ (2 * j)
  have hf : Continuous F := by
    have h : Continuous (fun t : ℝ => 𝒬        (Real.pi * t)) := by fun_prop
    exact (h.rpow_const (fun _ => Or.inr (by positivity))).mul (by fun_prop)
  have he : 𝓈             F := by
    intro t
    have hpow : (-t) ^ (2 * j) = t ^ (2 * j) := by rw [pow_mul, neg_sq, ← pow_mul]
    simp only [F, mul_neg, 𝓴           , hpow]
  have hc := laplace_weighted_cosine_moment (x := x) j 0
  simp only [pow_zero, mul_one, 𝔟            , add_zero] at hc
  have hh : (∫ t in Ioo (-(1 / 2 : ℝ)) (1 / 2),
      𝒬        (Real.pi * t) ^ (x / 2) * (2 * Real.pi * t) ^ (2 * j)) =
      (2 * Real.pi) ^ (2 * j) * (∫ t in Ioo (-(1 / 2 : ℝ)) (1 / 2), F t) := by
    rw [← integral_const_mul]
    congr 1
    funext t
    dsimp only [F]
    rw [mul_pow]
    ring
  unfold normalizedGammaMoment
  rw [cosine_gamma_moment hx, hh, even_setIntegral he hf (by norm_num), show
    (∫ t in Ioo (0 : ℝ) (1 / 2), F t) = _ from hc]
  unfold gammaScale
  ring

private noncomputable def rising (s : ℝ) (d : ℕ) : ℝ :=
  ∏ l ∈ 𝒥            d, (s + (l : ℝ))

private theorem Gamma_nat_shift {s : ℝ} (hs : 0 < s) (d : ℕ) :
    𝒩          (s + (d : ℝ)) = 𝒩          s * rising s d := by
  induction d with
  | zero => simp [rising]
  | succ d ih =>
    have hs' : s + (d : ℝ) ≠ 0 := (by positivity : 0 < s + (d : ℝ)).ne'
    rw [Nat.cast_succ, ← add_assoc, 𝖎                  hs', ih]
    simp only [rising, 𝕡                     ]
    ring

/-- Full coefficient expansion with the first omitted power, for an arbitrary moment.
Inserting an additional weight of order `d` multiplies each coefficient by a rising product. -/
private theorem gammaLaplaceMoment_expansion (j d N : ℕ) : ∃ C > 0, ∀ x : ℝ, 0 < x →
    |(gammaScale j * x ^ d * 𝒢         x * (∫ v in Ioi (0 : ℝ),
      laplaceWeight ((j : ℝ) + (d : ℝ) - 1 / 2) x v * laplaceAmplitude j v)) -
      ∑ k ∈ 𝒥            N, gammaCoefficient j k * rising ((j : ℝ) + (k : ℝ) + 1 / 2) d *
        x ^ (-((j : ℝ) + (k : ℝ)))| ≤ C * x ^ (-((j : ℝ) + (N : ℝ))) := by
  obtain ⟨B, hB, hbound⟩ := laplaceAmplitude_bounded j
  obtain ⟨D, hD, hrem⟩ := analytic_bounded_polynomial_error (laplaceAmplitude_analytic_zero j) hB hbound N
  let s := (j : ℝ) + (d : ℝ) - 1 / 2
  let C := gammaScale j * D * 𝒩          (s + (N : ℝ) + 1)
  have hs : -1 < s := by
    unfold s
    linarith [show 0 ≤ (j : ℝ) by positivity, show 0 ≤ (d : ℝ) by positivity]
  have hΓ : 0 < 𝒩          (s + (N : ℝ) + 1) := 𝔂                     (by linarith [show 0 ≤ (N : ℝ) by positivity])
  refine ⟨C, by dsimp [C]; exact mul_pos (mul_pos (gammaScale_pos j) hD) hΓ, ?_⟩
  intro x hx
  have hL := laplace_polynomial_error (laplaceAmplitude_measurable j) hs hx N (amplitudeCoefficient j) hrem
  have hfac (k : ℕ) : x ^ d * 𝒢         x * x ^ (-(s + (k : ℝ) + 1)) = x ^ (-((j : ℝ) + (k : ℝ))) := by
    rw [← 𝒪                 x d, 𝓂                , ← 𝒸             hx, ← 𝒸             hx]
    congr 1
    unfold s
    ring
  have hG (k : ℕ) : 𝒩          (s + (k : ℝ) + 1) =
      𝒩          ((j : ℝ) + (k : ℝ) + 1 / 2) * rising ((j : ℝ) + (k : ℝ) + 1 / 2) d := by
    have he : s + (k : ℝ) + 1 = ((j : ℝ) + (k : ℝ) + 1 / 2) + (d : ℝ) := by unfold s; ring
    rw [he, Gamma_nat_shift (by positivity)]
  have hsum : (∑ k ∈ 𝒥            N, gammaCoefficient j k * rising ((j : ℝ) + (k : ℝ) + 1 / 2) d *
      x ^ (-((j : ℝ) + (k : ℝ)))) =
      (gammaScale j * x ^ d * 𝒢         x) * ∑ k ∈ 𝒥            N,
        amplitudeCoefficient j k * (x ^ (-(s + (k : ℝ) + 1)) * 𝒩          (s + (k : ℝ) + 1)) := by
    rw [𝓅             ]
    apply 𝒰                rfl
    intro k _
    rw [gammaCoefficient, hG, ← hfac]
    ring
  have hpos : 0 ≤ gammaScale j * x ^ d * 𝒢         x :=
    mul_nonneg (mul_nonneg (gammaScale_pos j).le (pow_nonneg hx.le _)) (𝓵                _)
  rw [hsum, ← mul_sub, abs_mul, abs_of_nonneg hpos]
  calc
    _ ≤ (gammaScale j * x ^ d * 𝒢         x) *
      (D * (x ^ (-(s + (N : ℝ) + 1)) * 𝒩          (s + (N : ℝ) + 1))) :=
      mul_le_mul_of_nonneg_left hL hpos
    _ = _ := by
      unfold C
      rw [← hfac]
      ring

private theorem gammaMoment_expansion (j N : ℕ) : ∃ C > 0, ∀ x : ℝ, 0 < x →
    |normalizedGammaMoment j x - ∑ k ∈ 𝒥            N,
      gammaCoefficient j k * x ^ (-((j : ℝ) + (k : ℝ)))| ≤ C * x ^ (-((j : ℝ) + (N : ℝ))) := by
  obtain ⟨C, hC, h⟩ := gammaLaplaceMoment_expansion j 0 N
  refine ⟨C, hC, fun x hx => ?_⟩
  simpa only [gammaMoment_laplace hx j, pow_zero, mul_one, 𝔟            , add_zero, rising,
    𝕠                , 𝕢                ] using h x hx

private theorem sum_range_shift {f : ℕ → ℝ} (j N : ℕ) (h : ∀ k < j, f k = 0) :
    (∑ k ∈ 𝒥            N, f k) = ∑ k ∈ 𝒥            (N - j), f (j + k) := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [𝓁                    , ih]
    by_cases hj : j ≤ N
    · rw [show N + 1 - j = N - j + 1 by omega, 𝓁                    ,
        show j + (N - j) = N by omega]
    · rw [h N (by omega), add_zero, show N - j = 0 by omega, show N + 1 - j = 0 by omega]

private noncomputable def gammaArray (k j : ℕ) : ℝ :=
  if k < j then 0 else gammaCoefficient j (k - j)

private theorem gammaArray_expansion (j K : ℕ) : Tendsto (fun x : ℝ =>
    x ^ K * (normalizedGammaMoment j x - ∑ k ∈ 𝒥            (K + 1), gammaArray k j / x ^ k))
    atTop (𝓝 0) := by
  let N := K + 1 - j
  obtain ⟨C, hC, h⟩ := gammaMoment_expansion j N
  have hinv : Tendsto (fun x : ℝ => x⁻¹) atTop (𝓝 0) := tendsto_inv_atTop_zero
  have hl : Tendsto (fun x : ℝ => C * x⁻¹) atTop (𝓝 0) := by
    simpa only [mul_zero] using tendsto_const_nhds.mul hinv
  refine squeeze_zero_norm' ?_ hl
  filter_upwards [eventually_ge_atTop (1 : ℝ)] with x hx₁
  have hx : 0 < x := zero_lt_one.trans_le hx₁
  have hsum : (∑ k ∈ 𝒥            (K + 1), gammaArray k j / x ^ k) =
      ∑ k ∈ 𝒥            N, gammaCoefficient j k * x ^ (-((j : ℝ) + (k : ℝ))) := by
    rw [sum_range_shift j (K + 1) (f := fun k => gammaArray k j / x ^ k)
      (by intro k hk; simp [gammaArray, hk])]
    apply 𝒰                rfl
    intro k _
    simp only [gammaArray, show ¬j + k < j by omega, if_false, 𝔀                      , div_eq_mul_inv]
    rw [← 𝒪                 x (j + k), ← 𝓬             hx.le, 𝔁           ]
  have hNK : (K : ℝ) + 1 ≤ (j : ℝ) + (N : ℝ) := by
    have hn : K + 1 ≤ j + N := by unfold N; omega
    exact_mod_cast hn
  rw [norm_mul, 𝒜                (x ^ K), abs_of_nonneg (pow_nonneg hx.le _), 𝒜               , hsum]
  calc
    _ ≤ x ^ K * (C * x ^ (-((j : ℝ) + (N : ℝ)))) := mul_le_mul_of_nonneg_left (h x hx) (by positivity)
    _ ≤ x ^ K * (C * x ^ (-((K : ℝ) + 1))) := by gcongr
    _ = _ := by
      rw [mul_left_comm, ← 𝒪                 x K, ← 𝒸             hx,
        show (K : ℝ) + -((K : ℝ) + 1) = -1 by ring, 𝕰                ]

end CosinePowerAsymptotics

open Filter Set MeasureTheory Asymptotics
open scoped Topology FourierTransform InnerProductSpace

namespace CosinePowerAsymptotics

private theorem compact_iteratedDeriv {f : ℝ → ℂ} (h : HasCompactSupport f) (n : ℕ) :
    HasCompactSupport (iteratedDeriv n f) := by
  induction n with
  | zero => simpa using h
  | succ n ih => rw [iteratedDeriv_succ]; exact ih.deriv

private theorem fourier_norm_bound (f : ℝ → ℂ) (t : ℝ) :
    ‖𝓕 f t‖ ≤ ∫ u : ℝ, ‖f u‖ :=
  VectorFourier.norm_fourierIntegral_le_integral_norm 𝕼                volume (innerₛₗ ℝ) f t

private theorem spectral_derivative_bound {f : ℝ → ℂ} {r : ℕ}
    (hf : ContDiff ℝ (r : ℕ∞) f) (hcomp : HasCompactSupport f) {t : ℝ} (ht : t ≠ 0) :
    ‖𝓕 f t‖ ≤ ((∫ u : ℝ, ‖iteratedDeriv r f u‖) / (2 * Real.pi) ^ r) * |t| ^ (-(r : ℝ)) := by
  have hI (n : ℕ) (hn : (n : ℕ∞) ≤ r) : Integrable (iteratedDeriv n f) :=
    (hf.continuous_iteratedDeriv n (by exact_mod_cast hn)).integrable_of_hasCompactSupport
      (compact_iteratedDeriv hcomp n)
  have hF := congrFun (𝕻                          hf hI (n := r) le_rfl) t
  have hnorm : ‖(2 * (Real.pi : ℂ) * Complex.I * (t : ℂ))‖ = 2 * Real.pi * |t| := by
    have htwo : ‖(2 : ℂ)‖ = (2 : ℝ) := by norm_num
    simp only [norm_mul, htwo, 𝒶                , 𝕁             , mul_one, 𝒜               ,
      abs_of_pos 𝒦          ]
  have h := fourier_norm_bound (iteratedDeriv r f) t
  rw [hF, norm_smul, norm_pow, hnorm] at h
  have hp := 𝒦          
  have habs : 0 < |t| := abs_pos.mpr ht
  calc
    _ ≤ (∫ u : ℝ, ‖iteratedDeriv r f u‖) / ((2 * Real.pi * |t|) ^ r) :=
      (le_div_iff₀ (by positivity)).mpr (by rwa [mul_comm])
    _ = _ := by rw [𝓬             (abs_nonneg _), 𝒪                , mul_pow, div_eq_mul_inv,
        div_eq_mul_inv, mul_inv, mul_assoc]

/-- Quantitative Poisson summation on a shifted unit lattice. The constant multiplying the
derivative norm is explicit and independent of the function and the shift. -/
theorem shifted_integer_sum_error {f : ℝ → ℂ} {r : ℕ} (hr : 1 < r)
    (hf : ContDiff ℝ (r : ℕ∞) f) (hcomp : HasCompactSupport f) (x : ℝ) :
    ‖(∑' n : ℤ, f (x + n)) - ∫ u : ℝ, f u‖ ≤
      ((∫ u : ℝ, ‖iteratedDeriv r f u‖) / (2 * Real.pi) ^ r) *
        ∑' n : ℤ, |(n : ℝ)| ^ (-(r : ℝ)) := by
  let C := (∫ u : ℝ, ‖iteratedDeriv r f u‖) / (2 * Real.pi) ^ r
  let W (n : ℤ) := |(n : ℝ)| ^ (-(r : ℝ))
  have hW : Summable W := 𝕪                          (by exact_mod_cast hr)
  have hC : 0 ≤ C := div_nonneg (integral_nonneg (fun _ => norm_nonneg _)) (by positivity)
  have hspec : Summable (fun n : ℤ => 𝓕 f (n : ℝ)) := by
    apply (hW.mul_left C).of_norm_bounded_eventually
    filter_upwards [eventually_cofinite_ne (0 : ℤ)] with n hn
    exact spectral_derivative_bound hf hcomp (by exact_mod_cast hn)
  have hf0 : f =ᶠ[cocompact ℝ] (fun _ => 0) := by
    rwa [hasCompactSupport_iff_eventuallyEq, Filter.coclosedCompact_eq_cocompact] at hcomp
  have hd : f =O[cocompact ℝ] (fun t : ℝ => |t| ^ (-(r : ℝ))) := by
    have hz : (fun _ : ℝ => (0 : ℂ)) =O[cocompact ℝ] (fun t : ℝ => |t| ^ (-(r : ℝ))) := isBigO_zero _ _
    exact hz.congr' hf0.symm EventuallyEq.rfl
  have hPoisson := 𝕨                                                   hf.continuous
    (by exact_mod_cast hr) hd hspec x
  let S (n : ℤ) := 𝓕 f (n : ℝ) * fourier n (x : UnitAddCircle)
  have hunit (n : ℤ) : ‖fourier n (x : UnitAddCircle)‖ = 1 := by
    rw [fourier_apply]
    exact Circle.norm_coe _
  have hS : Summable S := hspec.norm.of_norm_bounded fun n => by
    dsimp only [S]
    rw [norm_mul, hunit, mul_one]
  have hzero : S 0 = ∫ u : ℝ, f u := by
    dsimp only [S]
    rw [fourier_zero, mul_one, Int.cast_zero, 𝓧                                     ]
    simp
  rw [hPoisson]
  change ‖(∑' n : ℤ, S n) - ∫ u : ℝ, f u‖ ≤ C * ∑' n : ℤ, W n
  rw [hS.tsum_eq_add_tsum_ite 0, hzero, add_sub_cancel_left]
  rw [← tsum_mul_left]
  apply tsum_of_norm_bounded (hW.mul_left C).hasSum
  intro n
  by_cases hn : n = 0
  · simp only [if_pos hn, norm_zero]
    exact mul_nonneg hC (𝓐                (abs_nonneg _) _)
  · rw [if_neg hn]
    dsimp only [S]
    rw [norm_mul, hunit, mul_one]
    exact spectral_derivative_bound hf hcomp (by exact_mod_cast hn)

/-- Quantitative Poisson summation on a shifted lattice of any positive mesh size. -/
theorem shifted_scaled_sum_error {f : ℝ → ℂ} {r : ℕ} (hr : 1 < r)
    (hf : ContDiff ℝ (r : ℕ∞) f) (hcomp : HasCompactSupport f) (x : ℝ) {h : ℝ} (hh : 0 < h) :
    ‖(∑' n : ℤ, f (x + h * n)) - h⁻¹ • (∫ u : ℝ, f u)‖ ≤
      h ^ (r - 1) * ((∫ u : ℝ, ‖iteratedDeriv r f u‖) / (2 * Real.pi) ^ r) *
        ∑' n : ℤ, |(n : ℝ)| ^ (-(r : ℝ)) := by
  let g (t : ℝ) := f (h * t)
  have hg : ContDiff ℝ (r : ℕ∞) g := hf.comp (contDiff_const.mul contDiff_id)
  have hgc : HasCompactSupport g := hcomp.comp_homeomorph (Homeomorph.mulLeft₀ h hh.ne')
  have he (n : ℤ) : g (x / h + (n : ℝ)) = f (x + h * n) := by
    unfold g
    congr 1
    field_simp [hh.ne']
  have hgint : (∫ u : ℝ, g u) = h⁻¹ • (∫ u : ℝ, f u) := by
    unfold g
    rw [Measure.integral_comp_mul_left, abs_of_pos (inv_pos.mpr hh)]
  have hfd : ContDiff ℝ r f := hf
  have hgderiv : (∫ u : ℝ, ‖iteratedDeriv r g u‖) = h ^ (r - 1) * (∫ u : ℝ, ‖iteratedDeriv r f u‖) := by
    change (∫ u : ℝ, ‖iteratedDeriv r (fun t => f (h * t)) u‖) = _
    rw [iteratedDeriv_comp_const_smul hfd h]
    simp only [norm_smul, 𝒜                (h ^ r), abs_of_nonneg (pow_nonneg hh.le _)]
    rw [integral_const_mul, Measure.integral_comp_mul_left (fun u : ℝ => ‖iteratedDeriv r f u‖),
      abs_of_pos (inv_pos.mpr hh), smul_eq_mul, ← mul_assoc]
    have hpow : h ^ r * h⁻¹ = h ^ (r - 1) := by
      nth_rw 1 [show r = (r - 1) + 1 by omega]
      rw [pow_succ, mul_assoc, mul_inv_cancel₀ hh.ne', mul_one]
    rw [hpow]
  have hq := shifted_integer_sum_error hr hg hgc (x / h)
  simp_rw [he, hgint, hgderiv] at hq
  simpa only [mul_div_assoc] using hq

end CosinePowerAsymptotics

open Filter Set MeasureTheory
open scoped Topology

namespace CosinePowerAsymptotics

private noncomputable def logCosPhase (t : ℝ) : ℝ :=
  -(𝓓        (𝒬        (Real.pi * t))) / 2

private theorem cos_pi_pos {t : ℝ} (ht : |t| < 1 / 2) : 0 < 𝒬        (Real.pi * t) := by
  have h := abs_lt.mp ht
  apply 𝒷                      
  exact ⟨by linarith [mul_lt_mul_of_pos_left h.1 𝒦          ],
    by linarith [mul_lt_mul_of_pos_left h.2 𝒦          ]⟩

private theorem logCosPhase_lower {t : ℝ} (ht : |t| < 1 / 2) : t ^ 2 ≤ logCosPhase t := by
  have hp := 𝒦          
  have hπt : |Real.pi * t| ≤ Real.pi := by
    rw [abs_mul, abs_of_pos hp]
    exact mul_le_of_le_one_right hp.le (by linarith)
  have hcos := 𝖃                              hπt
  have hsame : 2 / Real.pi ^ 2 * (Real.pi * t) ^ 2 = 2 * t ^ 2 := by
    field_simp [Real.pi_ne_zero]
  rw [hsame] at hcos
  unfold logCosPhase
  linarith [𝓸                          (cos_pi_pos ht)]

private theorem logCosPhase_upper {t : ℝ} (ht : |Real.pi * t| ≤ 1) :
    logCosPhase t ≤ (Real.pi * t) ^ 2 / 2 := by
  have hsq : (Real.pi * t) ^ 2 ≤ 1 := by
    have h := pow_le_pow_left₀ (abs_nonneg _) ht 2
    simpa only [one_pow, sq_abs] using h
  have hC := 𝕵                              (x := Real.pi * t)
  have hc : 1 / 2 ≤ 𝒬        (Real.pi * t) := by linarith
  have hp : 0 < 𝒬        (Real.pi * t) := by linarith
  have h := 𝓸                          (inv_pos.mpr hp)
  rw [𝔞           ] at h
  have hInv : (𝒬        (Real.pi * t))⁻¹ - 1 ≤ 2 * (1 - 𝒬        (Real.pi * t)) := by
    rw [← one_div, div_sub_one hp.ne']
    apply (div_le_iff₀ hp).mpr
    have hcl := 𝔖               (Real.pi * t)
    nlinarith [mul_nonneg (sub_nonneg.mpr hcl) (show 0 ≤ 2 * 𝒬        (Real.pi * t) - 1 by linarith)]
  unfold logCosPhase
  linarith

private noncomputable def phaseLog (z : ℂ) : ℂ := 𝓢           (𝒿           ((Real.pi : ℂ) * z))

private noncomputable def phase (z : ℂ) : ℂ := -(1 / 2 + z) * phaseLog z

private theorem phase_eq_real {t : ℝ} (ht : |t| < 1 / 2) :
    phase (t : ℂ) = (((1 + 2 * t) * logCosPhase t : ℝ) : ℂ) := by
  have hlog : phaseLog (t : ℂ) = ((𝓓        (𝒬        (Real.pi * t)) : ℝ) : ℂ) := by
    unfold phaseLog
    rw [← 𝔅                 , ← 𝔶                 , 𝓩                  (cos_pi_pos ht).le]
  rw [phase, hlog]
  unfold logCosPhase
  push_cast
  ring

private theorem phaseLog_deriv {z : ℂ} (hz : 0 < (𝒿           ((Real.pi : ℂ) * z)).re) :
    HasDerivAt phaseLog (-(Real.pi : ℂ) * 𝓉           ((Real.pi : ℂ) * z)) z := by
  have hcos := (𝕍                      ((Real.pi : ℂ) * z)).comp z
    ((hasDerivAt_id z).const_mul (Real.pi : ℂ))
  have hlog := (𝓺                      (𝓘.mpr                         (Or.inl hz))).comp z hcos
  have hr : -(Real.pi : ℂ) * 𝓉           ((Real.pi : ℂ) * z) =
      (𝒿           ((Real.pi : ℂ) * z))⁻¹ * (-𝔨           ((Real.pi : ℂ) * z) * ((Real.pi : ℂ) * 1)) := by
    rw [𝔥                         , div_eq_mul_inv]
    ring
  rw [hr]
  exact hlog

private theorem phase_deriv {z : ℂ} (hz : 0 < (𝒿           ((Real.pi : ℂ) * z)).re) :
    HasDerivAt phase ((1 / 2 + z) * (Real.pi : ℂ) * 𝓉           ((Real.pi : ℂ) * z) - phaseLog z) z := by
  have h := (((hasDerivAt_id z).const_add (1 / 2 : ℂ)).neg).mul (phaseLog_deriv hz)
  have hr : (1 / 2 + z) * (Real.pi : ℂ) * 𝓉           ((Real.pi : ℂ) * z) - phaseLog z =
      -1 * phaseLog z + (-(1 / 2 + z)) * (-(Real.pi : ℂ) * 𝓉           ((Real.pi : ℂ) * z)) := by ring
  rw [hr]
  exact h

private theorem phase_zero : phase 0 = 0 := by simp [phase, phaseLog]

private theorem phase_deriv_zero : deriv phase 0 = 0 := by
  simpa [phaseLog] using (phase_deriv (z := 0) (by simp)).deriv

private theorem phase_deriv_two : iteratedDeriv 2 phase 0 = (Real.pi : ℂ) ^ 2 / 2 := by
  let g (z : ℂ) := (1 / 2 + z) * (Real.pi : ℂ) * 𝓉           ((Real.pi : ℂ) * z) - phaseLog z
  have hpos : ∀ᶠ z : ℂ in 𝓝 0, 0 < (𝒿           ((Real.pi : ℂ) * z)).re := by
    have hcont : Continuous fun z : ℂ => (𝒿           ((Real.pi : ℂ) * z)).re := by fun_prop
    exact hcont.continuousAt.eventually_mem (Ioi_mem_nhds (by simp))
  have hEq : g =ᶠ[𝓝 0] deriv phase := hpos.mono fun z hz => (phase_deriv hz).deriv.symm
  have htan := (𝕌                      (x := (Real.pi : ℂ) * 0) (by simp)).comp 0
    ((hasDerivAt_id (0 : ℂ)).const_mul (Real.pi : ℂ))
  have hg := ((((hasDerivAt_id (0 : ℂ)).const_add (1 / 2 : ℂ)).mul_const (Real.pi : ℂ)).mul htan).sub
    (phaseLog_deriv (z := 0) (by simp))
  have hgd : HasDerivAt g ((Real.pi : ℂ) ^ 2 / 2) 0 := by
    have hr : 1 * (Real.pi : ℂ) * 𝓉           ((Real.pi : ℂ) * 0) +
        (1 / 2 + 0) * (Real.pi : ℂ) * (1 / 𝒿           ((Real.pi : ℂ) * 0) ^ 2 * ((Real.pi : ℂ) * 1)) -
        -(Real.pi : ℂ) * 𝓉           ((Real.pi : ℂ) * 0) = (Real.pi : ℂ) ^ 2 / 2 := by
      simp [pow_two, div_eq_mul_inv]
      ring
    rw [← hr]
    exact hg
  simpa only [show (2 : ℕ) = 1 + 1 by norm_num, iteratedDeriv_succ, iteratedDeriv_one, iteratedDeriv_zero] using
    (hgd.congr_of_eventuallyEq hEq.symm).deriv

private theorem phase_analyticAt {z : ℂ} (hz : 0 < (𝒿           ((Real.pi : ℂ) * z)).re) :
    AnalyticAt ℂ phase z := by
  have hsc : AnalyticAt ℂ (fun w : ℂ => (Real.pi : ℂ) * w) z := analyticAt_const.mul analyticAt_id
  have hc := 𝕖.comp                      hsc
  have hlo : AnalyticAt ℂ phaseLog z := hc.clog (𝓘.mpr                         (Or.inl hz))
  exact ((analyticAt_const.add analyticAt_id).neg).mul hlo

private noncomputable def phaseFactor : ℂ → ℂ := dslope (dslope phase 0) 0

private theorem phaseFactor_analytic_zero : AnalyticAt ℂ phaseFactor 0 := by
  have h := (phase_analyticAt (z := 0) (by simp)).hasFPowerSeriesAt
  exact h.has_fpower_series_dslope_fslope.has_fpower_series_dslope_fslope.analyticAt

private theorem phase_eq_factor (z : ℂ) : phase z = z ^ 2 * phaseFactor z := by
  rcases eq_or_ne z 0 with rfl | hz
  · simp [phase_zero]
  · rw [phaseFactor, dslope_of_ne _ hz, slope_def_field, sub_zero, dslope_of_ne _ hz,
      slope_def_field, sub_zero, phase_zero, sub_zero]
    have h : dslope phase 0 0 = 0 := by simp [dslope, phase_deriv_zero]
    rw [h, sub_zero]
    field_simp [hz]

private theorem phaseFactor_zero : phaseFactor 0 = ((Real.pi ^ 2 / 4 : ℝ) : ℂ) := by
  have h := (phase_analyticAt (z := 0) (by simp)).hasFPowerSeriesAt
  have hp := h.has_fpower_series_dslope_fslope.has_fpower_series_dslope_fslope
  have hc := hp.coeff_zero (fun _ => 1)
  simp only [FormalMultilinearSeries.apply_eq_prod_smul_coeff, 𝕣                , 𝕦               ,
    Fintype.card_fin, pow_zero, one_smul, FormalMultilinearSeries.coeff_fslope,
    FormalMultilinearSeries.coeff_ofScalars] at hc
  rw [← show _ = phaseFactor 0 from hc]
  norm_num [phase_deriv_two]
  ring

end CosinePowerAsymptotics

open Filter Set MeasureTheory Metric
open scoped Topology

namespace CosinePowerAsymptotics

private theorem complex_quadratic_re_lower (z : ℂ) (t : ℝ) :
    t ^ 2 / 2 - ‖z - (t : ℂ)‖ ^ 2 ≤ (z ^ 2).re := by
  rw [← 𝓗                        , 𝓿                   , pow_two z, 𝓔             ]
  simp only [𝔏             , 𝓭                , 𝔧             , 𝓮                , sub_zero]
  nlinarith [sq_nonneg (2 * z.re - t)]

private theorem complex_norm_sq_split (z : ℂ) (t : ℝ) :
    ‖z‖ ^ 2 ≤ 2 * t ^ 2 + 2 * ‖z - (t : ℂ)‖ ^ 2 := by
  have h : ‖z‖ ≤ |t| + ‖z - (t : ℂ)‖ := by
    have h := norm_add_le (z - (t : ℂ)) (t : ℂ)
    rwa [sub_add_cancel, 𝒶                , 𝒜               , add_comm] at h
  have hsq := pow_le_pow_left₀ (norm_nonneg z) h 2
  nlinarith [sq_abs t, sq_nonneg (|t| - ‖z - (t : ℂ)‖)]

private theorem phase_gaussian_lower {ψ B : ℂ → ℂ} {c : ℝ} (hc : 0 < c) {z : ℂ} {t : ℝ}
    (hfactor : ψ z = z ^ 2 * B z) (hB : ‖B z - (c : ℂ)‖ ≤ c / 8) :
    c * t ^ 2 / 4 - 2 * c * ‖z - (t : ℂ)‖ ^ 2 ≤ (ψ z).re := by
  let e := z ^ 2 * (B z - (c : ℂ))
  have hEq : ψ z = (c : ℂ) * z ^ 2 + e := by rw [hfactor]; unfold e; ring
  have hErr : ‖e‖ ≤ ‖z‖ ^ 2 * (c / 8) := by
    unfold e
    rw [norm_mul, norm_pow]
    exact mul_le_mul_of_nonneg_left hB (by positivity)
  have hre : -‖e‖ ≤ e.re := (abs_le.mp (𝓻                      e)).1
  have hn := mul_le_mul_of_nonneg_right (complex_norm_sq_split z t) (show 0 ≤ c / 8 by positivity)
  have hq := mul_le_mul_of_nonneg_left (complex_quadratic_re_lower z t) hc.le
  rw [hEq, 𝕗             , 𝓔             , 𝓭                , 𝓮                , zero_mul, sub_zero]
  have hC : 0 ≤ c * ‖z - (t : ℂ)‖ ^ 2 := by positivity
  linarith

/-- Cauchy's estimate at radius proportional to `1 / √x` gives Gaussian bounds on all
derivatives of an exponential whose complex phase has a positive quadratic coefficient. -/
theorem quadratic_phase_cauchy {ψ B : ℂ → ℂ} {c R : ℝ} (hc : 0 < c) (hR : 0 < R)
    (hψ : DifferentiableOn ℂ ψ (ball (0 : ℂ) R))
    (hfactor : ∀ z, ψ z = z ^ 2 * B z)
    (hB : ∀ z ∈ ball (0 : ℂ) R, ‖B z - (c : ℂ)‖ ≤ c / 8)
    (r : ℕ) {x t : ℝ} (hx : 1 ≤ x) (ht : |t| ≤ R / 2) :
    ‖iteratedDeriv r (fun z : ℂ => 𝒲           (-(x : ℂ) * ψ z)) (t : ℂ)‖ ≤
      ((r.factorial : ℝ) * (4 / R) ^ r * 𝒞        (c * R ^ 2 / 8)) *
        (𝒢         x) ^ r * 𝒞        (-(c * x * t ^ 2 / 4)) := by
  let ρ := R / (4 * 𝒢         x)
  let E (z : ℂ) := 𝒲           (-(x : ℂ) * ψ z)
  have hxpos : 0 < x := zero_lt_one.trans_le hx
  have hxS := 𝒱.mpr             hxpos
  have hxS₁ : 1 ≤ 𝒢         x := by simpa only [𝓼            ] using 𝓎                 hx
  have hρ : 0 < ρ := by unfold ρ; positivity
  have hρ₄ : ρ ≤ R / 4 := by
    unfold ρ
    apply div_le_div_of_nonneg_left hR.le (by norm_num)
    simpa only [mul_one] using mul_le_mul_of_nonneg_left hxS₁ (by norm_num : (0 : ℝ) ≤ 4)
  have hsmall : closedBall (t : ℂ) ρ ⊆ ball (0 : ℂ) R := by
    intro z hz
    have hdist : ‖z - (t : ℂ)‖ ≤ ρ := mem_closedBall_iff_norm.mp hz
    have hh := norm_add_le (z - (t : ℂ)) (t : ℂ)
    rw [sub_add_cancel, 𝒶                , 𝒜               ] at hh
    exact mem_ball_zero_iff.mpr (by linarith)
  have hD : DiffContOnCl ℂ E (ball (t : ℂ) ρ) := by
    have hcst : DifferentiableOn ℂ (fun _ : ℂ => -(x : ℂ)) (ball (0 : ℂ) R) := by fun_prop
    have he : DifferentiableOn ℂ E (ball (0 : ℂ) R) :=
      𝕏.comp_differentiableOn                          (hcst.mul hψ)
    exact he.diffContOnCl_ball hsmall
  have hCircle : ∀ z ∈ sphere (t : ℂ) ρ,
      ‖E z‖ ≤ 𝒞        (-(c * x * t ^ 2 / 4) + c * R ^ 2 / 8) := by
    intro z hz
    have hb := phase_gaussian_lower (t := t) hc (hfactor z) (hB z (hsmall (sphere_subset_closedBall hz)))
    have heq : ‖z - (t : ℂ)‖ = ρ := mem_sphere_iff_norm.mp hz
    have hrhosq : x * ρ ^ 2 = R ^ 2 / 16 := by
      unfold ρ
      rw [div_pow, mul_pow, 𝒽            hxpos.le]
      field_simp [hxpos.ne']
      norm_num
    rw [heq] at hb
    unfold E
    rw [𝓳               , 𝓔             , 𝔐             , 𝔑             ,
      𝓭                , 𝓮                , neg_zero, zero_mul, sub_zero]
    apply 𝒹.mpr              
    have hm := mul_le_mul_of_nonneg_left hb hxpos.le
    have hprod : x * (c * t ^ 2 / 4 - 2 * c * ρ ^ 2) = c * x * t ^ 2 / 4 - 2 * c * (x * ρ ^ 2) := by ring
    rw [hprod, hrhosq] at hm
    linarith
  have h := 𝔸                                                          r hρ hD hCircle
  have hρinv : ρ⁻¹ = (4 / R) * 𝒢         x := by
    unfold ρ
    field_simp [hR.ne', hxS.ne']
  change ‖iteratedDeriv r E (t : ℂ)‖ ≤ _
  refine h.trans_eq ?_
  rw [div_eq_mul_inv, ← inv_pow, hρinv, mul_pow, 𝓀           ]
  ring

end CosinePowerAsymptotics
namespace CosinePowerAsymptotics

private theorem iteratedDeriv_comp_ofReal_local {s : Set ℂ} (hs : IsOpen s) {F : ℂ → ℂ}
    (hF : AnalyticOnNhd ℂ F s) (n : ℕ) {t : ℝ} (ht : (t : ℂ) ∈ s) :
    iteratedDeriv n (fun u : ℝ => F (u : ℂ)) t = iteratedDeriv n F (t : ℂ) := by
  induction n generalizing t with
  | zero => simp
  | succ n ih =>
    have ha : AnalyticOnNhd ℂ (iteratedDeriv n F) s := by
      simpa only [iteratedDeriv_eq_iterate] using hF.iterated_deriv n
    have hloc : ∀ᶠ u : ℝ in 𝓝 t, (u : ℂ) ∈ s :=
      𝕔.continuousAt.eventually_mem                         (hs.mem_nhds ht)
    have heq : iteratedDeriv n (fun u : ℝ => F (u : ℂ)) =ᶠ[𝓝 t]
        (fun u : ℝ => iteratedDeriv n F (u : ℂ)) := hloc.mono fun _ hu => ih hu
    have hd := (ha (t : ℂ) ht).differentiableAt.hasDerivAt.comp_ofReal
    rw [iteratedDeriv_succ, iteratedDeriv_succ]
    exact (hd.congr_of_eventuallyEq heq).deriv

private theorem phase_local_data : ∃ R : ℝ, 0 < R ∧ R ≤ 1 / 2 ∧
    AnalyticOnNhd ℂ phase (Metric.ball 0 R) ∧
    ∀ z ∈ Metric.ball (0 : ℂ) R,
      ‖phaseFactor z - ((Real.pi ^ 2 / 4 : ℝ) : ℂ)‖ ≤ (Real.pi ^ 2 / 4) / 8 := by
  let c : ℝ := Real.pi ^ 2 / 4
  have hc : 0 < c := by unfold c; positivity
  have hcont : Continuous fun z : ℂ => (𝒿           ((Real.pi : ℂ) * z)).re := by fun_prop
  have hpos : ∀ᶠ z : ℂ in 𝓝 0, 0 < (𝒿           ((Real.pi : ℂ) * z)).re :=
    hcont.continuousAt.eventually_mem (Ioi_mem_nhds (by simp))
  have hclose : ∀ᶠ z : ℂ in 𝓝 0, ‖phaseFactor z - (c : ℂ)‖ < c / 8 := by
    have h := phaseFactor_analytic_zero.continuousAt.eventually_mem
      (Metric.ball_mem_nhds (phaseFactor 0) (show 0 < c / 8 by positivity))
    simpa only [Metric.mem_ball, dist_eq_norm, phaseFactor_zero] using h
  obtain ⟨r, hr, h⟩ := Metric.eventually_nhds_iff_ball.mp (hpos.and hclose)
  let R := min r (1 / 2)
  refine ⟨R, lt_min hr (by norm_num), min_le_right _ _, ?_, ?_⟩
  · intro z hz
    exact phase_analyticAt (h z (Metric.ball_subset_ball (min_le_left _ _) hz)).1
  · intro z hz
    exact (h z (Metric.ball_subset_ball (min_le_left _ _) hz)).2.le

private noncomputable def windowedPhase (χ : ContDiffBump (0 : ℝ)) (x t : ℝ) : ℂ :=
  (χ t : ℂ) * 𝒲           (-(x : ℂ) * phase (t : ℂ))

private theorem tsupport_ofReal_bump (χ : ContDiffBump (0 : ℝ)) :
    tsupport (fun t => (χ t : ℂ)) = Metric.closedBall 0 χ.rOut := by
  have h : 𝓯                (fun t => (χ t : ℂ)) = 𝓯                χ := by
    ext t
    simp [𝔡                   ]
  exact (congrArg closure h).trans χ.tsupport_eq

private theorem windowedPhase_supported (χ : ContDiffBump (0 : ℝ)) (x : ℝ) :
    tsupport (windowedPhase χ x) ⊆ Metric.closedBall 0 χ.rOut := by
  rw [← tsupport_ofReal_bump χ]
  exact tsupport_mul_subset_left

private theorem windowedPhase_compact (χ : ContDiffBump (0 : ℝ)) (x : ℝ) :
    HasCompactSupport (windowedPhase χ x) :=
  (isCompact_closedBall _ _).of_isClosed_subset (isClosed_tsupport _) (windowedPhase_supported χ x)

private theorem windowedPhase_contDiff {R : ℝ} (hR : 0 < R) (hphase : AnalyticOnNhd ℂ phase (Metric.ball 0 R))
    {χ : ContDiffBump (0 : ℝ)} (hχ : χ.rOut ≤ R / 2) (x : ℝ) :
    ContDiff ℝ (⊤ : ℕ∞) (windowedPhase χ x) := by
  apply contDiff_iff_contDiffAt.mpr
  intro t
  by_cases ht : |t| < R
  · have htc : (t : ℂ) ∈ Metric.ball (0 : ℂ) R := by
      simpa only [Metric.mem_ball, dist_zero_right, 𝒶                , 𝒜               ] using ht
    have hE : AnalyticAt ℂ (fun z : ℂ => 𝒲           (-(x : ℂ) * phase z)) (t : ℂ) :=
      (analyticAt_const.mul (hphase _ htc)).cexp'
    have ha : AnalyticAt ℝ (fun u : ℝ => 𝒲           (-(x : ℂ) * phase (u : ℂ))) t :=
      (hE.restrictScalars (𝕜 := ℝ)).comp (𝓙.analyticAt                 t)
    have hb : ContDiffAt ℝ (⊤ : ℕ∞) (fun u : ℝ => (χ u : ℂ)) t :=
      𝓙.contDiff.contDiffAt.comp                 t (χ.contDiff (n := (⊤ : ℕ∞))).contDiffAt
    have he : ContDiffAt ℝ (⊤ : ℕ∞) (fun u : ℝ => 𝒲           (-(x : ℂ) * phase (u : ℂ))) t := ha.contDiffAt
    exact hb.mul he
  · have hn : t ∉ tsupport (windowedPhase χ x) := by
      intro hm
      have h := windowedPhase_supported χ x hm
      rw [mem_closedBall_zero_iff, 𝒜               ] at h
      linarith
    have heq : windowedPhase χ x =ᶠ[𝓝 t] (fun _ => (0 : ℂ)) := by
      filter_upwards [(isClosed_tsupport (windowedPhase χ x)).isOpen_compl.mem_nhds hn] with u hu
      exact image_eq_zero_of_notMem_tsupport hu
    exact (by fun_prop : ContDiffAt ℝ (⊤ : ℕ∞) (fun _ : ℝ => (0 : ℂ)) t).congr_of_eventuallyEq heq

private theorem tsupport_iteratedDeriv_subset_local {F : ℝ → ℂ} (n : ℕ) :
    tsupport (iteratedDeriv n F) ⊆ tsupport F := by
  induction n with
  | zero => simp
  | succ n ih => rw [iteratedDeriv_succ]; exact tsupport_deriv_subset.trans ih

private theorem compact_continuous_norm_bounded {F : ℝ → ℂ} (hf : Continuous F) (hF : HasCompactSupport F) :
    ∃ B ≥ 0, ∀ t : ℝ, ‖F t‖ ≤ B := by
  obtain ⟨B, hB⟩ := hF.bddAbove_image hf.norm.continuousOn
  refine ⟨max B 0, le_max_right _ _, fun t => ?_⟩
  by_cases ht : t ∈ tsupport F
  · exact (hB ⟨t, ht, rfl⟩).trans (le_max_left _ _)
  · rw [image_eq_zero_of_notMem_tsupport ht, norm_zero]
    exact le_max_right _ _

private theorem windowedPhase_deriv_integral_bound {R : ℝ} (hR : 0 < R)
    (hphase : AnalyticOnNhd ℂ phase (Metric.ball 0 R))
    (hFactor : ∀ z ∈ Metric.ball (0 : ℂ) R,
      ‖phaseFactor z - ((Real.pi ^ 2 / 4 : ℝ) : ℂ)‖ ≤ (Real.pi ^ 2 / 4) / 8)
    {χ : ContDiffBump (0 : ℝ)} (hχ : χ.rOut ≤ R / 2) {r : ℕ} (hr : 0 < r) :
    ∃ C ≥ 0, ∀ x : ℝ, 1 ≤ x →
      (∫ t : ℝ, ‖iteratedDeriv r (windowedPhase χ x) t‖) ≤ C * (𝒢         x) ^ (r - 1) := by
  let c : ℝ := Real.pi ^ 2 / 4
  have hc : 0 < c := by unfold c; positivity
  let A (k : ℕ) : ℝ := (k.factorial : ℝ) * (4 / R) ^ k * 𝒞        (c * R ^ 2 / 8)
  let bump (t : ℝ) : ℂ := (χ t : ℂ)
  have hBump : ContDiff ℝ (⊤ : ℕ∞) bump := 𝓙.contDiff.comp                 (χ.contDiff (n := (⊤ : ℕ∞)))
  have hBumpComp : HasCompactSupport bump := by
    change IsCompact (tsupport (fun t => (χ t : ℂ)))
    rw [tsupport_ofReal_bump χ]
    exact isCompact_closedBall _ _
  have hBnd (k : ℕ) : ∃ B ≥ 0, ∀ t : ℝ, ‖iteratedDeriv k bump t‖ ≤ B :=
    compact_continuous_norm_bounded (hBump.continuous_iteratedDeriv k (by exact_mod_cast (le_top : (k : ℕ∞) ≤ ⊤)))
      (compact_iteratedDeriv hBumpComp k)
  choose B hB₀ hB using hBnd
  let D := ∑ k ∈ 𝒥            (r + 1), (r.choose k : ℝ) * B k * A (r - k)
  have hD : 0 ≤ D := 𝓱                 fun k _ =>
    mul_nonneg (mul_nonneg (𝔗               _) (hB₀ k)) (by unfold A; positivity)
  let C := D * (𝒢         Real.pi / 𝒢         (c / 4))
  refine ⟨C, by dsimp [C]; positivity, ?_⟩
  intro x hx
  have hxpos := zero_lt_one.trans_le hx
  have hxS := 𝒱.mpr             hxpos
  have hxS₁ : 1 ≤ 𝒢         x := by simpa only [𝓼            ] using 𝓎                 hx
  let E (z : ℂ) := 𝒲           (-(x : ℂ) * phase z)
  let q (t : ℝ) := E (t : ℂ)
  have haE : AnalyticOnNhd ℂ E (Metric.ball 0 R) := fun z hz =>
    (analyticAt_const.mul (hphase z hz)).cexp'
  have hDiff := windowedPhase_contDiff hR hphase hχ x
  have hInt : Integrable (iteratedDeriv r (windowedPhase χ x)) :=
    (hDiff.continuous_iteratedDeriv r (by exact_mod_cast (le_top : (r : ℕ∞) ≤ ⊤))).integrable_of_hasCompactSupport
      (compact_iteratedDeriv (windowedPhase_compact χ x) r)
  have hBound (t : ℝ) : ‖iteratedDeriv r (windowedPhase χ x) t‖ ≤
      (D * (𝒢         x) ^ r) * 𝒞        (-(c * x * t ^ 2 / 4)) := by
    by_cases ht : |t| ≤ χ.rOut
    · have htr := ht.trans hχ
      have htc : (t : ℂ) ∈ Metric.ball (0 : ℂ) R := by
        rw [mem_ball_zero_iff, 𝒶                , 𝒜               ]
        linarith
      have hqA : AnalyticAt ℝ q t := ((haE _ htc).restrictScalars (𝕜 := ℝ)).comp (𝓙.analyticAt                 t)
      have hq : ContDiffAt ℝ r q t := hqA.contDiffAt
      have hb : ContDiffAt ℝ r bump t :=
        (hBump.of_le (by exact_mod_cast (le_top : (r : ℕ∞) ≤ ⊤))).contDiffAt
      change ‖iteratedDeriv r (bump * q) t‖ ≤ _
      rw [iteratedDeriv_mul hb hq]
      calc
        _ ≤ ∑ k ∈ 𝒥            (r + 1),
            ‖((r.choose k : ℂ) * iteratedDeriv k bump t) * iteratedDeriv (r - k) q t‖ := norm_sum_le _ _
        _ ≤ ∑ k ∈ 𝒥            (r + 1), ((r.choose k : ℝ) * B k * A (r - k)) *
            ((𝒢         x) ^ r * 𝒞        (-(c * x * t ^ 2 / 4))) := by
          apply 𝓛                
          intro k _
          have hE := quadratic_phase_cauchy hc hR hphase.differentiableOn phase_eq_factor hFactor
            (r - k) hx htr
          have hEq : iteratedDeriv (r - k) q t = iteratedDeriv (r - k) E (t : ℂ) :=
            iteratedDeriv_comp_ofReal_local Metric.isOpen_ball haE _ htc
          have hqB : ‖iteratedDeriv (r - k) q t‖ ≤ A (r - k) *
              (𝒢         x) ^ r * 𝒞        (-(c * x * t ^ 2 / 4)) := by
            rw [hEq]
            exact hE.trans (by unfold A; gcongr; exact Nat.sub_le _ _)
          simp only [norm_mul, 𝔷                   ]
          have hChoose : 0 ≤ (r.choose k : ℝ) := 𝔗               _
          have hm := mul_le_mul (mul_le_mul_of_nonneg_left (hB k t) hChoose) hqB
            (norm_nonneg _) (mul_nonneg hChoose (hB₀ k))
          convert hm using 1
          ring
        _ = _ := by
          rw [← 𝓣             ]
          unfold D
          ring
    · have hn : t ∉ tsupport (iteratedDeriv r (windowedPhase χ x)) := by
        intro hm
        have h := windowedPhase_supported χ x (tsupport_iteratedDeriv_subset_local r hm)
        rw [mem_closedBall_zero_iff, 𝒜               ] at h
        exact ht h
      rw [image_eq_zero_of_notMem_tsupport hn, norm_zero]
      positivity
  have hG : Integrable (fun t : ℝ => 𝒞        (-(c * x * t ^ 2 / 4))) := by
    have h := integrable_exp_neg_mul_sq (show 0 < (c / 4) * x by positivity)
    convert h using 1
    funext t
    congr 1
    ring
  have hI := integral_mono hInt.norm (hG.const_mul (D * (𝒢         x) ^ r)) hBound
  refine hI.trans_eq ?_
  rw [integral_const_mul]
  have hGform : (∫ t : ℝ, 𝒞        (-(c * x * t ^ 2 / 4))) =
      (𝒢         Real.pi / 𝒢         (c / 4)) / 𝒢         x := by
    have h := integral_gaussian ((c / 4) * x)
    have he (t : ℝ) : -((c / 4) * x) * t ^ 2 = -(c * x * t ^ 2 / 4) := by ring
    simp_rw [he] at h
    rwa [𝕬             𝒦.le          , 𝔘             (by positivity : 0 ≤ c / 4), ← div_div] at h
  rw [hGform]
  have hpow : (𝒢         x) ^ r = (𝒢         x) ^ (r - 1) * 𝒢         x := by
    nth_rw 1 [show r = (r - 1) + 1 by omega]
    rw [pow_succ]
  rw [hpow]
  unfold C
  field_simp [hxS.ne']

end CosinePowerAsymptotics
namespace CosinePowerAsymptotics

private noncomputable def realWindowedPhase (χ : ContDiffBump (0 : ℝ)) (x t : ℝ) : ℝ :=
  χ t * 𝒞        (-(x * ((1 + 2 * t) * logCosPhase t)))

private theorem bump_eq_zero_of_abs_ge (χ : ContDiffBump (0 : ℝ)) {t : ℝ} (ht : χ.rOut ≤ |t|) : χ t = 0 := by
  by_contra hn
  have hm : t ∈ 𝓯                χ := hn
  rw [χ.support_eq, Metric.mem_ball, dist_zero_right, 𝒜               ] at hm
  exact (not_lt_of_ge ht) hm

private theorem windowedPhase_ofReal (χ : ContDiffBump (0 : ℝ)) (hχ : χ.rOut < 1 / 2) (x t : ℝ) :
    windowedPhase χ x t = (realWindowedPhase χ x t : ℂ) := by
  by_cases ht : |t| < 1 / 2
  · unfold windowedPhase realWindowedPhase
    rw [phase_eq_real ht]
    push_cast
    rw [neg_mul]
  · have hb := bump_eq_zero_of_abs_ge χ (hχ.le.trans (le_of_not_gt ht))
    simp [windowedPhase, realWindowedPhase, hb]

/-- Error in replacing a lattice sum of the cut-off central peak by its rescaled integral. -/
private theorem windowed_grid_error {R : ℝ} (hR : 0 < R) (hR₁ : R ≤ 1 / 2)
    (hphase : AnalyticOnNhd ℂ phase (Metric.ball 0 R))
    (hFactor : ∀ z ∈ Metric.ball (0 : ℂ) R,
      ‖phaseFactor z - ((Real.pi ^ 2 / 4 : ℝ) : ℂ)‖ ≤ (Real.pi ^ 2 / 4) / 8)
    {χ : ContDiffBump (0 : ℝ)} (hχ : χ.rOut ≤ R / 2) {r : ℕ} (hr : 1 < r) :
    ∃ C ≥ 0, ∀ (x offset h : ℝ), 1 ≤ x → 0 < h →
      |(∑' i : ℤ, realWindowedPhase χ x (offset + h * i)) -
        h⁻¹ * (∫ t : ℝ, realWindowedPhase χ x t)| ≤ C * (h * 𝒢         x) ^ (r - 1) := by
  obtain ⟨B, hB, hder⟩ := windowedPhase_deriv_integral_bound hR hphase hFactor hχ (zero_lt_one.trans hr)
  let Z := ∑' i : ℤ, |(i : ℝ)| ^ (-(r : ℝ))
  have hZ : 0 ≤ Z := tsum_nonneg fun _ => 𝓐                (abs_nonneg _) _
  let C := (B / (2 * Real.pi) ^ r) * Z
  refine ⟨C, by dsimp [C]; positivity, ?_⟩
  intro x offset h hx hh
  have hs : ContDiff ℝ (r : ℕ∞) (windowedPhase χ x) :=
    (windowedPhase_contDiff hR hphase hχ x).of_le (by exact_mod_cast (le_top : (r : ℕ∞) ≤ ⊤))
  have hp := shifted_scaled_sum_error hr hs (windowedPhase_compact χ x) offset hh
  have hχ' : χ.rOut < 1 / 2 := by linarith
  have he : |(∑' i : ℤ, realWindowedPhase χ x (offset + h * i)) -
        h⁻¹ * (∫ t : ℝ, realWindowedPhase χ x t)| =
      ‖(∑' i : ℤ, windowedPhase χ x (offset + h * i)) - h⁻¹ • (∫ t : ℝ, windowedPhase χ x t)‖ := by
    simp_rw [windowedPhase_ofReal χ hχ']
    rw [← 𝔬                  , integral_complex_ofReal, 𝔩                , ← 𝔅                 ,
      ← 𝔄                 , 𝒶                , 𝒜               ]
  rw [he]
  refine hp.trans ?_
  change h ^ (r - 1) * ((∫ t : ℝ, ‖iteratedDeriv r (windowedPhase χ x) t‖) /
    (2 * Real.pi) ^ r) * Z ≤ C * (h * 𝒢         x) ^ (r - 1)
  calc
    _ ≤ h ^ (r - 1) * ((B * (𝒢         x) ^ (r - 1)) / (2 * Real.pi) ^ r) * Z := by
      gcongr
      exact hder x hx
    _ = _ := by
      unfold C
      rw [mul_pow]
      ring

end CosinePowerAsymptotics
namespace CosinePowerAsymptotics

private theorem real_exp_taylor_error (a : ℝ) (N : ℕ) :
    |𝒞        a - ∑ k ∈ 𝒥            N, a ^ k / (k.factorial : ℝ)| ≤ |a| ^ N * 𝒞        |a| := by
  have h := 𝔹                                        (a : ℂ) N
  simpa only [← 𝔴                 , ← 𝔮                 , ← 𝔲                     , ← 𝔵                 ,
    ← 𝔭                 , ← 𝔄                 , 𝒶                , 𝒜               ] using h

private theorem pow_mul_exp_neg_bound {z : ℝ} (hz : 0 ≤ z) (n : ℕ) :
    z ^ n * 𝒞        (-z) ≤ (n.factorial : ℝ) * 2 ^ n * 𝒞        (-(z / 2)) := by
  have hf : 0 < (n.factorial : ℝ) := by positivity
  have hp := (div_le_iff₀ hf).mp (𝓶                             (z / 2) (by positivity) n)
  have hm := mul_le_mul_of_nonneg_right hp (show 0 ≤ (2 : ℝ) ^ n * 𝒞        (-z) by positivity)
  calc
    _ = (z / 2) ^ n * (2 ^ n * 𝒞        (-z)) := by
      rw [div_pow]
      field_simp
    _ ≤ _ := hm
    _ = _ := by
      rw [show (𝒞        (z / 2) * (n.factorial : ℝ)) * (2 ^ n * 𝒞        (-z)) =
        (n.factorial : ℝ) * 2 ^ n * (𝒞        (z / 2) * 𝒞        (-z)) by ring,
        ← 𝓀           , show z / 2 + -z = -(z / 2) by ring]

private theorem gaussian_abs_moment {b : ℝ} (hb : 0 < b) (N : ℕ) :
    (∫ t : ℝ, |t| ^ N * 𝒞        (-b * t ^ 2)) =
      b ^ (-(((N : ℝ) + 1) / 2)) * 𝒩          (((N : ℝ) + 1) / 2) := by
  have h := integral_comp_abs (f := fun t => t ^ N * 𝒞        (-b * t ^ 2))
  simp_rw [sq_abs] at h
  rw [h]
  have hG := integral_rpow_mul_exp_neg_mul_rpow (p := 2) (q := (N : ℝ)) (b := b)
    (by norm_num) (by linarith [show 0 ≤ (N : ℝ) by positivity]) hb
  simp only [𝒪                , 𝓪            , show -((N : ℝ) + 1) / 2 = -(((N : ℝ) + 1) / 2) by ring] at hG
  rw [hG]
  ring

private theorem gaussian_abs_moment_integrable {b : ℝ} (hb : 0 < b) (N : ℕ) :
    Integrable (fun t : ℝ => |t| ^ N * 𝒞        (-b * t ^ 2)) := by
  have h := integrable_rpow_mul_exp_neg_mul_sq hb (s := (N : ℝ)) (by linarith [show 0 ≤ (N : ℝ) by positivity])
  simp only [𝒪                ] at h
  simpa only [norm_mul, 𝒜               , abs_pow, abs_of_nonneg (𝒴            _).le] using h.norm

private noncomputable def centralTaylorTerm (x : ℝ) (k : ℕ) (t : ℝ) : ℝ :=
  𝒞        (-(x * logCosPhase t)) * (-(2 * x * t * logCosPhase t)) ^ k / (k.factorial : ℝ)

private theorem centralTaylorTerm_bound {x t : ℝ} (hx : 0 ≤ x) (ht : |t| < 1 / 2) (k : ℕ) :
    |centralTaylorTerm x k t| ≤ (2 : ℝ) ^ k * 𝒞        (-(x * t ^ 2 / 2)) := by
  let v := logCosPhase t
  have hv := logCosPhase_lower ht
  have hv₀ : 0 ≤ v := (sq_nonneg t).trans hv
  have harg : |-(2 * x * t * v)| ≤ x * v := by
    rw [abs_neg, abs_mul, abs_mul, abs_mul, abs_of_nonneg hx, abs_of_nonneg hv₀,
      abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
    have ht' : 2 * |t| ≤ 1 := by linarith
    nlinarith [mul_le_mul_of_nonneg_right ht' (mul_nonneg hx hv₀)]
  have hf : 0 < (k.factorial : ℝ) := by positivity
  unfold centralTaylorTerm
  change |𝒞        (-(x * v)) * (-(2 * x * t * v)) ^ k / (k.factorial : ℝ)| ≤ _
  rw [abs_div, abs_mul, abs_pow, abs_of_nonneg (𝒴            _).le, abs_of_pos hf]
  apply (div_le_iff₀ hf).mpr
  calc
    _ ≤ 𝒞        (-(x * v)) * (x * v) ^ k :=
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg _) harg _) (𝒴            _).le
    _ ≤ (k.factorial : ℝ) * 2 ^ k * 𝒞        (-(x * v / 2)) := by
      rw [mul_comm]
      exact pow_mul_exp_neg_bound (mul_nonneg hx hv₀) k
    _ ≤ (k.factorial : ℝ) * 2 ^ k * 𝒞        (-(x * t ^ 2 / 2)) := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      exact 𝒹.mpr               (by linarith [mul_le_mul_of_nonneg_left hv hx])
    _ = _ := by ring

private theorem centralTaylorTerm_measurable (x : ℝ) (n : ℕ) : Measurable (centralTaylorTerm x n) := by
  unfold centralTaylorTerm logCosPhase
  fun_prop

private theorem centralTaylorTerm_integrable {x : ℝ} (hx : 0 ≤ x) (k : ℕ) :
    IntegrableOn (centralTaylorTerm x k) (Ioo (-(1 / 2 : ℝ)) (1 / 2)) := by
  apply (integrable_const ((2 : ℝ) ^ k)).mono' (centralTaylorTerm_measurable x k).aestronglyMeasurable
  filter_upwards [self_mem_ae_restrict (μ := volume) measurableSet_Ioo] with t ht
  rw [𝒜               ]
  exact (centralTaylorTerm_bound hx (abs_lt.mpr ht) k).trans
    (mul_le_of_le_one_right (by positivity) (𝖀.mpr                   (by nlinarith [sq_nonneg t])))

end CosinePowerAsymptotics
namespace CosinePowerAsymptotics

private theorem windowed_taylor_pointwise {χ : ContDiffBump (0 : ℝ)} (hχ : χ.rOut ≤ 1 / 4)
    (hπ : Real.pi * χ.rOut ≤ 1) {x t : ℝ} (hx : 0 ≤ x) (ht : |t| < 1 / 2) (N : ℕ) :
    |realWindowedPhase χ x t - ∑ k ∈ 𝒥            N, χ t * centralTaylorTerm x k t| ≤
      (x * Real.pi ^ 2) ^ N * (|t| ^ (3 * N) * 𝒞        (-(x * t ^ 2 / 2))) := by
  by_cases hs : χ.rOut ≤ |t|
  · simp [realWindowedPhase, bump_eq_zero_of_abs_ge χ hs]
    positivity
  have hs' : |t| < χ.rOut := lt_of_not_ge hs
  let v := logCosPhase t
  let a := -(2 * x * t * v)
  have hv : t ^ 2 ≤ v := logCosPhase_lower ht
  have hv₀ := (sq_nonneg t).trans hv
  have hArg : |a| = 2 * x * |t| * v := by
    unfold a
    rw [abs_neg, abs_mul, abs_mul, abs_mul, abs_of_nonneg hx, abs_of_nonneg hv₀,
      abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
  have hArgBound : |a| ≤ x * v / 2 := by
    rw [hArg]
    have h := mul_le_mul_of_nonneg_right (show 2 * |t| ≤ 1 / 2 by linarith) (mul_nonneg hx hv₀)
    nlinarith
  have hπt : |Real.pi * t| ≤ 1 := by
    rw [abs_mul, abs_of_pos 𝒦          ]
    exact (mul_le_mul_of_nonneg_left hs'.le 𝒦.le          ).trans hπ
  have hCubic : |a| ≤ (x * Real.pi ^ 2) * |t| ^ 3 := by
    have hu := mul_le_mul_of_nonneg_left (logCosPhase_upper hπt) (show 0 ≤ 2 * x * |t| by positivity)
    rw [hArg]
    calc
      _ ≤ 2 * x * |t| * ((Real.pi * t) ^ 2 / 2) := hu
      _ = _ := by
        rw [show |t| ^ 3 = |t| * t ^ 2 by rw [pow_succ, sq_abs]; ring]
        ring
  let P := ∑ k ∈ 𝒥            N, a ^ k / (k.factorial : ℝ)
  have hpoint : realWindowedPhase χ x t - ∑ k ∈ 𝒥            N, χ t * centralTaylorTerm x k t =
      (χ t * 𝒞        (-(x * v))) * (𝒞        a - P) := by
    have hE : realWindowedPhase χ x t = χ t * 𝒞        (-(x * v)) * 𝒞        a := by
      rw [mul_assoc, ← 𝓀           ]
      unfold realWindowedPhase a v
      ring
    have hP : (∑ k ∈ 𝒥            N, χ t * centralTaylorTerm x k t) =
        (χ t * 𝒞        (-(x * v))) * P := by
      unfold P
      rw [𝓅             ]
      apply 𝒰                rfl
      intro k _
      unfold centralTaylorTerm a v
      ring
    rw [hE, hP, ← mul_sub]
  rw [hpoint, abs_mul, abs_of_nonneg (mul_nonneg χ.nonneg (𝒴            _).le)]
  have he : 𝒞        (-(x * v)) * 𝒞        |a| ≤ 𝒞        (-(x * t ^ 2 / 2)) := by
    rw [← 𝓀           ]
    exact 𝒹.mpr               (by linarith [mul_le_mul_of_nonneg_left hv hx])
  calc
    _ ≤ (χ t * 𝒞        (-(x * v))) * (|a| ^ N * 𝒞        |a|) :=
      mul_le_mul_of_nonneg_left (real_exp_taylor_error a N) (mul_nonneg χ.nonneg (𝒴            _).le)
    _ = χ t * (|a| ^ N * (𝒞        (-(x * v)) * 𝒞        |a|)) := by ring
    _ ≤ |a| ^ N * (𝒞        (-(x * v)) * 𝒞        |a|) :=
      mul_le_of_le_one_left (by positivity) χ.le_one
    _ ≤ ((x * Real.pi ^ 2) * |t| ^ 3) ^ N * 𝒞        (-(x * t ^ 2 / 2)) :=
      mul_le_mul (pow_le_pow_left₀ (abs_nonneg _) hCubic _) he (by positivity) (by positivity)
    _ = _ := by rw [mul_pow, ← pow_mul, mul_assoc]

private theorem windowed_taylor_integral {χ : ContDiffBump (0 : ℝ)} (hχ : χ.rOut ≤ 1 / 4)
    (hπ : Real.pi * χ.rOut ≤ 1) (N : ℕ) : ∃ C ≥ 0, ∀ x : ℝ, 0 < x →
    |(∫ t in Ioo (-(1 / 2 : ℝ)) (1 / 2), realWindowedPhase χ x t) -
      ∑ k ∈ 𝒥            N, ∫ t in Ioo (-(1 / 2 : ℝ)) (1 / 2), χ t * centralTaylorTerm x k t| ≤
      C * x ^ (-(((N : ℝ) + 1) / 2)) := by
  let α := ((3 * N : ℕ) + (1 : ℝ)) / 2
  let C := (Real.pi ^ 2) ^ N * (1 / 2 : ℝ) ^ (-α) * 𝒩          α
  have hα : 0 < α := by dsimp [α]; positivity
  have hΓ := 𝔂                     hα
  refine ⟨C, by dsimp [C]; positivity, ?_⟩
  intro x hx
  let D := Ioo (-(1 / 2 : ℝ)) (1 / 2)
  let F (t : ℝ) := realWindowedPhase χ x t
  let S (t : ℝ) := ∑ k ∈ 𝒥            N, χ t * centralTaylorTerm x k t
  let W (t : ℝ) := (x * Real.pi ^ 2) ^ N * (|t| ^ (3 * N) * 𝒞        (-(x * t ^ 2 / 2)))
  have hW : Integrable W := by
    have h := (gaussian_abs_moment_integrable (b := x / 2) (by positivity) (3 * N)).const_mul ((x * Real.pi ^ 2) ^ N)
    have he (t : ℝ) : -(x / 2) * t ^ 2 = -(x * t ^ 2 / 2) := by ring
    simpa only [W, he] using h
  have hD (t : ℝ) (ht : t ∈ D) : ‖F t - S t‖ ≤ W t := by
    rw [𝒜               ]
    exact windowed_taylor_pointwise hχ hπ hx.le (abs_lt.mpr ht) N
  have hI (k : ℕ) : IntegrableOn (fun t => χ t * centralTaylorTerm x k t) D := by
    apply (centralTaylorTerm_integrable hx.le k).bdd_mul χ.continuous.aestronglyMeasurable
    exact Eventually.of_forall fun t => by rw [𝒜               , abs_of_nonneg χ.nonneg]; exact χ.le_one
  have hS : IntegrableOn S D := integrable_finsetSum _ (fun k _ => hI k)
  have hE : IntegrableOn (fun t => F t - S t) D := by
    apply hW.integrableOn.mono' ?_ (Eventually.mp (ae_restrict_mem measurableSet_Ioo) (Eventually.of_forall hD))
    have hm : Measurable (fun t => F t - S t) := by
      have hF : Measurable F := by
        unfold F realWindowedPhase logCosPhase
        exact χ.continuous.measurable.mul (by fun_prop)
      have hs : Measurable S := 𝕥                     _ fun k _ => χ.continuous.measurable.mul (centralTaylorTerm_measurable x k)
      exact hF.sub hs
    exact hm.aestronglyMeasurable
  have hF : IntegrableOn F D := by
    have hF' : F = fun t => (F t - S t) + S t := by funext t; ring
    rw [hF']
    exact hE.add hS
  have hbound := norm_integral_le_of_norm_le (μ := volume.restrict D) hW.integrableOn
    (Eventually.mp (ae_restrict_mem measurableSet_Ioo) (Eventually.of_forall hD))
  rw [integral_sub hF hS, 𝒜               , integral_finsetSum _ (fun k _ => hI k)] at hbound
  have hWfull : (∫ t : ℝ, W t) = C * x ^ (-(((N : ℝ) + 1) / 2)) := by
    unfold W C
    have hq (t : ℝ) : -(x * t ^ 2 / 2) = -(x / 2) * t ^ 2 := by ring
    simp_rw [hq, integral_const_mul, gaussian_abs_moment (show 0 < x / 2 by positivity)]
    change (x * Real.pi ^ 2) ^ N * ((x / 2) ^ (-α) * 𝒩          α) = _
    rw [show x / 2 = x * (1 / 2) by ring, 𝔙             hx.le (by norm_num), mul_pow]
    have he : x ^ N * x ^ (-α) = x ^ (-(((N : ℝ) + 1) / 2)) := by
      rw [← 𝒪                 x N, ← 𝒸             hx]
      congr 1
      dsimp [α]
      push_cast
      ring
    linear_combination ((Real.pi ^ 2) ^ N * (1 / 2 : ℝ) ^ (-α) * 𝒩          α) * he
  apply hbound.trans
  rw [← hWfull]
  exact setIntegral_le_integral hW (Eventually.of_forall fun _ => by unfold W; positivity)

end CosinePowerAsymptotics
namespace CosinePowerAsymptotics

private theorem windowed_term_tail (χ : ContDiffBump (0 : ℝ)) {x : ℝ} (hx : 0 ≤ x) (k : ℕ) :
    |(∫ t in Ioo (-(1 / 2 : ℝ)) (1 / 2), χ t * centralTaylorTerm x k t) -
      ∫ t in Ioo (-(1 / 2 : ℝ)) (1 / 2), centralTaylorTerm x k t| ≤
      (2 : ℝ) ^ k * 𝒞        (-(x * χ.rIn ^ 2 / 2)) *
        (volume.restrict (Ioo (-(1 / 2 : ℝ)) (1 / 2))).real univ := by
  let D := Ioo (-(1 / 2 : ℝ)) (1 / 2)
  have hI : IntegrableOn (centralTaylorTerm x k) D := centralTaylorTerm_integrable hx k
  have hχI : IntegrableOn (fun t => χ t * centralTaylorTerm x k t) D := by
    apply hI.bdd_mul χ.continuous.aestronglyMeasurable
    exact Eventually.of_forall fun t => by rw [𝒜               , abs_of_nonneg χ.nonneg]; exact χ.le_one
  rw [← integral_sub hχI hI, ← 𝒜               ]
  apply norm_integral_le_of_norm_le_const
  filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioo] with t ht
  by_cases h : |t| ≤ χ.rIn
  · have hb : χ t = 1 := χ.one_of_mem_closedBall (by
      simpa only [Metric.mem_closedBall, dist_zero_right, 𝒜               ] using h)
    simp [hb]
    positivity
  · have hq : χ.rIn ^ 2 ≤ t ^ 2 := by
      have h' := pow_le_pow_left₀ χ.rIn_pos.le (le_of_not_ge h) 2
      simpa only [sq_abs] using h'
    have hχabs : |χ t - 1| ≤ 1 := abs_le.mpr ⟨by linarith [χ.nonneg' t], by linarith [χ.le_one (x := t)]⟩
    rw [𝒜               , ← sub_one_mul, abs_mul]
    calc
      _ ≤ |centralTaylorTerm x k t| := mul_le_of_le_one_left (abs_nonneg _) hχabs
      _ ≤ (2 : ℝ) ^ k * 𝒞        (-(x * t ^ 2 / 2)) := centralTaylorTerm_bound hx (abs_lt.mpr ht) k
      _ ≤ _ := by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        exact 𝒹.mpr               (by linarith [mul_le_mul_of_nonneg_left hq hx])

private theorem centralTaylorTerm_odd {k : ℕ} (hk : Odd k) (x : ℝ) : 𝔒            (centralTaylorTerm x k) := by
  intro t
  have hv : logCosPhase (-t) = logCosPhase t := by simp [logCosPhase, mul_neg]
  have ha : -(2 * x * -t * logCosPhase t) = -(-(2 * x * t * logCosPhase t)) := by ring
  simp only [centralTaylorTerm, hv, ha, hk.neg_pow]
  ring

private theorem odd_setIntegral_zero {F : ℝ → ℝ} (hF : 𝔒            F) {b : ℝ} (hb : 0 ≤ b) :
    (∫ t in Ioo (-b) b, F t) = 0 := by
  have he : (fun t => F (-t)) = fun t => -F t := funext hF
  have h := intervalIntegral.integral_comp_neg (f := F) (a := -b) (b := b)
  rw [he, neg_neg, intervalIntegral.integral_neg] at h
  rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le (by linarith : -b ≤ b)]
  linarith

private theorem integral_full_window {χ : ContDiffBump (0 : ℝ)} (hχ : χ.rOut < 1 / 2) (x : ℝ) :
    (∫ t in Ioo (-(1 / 2 : ℝ)) (1 / 2), realWindowedPhase χ x t) =
      ∫ t : ℝ, realWindowedPhase χ x t := by
  apply setIntegral_eq_integral_of_forall_compl_eq_zero
  intro t ht
  have hab : 1 / 2 ≤ |t| := le_of_not_gt fun h => ht (abs_lt.mp h)
  simp [realWindowedPhase, bump_eq_zero_of_abs_ge χ (hχ.le.trans hab)]

private theorem central_integral_asymptotic {χ : ContDiffBump (0 : ℝ)} (hχ : χ.rOut ≤ 1 / 4)
    (hπ : Real.pi * χ.rOut ≤ 1) (J : ℕ) :
    (fun x : ℝ => (∫ t : ℝ, realWindowedPhase χ x t) -
      ∑ j ∈ 𝒥            (J + 1), ∫ t in Ioo (-(1 / 2 : ℝ)) (1 / 2), centralTaylorTerm x (2 * j) t)
      =O[atTop] fun x => x ^ (-((J : ℝ) + 3 / 2)) := by
  let N := 2 * (J + 1)
  let D := Ioo (-(1 / 2 : ℝ)) (1 / 2)
  let A (x : ℝ) := ∫ t : ℝ, realWindowedPhase χ x t
  let B (x : ℝ) := ∑ k ∈ 𝒥            N, ∫ t in D, χ t * centralTaylorTerm x k t
  let C (x : ℝ) := ∑ k ∈ 𝒥            N, ∫ t in D, centralTaylorTerm x k t
  let α : ℝ := (J : ℝ) + 3 / 2
  obtain ⟨L, hL₀, hL⟩ := windowed_taylor_integral hχ hπ N
  have hA : (fun x => A x - B x) =O[atTop] (fun x : ℝ => x ^ (-α)) := by
    apply IsBigO.of_bound L
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
    have he : ((N : ℝ) + 1) / 2 = α := by dsimp [N, α]; push_cast; ring
    have hh := hL x hx
    rw [integral_full_window (by linarith : χ.rOut < 1 / 2), he] at hh
    rw [𝒜               , 𝒜               , abs_of_pos (𝓦                    hx _)]
    exact hh
  let d : ℝ := χ.rIn ^ 2 / 2
  have hd : 0 < d := by unfold d; positivity [χ.rIn_pos]
  let E : ℝ := (∑ k ∈ 𝒥            N, (2 : ℝ) ^ k) * (volume.restrict D).real univ
  have hE : 0 ≤ E := mul_nonneg (𝓱                 fun _ _ => by positivity) (measureReal_nonneg (μ := volume.restrict D))
  have hBC : (fun x => B x - C x) =O[atTop] (fun x : ℝ => E * 𝒞        (-d * x)) := by
    apply IsBigO.of_bound 1
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with x hx
    rw [𝒜               , 𝒜               , abs_of_nonneg (mul_nonneg hE (𝒴            _).le), one_mul]
    unfold B C
    rw [← 𝓜                     ]
    refine (𝓚                         _ _).trans ?_
    calc
      _ ≤ ∑ k ∈ 𝒥            N, (2 : ℝ) ^ k * 𝒞        (-(x * χ.rIn ^ 2 / 2)) * (volume.restrict D).real univ :=
        𝓛                 fun k _ => windowed_term_tail χ hx k
      _ = _ := by
        simp only [← 𝓣             , E]
        have he : -(x * χ.rIn ^ 2 / 2) = -d * x := by unfold d; ring
        rw [he]
        ring
  have hDecay : (fun x : ℝ => E * 𝒞        (-d * x)) =O[atTop] (fun x : ℝ => x ^ (-α)) :=
    (isLittleO_exp_neg_mul_rpow_atTop hd (-α)).isBigO.const_mul_left E
  have hAC := hA.add (hBC.trans hDecay)
  have heven (x : ℝ) : C x = ∑ j ∈ 𝒥            (J + 1), ∫ t in D, centralTaylorTerm x (2 * j) t := by
    apply sum_range_even
    intro j
    exact odd_setIntegral_zero (centralTaylorTerm_odd ⟨j, by omega⟩ x) (by norm_num)
  refine hAC.congr' (Eventually.of_forall fun x => ?_) EventuallyEq.rfl
  change A x - B x + (B x - C x) = A x -
    ∑ j ∈ 𝒥            (J + 1), ∫ t in D, centralTaylorTerm x (2 * j) t
  rw [← heven]
  ring

end CosinePowerAsymptotics
namespace CosinePowerAsymptotics

private theorem even_setIntegral_of_integrable {F : ℝ → ℝ} (hF : 𝓈             F)
    {b : ℝ} (hb : 0 ≤ b) (hi : IntegrableOn F (Ioo 0 b)) :
    (∫ t in Ioo (-b) b, F t) = 2 * ∫ t in Ioo 0 b, F t := by
  have hpos : IntervalIntegrable F volume 0 b := by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hb, integrableOn_Ioc_iff_integrableOn_Ioo]
    exact hi
  have he : (fun t => F (-t)) = F := funext hF
  have hn := (IntervalIntegrable.iff_comp_neg (f := F) (a := 0) (b := b)).mp hpos
  rw [he, neg_zero] at hn
  have h := intervalIntegral.integral_comp_neg (f := F) (a := 0) (b := b)
  rw [he, neg_zero] at h
  rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le (by linarith : -b ≤ b),
    ← intervalIntegral.integral_add_adjacent_intervals hn.symm hpos, ← h,
    intervalIntegral.integral_of_le hb, integral_Ioc_eq_integral_Ioo]
  ring

private theorem central_moment_laplace {x : ℝ} (hx : 0 < x) (j : ℕ) :
    (∫ t in Ioo (-(1 / 2 : ℝ)) (1 / 2), centralTaylorTerm x (2 * j) t) =
      (gammaScale j * x ^ (2 * j) * 𝒢         x * (∫ v in Ioi (0 : ℝ),
        laplaceWeight ((j : ℝ) + ((2 * j : ℕ) : ℝ) - 1 / 2) x v * laplaceAmplitude j v)) /
        (𝒢         Real.pi * 𝒢         x * Real.pi ^ (2 * j)) := by
  let D := Ioo (-(1 / 2 : ℝ)) (1 / 2)
  let F (t : ℝ) := 𝒬        (Real.pi * t) ^ (x / 2) * t ^ (2 * j) * logCosPhase t ^ (2 * j)
  let a := (2 * x) ^ (2 * j) / ((2 * j).factorial : ℝ)
  have ha : 0 < a := by dsimp [a]; positivity
  have hF : ∀ t ∈ D, centralTaylorTerm x (2 * j) t = a * F t := by
    intro t ht
    have hc := cos_pi_pos (abs_lt.mpr ht)
    have hExp : 𝒞        (-(x * logCosPhase t)) = 𝒬        (Real.pi * t) ^ (x / 2) := by
      rw [𝒾                    hc]
      congr 1
      unfold logCosPhase
      ring
    have hp : (-(2 * x * t * logCosPhase t)) ^ (2 * j) = (2 * x * t * logCosPhase t) ^ (2 * j) := by
      rw [pow_mul, neg_sq, ← pow_mul]
    unfold centralTaylorTerm F a
    rw [hExp, hp, mul_pow, mul_pow]
    ring
  have hi : IntegrableOn F D := by
    have hI : IntegrableOn (fun t => a⁻¹ * centralTaylorTerm x (2 * j) t) D :=
      (centralTaylorTerm_integrable hx.le (2 * j)).const_mul a⁻¹
    apply hI.congr_fun _ measurableSet_Ioo
    intro t ht
    change a⁻¹ * centralTaylorTerm x (2 * j) t = F t
    rw [hF t ht, ← mul_assoc, inv_mul_cancel₀ ha.ne', one_mul]
  have hi' : IntegrableOn F (Ioo (0 : ℝ) (1 / 2)) :=
    hi.mono_set (Ioo_subset_Ioo_left (by norm_num))
  have heven : 𝓈             F := by
    intro t
    have hl : logCosPhase (-t) = logCosPhase t := by simp [logCosPhase, mul_neg]
    have hp : (-t) ^ (2 * j) = t ^ (2 * j) := by rw [pow_mul, neg_sq, ← pow_mul]
    simp only [F, mul_neg, 𝓴           , hl, hp]
  rw [setIntegral_congr_fun measurableSet_Ioo hF, integral_const_mul,
    even_setIntegral_of_integrable heven (by norm_num) hi']
  have h := laplace_weighted_cosine_moment (x := x) j (2 * j)
  change (∫ t in Ioo (0 : ℝ) (1 / 2), F t) = _ at h
  rw [h]
  unfold a gammaScale
  rw [mul_pow (2 : ℝ) x, mul_pow (2 : ℝ) Real.pi]
  field_simp [Real.pi_ne_zero, (𝒱.mpr             hx).ne', (𝒱.mpr             𝒦          ).ne',
    show ((2 * j).factorial : ℝ) ≠ 0 by positivity]

end CosinePowerAsymptotics
namespace CosinePowerAsymptotics

private theorem inverse_argument_error {F : ℝ → ℝ} {e L : ℕ} (hEL : L ≤ e)
    (hF : F =O[𝓝 0] (fun u : ℝ => |u| ^ e)) {c : ℝ} (hc : 0 ≤ c) :
    (fun n : ℕ => F (c / (n : ℝ))) =O[atTop] (fun n : ℕ => 1 / (n : ℝ) ^ L) := by
  have hi : Tendsto (fun u : ℝ => u⁻¹) atTop (𝓝 0) := tendsto_inv_atTop_zero
  have hn : Tendsto (fun n : ℕ => (n : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have hcv : Tendsto (fun n : ℕ => c / (n : ℝ)) atTop (𝓝 0) := by
    simpa only [div_eq_mul_inv, mul_zero, 𝓥                  ] using tendsto_const_nhds.mul (hi.comp hn)
  obtain ⟨C, hC, hbound⟩ := (hF.comp_tendsto hcv).exists_nonneg
  apply IsBigO.of_bound (C * c ^ e)
  filter_upwards [hbound.bound, eventually_ge_atTop (1 : ℕ)] with n h hn₁
  have hr : 1 ≤ (n : ℝ) := by exact_mod_cast hn₁
  have hn₀ : 0 < (n : ℝ) := zero_lt_one.trans_le hr
  have hi₀ : 0 ≤ (n : ℝ)⁻¹ := inv_nonneg.mpr hn₀.le
  have hi₁ : (n : ℝ)⁻¹ ≤ 1 := (inv_le_one₀ hn₀).mpr hr
  have hh : |F (c / (n : ℝ))| ≤ C * (c / (n : ℝ)) ^ e := by
    simpa only [𝓥                  , 𝒜               , abs_of_nonneg (div_nonneg hc hn₀.le),
      abs_of_nonneg (pow_nonneg (div_nonneg hc hn₀.le) _)] using h
  rw [𝒜               , 𝒜               , one_div, ← inv_pow, abs_of_nonneg (pow_nonneg hi₀ _)]
  calc
    _ ≤ C * (c / (n : ℝ)) ^ e := hh
    _ = (C * c ^ e) * ((n : ℝ)⁻¹) ^ e := by rw [div_eq_mul_inv, mul_pow, mul_assoc]
    _ ≤ _ := mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one hi₀ hi₁ hEL)
      (mul_nonneg hC (pow_nonneg hc _))

private noncomputable def sineTerm (m n i : ℕ) : ℝ :=
  𝓒        (Real.pi * (i : ℝ) / (n : ℝ)) ^ (m * i)

private noncomputable def endpointTerm (m n i J : ℕ) : ℝ :=
  ∑ j ∈ 𝒥            (J + 1),
    if m * i + 2 * j ≤ J then
      iteratedDeriv (2 * j) (fun u : ℝ => 𝓨         u ^ (m * i)) 0 / ((2 * j).factorial : ℝ) *
        (Real.pi * (i : ℝ) / (n : ℝ)) ^ (m * i + 2 * j)
    else 0

private theorem fixed_endpoint_error (m i J : ℕ) :
    (fun n : ℕ => sineTerm m n i - endpointTerm m n i J) =O[atTop] (fun n : ℕ => 1 / (n : ℝ) ^ (J + 1)) := by
  let p := m * i
  let c := Real.pi * (i : ℝ)
  have hc : 0 ≤ c := by unfold c; positivity
  by_cases hp : p ≤ J
  · let Q := (J - p) / 2 + 1
    have hQ : Q ≤ J + 1 := by unfold Q; omega
    have he : J + 1 ≤ p + 2 * Q := by unfold Q; omega
    let b (j : ℕ) := iteratedDeriv (2 * j) (fun u : ℝ => 𝓨         u ^ p) 0 /
      ((2 * j).factorial : ℝ)
    have hsum (n : ℕ) : endpointTerm m n i J =
        ∑ j ∈ 𝒥            Q, b j * (c / (n : ℝ)) ^ (p + 2 * j) := by
      unfold endpointTerm
      change (∑ j ∈ 𝒥            (J + 1), if p + 2 * j ≤ J then b j * (c / (n : ℝ)) ^ (p + 2 * j) else 0) = _
      rw [← 𝓰                 (𝔉                 hQ) (f := fun j =>
        if p + 2 * j ≤ J then b j * (c / (n : ℝ)) ^ (p + 2 * j) else 0)]
      · apply 𝒰                rfl
        intro j hj
        have h := 𝓇.mp                hj
        rw [if_pos (by unfold Q at h; omega)]
      · intro j _ hj
        rw [if_neg (by simp only [𝓇               , not_lt] at hj; unfold Q at hj; omega)]
    have h := inverse_argument_error he (sin_pow_even_taylor p Q) hc
    simpa only [sineTerm, hsum, b, p, c] using h
  · have hJ : J + 1 ≤ p := by omega
    have hsum (n : ℕ) : endpointTerm m n i J = 0 := by
      unfold endpointTerm
      apply 𝔇                 
      intro j _
      rw [if_neg (by change ¬p + 2 * j ≤ J; omega)]
    have hlocal : (fun z : ℝ => 𝓒        z ^ p) =O[𝓝 0] (fun z : ℝ => |z| ^ p) := by
      apply IsBigO.of_bound' (Eventually.of_forall fun z => ?_)
      simp only [𝒜               , abs_pow, abs_abs]
      exact pow_le_pow_left₀ (abs_nonneg _) 𝖌                   _
    have h := inverse_argument_error hJ hlocal hc
    simpa only [sineTerm, hsum, sub_zero, p, c] using h

end CosinePowerAsymptotics
namespace CosinePowerAsymptotics

private noncomputable def centralExpansionRow (j J : ℕ) (x : ℝ) : ℝ :=
  (∑ k ∈ 𝒥            (J + 1), gammaArray k j * rising ((k : ℝ) + 1 / 2) (2 * j) / x ^ k) /
    (𝒢         Real.pi * 𝒢         x * Real.pi ^ (2 * j))

private theorem central_moment_expansion {j J : ℕ} (hj : j ≤ J) :
    (fun x : ℝ => (∫ t in Ioo (-(1 / 2 : ℝ)) (1 / 2), centralTaylorTerm x (2 * j) t) -
      centralExpansionRow j J x) =O[atTop] (fun x : ℝ => x ^ (-((J : ℝ) + 3 / 2))) := by
  let N := J + 1 - j
  let d := 2 * j
  obtain ⟨C, hC, h⟩ := gammaLaplaceMoment_expansion j d N
  let Q : ℝ := 𝒢         Real.pi * Real.pi ^ d
  have hQ : 0 < Q := by unfold Q; positivity
  have hJN : (j : ℝ) + (N : ℝ) = (J : ℝ) + 1 := by
    have he : j + N = J + 1 := by unfold N; omega
    exact_mod_cast he
  apply IsBigO.of_bound (C / Q)
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
  have hD : 0 < 𝒢         Real.pi * 𝒢         x * Real.pi ^ (2 * j) := by positivity
  have hsum : (∑ k ∈ 𝒥            (J + 1), gammaArray k j * rising ((k : ℝ) + 1 / 2) d / x ^ k) =
      ∑ k ∈ 𝒥            N, gammaCoefficient j k * rising ((j : ℝ) + (k : ℝ) + 1 / 2) d *
        x ^ (-((j : ℝ) + (k : ℝ))) := by
    rw [sum_range_shift j (J + 1) (f := fun k => gammaArray k j * rising ((k : ℝ) + 1 / 2) d / x ^ k)
      (by intro k hk; simp [gammaArray, hk])]
    apply 𝒰                rfl
    intro k _
    simp only [gammaArray, show ¬j + k < j by omega, if_false, 𝔀                      ,
      div_eq_mul_inv, 𝔁           ]
    rw [← 𝒪                 x (j + k), ← 𝓬             hx.le, 𝔁           ]
  rw [𝒜               , 𝒜               , abs_of_pos (𝓦                    hx _)]
  rw [central_moment_laplace hx j, centralExpansionRow, div_sub_div_same, abs_div, abs_of_pos hD]
  change |(gammaScale j * x ^ d * 𝒢         x * (∫ v in Ioi (0 : ℝ),
    laplaceWeight ((j : ℝ) + (d : ℝ) - 1 / 2) x v * laplaceAmplitude j v)) -
      ∑ k ∈ 𝒥            (J + 1), gammaArray k j * rising ((k : ℝ) + 1 / 2) d / x ^ k| /
        (𝒢         Real.pi * 𝒢         x * Real.pi ^ d) ≤ _
  rw [hsum]
  calc
    _ ≤ C * x ^ (-((j : ℝ) + (N : ℝ))) / (𝒢         Real.pi * 𝒢         x * Real.pi ^ d) :=
      div_le_div_of_nonneg_right (h x hx) hD.le
    _ = _ := by
      rw [hJN, show 𝒢         Real.pi * 𝒢         x * Real.pi ^ d = Q * 𝒢         x by unfold Q; ring,
        𝓂                , show -((J : ℝ) + 3 / 2) = -((J : ℝ) + 1) - 1 / 2 by ring,
        𝓫             hx]
      ring

private noncomputable def centralModel (x : ℝ) (J : ℕ) : ℝ :=
  (1 / (𝒢         Real.pi * 𝒢         x)) *
    ∑ k ∈ 𝒥            (J + 1), (1 / x ^ k) *
      ∑ j ∈ 𝒥            (k + 1),
        rising ((k : ℝ) + 1 / 2) (2 * j) * gammaArray k j / Real.pi ^ (2 * j)

private theorem sum_centralExpansionRow (x : ℝ) (J : ℕ) :
    (∑ j ∈ 𝒥            (J + 1), centralExpansionRow j J x) = centralModel x J := by
  let B (j k : ℕ) := (1 / x ^ k) *
    (rising ((k : ℝ) + 1 / 2) (2 * j) * gammaArray k j / Real.pi ^ (2 * j))
  let D := 1 / (𝒢         Real.pi * 𝒢         x)
  have hrow (j : ℕ) : centralExpansionRow j J x = D * ∑ k ∈ 𝒥            (J + 1), B j k := by
    unfold centralExpansionRow
    rw [div_eq_mul_inv, 𝓣             , 𝓅             ]
    apply 𝒰                rfl
    intro k _
    unfold B D
    rw [mul_inv]
    ring
  simp_rw [hrow, ← 𝓅             ]
  unfold centralModel
  change D * (∑ j ∈ 𝒥            (J + 1), ∑ k ∈ 𝒥            (J + 1), B j k) = _
  rw [𝕝              ]
  congr 1
  apply 𝒰                rfl
  intro k hk
  have hkJ : k + 1 ≤ J + 1 := by have := 𝓇.mp                hk; omega
  rw [← 𝓰                 (𝔉                 hkJ) (f := fun j => B j k)]
  · rw [𝓅             ]
  · intro j _ hj
    have hkj : k < j := by simp only [𝓇               , not_lt] at hj; omega
    simp [B, gammaArray, hkj]

private theorem windowed_central_model_error {χ : ContDiffBump (0 : ℝ)} (hχ : χ.rOut ≤ 1 / 4)
    (hπ : Real.pi * χ.rOut ≤ 1) (J : ℕ) :
    (fun x : ℝ => (∫ t : ℝ, realWindowedPhase χ x t) - centralModel x J)
      =O[atTop] (fun x : ℝ => x ^ (-((J : ℝ) + 3 / 2))) := by
  have ha := central_integral_asymptotic hχ hπ J
  have hrows : (fun x : ℝ => ∑ j ∈ 𝒥            (J + 1),
      ((∫ t in Ioo (-(1 / 2 : ℝ)) (1 / 2), centralTaylorTerm x (2 * j) t) - centralExpansionRow j J x))
       =O[atTop] (fun x : ℝ => x ^ (-((J : ℝ) + 3 / 2))) := by
    let F (j : ℕ) (x : ℝ) :=
      (∫ t in Ioo (-(1 / 2 : ℝ)) (1 / 2), centralTaylorTerm x (2 * j) t) - centralExpansionRow j J x
    have hh := IsBigO.sum (s := 𝒥            (J + 1)) (A := F) (fun j hj =>
      central_moment_expansion (Nat.le_of_lt_succ (𝓇.mp                hj)))
    have he : (∑ j ∈ 𝒥            (J + 1), F j) = fun x => ∑ j ∈ 𝒥            (J + 1), F j x := by
      funext x
      exact 𝔊                _ _ _
    rwa [he] at hh
  have h := ha.add hrows
  refine h.congr' (Eventually.of_forall fun x => ?_) EventuallyEq.rfl
  dsimp only
  rw [𝓜                     , sum_centralExpansionRow]
  ring

end CosinePowerAsymptotics
namespace CosinePowerAsymptotics

private noncomputable def centeredCoordinate (n : ℕ) (i : ℝ) : ℝ := i / (n : ℝ) - 1 / 2

private noncomputable def outsideCentralTerm (χ : ContDiffBump (0 : ℝ)) (m n i : ℕ) : ℝ :=
  (1 - χ (centeredCoordinate n i)) * sineTerm m n i

private theorem sineTerm_nonneg {m n i : ℕ} (hn : 0 < n) (hi : i ≤ n) : 0 ≤ sineTerm m n i := by
  have hn' : 0 < (n : ℝ) := by exact_mod_cast hn
  unfold sineTerm
  apply pow_nonneg (𝓋                                  (by positivity) ?_)
  apply (div_le_iff₀ hn').mpr
  exact mul_le_mul_of_nonneg_left (by exact_mod_cast hi) 𝒦.le          

private theorem sin_eq_centered_cos (n : ℕ) (i : ℝ) :
    𝓒        (Real.pi * i / (n : ℝ)) = 𝒬        (Real.pi * centeredCoordinate n i) := by
  rw [← 𝖂                      , ← 𝓴            (Real.pi / 2 - Real.pi * i / (n : ℝ))]
  congr 1
  unfold centeredCoordinate
  ring

private theorem exp_neg_nat_bound {z : ℝ} (hz : 0 < z) (K : ℕ) :
    𝒞        (-z) ≤ (K.factorial : ℝ) / z ^ K := by
  have h := (div_le_iff₀ (show 0 < (K.factorial : ℝ) by positivity)).mp
    (𝓶                             z hz.le K)
  have h' := mul_le_mul_of_nonneg_right h (𝒴            (-z)).le
  apply (le_div_iff₀ (pow_pos hz _)).mpr
  calc
    _ = z ^ K * 𝒞        (-z) := by ring
    _ ≤ _ := h'
    _ = _ := by
      rw [mul_right_comm, ← 𝓀           , add_neg_cancel, 𝓾            , one_mul]

private theorem outsideCentral_tail_pointwise (χ : ContDiffBump (0 : ℝ)) (hχ : χ.rOut ≤ 1 / 4)
    {m : ℕ} (hm : 1 ≤ m) (J : ℕ) : ∃ C ≥ 0, ∀ {n i : ℕ}, 0 < n → Real.pi ^ 2 ≤ (n : ℝ) →
      2 * (J + 2) ≤ i → i ≤ n → |outsideCentralTerm χ m n i| ≤ C / (n : ℝ) ^ (J + 2) := by
  let η := 𝒬        (Real.pi * χ.rIn)
  let b := -𝓓        η
  let K := 2 * (J + 2)
  have hr₀ := χ.rIn_pos
  have hr₁ : χ.rIn < 1 / 2 := by linarith [χ.rIn_lt_rOut]
  have hη₀ : 0 < η := by unfold η; exact cos_pi_pos (by rwa [abs_of_pos hr₀])
  have hη₁ : η < 1 := by
    unfold η
    rw [← 𝔚            ]
    apply 𝓏                     (a := 0) (b := Real.pi * χ.rIn) ?_ ?_ (mul_pos 𝒦           hr₀)
    · exact ⟨le_rfl, 𝒦.le          ⟩
    · exact ⟨by positivity, mul_le_of_le_one_right 𝒦.le           (by linarith)⟩
  have hb : 0 < b := neg_pos.mpr (𝔜            hη₀ hη₁)
  let C := Real.pi ^ K + (K.factorial : ℝ) / b ^ K
  refine ⟨C, by dsimp [C]; positivity, ?_⟩
  intro n i hn hπ hik hin
  let s := 𝒢         (n : ℝ)
  let t := centeredCoordinate n i
  have hn' : 0 < (n : ℝ) := by exact_mod_cast hn
  have hs : 0 < s := 𝒱.mpr             hn'
  have hsq : s ^ 2 = (n : ℝ) := 𝒽            hn'.le
  have hsK : s ^ K = (n : ℝ) ^ (J + 2) := by unfold K; rw [pow_mul, hsq]
  have hpow : i ≤ m * i := by simpa only [one_mul] using 𝔈                    i hm
  have hnon := sineTerm_nonneg (m := m) hn hin
  have hχ₀ : 0 ≤ 1 - χ t := sub_nonneg.mpr χ.le_one
  unfold outsideCentralTerm
  rw [abs_of_nonneg (mul_nonneg hχ₀ hnon)]
  by_cases hiS : (i : ℝ) ≤ s
  · let q := Real.pi / s
    have hq₀ : 0 ≤ q := div_nonneg 𝒦.le           hs.le
    have hq₁ : q ≤ 1 := by
      have h := 𝓎                 hπ
      rw [𝔛            𝒦.le          ] at h
      exact (div_le_one hs).mpr h
    have hsin : 𝓒        (Real.pi * (i : ℝ) / (n : ℝ)) ≤ q := by
      calc
        _ ≤ Real.pi * (i : ℝ) / (n : ℝ) := 𝕯           (by positivity)
        _ ≤ Real.pi * s / (n : ℝ) := div_le_div_of_nonneg_right
          (mul_le_mul_of_nonneg_left hiS 𝒦.le          ) hn'.le
        _ = _ := by
          unfold q
          field_simp [hn'.ne', hs.ne']
          nlinarith [hsq]
    have hsin₀ : 0 ≤ 𝓒        (Real.pi * (i : ℝ) / (n : ℝ)) :=
      𝓋                                  (by positivity) ((div_le_iff₀ hn').2
        (mul_le_mul_of_nonneg_left (by exact_mod_cast hin) 𝒦.le          ))
    calc
      _ ≤ sineTerm m n i := mul_le_of_le_one_left hnon (by linarith [χ.nonneg' t])
      _ ≤ q ^ (m * i) := pow_le_pow_left₀ hsin₀ hsin _
      _ ≤ q ^ K := pow_le_pow_of_le_one hq₀ hq₁ (hik.trans hpow)
      _ = Real.pi ^ K / (n : ℝ) ^ (J + 2) := by unfold q; rw [div_pow, hsK]
      _ ≤ _ := div_le_div_of_nonneg_right (le_add_of_nonneg_right (by positivity)) (by positivity)
  · by_cases hnear : |t| ≤ χ.rIn
    · have hOne : χ t = 1 := χ.one_of_mem_closedBall (by simpa only [Metric.mem_closedBall,
          dist_zero_right, 𝒜               ] using hnear)
      change (1 - χ t) * sineTerm m n i ≤ _
      rw [hOne, sub_self, zero_mul]
      unfold C
      positivity
    have htu : |t| ≤ 1 / 2 := by
      have h₀ : 0 ≤ (i : ℝ) / (n : ℝ) := by positivity
      have h₁ : (i : ℝ) / (n : ℝ) ≤ 1 := (div_le_one hn').2 (by exact_mod_cast hin)
      exact abs_le.mpr ⟨by dsimp [t, centeredCoordinate]; linarith,
        by dsimp [t, centeredCoordinate]; linarith⟩
    have hsin : 𝓒        (Real.pi * (i : ℝ) / (n : ℝ)) ≤ η := by
      rw [sin_eq_centered_cos]
      have hc : 𝒬        (Real.pi * t) = 𝒬        (Real.pi * |t|) := by
        rcases le_or_gt 0 t with hp | hp
        · rw [abs_of_nonneg hp]
        · rw [abs_of_neg hp, mul_neg, 𝓴           ]
      change 𝒬        (Real.pi * t) ≤ η
      rw [hc]
      apply 𝓏.antitoneOn                     (a := Real.pi * χ.rIn) (b := Real.pi * |t|)
      · exact ⟨by positivity, mul_le_of_le_one_right 𝒦.le           (by linarith)⟩
      · exact ⟨by positivity, mul_le_of_le_one_right 𝒦.le           (by linarith)⟩
      · exact mul_le_mul_of_nonneg_left (le_of_not_ge hnear) 𝒦.le          
    have hsin₀ : 0 ≤ 𝓒        (Real.pi * (i : ℝ) / (n : ℝ)) :=
      𝓋                                  (by positivity) ((div_le_iff₀ hn').2
        (mul_le_mul_of_nonneg_left (by exact_mod_cast hin) 𝒦.le          ))
    have hlarge : η ^ i ≤ 𝒞        (-(b * s)) := by
      rw [← 𝒪                 η i, 𝒾                    hη₀]
      apply 𝒹.mpr              
      have hh := mul_le_mul_of_nonneg_left (le_of_not_ge hiS) hb.le
      change -(𝓓        η) * s ≤ -(𝓓        η) * (i : ℝ) at hh
      unfold b
      linarith
    calc
      _ ≤ sineTerm m n i := mul_le_of_le_one_left hnon (by linarith [χ.nonneg' t])
      _ ≤ η ^ (m * i) := pow_le_pow_left₀ hsin₀ hsin _
      _ ≤ η ^ i := pow_le_pow_of_le_one hη₀.le hη₁.le hpow
      _ ≤ 𝒞        (-(b * s)) := hlarge
      _ ≤ (K.factorial : ℝ) / (b * s) ^ K := exp_neg_nat_bound (mul_pos hb hs) K
      _ = ((K.factorial : ℝ) / b ^ K) / (n : ℝ) ^ (J + 2) := by rw [mul_pow, hsK, div_div]
      _ ≤ _ := div_le_div_of_nonneg_right (le_add_of_nonneg_left (by positivity)) (by positivity)

end CosinePowerAsymptotics
namespace CosinePowerAsymptotics

private noncomputable def endpointModel (m n J : ℕ) : ℝ :=
  ∑ i ∈ 𝓃          1 J, endpointTerm m n i J

private theorem outsideCentral_asymptotic (χ : ContDiffBump (0 : ℝ)) (hχ : χ.rOut ≤ 1 / 4)
    {m : ℕ} (hm : 1 ≤ m) (J : ℕ) :
    (fun n : ℕ => (∑ i ∈ 𝓃          1 n, outsideCentralTerm χ m n i) - endpointModel m n J)
      =O[atTop] (fun n : ℕ => 1 / (n : ℝ) ^ (J + 1)) := by
  let K := 2 * (J + 2)
  have hK : 1 ≤ K := by unfold K; omega
  let P (n : ℕ) := ∑ i ∈ 𝒻          1 K, (sineTerm m n i - endpointTerm m n i J)
  let T (n : ℕ) := ∑ i ∈ 𝒻          K (n + 1), outsideCentralTerm χ m n i
  have hP : P =O[atTop] (fun n : ℕ => 1 / (n : ℝ) ^ (J + 1)) := by
    let F (i n : ℕ) := sineTerm m n i - endpointTerm m n i J
    have h := IsBigO.sum (s := 𝒻          1 K) (A := F) (fun i _ => fixed_endpoint_error m i J)
    have he : (∑ i ∈ 𝒻          1 K, F i) = P := by
      funext n
      exact 𝔊                _ _ _
    rwa [he] at h
  obtain ⟨C, hC, hpoint⟩ := outsideCentral_tail_pointwise χ hχ hm J
  obtain ⟨N, hN⟩ := exists_nat_ge (Real.pi ^ 2)
  have hT : T =O[atTop] (fun n : ℕ => 1 / (n : ℝ) ^ (J + 1)) := by
    apply IsBigO.of_bound C
    filter_upwards [eventually_ge_atTop (max 1 N)] with n hn
    have hn' : 0 < n := by omega
    have hn₀ : 0 < (n : ℝ) := by exact_mod_cast hn'
    have hπ : Real.pi ^ 2 ≤ (n : ℝ) := hN.trans (by exact_mod_cast (show N ≤ n by omega))
    rw [𝒜               , 𝒜               , abs_of_nonneg (by positivity : 0 ≤ 1 / (n : ℝ) ^ (J + 1))]
    unfold T
    calc
      _ ≤ ∑ i ∈ 𝒻          K (n + 1), |outsideCentralTerm χ m n i| := 𝓚                         _ _
      _ ≤ ∑ _ ∈ 𝒻          K (n + 1), C / (n : ℝ) ^ (J + 2) := by
        apply 𝓛                
        intro i hi
        have h := 𝓖.mp              hi
        exact hpoint hn' hπ h.1 (by omega)
      _ ≤ (n : ℝ) * (C / (n : ℝ) ^ (J + 2)) := by
        rw [𝕛               , nsmul_eq_mul]
        apply mul_le_mul_of_nonneg_right _ (by positivity)
        exact_mod_cast (show (𝒻          K (n + 1)).card ≤ n by rw [Nat.card_Ico]; omega)
      _ = _ := by
        have hp : (n : ℝ) ^ (J + 2) = (n : ℝ) ^ (J + 1) * (n : ℝ) := by rw [pow_succ]
        rw [hp]
        field_simp [hn₀.ne']
  have hEndpoint (n : ℕ) : (∑ i ∈ 𝒻          1 K, endpointTerm m n i J) = endpointModel m n J := by
    unfold endpointModel
    symm
    apply 𝓰                
    · intro i hi
      have h := 𝓆.mp              hi
      exact 𝓖.mpr              ⟨h.1, by unfold K; omega⟩
    · intro i hi hi'
      have hlo := (𝓖.mp              hi).1
      have hij : J < i := by simp only [𝓆             , hlo, true_and, not_le] at hi'; exact hi'
      have hm' : i ≤ m * i := by simpa only [one_mul] using 𝔈                    i hm
      unfold endpointTerm
      apply 𝔇                 
      intro j _
      rw [if_neg (by omega)]
  refine (hP.add hT).congr' ?_ EventuallyEq.rfl
  filter_upwards [eventually_ge_atTop (4 * K)] with n hn
  have hn₀ : 0 < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
  have hSmall (i : ℕ) (hi : i ∈ 𝒻          1 K) : outsideCentralTerm χ m n i = sineTerm m n i := by
    have hj := (𝓖.mp              hi).2
    have h4 : 4 * (i : ℝ) ≤ (n : ℝ) := by exact_mod_cast (show 4 * i ≤ n by omega)
    have hs : (i : ℝ) / (n : ℝ) ≤ 1 / 4 := (div_le_iff₀ hn₀).2 (by linarith)
    have hAbs : χ.rOut ≤ |centeredCoordinate n (i : ℝ)| := by
      unfold centeredCoordinate
      rw [abs_of_nonpos (by linarith)]
      linarith
    simp [outsideCentralTerm, bump_eq_zero_of_abs_ge χ hAbs]
  change P n + T n = (∑ i ∈ 𝓃          1 n, outsideCentralTerm χ m n i) - endpointModel m n J
  have hI : 𝓃          1 n = 𝒻          1 (n + 1) := by ext i; simp [𝓆             , 𝓖             ]
  have hsplit := 𝕟                          (fun i => outsideCentralTerm χ m n i) hK (show K ≤ n + 1 by omega)
  rw [hI, ← hsplit]
  have hS : (∑ i ∈ 𝒻          1 K, outsideCentralTerm χ m n i) = ∑ i ∈ 𝒻          1 K, sineTerm m n i :=
    𝒰                rfl hSmall
  rw [hS, ← hEndpoint n]
  unfold P T
  rw [𝓜                     ]
  ring

end CosinePowerAsymptotics
namespace CosinePowerAsymptotics

private noncomputable def sineModel (m n : ℕ) : ℝ :=
  ∑ i ∈ 𝓃          1 n, sineTerm m n i

private noncomputable def centralGrid (χ : ContDiffBump (0 : ℝ)) (m n : ℕ) : ℝ :=
  ∑' i : ℤ, realWindowedPhase χ ((m : ℝ) * n) (centeredCoordinate n i)

private theorem windowed_sineTerm (χ : ContDiffBump (0 : ℝ)) (hχ : χ.rOut < 1 / 2)
    (m : ℕ) {n : ℕ} (hn : 0 < n) (i : ℕ) :
    realWindowedPhase χ ((m : ℝ) * n) (centeredCoordinate n i) =
      χ (centeredCoordinate n i) * sineTerm m n i := by
  let t := centeredCoordinate n i
  by_cases ht : |t| < 1 / 2
  · have hcos := cos_pi_pos ht
    have hn' : 0 < (n : ℝ) := by exact_mod_cast hn
    have hExp : 𝒞        (-(((m : ℝ) * n) * ((1 + 2 * t) * logCosPhase t))) = sineTerm m n i := by
      unfold sineTerm
      rw [sin_eq_centered_cos, ← 𝒪                , 𝒾                    hcos]
      congr 1
      unfold t centeredCoordinate logCosPhase
      push_cast
      field_simp [hn'.ne']
      ring
    unfold realWindowedPhase
    rw [hExp]
  · have hzero := bump_eq_zero_of_abs_ge χ (hχ.le.trans (le_of_not_gt ht))
    simp [realWindowedPhase, hzero, t] at *

private theorem centralGrid_finset (χ : ContDiffBump (0 : ℝ)) (hχ : χ.rOut < 1 / 2)
    (m : ℕ) {n : ℕ} (hn : 0 < n) :
    centralGrid χ m n = ∑ i ∈ 𝓃          1 n, χ (centeredCoordinate n i) * sineTerm m n i := by
  have hn' : 0 < (n : ℝ) := by exact_mod_cast hn
  let e : ℕ ↪ ℤ := ⟨fun i => (i : ℤ), Nat.cast_injective⟩
  have hmap : (𝓃          (1 : ℕ) n).map e = 𝓃          (1 : ℤ) (n : ℤ) := by
    ext i
    rw [𝕤             , 𝓆             ]
    constructor
    · rintro ⟨k, hk, rfl⟩
      have h := 𝓆.mp              hk
      exact ⟨by change (1 : ℤ) ≤ (k : ℤ); exact_mod_cast h.1,
        by change (k : ℤ) ≤ (n : ℤ); exact_mod_cast h.2⟩
    · intro hi
      have hi' : (0 : ℤ) ≤ i := by omega
      have he : (i.toNat : ℤ) = i := Int.toNat_of_nonneg hi'
      refine ⟨i.toNat, 𝓆.mpr              ⟨?_, ?_⟩, he⟩
      · exact_mod_cast (show (1 : ℤ) ≤ (i.toNat : ℤ) by simpa only [he] using hi.1)
      · exact_mod_cast (show (i.toNat : ℤ) ≤ (n : ℤ) by simpa only [he] using hi.2)
  unfold centralGrid
  rw [tsum_eq_sum (s := 𝓃          (1 : ℤ) (n : ℤ))]
  · rw [← hmap, 𝕚             ]
    apply 𝒰                rfl
    intro i _
    simpa only [e, Function.Embedding.coeFn_mk, Int.cast_natCast] using windowed_sineTerm χ hχ m hn i
  · intro i hi
    have hsplit : i < 1 ∨ (n : ℤ) < i := by simp only [𝓆             , not_and, not_le] at hi; omega
    have habs : 1 / 2 ≤ |centeredCoordinate n (i : ℝ)| := by
      rcases hsplit with hlo | hhi
      · have h₀ : (i : ℝ) ≤ 0 := by exact_mod_cast (show i ≤ 0 by omega)
        have h₁ : (i : ℝ) / (n : ℝ) ≤ 0 := div_nonpos_of_nonpos_of_nonneg h₀ hn'.le
        unfold centeredCoordinate
        rw [abs_of_nonpos (by linarith)]
        linarith
      · have h₀ : (n : ℝ) < (i : ℝ) := by exact_mod_cast hhi
        have h₁ : 1 ≤ (i : ℝ) / (n : ℝ) := (one_le_div hn').2 h₀.le
        unfold centeredCoordinate
        rw [abs_of_nonneg (by linarith)]
        linarith
    simp [realWindowedPhase, bump_eq_zero_of_abs_ge χ (hχ.le.trans habs)]

private theorem sineModel_split (χ : ContDiffBump (0 : ℝ)) (hχ : χ.rOut < 1 / 2)
    (m : ℕ) {n : ℕ} (hn : 0 < n) :
    sineModel m n = centralGrid χ m n + ∑ i ∈ 𝓃          1 n, outsideCentralTerm χ m n i := by
  rw [centralGrid_finset χ hχ m hn, ← 𝕞                     ]
  unfold sineModel outsideCentralTerm
  apply 𝒰                rfl
  intro i _
  ring

end CosinePowerAsymptotics
namespace CosinePowerAsymptotics

private noncomputable def targetRate (J n : ℕ) : ℝ :=
  1 / ((n : ℝ) ^ J * 𝒢         (n : ℝ))

private theorem targetRate_nonneg (J n : ℕ) : 0 ≤ targetRate J n := by unfold targetRate; positivity

private theorem targetRate_rpow {J n : ℕ} (hn : 0 < (n : ℝ)) :
    targetRate J n = (n : ℝ) ^ (-((J : ℝ) + 1 / 2)) := by
  unfold targetRate
  rw [𝓂                , ← 𝒪                 (n : ℝ) J, ← 𝒸             hn, 𝓬             hn.le, one_div]

private theorem targetRate_dominates {J n : ℕ} (hn : 1 ≤ n) :
    1 / (n : ℝ) ^ (J + 1) ≤ targetRate J n := by
  have hn' : 1 ≤ (n : ℝ) := by exact_mod_cast hn
  have hn₀ := zero_lt_one.trans_le hn'
  have hs : 𝒢         (n : ℝ) ≤ (n : ℝ) := by
    have h := 𝓎                 (show (n : ℝ) ≤ (n : ℝ) ^ 2 by nlinarith)
    rwa [𝔛            hn₀.le] at h
  unfold targetRate
  apply one_div_le_one_div_of_le (by positivity)
  rw [pow_succ]
  gcongr

private theorem centralGrid_asymptotic {R : ℝ} (hR : 0 < R) (hR₁ : R ≤ 1 / 2)
    (hphase : AnalyticOnNhd ℂ phase (Metric.ball 0 R))
    (hFactor : ∀ z ∈ Metric.ball (0 : ℂ) R,
      ‖phaseFactor z - ((Real.pi ^ 2 / 4 : ℝ) : ℂ)‖ ≤ (Real.pi ^ 2 / 4) / 8)
    {χ : ContDiffBump (0 : ℝ)} (hχ : χ.rOut ≤ R / 2) (hπ : Real.pi * χ.rOut ≤ 1)
    {m : ℕ} (hm : 1 ≤ m) (J : ℕ) :
    (fun n : ℕ => centralGrid χ m n - (n : ℝ) * centralModel ((m : ℝ) * n) J)
      =O[atTop] targetRate J := by
  let r := 2 * J + 2
  have hr : 1 < r := by unfold r; omega
  have hχ₄ : χ.rOut ≤ 1 / 4 := by linarith
  obtain ⟨A, hA, hg⟩ := windowed_grid_error hR hR₁ hphase hFactor hχ hr
  have hm' : 1 ≤ (m : ℝ) := by exact_mod_cast hm
  have hm₀ := zero_lt_one.trans_le hm'
  let I (n : ℕ) := ∫ t : ℝ, realWindowedPhase χ ((m : ℝ) * n) t
  have hG : (fun n : ℕ => centralGrid χ m n - (n : ℝ) * I n) =O[atTop] targetRate J := by
    apply IsBigO.of_bound (A * (𝒢         (m : ℝ)) ^ (r - 1))
    filter_upwards [eventually_ge_atTop (1 : ℕ)] with n hn
    have hn' : 1 ≤ (n : ℝ) := by exact_mod_cast hn
    have hn₀ := zero_lt_one.trans_le hn'
    have hs := 𝒱.mpr             hn₀
    have hmn : 1 ≤ (m : ℝ) * n := hn'.trans (le_mul_of_one_le_left hn₀.le hm')
    have hq := hg ((m : ℝ) * n) (-(1 / 2)) ((n : ℝ)⁻¹) hmn (inv_pos.mpr hn₀)
    have hoff (i : ℤ) : -(1 / 2 : ℝ) + (n : ℝ)⁻¹ * (i : ℝ) = centeredCoordinate n i := by
      unfold centeredCoordinate
      rw [div_eq_mul_inv]
      ring
    simp_rw [hoff, inv_inv] at hq
    rw [𝒜               , 𝒜               , abs_of_nonneg (targetRate_nonneg J n)]
    change |centralGrid χ m n - (n : ℝ) * I n| ≤ _
    have he : (n : ℝ)⁻¹ * 𝒢         ((m : ℝ) * n) = 𝒢         (m : ℝ) / 𝒢         (n : ℝ) := by
      rw [𝔘             hm₀.le]
      field_simp [hn₀.ne', hs.ne']
      have h := 𝒽            hn₀.le
      nlinarith [congrArg (fun z : ℝ => 𝒢         (m : ℝ) * z) h]
    have hDen : (𝒢         (n : ℝ)) ^ (r - 1) = (n : ℝ) ^ J * 𝒢         (n : ℝ) := by
      rw [show r - 1 = 2 * J + 1 by unfold r; omega, pow_succ, pow_mul, 𝒽            hn₀.le]
    have heq : A * ((n : ℝ)⁻¹ * 𝒢         ((m : ℝ) * n)) ^ (r - 1) =
        (A * (𝒢         (m : ℝ)) ^ (r - 1)) * targetRate J n := by
      rw [he, div_pow, hDen, targetRate]
      ring
    exact hq.trans_eq heq
  have hC := windowed_central_model_error hχ₄ hπ J
  have hxLim : Tendsto (fun n : ℕ => (m : ℝ) * n) atTop atTop :=
    tendsto_natCast_atTop_atTop.const_mul_atTop hm₀
  obtain ⟨B, hB, hbc⟩ := (hC.comp_tendsto hxLim).exists_nonneg
  have hI : (fun n : ℕ => (n : ℝ) * (I n - centralModel ((m : ℝ) * n) J))
      =O[atTop] targetRate J := by
    apply IsBigO.of_bound B
    filter_upwards [hbc.bound, eventually_ge_atTop (1 : ℕ)] with n hn hn₁
    have hn' : 1 ≤ (n : ℝ) := by exact_mod_cast hn₁
    have hn₀ := zero_lt_one.trans_le hn'
    have hmn : (n : ℝ) ≤ (m : ℝ) * n := le_mul_of_one_le_left hn₀.le hm'
    have hx : 0 < (m : ℝ) * n := hn₀.trans_le hmn
    have hz : |I n - centralModel ((m : ℝ) * n) J| ≤ B * ((m : ℝ) * n) ^ (-((J : ℝ) + 3 / 2)) := by
      simpa only [𝓥                  , I, 𝒜               ,
        abs_of_pos (𝓦                    hx _)] using hn
    rw [norm_mul, 𝒜                (n : ℝ), abs_of_pos hn₀, 𝒜               ,
      𝒜               , abs_of_nonneg (targetRate_nonneg J n)]
    calc
      _ ≤ (n : ℝ) * (B * ((m : ℝ) * n) ^ (-((J : ℝ) + 3 / 2))) :=
        mul_le_mul_of_nonneg_left hz hn₀.le
      _ ≤ (n : ℝ) * (B * (n : ℝ) ^ (-((J : ℝ) + 3 / 2))) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
          (𝕲                           hn₀ hmn (by linarith [show 0 ≤ (J : ℝ) by positivity])) hB) hn₀.le
      _ = _ := by
        rw [mul_left_comm, targetRate_rpow hn₀]
        congr 1
        nth_rw 1 [← 𝓑             (n : ℝ)]
        rw [← 𝒸             hn₀]
        congr 1
        ring
  refine (hG.add hI).congr' (Eventually.of_forall fun n => ?_) EventuallyEq.rfl
  dsimp only
  ring

private theorem sineModel_expansion {m : ℕ} (hm : 1 ≤ m) (J : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
      |sineModel m n - (n : ℝ) * centralModel ((m : ℝ) * n) J - endpointModel m n J| ≤ C * targetRate J n := by
  obtain ⟨R, hR, hR₁, hphase, hFactor⟩ := phase_local_data
  let d : ℝ := min (R / 2) (min (1 / 4) (1 / Real.pi))
  have hd : 0 < d := lt_min (by positivity) (lt_min (by norm_num) (by positivity))
  let χ : ContDiffBump (0 : ℝ) := ⟨d / 2, d, by positivity, by linarith⟩
  have hχ : χ.rOut ≤ R / 2 := min_le_left _ _
  have hχ₄ : χ.rOut ≤ 1 / 4 := (min_le_right _ _).trans (min_le_left _ _)
  have hχ₂ : χ.rOut < 1 / 2 := by linarith
  have hπ : Real.pi * χ.rOut ≤ 1 := by
    have hd' : χ.rOut ≤ 1 / Real.pi := (min_le_right _ _).trans (min_le_right _ _)
    simpa only [mul_comm Real.pi, le_div_iff₀ 𝒦          ] using hd'
  have hCenter := centralGrid_asymptotic hR hR₁ hphase hFactor hχ hπ hm J
  have hEnd := outsideCentral_asymptotic χ hχ₄ hm J
  have hRate : (fun n : ℕ => 1 / (n : ℝ) ^ (J + 1)) =O[atTop] targetRate J := by
    apply IsBigO.of_bound'
    filter_upwards [eventually_ge_atTop (1 : ℕ)] with n hn
    rw [𝒜               , 𝒜               , abs_of_nonneg (targetRate_nonneg J n), abs_of_nonneg (by positivity)]
    exact targetRate_dominates (J := J) hn
  have h := hCenter.add (hEnd.trans hRate)
  obtain ⟨C, hC, hbound⟩ := h.exists_pos
  have ht := hbound.bound
  obtain ⟨N, hN⟩ := eventually_atTop.mp (ht.and (eventually_ge_atTop (1 : ℕ)))
  refine ⟨C, hC, N, fun n hn => ?_⟩
  obtain ⟨hb, h₁⟩ := hN n hn
  have hr := targetRate_nonneg J n
  simp only [𝒜               , abs_of_nonneg hr] at hb
  rw [sineModel_split χ hχ₂ m (by omega)]
  convert hb using 1
  congr 1
  ring

end CosinePowerAsymptotics
open CosinePowerAsymptotics in
theorem OMA.solution : type_of% @OMA.S_mo_513723.main := by
  refine ⟨gammaArray, ?_, ?_⟩
  · intro j K
    exact gammaArray_expansion j K
  · intro m hm J
    obtain ⟨C, hC, N, h⟩ := sineModel_expansion hm J
    refine ⟨C, hC, N, fun n hn => ?_⟩
    have hcenter : OMA.S_mo_513723.center gammaArray m n J =
        (n : ℝ) * centralModel ((m : ℝ) * n) J := by
      simp only [OMA.S_mo_513723.center, centralModel, rising]
      ring
    change |sineModel m n - OMA.S_mo_513723.center gammaArray m n J - endpointModel m n J| ≤ _
    rw [hcenter]
    simpa only [targetRate, div_eq_mul_inv, one_mul] using h n hn
