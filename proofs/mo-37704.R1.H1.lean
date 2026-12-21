import OMAReductions.R_mo_37704_R1
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Analysis.SpecialFunctions.Trigonometric.InverseDeriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Function.Jacobian
import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
open Complex renaming real_smul → 𝒪,arg → 𝒯,continuous_ofReal → 𝒴,ofRealCLM → 𝒻,mem_slitPlane_iff → 𝓀,norm_real → 𝓁,imCLM → 𝓃,arg_mul_cos_add_sin_mul_I → 𝓊,ofReal_sin → 𝓐,slitPlane → 𝓑,ofReal_re → 𝓒,ofReal_im → 𝓓,neg_pi_lt_arg → 𝓘,arg_eq_pi_iff → 𝓙,log → 𝓛,ofReal_neg → 𝓥,ofReal_cos → 𝓦,I_re → 𝓪,I_im → 𝓫,arg_le_pi → 𝓬,norm_eq_sqrt_sq_add_sq → 𝓮,mul_im → 𝓰,log_im → 𝓱,add_im → 𝓲,continuous_conj → 𝓷,arg_eq_zero_iff → 𝓸,contDiffAt_log → 𝓺,im → 𝔂,sin_arg → 𝔏,cos_arg → 𝔐,conjCLE → 𝔑,sin → 𝔗,cos → 𝔘,slitPlane_ne_zero → 𝔪,reCLM_apply → 𝔫,reCLM → 𝔬,re → 𝔭,ofReal_zero → 𝔮,ofRealCLM_apply → 𝔯,mul_re → 𝔰,measurable_arg → 𝔱,imCLM_apply → 𝔲,hasDerivAt_log → 𝔳,ext → 𝔴,div_ofReal_re → 𝔵,div_ofReal_im → 𝔶,conj_ofReal → 𝔷,conj_I → 𝔸,arg_nonneg_iff → 𝔹,arg_neg_iff → 𝔾,arg_neg_eq_arg_sub_pi_of_im_pos → 𝕀,arg_neg_eq_arg_add_pi_of_im_neg → 𝕁,add_re → 𝕂,I_sq → 𝕃
open ENNReal renaming ofReal → 𝒢,ofReal_le_ofReal → 𝒸,measurable_ofReal → 𝒹,ofReal_lt_top → 𝒿,ofReal_ne_top → 𝓅,ofReal_eq_zero → 𝓋,toReal_ofReal → 𝓌,toReal_ofNat → 𝓜,ofNat_ne_top → 𝓠,ofReal_mul → 𝓣,ofReal_pos → 𝔇,top_rpow_of_pos → 𝔢,toReal_eq_toReal_iff' → 𝔣,rpow_two → 𝔤,ofReal_toReal → 𝔥,ofReal_pow → 𝔦,ofReal_one → 𝔧,mul_top → 𝔨,mul_lt_top → 𝔩
open Filter.Eventually renaming of_forall → 𝒥
open Function renaming mem_support → 𝓚,support → 𝓭,comp_apply → 𝔡
open MeasureTheory renaming integral_Ioc_eq_integral_Ioo → 𝓂
open Real renaming sin → 𝒜,cos → 𝒞,tan → 𝒦,sin_sq_add_cos_sq → 𝒩,tan_pos_of_pos_of_lt_pi_div_two → 𝒰,pi_pos → 𝒱,continuous_sin → 𝒲,sin_pos_of_pos_of_lt_pi → 𝒳,cos_pos_of_mem_Ioo → 𝒵,sqrt → 𝒶,hasDerivAt_sin → 𝒷,arccos → 𝒽,volume_Ioo → 𝓆,rpow_pos_of_pos → 𝓇,continuous_cos → 𝓈,strictAntiOn_arccos → 𝓉,exp → 𝓍,hasDerivAt_cos → 𝓏,enorm_eq_ofReal_abs → 𝓔,log → 𝓗,norm_of_nonneg → 𝓧,contDiffAt_tan → 𝓨,arccos_neg_one → 𝓩,norm_eq_abs → 𝓯,sin_arccos → 𝓳,arccos_one → 𝓴,arccos_cos → 𝓵,sqrt_pos → 𝓻,exp_pos → 𝓽,dist_eq → 𝓾,continuous_arccos → 𝔁,volume_singleton → 𝔄,strictMonoOn_tan → 𝔅,tan_pi_div_four → 𝔉,continuous_sqrt → 𝔊,sqrt_sq_eq_abs → 𝔎,cos_pi_sub → 𝔓,cos_arccos → 𝔔,sqrt_sq → 𝔚,volume_ball → 𝕊,tan_eq_sin_div_cos → 𝕌,sqrt_one → 𝕍,sqrt_le_sqrt → 𝕎,sq_sqrt → 𝕏,sin_zero → 𝕐,sin_two_mul → 𝕒,sin_pi_sub → 𝕓,sin_neg_of_neg_of_neg_pi_lt → 𝕔,sin_le_one → 𝕕,rpow_zero → 𝕖,rpow_neg → 𝕗,rpow_natCast → 𝕘,rpow_mul → 𝕙,rpow_def_of_pos → 𝕚,rpow_add_one → 𝕛,rpow_add → 𝕝,one_le_rpow_of_pos_of_le_one_of_nonpos → 𝕞,one_le_rpow → 𝕟,log_le_log → 𝕠,log_exp → 𝕡,log_div → 𝕢,hasDerivAt_tan → 𝕣,hasDerivAt_log → 𝕤,hasDerivAt_arccos → 𝕥,exp_zero → 𝕦,exp_add → 𝕧,enorm_eq_ofReal → 𝕨,cos_le_one → 𝕩,cos_add_pi → 𝕪,contDiff_sin → 𝕫,contDiff_exp → 𝕬,contDiffAt_sqrt → 𝕭,contDiffAt_log → 𝕮,contDiffAt_arccos → 𝕯
open Set renaming Ioo_subset_Icc_self → 𝒾,prod_mono → 𝓎,mem_ofPred → 𝓢,not_nonempty_iff_eq_empty → 𝓶,uIcc_of_le → 𝓹,indicator → 𝓼,indicator_of_notMem → 𝓿,Ioo_subset_Ioo_left → 𝔀,inter_subset_right → 𝔃,mem_singleton_iff → 𝔈,indicator_of_mem → 𝔍,sdiff_eq_empty → 𝔒,subset_univ → 𝔖,uIcc_of_ge → 𝔙,InjOn → 𝔛,univ → 𝔞,uIcc → 𝔟


-- Step mo-37704.R1.H1 of reduction mo-37704.R1.
-- The body below is the ACCEPTED root proof proofs/mo-37704.lean vendored verbatim, except: line 1 is the
-- reduction import (the root imported OMAStatements.S_mo_37704, which the reduction imports), its Mathlib
-- imports follow it; and its final theorem is renamed (OMA.solution -> oma_root_main_mo_37704).
-- The step is derived from the root proof in the tail after it. All credit for the proof goes
-- to its authors. Assembled by @poyih (Claude Code, claude-opus-5-5).

open MeasureTheory Real
open scoped ENNReal Topology

namespace OMA.P_mo_37704

open OMA.S_mo_37704

/-! ### Section 1: Sphere measure, ambient operators, `L²` membership, and symmetry of `pZ` -/

private lemma measurableSet_sphereChart : MeasurableSet sphereChart :=
  measurableSet_Ioo.prod measurableSet_Ioo

private lemma isOpen_sphereChart : IsOpen sphereChart :=
  isOpen_Ioo.prod isOpen_Ioo

private lemma sin_pos_of_mem_sphereChart {p : ℝ × ℝ} (hp : p ∈ sphereChart) :
    0 < 𝒜        p.1 :=
  𝒳                            hp.1.1 hp.1.2

private lemma isFiniteMeasure_sphereMeasure : IsFiniteMeasure sphereMeasure := by
  refine ⟨?_⟩
  unfold sphereMeasure
  rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
  calc ∫⁻ p in sphereChart, 𝒢              (𝒜        p.1)
      ≤ ∫⁻ _p in sphereChart, (1 : ℝ≥0∞) := by
        refine setLIntegral_mono' measurableSet_sphereChart fun p _ => ?_
        rw [← 𝔧                 ]
        exact 𝒸                        (𝕕               p.1)
    _ = volume sphereChart := by rw [setLIntegral_one]
    _ < ⊤ := by
        unfold sphereChart
        rw [Measure.volume_eq_prod, Measure.prod_prod, 𝓆              , 𝓆              ]
        exact 𝔩                  𝒿                     𝒿                    

private lemma integral_sphereMeasure {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (g : ℝ × ℝ → E) :
    ∫ p, g p ∂sphereMeasure = ∫ p in sphereChart, 𝒜        p.1 • g p := by
  unfold sphereMeasure
  have hm : Measurable (fun p : ℝ × ℝ => 𝒢              (𝒜        p.1)) :=
    𝒹.comp                         (𝒲.measurable.comp                   measurable_fst)
  rw [integral_withDensity_eq_integral_toReal_smul hm (𝒥                           fun _ => 𝒿                    )]
  refine setIntegral_congr_fun measurableSet_sphereChart fun p hp => ?_
  rw [𝓌                     (sin_pos_of_mem_sphereChart hp).le]

private lemma ae_sphereMeasure_iff {P : ℝ × ℝ → Prop} :
    (∀ᵐ p ∂sphereMeasure, P p) ↔ ∀ᵐ p ∂(volume.restrict sphereChart), P p := by
  unfold sphereMeasure
  have hm : Measurable (fun p : ℝ × ℝ => 𝒢              (𝒜        p.1)) :=
    𝒹.comp                         (𝒲.measurable.comp                   measurable_fst)
  rw [ae_withDensity_iff hm]
  constructor
  · intro h
    filter_upwards [h, ae_restrict_mem measurableSet_sphereChart] with p hp hmem
    exact hp (𝔇.mpr                  (sin_pos_of_mem_sphereChart hmem)).ne'
  · intro h
    filter_upwards [h] with p hp _
    exact hp

private lemma memLp_sphereMeasure_of_bounded {f : ℝ × ℝ → ℂ}
    (hf_meas : AEStronglyMeasurable f (volume.restrict sphereChart))
    {C : ℝ} (hC : ∀ p ∈ sphereChart, ‖f p‖ ≤ C) :
    MemLp f 2 sphereMeasure := by
  have : IsFiniteMeasure sphereMeasure := isFiniteMeasure_sphereMeasure
  have hmeas : AEStronglyMeasurable f sphereMeasure :=
    hf_meas.mono_ac (withDensity_absolutelyContinuous _ _)
  have hbound : ∀ᵐ p ∂sphereMeasure, ‖f p‖ ≤ max C 0 := by
    rw [ae_sphereMeasure_iff]
    filter_upwards [ae_restrict_mem measurableSet_sphereChart] with p hp
    exact (hC p hp).trans (le_max_left _ _)
  exact MemLp.of_bound hmeas (max C 0) hbound

private def inner3_def (a b : ℝ × ℝ × ℝ) : ℝ :=
  a.1 * b.1 + a.2.1 * b.2.1 + a.2.2 * b.2.2

private noncomputable def ambientOp (ħ r : ℝ) (e : ℝ × ℝ × ℝ)
    (F : ℝ × ℝ × ℝ → ℂ) (v : ℝ × ℝ × ℝ) : ℂ :=
  -((Complex.I * ħ / r) *
    (fderiv ℝ F v (e - inner3_def e v • v) - ((inner3_def e v : ℝ) : ℂ) * F v))

private lemma continuous_sphereParam : Continuous (fun p : ℝ × ℝ => sphereParam p.1 p.2) := by
  unfold sphereParam
  exact ((𝒲.comp                   continuous_fst).mul (𝓈.comp                   continuous_snd)).prodMk
    (((𝒲.comp                   continuous_fst).mul (𝒲.comp                   continuous_snd)).prodMk
      (𝓈.comp                   continuous_fst))

private lemma hasDerivAt_sphereParam_theta (θ φ : ℝ) :
    HasDerivAt (fun t => sphereParam t φ)
      (𝒞        θ * 𝒞        φ, 𝒞        θ * 𝒜        φ, -𝒜        θ) θ := by
  unfold sphereParam
  exact (((𝒷                   θ).mul_const (𝒞        φ)).prodMk
    (((𝒷                   θ).mul_const (𝒜        φ)).prodMk (𝓏                   θ)))

private lemma hasDerivAt_sphereParam_phi (θ φ : ℝ) :
    HasDerivAt (fun s => sphereParam θ s)
      (-(𝒜        θ * 𝒜        φ), 𝒜        θ * 𝒞        φ, 0) φ := by
  unfold sphereParam
  have h1 : HasDerivAt (fun s => 𝒜        θ * 𝒞        s) (-(𝒜        θ * 𝒜        φ)) φ := by
    have h := (𝓏                   φ).const_mul (𝒜        θ)
    simpa [mul_neg] using h
  have h2 : HasDerivAt (fun s => 𝒜        θ * 𝒜        s) (𝒜        θ * 𝒞        φ) φ :=
    (𝒷                   φ).const_mul (𝒜        θ)
  exact h1.prodMk (h2.prodMk (hasDerivAt_const φ (𝒞        θ)))

private lemma deriv_theta_smoothOnSphere {f : ℝ × ℝ → ℂ} {F : ℝ × ℝ × ℝ → ℂ}
    (hF : ContDiff ℝ (⊤ : ℕ∞) F)
    (hf : ∀ p ∈ sphereChart, f p = F (sphereParam p.1 p.2))
    {p : ℝ × ℝ} (hp : p ∈ sphereChart) :
    deriv (fun t => f (t, p.2)) p.1 =
      fderiv ℝ F (sphereParam p.1 p.2)
        (𝒞        p.1 * 𝒞        p.2, 𝒞        p.1 * 𝒜        p.2, -𝒜        p.1) := by
  have hev : (fun t => f (t, p.2)) =ᶠ[𝓝 p.1] (fun t => F (sphereParam t p.2)) := by
    filter_upwards [isOpen_Ioo.mem_nhds hp.1] with t ht
    exact hf (t, p.2) ⟨ht, hp.2⟩
  rw [hev.deriv_eq]
  have hd : HasDerivAt (fun t => F (sphereParam t p.2))
      (fderiv ℝ F (sphereParam p.1 p.2)
        (𝒞        p.1 * 𝒞        p.2, 𝒞        p.1 * 𝒜        p.2, -𝒜        p.1)) p.1 :=
    (hF.differentiable (by simp) _).hasFDerivAt.comp_hasDerivAt p.1
      (hasDerivAt_sphereParam_theta p.1 p.2)
  exact hd.deriv

private lemma deriv_phi_smoothOnSphere {f : ℝ × ℝ → ℂ} {F : ℝ × ℝ × ℝ → ℂ}
    (hF : ContDiff ℝ (⊤ : ℕ∞) F)
    (hf : ∀ p ∈ sphereChart, f p = F (sphereParam p.1 p.2))
    {p : ℝ × ℝ} (hp : p ∈ sphereChart) :
    deriv (fun s => f (p.1, s)) p.2 =
      fderiv ℝ F (sphereParam p.1 p.2)
        (-(𝒜        p.1 * 𝒜        p.2), 𝒜        p.1 * 𝒞        p.2, 0) := by
  have hev : (fun s => f (p.1, s)) =ᶠ[𝓝 p.2] (fun s => F (sphereParam p.1 s)) := by
    filter_upwards [isOpen_Ioo.mem_nhds hp.2] with s hs
    exact hf (p.1, s) ⟨hp.1, hs⟩
  rw [hev.deriv_eq]
  have hd : HasDerivAt (fun s => F (sphereParam p.1 s))
      (fderiv ℝ F (sphereParam p.1 p.2)
        (-(𝒜        p.1 * 𝒜        p.2), 𝒜        p.1 * 𝒞        p.2, 0)) p.2 :=
    (hF.differentiable (by simp) _).hasFDerivAt.comp_hasDerivAt p.2
      (hasDerivAt_sphereParam_phi p.1 p.2)
  exact hd.deriv

private lemma pX_eq_ambient {ħ r : ℝ} {f : ℝ × ℝ → ℂ} {F : ℝ × ℝ × ℝ → ℂ}
    (hF : ContDiff ℝ (⊤ : ℕ∞) F)
    (hf : ∀ p ∈ sphereChart, f p = F (sphereParam p.1 p.2))
    {p : ℝ × ℝ} (hp : p ∈ sphereChart) :
    pX ħ r f p = ambientOp ħ r (1, 0, 0) F (sphereParam p.1 p.2) := by
  unfold pX ambientOp
  rw [deriv_theta_smoothOnSphere hF hf hp, deriv_phi_smoothOnSphere hF hf hp, hf p hp]
  have hsin : 𝒜        p.1 ≠ 0 := (sin_pos_of_mem_sphereChart hp).ne'
  have hvec : (𝒞        p.1 * 𝒞        p.2) •
        (𝒞        p.1 * 𝒞        p.2, 𝒞        p.1 * 𝒜        p.2, -𝒜        p.1) -
      (𝒜        p.2 / 𝒜        p.1) •
        (-(𝒜        p.1 * 𝒜        p.2), 𝒜        p.1 * 𝒞        p.2, (0 : ℝ)) =
      (1, 0, 0) - inner3_def (1, 0, 0) (sphereParam p.1 p.2) • sphereParam p.1 p.2 := by
    ext <;> simp only [Prod.fst_sub, Prod.snd_sub, Prod.smul_fst, Prod.smul_snd, smul_eq_mul,
      inner3_def, sphereParam]
    · field_simp [hsin]
      linear_combination 𝒞        p.2 ^ 2 * 𝒩                      p.1 + 𝒩                      p.2
    · field_simp [hsin]
      linear_combination 𝒞        p.2 * 𝒜        p.2 * 𝒩                      p.1
    · ring
  have hmap : ((𝒞        p.1 * 𝒞        p.2 : ℝ) : ℂ) *
        fderiv ℝ F (sphereParam p.1 p.2)
          (𝒞        p.1 * 𝒞        p.2, 𝒞        p.1 * 𝒜        p.2, -𝒜        p.1) -
      ((𝒜        p.2 / 𝒜        p.1 : ℝ) : ℂ) *
        fderiv ℝ F (sphereParam p.1 p.2)
          (-(𝒜        p.1 * 𝒜        p.2), 𝒜        p.1 * 𝒞        p.2, 0) =
      fderiv ℝ F (sphereParam p.1 p.2)
        ((1, 0, 0) - inner3_def (1, 0, 0) (sphereParam p.1 p.2) • sphereParam p.1 p.2) := by
    rw [← hvec, map_sub, map_smul, map_smul, 𝒪                , 𝒪                ]
  rw [hmap]
  have hinner : inner3_def (1, 0, 0) (sphereParam p.1 p.2) = 𝒜        p.1 * 𝒞        p.2 := by
    simp [inner3_def, sphereParam]
  rw [hinner]

private lemma pY_eq_ambient {ħ r : ℝ} {f : ℝ × ℝ → ℂ} {F : ℝ × ℝ × ℝ → ℂ}
    (hF : ContDiff ℝ (⊤ : ℕ∞) F)
    (hf : ∀ p ∈ sphereChart, f p = F (sphereParam p.1 p.2))
    {p : ℝ × ℝ} (hp : p ∈ sphereChart) :
    pY ħ r f p = ambientOp ħ r (0, 1, 0) F (sphereParam p.1 p.2) := by
  unfold pY ambientOp
  rw [deriv_theta_smoothOnSphere hF hf hp, deriv_phi_smoothOnSphere hF hf hp, hf p hp]
  have hsin : 𝒜        p.1 ≠ 0 := (sin_pos_of_mem_sphereChart hp).ne'
  have hvec : (𝒞        p.1 * 𝒜        p.2) •
        (𝒞        p.1 * 𝒞        p.2, 𝒞        p.1 * 𝒜        p.2, -𝒜        p.1) +
      (𝒞        p.2 / 𝒜        p.1) •
        (-(𝒜        p.1 * 𝒜        p.2), 𝒜        p.1 * 𝒞        p.2, (0 : ℝ)) =
      (0, 1, 0) - inner3_def (0, 1, 0) (sphereParam p.1 p.2) • sphereParam p.1 p.2 := by
    ext <;> simp only [Prod.fst_add, Prod.snd_add, Prod.fst_sub, Prod.snd_sub,
      Prod.smul_fst, Prod.smul_snd, smul_eq_mul, inner3_def, sphereParam]
    · field_simp [hsin]
      linear_combination 𝒞        p.2 * 𝒜        p.2 * 𝒩                      p.1
    · field_simp [hsin]
      linear_combination 𝒜        p.2 ^ 2 * 𝒩                      p.1 + 𝒩                      p.2
    · ring
  have hmap : ((𝒞        p.1 * 𝒜        p.2 : ℝ) : ℂ) *
        fderiv ℝ F (sphereParam p.1 p.2)
          (𝒞        p.1 * 𝒞        p.2, 𝒞        p.1 * 𝒜        p.2, -𝒜        p.1) +
      ((𝒞        p.2 / 𝒜        p.1 : ℝ) : ℂ) *
        fderiv ℝ F (sphereParam p.1 p.2)
          (-(𝒜        p.1 * 𝒜        p.2), 𝒜        p.1 * 𝒞        p.2, 0) =
      fderiv ℝ F (sphereParam p.1 p.2)
        ((0, 1, 0) - inner3_def (0, 1, 0) (sphereParam p.1 p.2) • sphereParam p.1 p.2) := by
    rw [← hvec, map_add, map_smul, map_smul, 𝒪                , 𝒪                ]
  rw [hmap]
  have hinner : inner3_def (0, 1, 0) (sphereParam p.1 p.2) = 𝒜        p.1 * 𝒜        p.2 := by
    simp [inner3_def, sphereParam]
  rw [hinner]

private lemma pZ_eq_ambient {ħ r : ℝ} {f : ℝ × ℝ → ℂ} {F : ℝ × ℝ × ℝ → ℂ}
    (hF : ContDiff ℝ (⊤ : ℕ∞) F)
    (hf : ∀ p ∈ sphereChart, f p = F (sphereParam p.1 p.2))
    {p : ℝ × ℝ} (hp : p ∈ sphereChart) :
    pZ ħ r f p = ambientOp ħ r (0, 0, 1) F (sphereParam p.1 p.2) := by
  unfold pZ ambientOp
  rw [deriv_theta_smoothOnSphere hF hf hp, hf p hp]
  have hvec : (-𝒜        p.1) •
        (𝒞        p.1 * 𝒞        p.2, 𝒞        p.1 * 𝒜        p.2, -𝒜        p.1) =
      (0, 0, 1) - inner3_def (0, 0, 1) (sphereParam p.1 p.2) • sphereParam p.1 p.2 := by
    ext <;> simp only [Prod.fst_sub, Prod.snd_sub, Prod.smul_fst, Prod.smul_snd, smul_eq_mul,
      inner3_def, sphereParam]
    · ring
    · ring
    · linear_combination 𝒩                      p.1
  have hmap : -(((𝒜        p.1 : ℝ) : ℂ) *
        fderiv ℝ F (sphereParam p.1 p.2)
          (𝒞        p.1 * 𝒞        p.2, 𝒞        p.1 * 𝒜        p.2, -𝒜        p.1)) =
      fderiv ℝ F (sphereParam p.1 p.2)
        ((0, 0, 1) - inner3_def (0, 0, 1) (sphereParam p.1 p.2) • sphereParam p.1 p.2) := by
    rw [← hvec, map_smul, 𝒪                , 𝓥                 ]; ring
  have hinner : inner3_def (0, 0, 1) (sphereParam p.1 p.2) = 𝒞        p.1 := by
    simp [inner3_def, sphereParam]
  rw [← hmap, hinner]
  ring

private lemma continuous_ambientOp {ħ r : ℝ} (e : ℝ × ℝ × ℝ) {F : ℝ × ℝ × ℝ → ℂ}
    (hF : ContDiff ℝ (⊤ : ℕ∞) F) :
    Continuous (ambientOp ħ r e F) := by
  unfold ambientOp
  have hcont_inner : Continuous (fun v : ℝ × ℝ × ℝ => inner3_def e v) := by
    unfold inner3_def
    exact ((continuous_const.mul continuous_fst).add
      (continuous_const.mul (continuous_fst.comp continuous_snd))).add
      (continuous_const.mul (continuous_snd.comp continuous_snd))
  have hcont_df : Continuous (fderiv ℝ F) := hF.continuous_fderiv (by simp)
  exact (continuous_const.mul
    ((hcont_df.clm_apply (continuous_const.sub (hcont_inner.smul continuous_id))).sub
      ((𝒴.comp                         hcont_inner).mul hF.continuous))).neg

private lemma memLp_ambientOp_comp {ħ r : ℝ} (e : ℝ × ℝ × ℝ) {F : ℝ × ℝ × ℝ → ℂ}
    (hF : ContDiff ℝ (⊤ : ℕ∞) F) :
    MemLp (fun p : ℝ × ℝ => ambientOp ħ r e F (sphereParam p.1 p.2)) 2 sphereMeasure := by
  have hcont : Continuous (fun p : ℝ × ℝ => ambientOp ħ r e F (sphereParam p.1 p.2)) :=
    (continuous_ambientOp e hF).comp continuous_sphereParam
  obtain ⟨C, hC⟩ := (isCompact_Icc.prod isCompact_Icc).exists_bound_of_continuousOn
    (f := fun p : ℝ × ℝ => ambientOp ħ r e F (sphereParam p.1 p.2))
    (s := Set.Icc (0 : ℝ) Real.pi ×ˢ Set.Icc (-Real.pi) Real.pi) hcont.continuousOn
  refine memLp_sphereMeasure_of_bounded hcont.aestronglyMeasurable (C := C) fun p hp => ?_
  exact hC p ⟨𝒾                       hp.1, 𝒾                       hp.2⟩

private lemma memLp_pZ {ħ r : ℝ} {f : ℝ × ℝ → ℂ} (hf : SmoothOnSphere f) :
    MemLp (pZ ħ r f) 2 sphereMeasure := by
  obtain ⟨F, hF, hf_eq⟩ := hf
  refine (memLp_ambientOp_comp (ħ := ħ) (r := r) (0, 0, 1) hF).ae_eq ?_
  show ∀ᵐ p ∂sphereMeasure, ambientOp ħ r (0, 0, 1) F (sphereParam p.1 p.2) = pZ ħ r f p
  rw [ae_sphereMeasure_iff]
  filter_upwards [ae_restrict_mem measurableSet_sphereChart] with p hp
  exact (pZ_eq_ambient hF hf_eq hp).symm

private lemma pZ_symm {ħ r : ℝ} {f g : ℝ × ℝ → ℂ}
    (hf : SmoothOnSphere f) (hg : SmoothOnSphere g) :
    ∫ p, starRingEnd ℂ (f p) * pZ ħ r g p ∂sphereMeasure =
      ∫ p, starRingEnd ℂ (pZ ħ r f p) * g p ∂sphereMeasure := by
  obtain ⟨F, hF, hf_eq⟩ := hf
  obtain ⟨G, hG, hg_eq⟩ := hg
  rw [integral_sphereMeasure, integral_sphereMeasure]
  let A : ℝ × ℝ → ℂ := fun p => 𝒜        p.1 • (starRingEnd ℂ (F (sphereParam p.1 p.2)) *
    ambientOp ħ r (0, 0, 1) G (sphereParam p.1 p.2))
  let B : ℝ × ℝ → ℂ := fun p => 𝒜        p.1 • (starRingEnd ℂ (ambientOp ħ r (0, 0, 1) F (sphereParam p.1 p.2)) *
    G (sphereParam p.1 p.2))
  have hA_eq : ∫ p in sphereChart, 𝒜        p.1 • (starRingEnd ℂ (f p) * pZ ħ r g p) =
      ∫ p in sphereChart, A p := by
    refine setIntegral_congr_fun measurableSet_sphereChart fun p hp => ?_
    dsimp only [A]
    rw [hf_eq p hp, pZ_eq_ambient hG hg_eq hp]
  have hB_eq : ∫ p in sphereChart, 𝒜        p.1 • (starRingEnd ℂ (pZ ħ r f p) * g p) =
      ∫ p in sphereChart, B p := by
    refine setIntegral_congr_fun measurableSet_sphereChart fun p hp => ?_
    dsimp only [B]
    rw [hg_eq p hp, pZ_eq_ambient hF hf_eq hp]
  rw [hA_eq, hB_eq]
  have hA_cont : Continuous A :=
    (𝒲.comp                   continuous_fst).smul
      ((𝓷.comp                       (hF.continuous.comp continuous_sphereParam)).mul
        ((continuous_ambientOp (0, 0, 1) hG).comp continuous_sphereParam))
  have hB_cont : Continuous B :=
    (𝒲.comp                   continuous_fst).smul
      ((𝓷.comp                       ((continuous_ambientOp (0, 0, 1) hF).comp continuous_sphereParam)).mul
        (hG.continuous.comp continuous_sphereParam))
  have hA_int : IntegrableOn A sphereChart volume :=
    (hA_cont.continuousOn.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)).mono_set
      (𝓎             𝒾                       𝒾                      )
  have hB_int : IntegrableOn B sphereChart volume :=
    (hB_cont.continuousOn.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)).mono_set
      (𝓎             𝒾                       𝒾                      )
  have hA_prod : Integrable A
      ((volume.restrict (Set.Ioo (0 : ℝ) Real.pi)).prod (volume.restrict (Set.Ioo (-Real.pi) Real.pi))) := by
    rwa [Measure.prod_restrict, ← Measure.volume_eq_prod]
  have hB_prod : Integrable B
      ((volume.restrict (Set.Ioo (0 : ℝ) Real.pi)).prod (volume.restrict (Set.Ioo (-Real.pi) Real.pi))) := by
    rwa [Measure.prod_restrict, ← Measure.volume_eq_prod]
  unfold sphereChart
  rw [Measure.volume_eq_prod, ← Measure.prod_restrict,
    integral_prod_symm _ hA_prod, integral_prod_symm _ hB_prod]
  refine setIntegral_congr_fun measurableSet_Ioo fun φ _ => ?_
  rw [← 𝓂                                         , ← intervalIntegral.integral_of_le 𝒱.le          ,
    ← 𝓂                                         , ← intervalIntegral.integral_of_le 𝒱.le          ]
  let f1 : ℝ → ℂ := fun θ => F (sphereParam θ φ)
  let g1 : ℝ → ℂ := fun θ => G (sphereParam θ φ)
  have hf1_d : ∀ θ : ℝ, HasDerivAt f1
      (fderiv ℝ F (sphereParam θ φ) (𝒞        θ * 𝒞        φ, 𝒞        θ * 𝒜        φ, -𝒜        θ)) θ :=
    fun θ => (hF.differentiable (by simp) _).hasFDerivAt.comp_hasDerivAt θ (hasDerivAt_sphereParam_theta θ φ)
  have hg1_d : ∀ θ : ℝ, HasDerivAt g1
      (fderiv ℝ G (sphereParam θ φ) (𝒞        θ * 𝒞        φ, 𝒞        θ * 𝒜        φ, -𝒜        θ)) θ :=
    fun θ => (hG.differentiable (by simp) _).hasFDerivAt.comp_hasDerivAt θ (hasDerivAt_sphereParam_theta θ φ)
  let H : ℝ → ℂ := fun θ => ((𝒜        θ : ℝ) : ℂ) ^ 2 * starRingEnd ℂ (f1 θ) * g1 θ
  have hH_deriv : ∀ θ ∈ 𝔟        (0 : ℝ) Real.pi,
      HasDerivAt (fun t => (Complex.I * ħ / r) * H t) (A (θ, φ) - B (θ, φ)) θ := by
    intro θ _
    have hsin2 : HasDerivAt (fun t : ℝ => ((𝒜        t : ℝ) : ℂ) ^ 2)
        (2 * ((𝒜        θ : ℝ) : ℂ) * ((𝒞        θ : ℝ) : ℂ)) θ := by
      have hreal : HasDerivAt (fun t : ℝ => 𝒜        t ^ 2) (2 * 𝒜        θ * 𝒞        θ) θ := by
        have h := (𝒷                   θ).mul (𝒷                   θ)
        have hfun : (𝒜        * 𝒜       ) = fun t : ℝ => 𝒜        t ^ 2 := funext fun t => (sq _).symm
        have hval : 𝒞        θ * 𝒜        θ + 𝒜        θ * 𝒞        θ = 2 * 𝒜        θ * 𝒞        θ := by ring
        rw [hfun, hval] at h
        exact h
      have hcomp := 𝒻.hasFDerivAt.comp_hasDerivAt                 θ hreal
      have hfun : (𝒻                 ∘ fun t : ℝ => 𝒜        t ^ 2) =
          fun t : ℝ => ((𝒜        t : ℝ) : ℂ) ^ 2 := funext fun t => by simp
      have hval : 𝒻                 (2 * 𝒜        θ * 𝒞        θ) =
          2 * ((𝒜        θ : ℝ) : ℂ) * ((𝒞        θ : ℝ) : ℂ) := by
        simp [𝔯                      ]
      rw [hfun, hval] at hcomp
      exact hcomp
    have hcf : HasDerivAt (fun t => starRingEnd ℂ (f1 t))
        (starRingEnd ℂ (fderiv ℝ F (sphereParam θ φ)
          (𝒞        θ * 𝒞        φ, 𝒞        θ * 𝒜        φ, -𝒜        θ))) θ :=
      𝔑.hasFDerivAt.comp_hasDerivAt               θ (hf1_d θ)
    have hH : HasDerivAt H
        (((2 * ((𝒜        θ : ℝ) : ℂ) * ((𝒞        θ : ℝ) : ℂ)) * starRingEnd ℂ (f1 θ) +
          ((𝒜        θ : ℝ) : ℂ) ^ 2 * starRingEnd ℂ (fderiv ℝ F (sphereParam θ φ)
            (𝒞        θ * 𝒞        φ, 𝒞        θ * 𝒜        φ, -𝒜        θ))) * g1 θ +
         ((𝒜        θ : ℝ) : ℂ) ^ 2 * starRingEnd ℂ (f1 θ) *
           fderiv ℝ G (sphereParam θ φ)
             (𝒞        θ * 𝒞        φ, 𝒞        θ * 𝒜        φ, -𝒜        θ)) θ :=
      (hsin2.mul hcf).mul (hg1_d θ)
    have hscaled := hH.const_mul (Complex.I * ħ / r)
    have hval : (Complex.I * ħ / r) *
        (((2 * ((𝒜        θ : ℝ) : ℂ) * ((𝒞        θ : ℝ) : ℂ)) * starRingEnd ℂ (f1 θ) +
          ((𝒜        θ : ℝ) : ℂ) ^ 2 * starRingEnd ℂ (fderiv ℝ F (sphereParam θ φ)
            (𝒞        θ * 𝒞        φ, 𝒞        θ * 𝒜        φ, -𝒜        θ))) * g1 θ +
         ((𝒜        θ : ℝ) : ℂ) ^ 2 * starRingEnd ℂ (f1 θ) *
           fderiv ℝ G (sphereParam θ φ)
             (𝒞        θ * 𝒞        φ, 𝒞        θ * 𝒜        φ, -𝒜        θ)) =
        A (θ, φ) - B (θ, φ) := by
      have hvec : (-𝒜        θ) •
            (𝒞        θ * 𝒞        φ, 𝒞        θ * 𝒜        φ, -𝒜        θ) =
          (0, 0, 1) - inner3_def (0, 0, 1) (sphereParam θ φ) • sphereParam θ φ := by
        ext <;> simp only [Prod.fst_sub, Prod.snd_sub, Prod.smul_fst, Prod.smul_snd, smul_eq_mul,
          inner3_def, sphereParam]
        · ring
        · ring
        · linear_combination 𝒩                      θ
      have hinner : inner3_def (0, 0, 1) (sphereParam θ φ) = 𝒞        θ := by
        simp [inner3_def, sphereParam]
      have hG_amb : ambientOp ħ r (0, 0, 1) G (sphereParam θ φ) =
          (Complex.I * ħ / r) * (((𝒜        θ : ℝ) : ℂ) *
            fderiv ℝ G (sphereParam θ φ)
              (𝒞        θ * 𝒞        φ, 𝒞        θ * 𝒜        φ, -𝒜        θ) +
            ((𝒞        θ : ℝ) : ℂ) * g1 θ) := by
        unfold ambientOp
        rw [← hvec, hinner, map_smul, 𝒪                , 𝓥                 ]
        dsimp only [g1]; ring
      have hF_amb : ambientOp ħ r (0, 0, 1) F (sphereParam θ φ) =
          (Complex.I * ħ / r) * (((𝒜        θ : ℝ) : ℂ) *
            fderiv ℝ F (sphereParam θ φ)
              (𝒞        θ * 𝒞        φ, 𝒞        θ * 𝒜        φ, -𝒜        θ) +
            ((𝒞        θ : ℝ) : ℂ) * f1 θ) := by
        unfold ambientOp
        rw [← hvec, hinner, map_smul, 𝒪                , 𝓥                 ]
        dsimp only [f1]; ring
      dsimp only [A, B]
      rw [hG_amb, hF_amb, 𝒪                , 𝒪                ]
      simp only [map_mul, map_add, map_div₀, 𝔸             , 𝔷                  ]
      dsimp only [f1, g1]
      ring
    rwa [hval] at hscaled
  have hA_ii : IntervalIntegrable (fun θ => A (θ, φ)) volume 0 Real.pi :=
    (hA_cont.comp (continuous_id.prodMk continuous_const)).intervalIntegrable 0 Real.pi
  have hB_ii : IntervalIntegrable (fun θ => B (θ, φ)) volume 0 Real.pi :=
    (hB_cont.comp (continuous_id.prodMk continuous_const)).intervalIntegrable 0 Real.pi
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hH_deriv (hA_ii.sub hB_ii)
  have hH0 : H 0 = 0 := by simp [H]
  have hHpi : H Real.pi = 0 := by simp [H]
  rw [hHpi, hH0, mul_zero, sub_zero, intervalIntegral.integral_sub hA_ii hB_ii] at hftc
  exact sub_eq_zero.mp hftc


/-! ### Section 2: Deficiency indices `(0, 0)` and essential self-adjointness of `pZ` -/

private lemma abs_arg_eq_pi_sub_abs_arg_neg {z : ℂ} (hre : z.re < 0) :
    |𝒯           z| = Real.pi - |𝒯           (-z)| := by
  by_cases him : 0 < z.im
  · have harg_nonneg : 0 ≤ 𝒯           z := 𝔹.mpr                      him.le
    have hneg : 𝒯           (-z) = 𝒯           z - Real.pi :=
      𝕀                                       him
    have hle : 𝒯           z ≤ Real.pi := 𝓬                 z
    rw [abs_of_nonneg harg_nonneg, hneg, abs_of_nonpos (sub_nonpos.mpr hle)]
    ring
  · push Not at him
    by_cases him0 : z.im = 0
    · have hz : 𝒯           z = Real.pi := 𝓙.mpr                     ⟨hre, him0⟩
      have hnz : 𝒯           (-z) = 0 :=
        𝓸.mpr                       ⟨by simp [hre.le], by simp [him0]⟩
      rw [hz, hnz, abs_of_pos 𝒱          , abs_zero, sub_zero]
    · have him_lt : z.im < 0 := lt_of_le_of_ne him him0
      have harg_neg : 𝒯           z < 0 := 𝔾.mpr                   him_lt
      have hneg : 𝒯           (-z) = 𝒯           z + Real.pi :=
        𝕁                                       him_lt
      have hgt : -Real.pi < 𝒯           z := 𝓘                     z
      rw [abs_of_neg harg_neg, hneg, abs_of_pos (by linarith)]
      ring

private lemma smoothOnSphere_of_compactSupport_prod {g h : ℝ → ℝ}
    (hg_diff : ContDiff ℝ (⊤ : ℕ∞) g) (hg_supp : tsupport g ⊆ Set.Ioo (0 : ℝ) Real.pi)
    (hh_diff : ContDiff ℝ (⊤ : ℕ∞) h) (hh_comp : HasCompactSupport h)
    (hh_supp : tsupport h ⊆ Set.Ioo (-Real.pi) Real.pi) :
    SmoothOnSphere (fun p => ((g p.1 * h p.2 : ℝ) : ℂ)) := by
  let b : ContDiffBump (1 : ℝ) := ⟨1 / 4, 1 / 2, by norm_num, by norm_num⟩
  let rsq : ℝ × ℝ × ℝ → ℝ := fun v => v.1 ^ 2 + v.2.1 ^ 2 + v.2.2 ^ 2
  let F : ℝ × ℝ × ℝ → ℂ := fun v =>
    ((b (rsq v) * g (𝒽           (v.2.2 / 𝒶         (rsq v))) *
      h (𝒯           ((v.1 : ℂ) + (v.2.1 : ℂ) * Complex.I)) : ℝ) : ℂ)
  have hrsq_diff : ContDiff ℝ (⊤ : ℕ∞) rsq := by
    unfold rsq
    exact ((contDiff_fst.pow 2).add ((contDiff_fst.comp contDiff_snd).pow 2)).add
      ((contDiff_snd.comp contDiff_snd).pow 2)
  refine ⟨F, ?_, ?_⟩
  · rw [contDiff_iff_contDiffAt]
    intro v
    by_cases hv_small : rsq v < 1 / 2
    · have hev : F =ᶠ[𝓝 v] 0 := by
        have hopen : IsOpen {u : ℝ × ℝ × ℝ | rsq u < 1 / 2} :=
          isOpen_lt hrsq_diff.continuous continuous_const
        filter_upwards [hopen.mem_nhds hv_small] with u hu
        have hnot : u.1 ^ 2 + u.2.1 ^ 2 + u.2.2 ^ 2 ∉ Metric.ball (1 : ℝ) (1 / 2) := by
          rw [Metric.mem_ball, 𝓾           , abs_lt]
          intro hlt
          dsimp only [rsq] at hu
          linarith
        have hb0 : b (rsq u) = 0 := b.zero_of_le_dist (by
          rw [Metric.mem_ball, not_lt] at hnot
          exact hnot)
        simp [F, hb0]
      exact contDiffAt_const.congr_of_eventuallyEq hev
    · push Not at hv_small
      have hrsq_pos : 0 < rsq v := by linarith
      have hsqrt_pos : 0 < 𝒶         (rsq v) := 𝓻.mpr             hrsq_pos
      have hsqrt_diff : ContDiffAt ℝ (⊤ : ℕ∞) (fun u => 𝒶         (rsq u)) v :=
        (𝕭                    hrsq_pos.ne').comp v hrsq_diff.contDiffAt
      have hratio_diff : ContDiffAt ℝ (⊤ : ℕ∞) (fun u => u.2.2 / 𝒶         (rsq u)) v :=
        (contDiff_snd.comp contDiff_snd).contDiffAt.div hsqrt_diff hsqrt_pos.ne'
      have hratio_le : |v.2.2 / 𝒶         (rsq v)| ≤ 1 := by
        rw [abs_div, abs_of_pos hsqrt_pos, div_le_one hsqrt_pos, ← 𝔎                  ]
        apply 𝕎                
        dsimp only [rsq]
        nlinarith [sq_nonneg v.1, sq_nonneg v.2.1]
      by_cases hpole : v.2.2 / 𝒶         (rsq v) = 1 ∨ v.2.2 / 𝒶         (rsq v) = -1
      · have hnot_mem : 𝒽           (v.2.2 / 𝒶         (rsq v)) ∉ tsupport g := by
          intro hmem
          have hIoo := hg_supp hmem
          rcases hpole with h1 | hm1
          · rw [h1, 𝓴              ] at hIoo; exact lt_irrefl _ hIoo.1
          · rw [hm1, 𝓩                  ] at hIoo; exact lt_irrefl _ hIoo.2
        have hg_ev : g =ᶠ[𝓝 (𝒽           (v.2.2 / 𝒶         (rsq v)))] 0 :=
          notMem_tsupport_iff_eventuallyEq.mp hnot_mem
        have hcont_acos : ContinuousAt (fun u => 𝒽           (u.2.2 / 𝒶         (rsq u))) v :=
          𝔁.continuousAt.comp                      hratio_diff.continuousAt
        have hev : F =ᶠ[𝓝 v] 0 := by
          filter_upwards [hcont_acos.eventually hg_ev] with u hu
          simp [F, hu]
        exact contDiffAt_const.congr_of_eventuallyEq hev
      · push Not at hpole
        have hacos_diff : ContDiffAt ℝ (⊤ : ℕ∞)
            (fun u => 𝒽           (u.2.2 / 𝒶         (rsq u))) v := by
          change ContDiffAt ℝ (⊤ : ℕ∞) (𝒽           ∘ fun u : ℝ × ℝ × ℝ => u.2.2 / 𝒶         (rsq u)) v
          exact (𝕯                      hpole.2 hpole.1).comp v hratio_diff
        have hxy_pos : 0 < v.1 ^ 2 + v.2.1 ^ 2 := by
          by_contra hle
          push Not at hle
          have h1 : v.1 = 0 := by nlinarith [sq_nonneg v.1, sq_nonneg v.2.1]
          have h2 : v.2.1 = 0 := by nlinarith [sq_nonneg v.1, sq_nonneg v.2.1]
          have hsq : 𝒶         (rsq v) = |v.2.2| := by
            simp [rsq, h1, h2, 𝔎                  ]
          have hv2 : v.2.2 ≠ 0 := by
            intro h0; simp [rsq, h1, h2, h0] at hrsq_pos
          rcases lt_or_gt_of_ne hv2 with hneg | hpos
          · apply hpole.2; rw [hsq, abs_of_neg hneg]; field_simp [hv2]
          · apply hpole.1; rw [hsq, abs_of_pos hpos]; field_simp [hv2]
        let zmap : ℝ × ℝ × ℝ → ℂ := fun u => (u.1 : ℂ) + (u.2.1 : ℂ) * Complex.I
        have hzmap_diff : ContDiff ℝ (⊤ : ℕ∞) zmap := by
          unfold zmap
          exact (𝒻.contDiff.comp                 contDiff_fst).add
            ((𝒻.contDiff.comp                 (contDiff_fst.comp contDiff_snd)).mul contDiff_const)
        by_cases hslit : zmap v ∈ 𝓑                
        · have hlog_diff : ContDiffAt ℝ (⊤ : ℕ∞) (fun u => (𝓛           (zmap u)).im) v :=
            𝓃.contDiff.contDiffAt.comp             v
              (((𝓺                      hslit).restrict_scalars ℝ).comp v hzmap_diff.contDiffAt)
          have harg_diff : ContDiffAt ℝ (⊤ : ℕ∞) (fun u => 𝒯           (zmap u)) v := by
            simpa only [𝓱             ] using hlog_diff
          have hreal_diff : ContDiffAt ℝ (⊤ : ℕ∞)
              (fun u => b (rsq u) * g (𝒽           (u.2.2 / 𝒶         (rsq u))) *
                h (𝒯           (zmap u))) v :=
            ((b.contDiff.contDiffAt.comp v hrsq_diff.contDiffAt).mul
              (hg_diff.contDiffAt.comp v hacos_diff)).mul
              (hh_diff.contDiffAt.comp v harg_diff)
          exact 𝒻.contDiff.contDiffAt.comp                 v hreal_diff
        · have hv_re : v.1 < 0 := by
            rw [𝓀                        ] at hslit
            push Not at hslit
            have hre_le : v.1 ≤ 0 := by simpa [zmap] using hslit.1
            have him_eq : v.2.1 = 0 := by simpa [zmap] using hslit.2
            have hv1_ne : v.1 ≠ 0 := by
              intro h0; simp [h0, him_eq] at hxy_pos
            exact lt_of_le_of_ne hre_le hv1_ne
          have hM_exists : ∃ M : ℝ, M < Real.pi ∧ ∀ φ ∈ tsupport h, |φ| ≤ M := by
            by_cases hne : (tsupport h).Nonempty
            · obtain ⟨φ₀, hφ₀, hmax⟩ := hh_comp.exists_isMaxOn hne continuous_abs.continuousOn
              refine ⟨|φ₀|, ?_, fun φ hφ => hmax hφ⟩
              have hIoo := hh_supp hφ₀
              exact abs_lt.mpr ⟨hIoo.1, hIoo.2⟩
            · rw [𝓶                            ] at hne
              exact ⟨0, 𝒱          , by simp [hne]⟩
          obtain ⟨M, hM_lt, hM_bound⟩ := hM_exists
          have hneg_slit : -zmap v ∈ 𝓑                 := by
            rw [𝓀                        ]
            left
            simpa [zmap] using neg_pos.mpr hv_re
          have hcont_neg_arg : ContinuousAt (fun u => 𝒯           (-zmap u)) v := by
            have h1 : ContDiffAt ℝ (⊤ : ℕ∞) (fun u => 𝓃             (𝓛           (-zmap u))) v := by
              change ContDiffAt ℝ (⊤ : ℕ∞) (𝓃             ∘ 𝓛           ∘ fun u : ℝ × ℝ × ℝ => -zmap u) v
              exact 𝓃.contDiff.contDiffAt.comp             v
                (((𝓺                      hneg_slit).restrict_scalars ℝ).comp v hzmap_diff.neg.contDiffAt)
            have h2 : ContinuousAt (fun u => (𝓛           (-zmap u)).im) v := h1.continuousAt
            simpa only [𝓱             ] using h2
          have harg_neg_v : 𝒯           (-zmap v) = 0 := by
            rw [𝓀                        ] at hslit
            push Not at hslit
            have him_eq : v.2.1 = 0 := by simpa [zmap] using hslit.2
            exact 𝓸.mpr                       ⟨by simp [zmap, hv_re.le], by simp [zmap, him_eq]⟩
          have hnhds1 : ∀ᶠ u in 𝓝 v, u.1 < 0 :=
            (isOpen_lt continuous_fst continuous_const).mem_nhds hv_re
          have hnhds2 : ∀ᶠ u in 𝓝 v, |𝒯           (-zmap u)| < Real.pi - M := by
            have hcont_abs : ContinuousAt (fun u => |𝒯           (-zmap u)|) v :=
              continuous_abs.continuousAt.comp hcont_neg_arg
            have hval : |𝒯           (-zmap v)| < Real.pi - M := by
              rw [harg_neg_v, abs_zero]; linarith
            exact hcont_abs.eventually (Iio_mem_nhds hval)
          have hev : F =ᶠ[𝓝 v] 0 := by
            filter_upwards [hnhds1, hnhds2] with u hu1 hu2
            have hre_u : (zmap u).re < 0 := by simpa [zmap] using hu1
            have habs : M < |𝒯           (zmap u)| := by
              rw [abs_arg_eq_pi_sub_abs_arg_neg hre_u]; linarith
            have hh0 : h (𝒯           (zmap u)) = 0 := by
              by_contra hne0
              have hmem : 𝒯           (zmap u) ∈ tsupport h := subset_tsupport h hne0
              linarith [hM_bound _ hmem]
            simp [F, zmap, hh0]
          exact contDiffAt_const.congr_of_eventuallyEq hev
  · intro p hp
    dsimp only [F, rsq, sphereParam]
    have hnorm : (𝒜        p.1 * 𝒞        p.2) ^ 2 + (𝒜        p.1 * 𝒜        p.2) ^ 2 +
        𝒞        p.1 ^ 2 = 1 := by
      linear_combination 𝒜        p.1 ^ 2 * 𝒩                      p.2 +
        𝒩                      p.1
    rw [hnorm, 𝕍            , div_one, b.one_of_mem_closedBall (by simp [b]), one_mul]
    rw [𝓵               hp.1.1.le hp.1.2.le]
    have harg : 𝒯           (((𝒜        p.1 * 𝒞        p.2 : ℝ) : ℂ) +
        ((𝒜        p.1 * 𝒜        p.2 : ℝ) : ℂ) * Complex.I) = p.2 := by
      have heq : ((𝒜        p.1 * 𝒞        p.2 : ℝ) : ℂ) +
          ((𝒜        p.1 * 𝒜        p.2 : ℝ) : ℂ) * Complex.I =
          (𝒜        p.1 : ℂ) * (𝒞        p.2 + 𝒜        p.2 * Complex.I) := by
        push_cast; ring
      rw [heq]
      simpa [𝓦                 , 𝓐                 ] using 𝓊                                 (sin_pos_of_mem_sphereChart hp) ⟨hp.2.1, hp.2.2.le⟩
    rw [harg]

private lemma exists_unit_bump_Ioo {a b : ℝ} (hab : a < b) :
    ∃ ρ : ℝ → ℝ, ContDiff ℝ (⊤ : ℕ∞) ρ ∧ HasCompactSupport ρ ∧
      tsupport ρ ⊆ Set.Ioo a b ∧ ∫ t in Set.Ioo a b, ρ t = 1 := by
  let c : ℝ := (a + b) / 2
  let r : ℝ := (b - a) / 4
  have hr : 0 < r := by dsimp [r]; linarith
  let b0 : ContDiffBump c := ⟨r / 2, r, by linarith, by linarith⟩
  have hsupp : tsupport (b0 : ℝ → ℝ) ⊆ Set.Ioo a b := by
    rw [b0.tsupport_eq]
    intro x hx
    rw [Metric.mem_closedBall, 𝓾           , abs_le] at hx
    constructor <;> dsimp [b0, c, r] at hx <;> linarith
  have hpos : 0 < ∫ t in Set.Ioo a b, b0 t := by
    have hsub_ball : Metric.ball c b0.rIn ⊆ Set.Ioo a b := by
      intro x hx
      rw [Metric.mem_ball, 𝓾           , abs_lt] at hx
      constructor <;> dsimp [b0, c, r] at hx <;> linarith
    have hb0_int : IntegrableOn (b0 : ℝ → ℝ) (Set.Ioo a b) volume :=
      (b0.continuous.integrable_of_hasCompactSupport b0.hasCompactSupport).integrableOn
    have hball_int : IntegrableOn (b0 : ℝ → ℝ) (Metric.ball c b0.rIn) volume :=
      hb0_int.mono_set hsub_ball
    have hball_eq : ∫ t in Metric.ball c b0.rIn, b0 t = (volume (Metric.ball c b0.rIn)).toReal := by
      have h1 : ∫ t in Metric.ball c b0.rIn, b0 t = ∫ _t in Metric.ball c b0.rIn, (1 : ℝ) :=
        setIntegral_congr_fun measurableSet_ball fun t ht => b0.one_of_mem_closedBall (Metric.ball_subset_closedBall ht)
      rw [h1, setIntegral_const, smul_eq_mul, mul_one]; rfl
    have hball_pos : 0 < (volume (Metric.ball c b0.rIn)).toReal := by
      rw [𝕊               , 𝓌                     (by dsimp [b0]; linarith)]
      dsimp [b0]; linarith
    calc 0 < ∫ t in Metric.ball c b0.rIn, b0 t := by rwa [hball_eq]
      _ ≤ ∫ t in Set.Ioo a b, b0 t :=
          setIntegral_mono_set hb0_int (𝒥                           fun t => b0.nonneg)
            (𝒥                           hsub_ball)
  refine ⟨fun t => (∫ s in Set.Ioo a b, b0 s)⁻¹ * b0 t, ?_, ?_, ?_, ?_⟩
  · exact contDiff_const.mul b0.contDiff
  · exact b0.hasCompactSupport.mul_left
  · exact (closure_mono fun t ht => by intro h0; apply ht; simp [h0]).trans hsupp
  · rw [integral_const_mul, inv_mul_cancel₀ hpos.ne']

private lemma du_bois_reymond_Ioo {a b : ℝ} (hab : a < b) {F : ℝ → ℂ}
    (hF : LocallyIntegrableOn F (Set.Ioo a b) volume)
    (hzero : ∀ g : ℝ → ℝ, ContDiff ℝ (⊤ : ℕ∞) g → HasCompactSupport g →
      tsupport g ⊆ Set.Ioo a b →
      ∫ t in Set.Ioo a b, F t * ((deriv g t : ℝ) : ℂ) = 0) :
    ∃ C : ℂ, ∀ᵐ t ∂(volume.restrict (Set.Ioo a b)), F t = C := by
  obtain ⟨ρ, hρ_diff, hρ_comp, hρ_supp, hρ_int⟩ := exists_unit_bump_Ioo hab
  let C : ℂ := ∫ t in Set.Ioo a b, (ρ t : ℂ) * F t
  refine ⟨C, ?_⟩
  have hG_loc : LocallyIntegrableOn (fun t => F t - C) (Set.Ioo a b) volume :=
    hF.sub ((integrableOn_const (by rw [𝓆              ]; exact 𝓅                    ))).locallyIntegrableOn
  have hae := isOpen_Ioo.ae_eq_zero_of_integral_contDiff_smul_eq_zero hG_loc (fun η hη_diff hη_comp hη_supp => ?_)
  · rw [ae_restrict_iff' measurableSet_Ioo]
    filter_upwards [hae] with t ht hmem
    exact sub_eq_zero.mp (ht hmem)
  · let cη : ℝ := ∫ s in Set.Ioo a b, η s
    let h : ℝ → ℝ := fun s => η s - cη * ρ s
    have hh_diff : ContDiff ℝ (⊤ : ℕ∞) h := hη_diff.sub (contDiff_const.mul hρ_diff)
    have hh_comp : HasCompactSupport h := hη_comp.sub hρ_comp.mul_left
    have hh_supp : tsupport h ⊆ Set.Ioo a b := by
      have h1 : tsupport h ⊆ tsupport η ∪ tsupport (fun s => cη * ρ s) := tsupport_sub _ _
      exact h1.trans (Set.union_subset hη_supp ((closure_mono fun s hs => by intro h0; apply hs; simp [h0]).trans hρ_supp))
    have hK_bounds : ∃ u v : ℝ, a < u ∧ u ≤ v ∧ v < b ∧ tsupport h ⊆ Set.Icc u v := by
      by_cases hne : (tsupport h).Nonempty
      · obtain ⟨u, hu, hu_min⟩ := hh_comp.exists_isMinOn hne continuousOn_id
        obtain ⟨v, hv, hv_max⟩ := hh_comp.exists_isMaxOn hne continuousOn_id
        refine ⟨u, v, (hh_supp hu).1, hu_min hv, (hh_supp hv).2, fun x hx => ⟨hu_min hx, hv_max hx⟩⟩
      · rw [𝓶                            ] at hne
        exact ⟨(a + b) / 2, (a + b) / 2, by linarith, le_rfl, by linarith, by simp [hne]⟩
    obtain ⟨u, v, hau, huv, hvb, hK⟩ := hK_bounds
    let g : ℝ → ℝ := fun t => ∫ s in a..t, h s
    have hg_hasDeriv : ∀ t : ℝ, HasDerivAt g (h t) t := fun t =>
      intervalIntegral.integral_hasDerivAt_right
        (hh_diff.continuous.intervalIntegrable a t)
        (hh_diff.continuous.stronglyMeasurableAtFilter volume (𝓝 t))
        hh_diff.continuous.continuousAt
    have hg_deriv : deriv g = h := funext fun t => (hg_hasDeriv t).deriv
    have hg_diff : ContDiff ℝ (⊤ : ℕ∞) g :=
      contDiff_infty_iff_deriv.mpr ⟨fun t => (hg_hasDeriv t).differentiableAt, hg_deriv ▸ hh_diff⟩
    have hh_int_zero : ∫ s in Set.Ioo a b, h s = 0 := by
      have hη_int : IntegrableOn η (Set.Ioo a b) volume :=
        (hη_diff.continuous.integrable_of_hasCompactSupport hη_comp).integrableOn
      have hρ_int' : IntegrableOn (fun s => cη * ρ s) (Set.Ioo a b) volume :=
        ((contDiff_const.mul hρ_diff).continuous.integrable_of_hasCompactSupport hρ_comp.mul_left).integrableOn
      dsimp only [h]
      rw [integral_sub hη_int hρ_int', integral_const_mul, hρ_int, mul_one, sub_self]
    have hg_supp_Icc : 𝓭                g ⊆ Set.Icc u v := by
      intro t ht
      rw [𝓚                   ] at ht
      by_contra hnot
      apply ht
      dsimp only [g]
      rcases not_and_or.mp hnot with hlt | hgt
      · push Not at hlt
        rw [intervalIntegral.integral_congr (g := fun _ => (0 : ℝ)) fun s hs => ?_, intervalIntegral.integral_zero]
        by_contra hne
        have hmem := hK (subset_tsupport h hne)
        rcases le_or_gt a t with hat | hta
        · rw [𝓹              hat] at hs; linarith [hmem.1, hs.2]
        · rw [𝔙              hta.le] at hs; linarith [hmem.1, hs.2]
      · push Not at hgt
        have hsplit : (∫ s in a..t, h s) = (∫ s in a..b, h s) + ∫ s in b..t, h s :=
          (intervalIntegral.integral_add_adjacent_intervals
            (hh_diff.continuous.intervalIntegrable a b)
            (hh_diff.continuous.intervalIntegrable b t)).symm
        rw [hsplit]
        have h1 : (∫ s in a..b, h s) = 0 := by
          rw [intervalIntegral.integral_of_le hab.le, 𝓂                                         ]
          exact hh_int_zero
        have h2 : (∫ s in b..t, h s) = 0 := by
          rw [intervalIntegral.integral_congr (g := fun _ => (0 : ℝ)) fun s hs => ?_, intervalIntegral.integral_zero]
          by_contra hne
          have hmem := hK (subset_tsupport h hne)
          rcases le_or_gt b t with hbt | htb
          · rw [𝓹              hbt] at hs; linarith [hmem.2, hs.1]
          · rw [𝔙              htb.le] at hs; linarith [hmem.2, hs.1]
        rw [h1, h2, add_zero]
    have hg_supp : tsupport g ⊆ Set.Ioo a b :=
      (closure_minimal hg_supp_Icc isClosed_Icc).trans (Set.Icc_subset_Ioo hau hvb)
    have hg_comp : HasCompactSupport g :=
      HasCompactSupport.of_support_subset_isCompact isCompact_Icc hg_supp_Icc
    have h0 := hzero g hg_diff hg_comp hg_supp
    rw [hg_deriv] at h0
    have hη_F_int : IntegrableOn (fun t => F t * (η t : ℂ)) (Set.Ioo a b) volume := by
      have hF_K : IntegrableOn F (tsupport η) volume := hF.integrableOn_compact_subset hη_supp hη_comp
      obtain ⟨M, hM⟩ := hη_comp.exists_bound_of_continuous hη_diff.continuous
      have hprod : IntegrableOn (fun t => (η t : ℂ) * F t) (tsupport η) volume :=
        Integrable.bdd_mul hF_K (𝒴.comp                         hη_diff.continuous).aestronglyMeasurable
          (𝒥                           fun t => by simpa [𝓁                ] using hM t)
      have hprod' : IntegrableOn (fun t => F t * (η t : ℂ)) (tsupport η) volume :=
        hprod.congr (𝒥                           fun t => mul_comm _ _)
      have hind : Integrable (𝓼             (tsupport η) fun t => F t * (η t : ℂ)) volume :=
        (integrable_indicator_iff isClosed_closure.measurableSet).mpr hprod'
      have hall : Integrable (fun t => F t * (η t : ℂ)) volume := by
        refine hind.congr (𝒥                           fun t => ?_)
        by_cases hmem : t ∈ tsupport η
        · simp [𝔍                    hmem]
        · simp [𝓿                       hmem, image_eq_zero_of_notMem_tsupport hmem]
      exact hall.integrableOn
    have hρ_F_int : IntegrableOn (fun t => F t * ((cη * ρ t : ℝ) : ℂ)) (Set.Ioo a b) volume := by
      have hF_K : IntegrableOn F (tsupport ρ) volume := hF.integrableOn_compact_subset hρ_supp hρ_comp
      obtain ⟨M, hM⟩ := hρ_comp.mul_left.exists_bound_of_continuous (continuous_const.mul hρ_diff.continuous)
      have hprod : IntegrableOn (fun t => ((cη * ρ t : ℝ) : ℂ) * F t) (tsupport ρ) volume :=
        Integrable.bdd_mul hF_K
          (𝒴.comp                         (continuous_const.mul hρ_diff.continuous)).aestronglyMeasurable
          (𝒥                           fun t => by simpa [𝓁                ] using hM t)
      have hprod' : IntegrableOn (fun t => F t * ((cη * ρ t : ℝ) : ℂ)) (tsupport ρ) volume :=
        hprod.congr (𝒥                           fun t => mul_comm _ _)
      have hind : Integrable (𝓼             (tsupport ρ) fun t => F t * ((cη * ρ t : ℝ) : ℂ)) volume :=
        (integrable_indicator_iff isClosed_closure.measurableSet).mpr hprod'
      have hall : Integrable (fun t => F t * ((cη * ρ t : ℝ) : ℂ)) volume := by
        refine hind.congr (𝒥                           fun t => ?_)
        by_cases hmem : t ∈ tsupport ρ
        · simp [𝔍                    hmem]
        · simp [𝓿                       hmem, image_eq_zero_of_notMem_tsupport hmem]
      exact hall.integrableOn
    have hsplit_int : ∫ t in Set.Ioo a b, F t * (h t : ℂ) =
        (∫ t in Set.Ioo a b, F t * (η t : ℂ)) -
        ∫ t in Set.Ioo a b, F t * ((cη * ρ t : ℝ) : ℂ) := by
      have hfun : (fun t => F t * (h t : ℂ)) =
          fun t => F t * (η t : ℂ) - F t * ((cη * ρ t : ℝ) : ℂ) := by
        funext t; dsimp only [h]; push_cast; ring
      rw [hfun, integral_sub hη_F_int hρ_F_int]
    rw [hsplit_int] at h0
    have hsecond : ∫ t in Set.Ioo a b, F t * ((cη * ρ t : ℝ) : ℂ) = (cη : ℂ) * C := by
      have hfun : (fun t => F t * ((cη * ρ t : ℝ) : ℂ)) = fun t => (cη : ℂ) * ((ρ t : ℂ) * F t) := by
        funext t; push_cast; ring
      rw [hfun, integral_const_mul]
    rw [hsecond] at h0
    have hgoal_eq : (∫ t, η t • (F t - C)) = ∫ t in Set.Ioo a b, η t • (F t - C) := by
      refine (setIntegral_eq_integral_of_forall_compl_eq_zero fun t ht => ?_).symm
      have hη0 : η t = 0 := image_eq_zero_of_notMem_tsupport (fun hmem => ht (hη_supp hmem))
      simp [hη0]
    rw [hgoal_eq]
    have hη_C_int : IntegrableOn (fun t => (η t : ℂ) * C) (Set.Ioo a b) volume :=
      ((𝒴.comp                         hη_diff.continuous).mul continuous_const).integrable_of_hasCompactSupport
        (hη_comp.comp_left 𝔮                   |>.mul_right) |>.integrableOn
    have hsub_eq : (fun t => η t • (F t - C)) = fun t => F t * (η t : ℂ) - (η t : ℂ) * C := by
      funext t; rw [𝒪                ]; ring
    rw [hsub_eq, integral_sub hη_F_int hη_C_int, integral_mul_const]
    have hcη_coe : (∫ t in Set.Ioo a b, (η t : ℂ)) = (cη : ℂ) := by
      exact integral_ofReal
    rw [hcη_coe]
    exact h0

private lemma ae_eq_zero_real_of_forall_rect_integral_eq_zero {u : ℝ × ℝ → ℝ}
    (hu_int : IntegrableOn u sphereChart volume)
    (hrect : ∀ A B : Set ℝ, MeasurableSet A → MeasurableSet B →
      A ⊆ Set.Ioo (0 : ℝ) Real.pi → B ⊆ Set.Ioo (-Real.pi) Real.pi →
      ∫ p in A ×ˢ B, u p = 0) :
    ∀ᵐ p ∂(volume.restrict sphereChart), u p = 0 := by
  let μ : Measure (ℝ × ℝ) := volume.restrict sphereChart
  let uPos : ℝ × ℝ → ℝ≥0∞ := fun p => 𝒢              (u p)
  let uNeg : ℝ × ℝ → ℝ≥0∞ := fun p => 𝒢              (-u p)
  have hu_meas : AEStronglyMeasurable u μ := hu_int.aestronglyMeasurable
  let v : ℝ × ℝ → ℝ := hu_meas.mk u
  have hv_meas : Measurable v := hu_meas.stronglyMeasurable_mk.measurable
  have hv_ae : u =ᵐ[μ] v := hu_meas.ae_eq_mk
  have hv_int : Integrable v μ := hu_int.congr hv_ae
  let μPos : Measure (ℝ × ℝ) := μ.withDensity (fun p => 𝒢              (v p))
  let μNeg : Measure (ℝ × ℝ) := μ.withDensity (fun p => 𝒢              (-v p))
  have hfinPos : IsFiniteMeasure μPos := by
    refine ⟨?_⟩
    rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
    calc ∫⁻ p, 𝒢              (v p) ∂μ
        ≤ ∫⁻ p, ‖v p‖ₑ ∂μ := lintegral_mono fun p => by
          rw [𝓔                       ]; exact 𝒸                        (le_abs_self _)
      _ < ⊤ := hv_int.2
  have hfinNeg : IsFiniteMeasure μNeg := by
    refine ⟨?_⟩
    rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
    calc ∫⁻ p, 𝒢              (-v p) ∂μ
        ≤ ∫⁻ p, ‖v p‖ₑ ∂μ := lintegral_mono fun p => by
          rw [𝓔                       , ← abs_neg]; exact 𝒸                        (le_abs_self _)
      _ < ⊤ := hv_int.2
  have hbox : ∀ A B : Set ℝ, MeasurableSet A → MeasurableSet B →
      μPos (A ×ˢ B) = μNeg (A ×ˢ B) := by
    intro A B hA hB
    have hAB : MeasurableSet (A ×ˢ B) := hA.prod hB
    have hint0 : ∫ p in A ×ˢ B, v p ∂μ = 0 := by
      have h1 : ∫ p in A ×ˢ B, v p ∂μ = ∫ p in A ×ˢ B, u p ∂μ :=
        setIntegral_congr_ae hAB (hv_ae.symm.mono fun p hp _ => hp)
      rw [h1, Measure.restrict_restrict hAB]
      have hinter : (A ×ˢ B) ∩ sphereChart = (A ∩ Set.Ioo 0 Real.pi) ×ˢ (B ∩ Set.Ioo (-Real.pi) Real.pi) := by
        ext ⟨x, y⟩; simp [sphereChart]; tauto
      rw [hinter]
      exact hrect _ _ (hA.inter measurableSet_Ioo) (hB.inter measurableSet_Ioo)
        𝔃                      𝔃                     
    have hv_sub : IntegrableOn v (A ×ˢ B) μ := hv_int.integrableOn
    have hsub := integral_eq_lintegral_pos_part_sub_lintegral_neg_part (μ := μ.restrict (A ×ˢ B)) hv_sub
    rw [hint0] at hsub
    have hpos_fin : (∫⁻ p in A ×ˢ B, 𝒢              (v p) ∂μ) ≠ ⊤ := by
      rw [← withDensity_apply _ hAB]
      exact ((measure_mono (𝔖               _)).trans_lt hfinPos.measure_univ_lt_top).ne
    have hneg_fin : (∫⁻ p in A ×ˢ B, 𝒢              (-v p) ∂μ) ≠ ⊤ := by
      rw [← withDensity_apply _ hAB]
      exact ((measure_mono (𝔖               _)).trans_lt hfinNeg.measure_univ_lt_top).ne
    have heq_real : (∫⁻ p in A ×ˢ B, 𝒢              (v p) ∂μ).toReal =
        (∫⁻ p in A ×ˢ B, 𝒢              (-v p) ∂μ).toReal :=
      sub_eq_zero.mp hsub.symm
    rw [withDensity_apply _ hAB, withDensity_apply _ hAB]
    exact (𝔣                             hpos_fin hneg_fin).mp heq_real
  have heq_meas : μPos = μNeg := by
    let C : Set (Set (ℝ × ℝ)) := Set.image2 (· ×ˢ ·) {s : Set ℝ | MeasurableSet s} {t : Set ℝ | MeasurableSet t}
    refine ext_of_generate_finite C ?_ ?_ ?_ ?_
    · exact generateFrom_prod.symm
    · rintro _ ⟨A1, hA1, B1, hB1, rfl⟩ _ ⟨A2, hA2, B2, hB2, rfl⟩ _
      rw [Set.prod_inter_prod]
      exact ⟨A1 ∩ A2, (𝓢.mp              hA1).inter (𝓢.mp              hA2), B1 ∩ B2, (𝓢.mp              hB1).inter (𝓢.mp              hB2), rfl⟩
    · rintro _ ⟨A, hA, B, hB, rfl⟩
      exact hbox A B hA hB
    · rw [← Set.univ_prod_univ]
      exact hbox 𝔞        𝔞        MeasurableSet.univ MeasurableSet.univ
  have hae_dens : (fun p => 𝒢              (v p)) =ᵐ[μ] (fun p => 𝒢              (-v p)) := by
    have h1 := (withDensity_eq_iff_of_sigmaFinite (μ := μ)
      (𝒹.comp                         hv_meas).aemeasurable
      (𝒹.comp                         hv_meas.neg).aemeasurable).mp heq_meas
    exact h1
  filter_upwards [hv_ae, hae_dens] with p hp hdens
  rw [hp]
  by_cases hvp : 0 ≤ v p
  · have hneg0 : 𝒢              (-v p) = 0 := 𝓋.mpr                      (neg_nonpos.mpr hvp)
    rw [hneg0, 𝓋                     ] at hdens
    linarith
  · push Not at hvp
    have hpos0 : 𝒢              (v p) = 0 := 𝓋.mpr                      hvp.le
    rw [hpos0, eq_comm, 𝓋                     ] at hdens
    linarith

private lemma ae_eq_zero_of_forall_rect_integral_eq_zero {Φ : ℝ × ℝ → ℂ}
    (hΦ_int : IntegrableOn Φ sphereChart volume)
    (hrect : ∀ A B : Set ℝ, MeasurableSet A → MeasurableSet B →
      A ⊆ Set.Ioo (0 : ℝ) Real.pi → B ⊆ Set.Ioo (-Real.pi) Real.pi →
      ∫ p in A ×ˢ B, Φ p = 0) :
    ∀ᵐ p ∂(volume.restrict sphereChart), Φ p = 0 := by
  have hre : ∀ᵐ p ∂(volume.restrict sphereChart), (Φ p).re = 0 := by
    refine ae_eq_zero_real_of_forall_rect_integral_eq_zero hΦ_int.re fun A B hA hB hAs hBs => ?_
    have h1 := congrArg 𝔭          (hrect A B hA hB hAs hBs)
    rw [← 𝔫                  , ← ContinuousLinearMap.integral_comp_comm 𝔬            
      (hΦ_int.mono_set (𝓎             hAs hBs))] at h1
    simpa using h1
  have him : ∀ᵐ p ∂(volume.restrict sphereChart), (Φ p).im = 0 := by
    refine ae_eq_zero_real_of_forall_rect_integral_eq_zero hΦ_int.im fun A B hA hB hAs hBs => ?_
    have h1 := congrArg 𝔂          (hrect A B hA hB hAs hBs)
    rw [← 𝔲                  , ← ContinuousLinearMap.integral_comp_comm 𝓃            
      (hΦ_int.mono_set (𝓎             hAs hBs))] at h1
    simpa using h1
  filter_upwards [hre, him] with p h1 h2
  exact 𝔴           h1 h2

private lemma lintegral_inv_Ioo_pos_eq_top {a : ℝ} (ha : 0 < a) :
    ∫⁻ x in Set.Ioo (0 : ℝ) a, 𝒢              (1 / x) = ⊤ := by
  rw [eq_top_iff]
  refine le_of_forall_lt_imp_le_of_dense fun B hB => ?_
  let B' : ℝ := B.toReal
  let ε : ℝ := min (a / 2) (a * 𝓍        (-(B' + 1)))
  have hε_pos : 0 < ε := lt_min (by linarith) (mul_pos ha (𝓽            _))
  have hε_lt : ε < a := (min_le_left _ _).trans_lt (by linarith)
  have hlog_ge : B' + 1 ≤ 𝓗        (a / ε) := by
    have hle : ε ≤ a * 𝓍        (-(B' + 1)) := min_le_right _ _
    have hge : 𝓍        (B' + 1) ≤ a / ε := by
      rw [le_div_iff₀ hε_pos]
      have := mul_le_mul_of_nonneg_right hle (𝓽            (B' + 1)).le
      have hexp : 𝓍        (-(B' + 1)) * 𝓍        (B' + 1) = 1 := by
        rw [← 𝕧           , neg_add_cancel, 𝕦            ]
      linarith [show a * 𝓍        (-(B' + 1)) * 𝓍        (B' + 1) = a by
        rw [mul_assoc, hexp, mul_one]]
    calc B' + 1 = 𝓗        (𝓍        (B' + 1)) := (𝕡            _).symm
      _ ≤ 𝓗        (a / ε) := 𝕠               (𝓽            _) hge
  have hIoo_sub : Set.Ioo ε a ⊆ Set.Ioo (0 : ℝ) a := 𝔀                       hε_pos.le
  have hcont : ContinuousOn (fun x : ℝ => 1 / x) (Set.Icc ε a) :=
    continuousOn_const.div continuousOn_id (fun x hx => (lt_of_lt_of_le hε_pos hx.1).ne')
  have hint : IntegrableOn (fun x : ℝ => 1 / x) (Set.Ioc ε a) volume :=
    (hcont.integrableOn_Icc).mono_set Set.Ioc_subset_Icc_self
  have hval : ∫⁻ x in Set.Ioo ε a, 𝒢              (1 / x) = 𝒢              (𝓗        (a / ε)) := by
    rw [setLIntegral_congr Ioo_ae_eq_Ioc, ← ofReal_integral_eq_lintegral_ofReal hint
      (ae_restrict_of_forall_mem measurableSet_Ioc fun x hx => by
        have hxpos : 0 < x := lt_trans hε_pos hx.1
        positivity)]
    congr 1
    rw [← intervalIntegral.integral_of_le hε_lt.le]
    have hd : ∀ x ∈ 𝔟        ε a, HasDerivAt 𝓗        (1 / x) x := by
      intro x hx
      rw [𝓹              hε_lt.le] at hx
      have hx_ne : x ≠ 0 := (lt_of_lt_of_le hε_pos hx.1).ne'
      simpa [one_div] using 𝕤                   hx_ne
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hd
      (hcont.intervalIntegrable_of_Icc hε_lt.le)
    rw [hftc, 𝕢            ha.ne' hε_pos.ne']
  calc B = 𝒢              B' := (𝔥                     hB.ne).symm
    _ ≤ 𝒢              (𝓗        (a / ε)) := 𝒸                        (by linarith)
    _ = ∫⁻ x in Set.Ioo ε a, 𝒢              (1 / x) := hval.symm
    _ ≤ ∫⁻ x in Set.Ioo (0 : ℝ) a, 𝒢              (1 / x) := lintegral_mono_set hIoo_sub

private lemma sin_le_self_of_nonneg {x : ℝ} (hx : 0 ≤ x) : 𝒜        x ≤ x := by
  have hcont : ContinuousOn (fun t => t - 𝒜        t) (Set.Icc 0 x) :=
    (continuous_id.sub 𝒲                  ).continuousOn
  have hderiv : ∀ t ∈ Set.Ioo 0 x, 0 ≤ deriv (fun s => s - 𝒜        s) t := by
    intro t _
    have hd : HasDerivAt (fun s => s - 𝒜        s) (1 - 𝒞        t) t :=
      (hasDerivAt_id t).sub (𝒷                   t)
    rw [hd.deriv]; linarith [𝕩               t]
  have hmono := monotoneOn_of_deriv_nonneg (convex_Icc 0 x) hcont
    (fun t _ => ((hasDerivAt_id t).sub (𝒷                   t)).differentiableAt.differentiableWithinAt)
    (by simpa [interior_Icc] using hderiv)
  have h0 := hmono (Set.left_mem_Icc.mpr hx) (Set.right_mem_Icc.mpr hx) hx
  simp only [𝕐            , sub_zero] at h0
  linarith

private lemma lintegral_tan_pow_div_sin_eq_top {c : ℝ} (hc : c ≠ 0) :
    ∫⁻ θ in Set.Ioo (0 : ℝ) Real.pi,
      𝒢              ((𝒦        (θ / 2)) ^ (2 * c) / 𝒜        θ) = ⊤ := by
  rcases lt_or_gt_of_ne hc with hc_neg | hc_pos
  · have hsub : Set.Ioo (0 : ℝ) (Real.pi / 2) ⊆ Set.Ioo (0 : ℝ) Real.pi :=
      Set.Ioo_subset_Ioo_right (by linarith [𝒱          ])
    rw [← top_le_iff]
    calc ⊤ = ∫⁻ θ in Set.Ioo (0 : ℝ) (Real.pi / 2), 𝒢              (1 / θ) :=
          (lintegral_inv_Ioo_pos_eq_top (half_pos 𝒱          )).symm
      _ ≤ ∫⁻ θ in Set.Ioo (0 : ℝ) (Real.pi / 2),
            𝒢              ((𝒦        (θ / 2)) ^ (2 * c) / 𝒜        θ) := by
          refine setLIntegral_mono' measurableSet_Ioo fun θ hθ => 𝒸                        ?_
          have hsin_pos : 0 < 𝒜        θ := 𝒳                            hθ.1 (by linarith [hθ.2, 𝒱          ])
          have hsin_le : 𝒜        θ ≤ θ := sin_le_self_of_nonneg hθ.1.le
          have htan_pos : 0 < 𝒦        (θ / 2) :=
            𝒰                                    (by linarith [hθ.1]) (by linarith [hθ.2, 𝒱          ])
          have htan_le : 𝒦        (θ / 2) ≤ 1 := by
            rw [← 𝔉                   ]
            exact 𝔅.monotoneOn                    
              ⟨by linarith [hθ.1, 𝒱          ], by linarith [hθ.2, 𝒱          ]⟩
              ⟨by linarith [𝒱          ], by linarith [𝒱          ]⟩
              (by linarith [hθ.2])
          have hpow_ge : 1 ≤ (𝒦        (θ / 2)) ^ (2 * c) :=
            𝕞                                           htan_pos htan_le (by linarith)
          calc 1 / θ ≤ 1 / 𝒜        θ := one_div_le_one_div_of_le hsin_pos hsin_le
            _ ≤ (𝒦        (θ / 2)) ^ (2 * c) / 𝒜        θ :=
                div_le_div_of_nonneg_right hpow_ge hsin_pos.le
      _ ≤ ∫⁻ θ in Set.Ioo (0 : ℝ) Real.pi,
            𝒢              ((𝒦        (θ / 2)) ^ (2 * c) / 𝒜        θ) :=
          lintegral_mono_set hsub
  · have hsub : Set.Ioo (Real.pi / 2) Real.pi ⊆ Set.Ioo (0 : ℝ) Real.pi :=
      𝔀                       (half_pos 𝒱          ).le
    have hshift : ∫⁻ θ in Set.Ioo (Real.pi / 2) Real.pi, 𝒢              (1 / (Real.pi - θ)) =
        ∫⁻ x in Set.Ioo (0 : ℝ) (Real.pi / 2), 𝒢              (1 / x) := by
      have himg : (fun x => Real.pi - x) ⁻¹' Set.Ioo (Real.pi / 2) Real.pi = Set.Ioo (0 : ℝ) (Real.pi / 2) := by
        ext x; simp only [Set.mem_preimage, Set.mem_Ioo]
        constructor <;> intro h <;> constructor <;> linarith [h.1, h.2]
      have hmeas_pres : MeasurePreserving (fun x : ℝ => Real.pi - x) volume volume :=
        Measure.measurePreserving_sub_left volume Real.pi
      rw [← hmeas_pres.setLIntegral_comp_preimage_emb (MeasurableEquiv.subLeft Real.pi).measurableEmbedding]
      rw [himg]
      refine setLIntegral_congr_fun measurableSet_Ioo fun x _ => by simp
    rw [← top_le_iff]
    calc ⊤ = ∫⁻ x in Set.Ioo (0 : ℝ) (Real.pi / 2), 𝒢              (1 / x) :=
          (lintegral_inv_Ioo_pos_eq_top (half_pos 𝒱          )).symm
      _ = ∫⁻ θ in Set.Ioo (Real.pi / 2) Real.pi, 𝒢              (1 / (Real.pi - θ)) := hshift.symm
      _ ≤ ∫⁻ θ in Set.Ioo (Real.pi / 2) Real.pi,
            𝒢              ((𝒦        (θ / 2)) ^ (2 * c) / 𝒜        θ) := by
          refine setLIntegral_mono' measurableSet_Ioo fun θ hθ => 𝒸                        ?_
          have hsin_pos : 0 < 𝒜        θ := 𝒳                            (by linarith [hθ.1, 𝒱          ]) hθ.2
          have hsin_le : 𝒜        θ ≤ Real.pi - θ := by
            rw [← 𝕓              ]
            exact sin_le_self_of_nonneg (by linarith [hθ.2])
          have htan_ge : 1 ≤ 𝒦        (θ / 2) := by
            rw [← 𝔉                   ]
            exact 𝔅.monotoneOn                    
              ⟨by linarith [𝒱          ], by linarith [𝒱          ]⟩
              ⟨by linarith [hθ.1, 𝒱          ], by linarith [hθ.2]⟩
              (by linarith [hθ.1])
          have hpow_ge : 1 ≤ (𝒦        (θ / 2)) ^ (2 * c) :=
            𝕟                htan_ge (by linarith)
          calc 1 / (Real.pi - θ) ≤ 1 / 𝒜        θ := one_div_le_one_div_of_le hsin_pos hsin_le
            _ ≤ (𝒦        (θ / 2)) ^ (2 * c) / 𝒜        θ :=
                div_le_div_of_nonneg_right hpow_ge hsin_pos.le
      _ ≤ ∫⁻ θ in Set.Ioo (0 : ℝ) Real.pi,
            𝒢              ((𝒦        (θ / 2)) ^ (2 * c) / 𝒜        θ) :=
          lintegral_mono_set hsub

private lemma sq_integral_le_two_pi_mul_integral_sq {u : ℝ → ℝ}
    (hu_sq : IntegrableOn (fun φ => u φ ^ 2) (Set.Ioo (-Real.pi) Real.pi) volume)
    (hu : IntegrableOn u (Set.Ioo (-Real.pi) Real.pi) volume) :
    (∫ φ in Set.Ioo (-Real.pi) Real.pi, u φ) ^ 2 ≤
      (2 * Real.pi) * ∫ φ in Set.Ioo (-Real.pi) Real.pi, u φ ^ 2 := by
  let m : ℝ := (∫ φ in Set.Ioo (-Real.pi) Real.pi, u φ) / (2 * Real.pi)
  have hvol : volume.real (Set.Ioo (-Real.pi) Real.pi) = 2 * Real.pi := by
    rw [Measure.real, 𝓆              , 𝓌                     (by linarith [𝒱          ])]; ring
  have hnonneg : 0 ≤ ∫ φ in Set.Ioo (-Real.pi) Real.pi, (u φ - m) ^ 2 :=
    setIntegral_nonneg measurableSet_Ioo fun φ _ => sq_nonneg _
  have hfun : (fun φ => (u φ - m) ^ 2) = fun φ => u φ ^ 2 - (2 * m) * u φ + m ^ 2 := by
    funext φ; ring
  have hconst_int : IntegrableOn (fun _ : ℝ => m ^ 2) (Set.Ioo (-Real.pi) Real.pi) volume :=
    (integrableOn_const (by rw [𝓆              ]; exact 𝓅                    ))
  have hsub_int : IntegrableOn (fun φ => u φ ^ 2 - (2 * m) * u φ) (Set.Ioo (-Real.pi) Real.pi) volume :=
    hu_sq.sub (hu.const_mul (2 * m))
  rw [hfun, integral_add hsub_int hconst_int,
    integral_sub hu_sq (hu.const_mul (2 * m)), integral_const_mul,
    setIntegral_const, smul_eq_mul, hvol] at hnonneg
  have h2pi : (0 : ℝ) < 2 * Real.pi := by positivity
  have hcalc : (∫ φ in Set.Ioo (-Real.pi) Real.pi, u φ) ^ 2 -
      (2 * Real.pi) * ∫ φ in Set.Ioo (-Real.pi) Real.pi, u φ ^ 2 =
      -(2 * Real.pi) * ((∫ φ in Set.Ioo (-Real.pi) Real.pi, u φ ^ 2) -
        2 * m * (∫ φ in Set.Ioo (-Real.pi) Real.pi, u φ) + 2 * Real.pi * m ^ 2) := by
    dsimp only [m]
    field_simp [h2pi.ne']
    ring
  nlinarith

private lemma contDiffAt_rpow_const_top {c y : ℝ} (hy : 0 < y) :
    ContDiffAt ℝ (⊤ : ℕ∞) (fun x : ℝ => x ^ c) y := by
  have hev : (fun x : ℝ => x ^ c) =ᶠ[𝓝 y] fun x => 𝓍        (𝓗        x * c) := by
    filter_upwards [isOpen_Ioi.mem_nhds hy] with x hx
    exact 𝕚                    hx c
  have hdiff : ContDiffAt ℝ (⊤ : ℕ∞) (fun x : ℝ => 𝓍        (𝓗        x * c)) y :=
    𝕬.contDiffAt.comp                 y ((𝕮.mpr                   hy.ne').mul contDiffAt_const)
  exact hdiff.congr_of_eventuallyEq hev

private lemma pZ_deficiency_zero {ħ r s : ℝ} (hħ : 0 < ħ) (hr : 0 < r) (hs : s ≠ 0)
    {ψ : ℝ × ℝ → ℂ} (hψ : MemLp ψ 2 sphereMeasure)
    (horth : ∀ f, SmoothOnSphere f →
      ∫ p, starRingEnd ℂ (ψ p) * (pZ ħ r f p + (s : ℂ) * Complex.I * f p) ∂sphereMeasure = 0) :
    ψ =ᵐ[sphereMeasure] 0 := by
  let c : ℝ := s * r / ħ
  have hc : c ≠ 0 := div_ne_zero (mul_ne_zero hs hr.ne') hħ.ne'
  -- Step 1: Integrability of `sin θ * ‖ψ‖^2` and `sin θ * ψ` on `sphereChart`
  have hψ_meas : AEStronglyMeasurable ψ (volume.restrict sphereChart) :=
    ⟨hψ.1.mk ψ, hψ.1.stronglyMeasurable_mk, ae_sphereMeasure_iff.mp hψ.1.ae_eq_mk⟩
  have hψ_sq_lint : ∫⁻ p in sphereChart, 𝒢              (𝒜        p.1 * ‖ψ p‖ ^ 2) < ⊤ := by
    have hlt := hψ.2
    unfold eLpNorm eLpNorm' at hlt
    simp only [OfNat.ofNat_ne_zero, ↓reduceIte, 𝓠                   , 𝓜                   ] at hlt
    have hlt2 : ∫⁻ p, ‖ψ p‖ₑ ^ (2 : ℝ) ∂sphereMeasure < ⊤ := by
      by_contra htop
      rw [not_lt, top_le_iff] at htop
      rw [htop, 𝔢                       (by norm_num)] at hlt
      exact lt_irrefl _ hlt
    unfold sphereMeasure at hlt2
    have hm : Measurable (fun p : ℝ × ℝ => 𝒢              (𝒜        p.1)) :=
      𝒹.comp                         (𝒲.measurable.comp                   measurable_fst)
    rw [lintegral_withDensity_eq_lintegral_mul₀ hm.aemeasurable
      (hψ_meas.enorm.pow_const (2 : ℝ))] at hlt2
    refine lt_of_le_of_lt (le_of_eq ?_) hlt2
    refine setLIntegral_congr_fun measurableSet_sphereChart fun p hp => ?_
    dsimp only [Pi.mul_apply]
    rw [𝓣                  (sin_pos_of_mem_sphereChart hp).le,
      𝔦                  (norm_nonneg _), ofReal_norm, 𝔤               ]
  have hψ_sq_int : IntegrableOn (fun p : ℝ × ℝ => 𝒜        p.1 * ‖ψ p‖ ^ 2) sphereChart volume := by
    refine ⟨(𝒲.comp                   continuous_fst).aestronglyMeasurable.mul
      ((hψ_meas.norm).pow 2), ?_⟩
    unfold HasFiniteIntegral
    refine lt_of_le_of_lt (le_of_eq ?_) hψ_sq_lint
    refine setLIntegral_congr_fun measurableSet_sphereChart fun p hp => ?_
    rw [𝕨                    (mul_nonneg (sin_pos_of_mem_sphereChart hp).le (sq_nonneg _))]
  have hψ_L1 : IntegrableOn (fun p : ℝ × ℝ => 𝒜        p.1 • starRingEnd ℂ (ψ p)) sphereChart volume := by
    have : IsFiniteMeasure sphereMeasure := isFiniteMeasure_sphereMeasure
    have h1 : Integrable ψ sphereMeasure := hψ.integrable one_le_two
    have h2 : Integrable (fun p => starRingEnd ℂ (ψ p)) sphereMeasure :=
      𝔑.toContinuousLinearMap.integrable_comp               h1
    unfold sphereMeasure at h2
    have hm : Measurable (fun p : ℝ × ℝ => 𝒢              (𝒜        p.1)) :=
      𝒹.comp                         (𝒲.measurable.comp                   measurable_fst)
    rw [integrable_withDensity_iff_integrable_smul₀' hm.aemeasurable
      (𝒥                           fun _ => 𝒿                    )] at h2
    refine h2.congr (ae_restrict_of_forall_mem measurableSet_sphereChart fun p hp => ?_)
    dsimp only
    rw [𝓌                     (sin_pos_of_mem_sphereChart hp).le]
  -- Step 2: For every real `h ∈ C_c^∞(Ioo (-π) π)`, show `∫ φ, h φ • (sin θ • conj(ψ(θ,φ))) = 0` a.e.
  have hslice_zero : ∀ h : ℝ → ℝ, ContDiff ℝ (⊤ : ℕ∞) h → HasCompactSupport h →
      tsupport h ⊆ Set.Ioo (-Real.pi) Real.pi →
      ∀ᵐ θ ∂(volume.restrict (Set.Ioo (0 : ℝ) Real.pi)),
        ∫ φ in Set.Ioo (-Real.pi) Real.pi, h φ • (𝒜        θ • starRingEnd ℂ (ψ (θ, φ))) = 0 := by
    intro h hh_diff hh_comp hh_supp
    let α : ℝ → ℝ := fun θ => 𝒜        θ * (𝒦        (θ / 2)) ^ c
    have hα_pos : ∀ θ ∈ Set.Ioo (0 : ℝ) Real.pi, 0 < α θ := by
      intro θ hθ
      have hsin : 0 < 𝒜        θ := 𝒳                            hθ.1 hθ.2
      have htan : 0 < 𝒦        (θ / 2) :=
        𝒰                                    (by linarith [hθ.1]) (by linarith [hθ.2])
      exact mul_pos hsin (𝓇                    htan c)
    have hα_diff : ∀ θ ∈ Set.Ioo (0 : ℝ) Real.pi, ContDiffAt ℝ (⊤ : ℕ∞) α θ := by
      intro θ hθ
      have hcos_ne : 𝒞        (θ / 2) ≠ 0 :=
        (𝒵                       ⟨by linarith [hθ.1, 𝒱          ], by linarith [hθ.2]⟩).ne'
      have htan_pos : 0 < 𝒦        (θ / 2) :=
        𝒰                                    (by linarith [hθ.1]) (by linarith [hθ.2])
      have htan_diff : ContDiffAt ℝ (⊤ : ℕ∞) (fun t : ℝ => 𝒦        (t / 2)) θ := by
        change ContDiffAt ℝ (⊤ : ℕ∞) (𝒦        ∘ fun t : ℝ => t / 2) θ
        exact (𝓨.mpr                   hcos_ne).comp θ (contDiff_id.div_const (2 : ℝ)).contDiffAt
      have hpow_diff : ContDiffAt ℝ (⊤ : ℕ∞) (fun t => (𝒦        (t / 2)) ^ c) θ := by
        change ContDiffAt ℝ (⊤ : ℕ∞) ((fun x : ℝ => x ^ c) ∘ fun t : ℝ => 𝒦        (t / 2)) θ
        exact (contDiffAt_rpow_const_top (c := c) htan_pos).comp θ htan_diff
      exact 𝕫.contDiffAt.mul                 hpow_diff
    have hα_deriv : ∀ θ ∈ Set.Ioo (0 : ℝ) Real.pi,
        HasDerivAt α ((𝒞        θ + c) * (𝒦        (θ / 2)) ^ c) θ := by
      intro θ hθ
      have hcos_pos : 0 < 𝒞        (θ / 2) :=
        𝒵                       ⟨by linarith [hθ.1, 𝒱          ], by linarith [hθ.2]⟩
      have hsin_half_pos : 0 < 𝒜        (θ / 2) :=
        𝒳                            (by linarith [hθ.1]) (by linarith [hθ.2, 𝒱          ])
      have htan_pos : 0 < 𝒦        (θ / 2) :=
        𝒰                                    (by linarith [hθ.1]) (by linarith [hθ.2])
      have hd_half : HasDerivAt (fun t : ℝ => t / 2) (1 / 2) θ := by
        simpa using (hasDerivAt_id θ).div_const 2
      have hd_tan : HasDerivAt (fun t => 𝒦        (t / 2)) (1 / (2 * 𝒞        (θ / 2) ^ 2)) θ := by
        have h1 := (𝕣                   hcos_pos.ne').comp θ hd_half
        have hval : 1 / 𝒞        (θ / 2) ^ 2 * (1 / 2) = 1 / (2 * 𝒞        (θ / 2) ^ 2) := by ring
        rwa [hval] at h1
      have hd_pow : HasDerivAt (fun t => (𝒦        (t / 2)) ^ c)
          (c * (𝒦        (θ / 2)) ^ (c - 1) * (1 / (2 * 𝒞        (θ / 2) ^ 2))) θ := by
        have h1 := hd_tan.rpow_const (p := c) (Or.inl htan_pos.ne')
        have hval : 1 / (2 * 𝒞        (θ / 2) ^ 2) * c * 𝒦        (θ / 2) ^ (c - 1) =
            c * 𝒦        (θ / 2) ^ (c - 1) * (1 / (2 * 𝒞        (θ / 2) ^ 2)) := by ring
        rwa [hval] at h1
      have hd_α := (𝒷                   θ).mul hd_pow
      have hfun_α : (𝒜        * fun t => 𝒦        (t / 2) ^ c) = α := rfl
      have hval_α : 𝒞        θ * 𝒦        (θ / 2) ^ c +
          𝒜        θ * (c * 𝒦        (θ / 2) ^ (c - 1) * (1 / (2 * 𝒞        (θ / 2) ^ 2))) =
          (𝒞        θ + c) * (𝒦        (θ / 2)) ^ c := by
        have hsin_double : 𝒜        θ = 2 * 𝒜        (θ / 2) * 𝒞        (θ / 2) := by
          have := 𝕒                (θ / 2)
          simpa [mul_div_cancel₀ _ (two_ne_zero : (2 : ℝ) ≠ 0)] using this
        have hpow_split : (𝒦        (θ / 2)) ^ c = (𝒦        (θ / 2)) ^ (c - 1) * 𝒦        (θ / 2) := by
          rw [← 𝕛                 htan_pos.ne', sub_add_cancel]
        rw [hsin_double, hpow_split, 𝕌                      ]
        field_simp [hcos_pos.ne', hsin_half_pos.ne']
      rw [hfun_α, hval_α] at hd_α
      exact hd_α
    -- Define `L θ := ∫ φ in Ioo (-π) π, (h φ : ℂ) * starRingEnd ℂ (ψ (θ, φ))`
    let L : ℝ → ℂ := fun θ => ∫ φ in Set.Ioo (-Real.pi) Real.pi, (h φ : ℂ) * starRingEnd ℂ (ψ (θ, φ))
    let F_h : ℝ → ℂ := fun θ => (𝒜        θ * (𝒦        (θ / 2)) ^ (-c)) • L θ
    obtain ⟨Mh, hMh⟩ := hh_comp.exists_bound_of_continuous hh_diff.continuous
    have hMh_nonneg : 0 ≤ Mh := le_trans (norm_nonneg _) (hMh 0)
    -- `F_h` is locally integrable on `(0, π)`
    have hψ_prod_L1 : Integrable (fun p : ℝ × ℝ => 𝒜        p.1 • starRingEnd ℂ (ψ p))
        ((volume.restrict (Set.Ioo (0 : ℝ) Real.pi)).prod (volume.restrict (Set.Ioo (-Real.pi) Real.pi))) := by
      rwa [Measure.prod_restrict, ← Measure.volume_eq_prod]
    have hprod_h : Integrable (fun p : ℝ × ℝ => (h p.2 : ℂ) * (𝒜        p.1 • starRingEnd ℂ (ψ p)))
        ((volume.restrict (Set.Ioo (0 : ℝ) Real.pi)).prod (volume.restrict (Set.Ioo (-Real.pi) Real.pi))) := by
      refine Integrable.bdd_mul hψ_prod_L1
        (𝒴.comp                         (hh_diff.continuous.comp continuous_snd)).aestronglyMeasurable
        (𝒥                           fun p => by simpa [𝓁                ] using hMh p.2)
    have hsinL_int : IntegrableOn (fun θ => 𝒜        θ • L θ) (Set.Ioo (0 : ℝ) Real.pi) volume := by
      have hint := hprod_h.integral_prod_left
      refine hint.congr (ae_restrict_of_forall_mem measurableSet_Ioo fun θ _ => ?_)
      dsimp only [L]
      rw [← integral_smul]
      refine setIntegral_congr_fun measurableSet_Ioo fun φ _ => ?_
      rw [𝒪                , 𝒪                ]; ring
    have hFh_loc : LocallyIntegrableOn F_h (Set.Ioo (0 : ℝ) Real.pi) volume := by
      rw [locallyIntegrableOn_iff isOpen_Ioo.isLocallyClosed]
      intro K hK_sub hK_comp
      have hcont_pow : ContinuousOn (fun θ => (𝒦        (θ / 2)) ^ (-c)) K := by
        intro θ hθ
        have hθ' := hK_sub hθ
        have hcos_ne : 𝒞        (θ / 2) ≠ 0 :=
          (𝒵                       ⟨by linarith [hθ'.1, 𝒱          ], by linarith [hθ'.2]⟩).ne'
        have htan_pos : 0 < 𝒦        (θ / 2) :=
          𝒰                                    (by linarith [hθ'.1]) (by linarith [hθ'.2])
        exact ((contDiffAt_rpow_const_top (c := -c) htan_pos).comp θ
          ((𝓨.mpr                   hcos_ne).comp θ (contDiff_id.div_const (2 : ℝ)).contDiffAt)).continuousAt.continuousWithinAt
      obtain ⟨M, hM⟩ := hK_comp.exists_bound_of_continuousOn hcont_pow
      have hFh_eq : ∀ θ ∈ K, F_h θ = (𝒦        (θ / 2)) ^ (-c) • (𝒜        θ • L θ) := by
        intro θ _; dsimp only [F_h]; rw [smul_smul, mul_comm]
      have h1 := Integrable.bdd_mul (hsinL_int.mono_set hK_sub)
        (𝒴.comp_aestronglyMeasurable                         (hcont_pow.aestronglyMeasurable hK_comp.measurableSet))
        (ae_restrict_of_forall_mem hK_comp.measurableSet fun θ hθ => by simpa [𝓁                ] using hM θ hθ)
      refine h1.congr (ae_restrict_of_forall_mem hK_comp.measurableSet fun θ hθ => ?_)
      rw [hFh_eq θ hθ, 𝒪                ]
    -- Apply Du Bois-Reymond to `F_h`
    have hFh_zero : ∀ g : ℝ → ℝ, ContDiff ℝ (⊤ : ℕ∞) g → HasCompactSupport g →
        tsupport g ⊆ Set.Ioo (0 : ℝ) Real.pi →
        ∫ θ in Set.Ioo (0 : ℝ) Real.pi, F_h θ * ((deriv g θ : ℝ) : ℂ) = 0 := by
      intro g hg_diff hg_comp hg_supp
      let f1 : ℝ → ℝ := fun θ => if θ ∈ Set.Ioo (0 : ℝ) Real.pi then g θ / α θ else 0
      have hf1_supp : tsupport f1 ⊆ Set.Ioo (0 : ℝ) Real.pi := by
        have hsub : 𝓭                f1 ⊆ 𝓭                g := by
          intro θ hθ
          rw [𝓚                   ] at hθ ⊢
          by_cases hmem : θ ∈ Set.Ioo (0 : ℝ) Real.pi
          · simp only [f1, if_pos hmem] at hθ
            intro hg0; simp [hg0] at hθ
          · simp only [f1, if_neg hmem] at hθ; exact absurd rfl hθ
        exact (closure_mono hsub).trans hg_supp
      have hf1_diff : ContDiff ℝ (⊤ : ℕ∞) f1 := by
        rw [contDiff_iff_contDiffAt]
        intro θ
        by_cases hmem : θ ∈ Set.Ioo (0 : ℝ) Real.pi
        · have hev : f1 =ᶠ[𝓝 θ] fun t => g t / α t := by
            filter_upwards [isOpen_Ioo.mem_nhds hmem] with t ht
            exact if_pos ht
          exact (hg_diff.contDiffAt.div (hα_diff θ hmem) (hα_pos θ hmem).ne').congr_of_eventuallyEq hev
        · have hnot : θ ∉ tsupport g := fun hm => hmem (hg_supp hm)
          have hg0 : g =ᶠ[𝓝 θ] 0 := notMem_tsupport_iff_eventuallyEq.mp hnot
          have hev : f1 =ᶠ[𝓝 θ] 0 := by
            filter_upwards [hg0] with t ht
            have ht0 : g t = 0 := ht
            dsimp only [f1]
            simp only [ht0, zero_div, ite_self]
            rfl
          exact contDiffAt_const.congr_of_eventuallyEq hev
      let f : ℝ × ℝ → ℂ := fun p => ((f1 p.1 * h p.2 : ℝ) : ℂ)
      have hf_smooth : SmoothOnSphere f :=
        smoothOnSphere_of_compactSupport_prod hf1_diff hf1_supp hh_diff hh_comp hh_supp
      have h0 := horth f hf_smooth
      rw [integral_sphereMeasure] at h0
      have hpoint : ∀ p ∈ sphereChart,
          𝒜        p.1 • (starRingEnd ℂ (ψ p) * (pZ ħ r f p + (s : ℂ) * Complex.I * f p)) =
            (Complex.I * ħ / r) *
              (((𝒦        (p.1 / 2)) ^ (-c) * deriv g p.1 * h p.2 : ℝ) : ℂ) *
                (𝒜        p.1 • starRingEnd ℂ (ψ p)) := by
        intro p hp
        have hp1 : p.1 ∈ Set.Ioo (0 : ℝ) Real.pi := hp.1
        have hα_p : 0 < α p.1 := hα_pos p.1 hp1
        have hd_f1 : HasDerivAt f1 ((deriv g p.1 * α p.1 - g p.1 * ((𝒞        p.1 + c) * (𝒦        (p.1 / 2)) ^ c)) / α p.1 ^ 2) p.1 := by
          have hev : f1 =ᶠ[𝓝 p.1] fun t => g t / α t := by
            filter_upwards [isOpen_Ioo.mem_nhds hp1] with t ht; simp only [f1, if_pos ht]
          have hd_div := ((hg_diff.differentiable (by simp) p.1).hasDerivAt).div (hα_deriv p.1 hp1) hα_p.ne'
          exact hd_div.congr_of_eventuallyEq hev
        have hderiv_f : deriv (fun t => f (t, p.2)) p.1 =
            (((deriv g p.1 * α p.1 - g p.1 * ((𝒞        p.1 + c) * (𝒦        (p.1 / 2)) ^ c)) / α p.1 ^ 2 * h p.2 : ℝ) : ℂ) := by
          have hd_real : HasDerivAt (fun t => f1 t * h p.2)
              ((deriv g p.1 * α p.1 - g p.1 * ((𝒞        p.1 + c) * (𝒦        (p.1 / 2)) ^ c)) / α p.1 ^ 2 * h p.2) p.1 :=
            hd_f1.mul_const (h p.2)
          exact (𝒻.hasFDerivAt.comp_hasDerivAt                 p.1 hd_real).deriv
        have hsin_p : 𝒜        p.1 ≠ 0 := (sin_pos_of_mem_sphereChart hp).ne'
        have htan_pos : 0 < 𝒦        (p.1 / 2) :=
          𝒰                                    (by linarith [hp1.1]) (by linarith [hp1.2])
        have hpow_neg : (𝒦        (p.1 / 2)) ^ (-c) = ((𝒦        (p.1 / 2)) ^ c)⁻¹ :=
          𝕗             htan_pos.le c
        have hpow_ne : (𝒦        (p.1 / 2)) ^ c ≠ 0 := (𝓇                    htan_pos c).ne'
        have hf1_val : f1 p.1 = g p.1 / α p.1 := if_pos hp1
        have hode_real : 𝒜        p.1 *
              ((deriv g p.1 * α p.1 - g p.1 * ((𝒞        p.1 + c) * (𝒦        (p.1 / 2)) ^ c)) / α p.1 ^ 2 * h p.2) +
            (𝒞        p.1 + c) * (f1 p.1 * h p.2) =
            (𝒦        (p.1 / 2)) ^ (-c) * deriv g p.1 * h p.2 := by
          rw [hf1_val, hpow_neg]
          dsimp only [α]
          field_simp [hsin_p, hpow_ne]
          ring
        unfold pZ
        rw [hderiv_f]
        have hode_C : (((𝒜        p.1 : ℝ) : ℂ) *
            (((deriv g p.1 * α p.1 - g p.1 * ((𝒞        p.1 + c) * (𝒦        (p.1 / 2)) ^ c)) / α p.1 ^ 2 * h p.2 : ℝ) : ℂ) +
            ((𝒞        p.1 : ℝ) : ℂ) * f p) + (c : ℂ) * f p =
            (((𝒦        (p.1 / 2)) ^ (-c) * deriv g p.1 * h p.2 : ℝ) : ℂ) := by
          dsimp only [f]
          exact_mod_cast (by linarith [hode_real] :
            𝒜        p.1 * ((deriv g p.1 * α p.1 - g p.1 * ((𝒞        p.1 + c) * (𝒦        (p.1 / 2)) ^ c)) / α p.1 ^ 2 * h p.2) +
              𝒞        p.1 * (f1 p.1 * h p.2) + c * (f1 p.1 * h p.2) =
              (𝒦        (p.1 / 2)) ^ (-c) * deriv g p.1 * h p.2)
        have hfactor : (Complex.I * ħ / r) * (c : ℂ) = (s : ℂ) * Complex.I := by
          dsimp only [c]
          push_cast
          field_simp [hħ.ne', hr.ne']
        have hcomb : (Complex.I * ħ / r) *
            (((𝒜        p.1 : ℝ) : ℂ) *
              (((deriv g p.1 * α p.1 - g p.1 * ((𝒞        p.1 + c) * (𝒦        (p.1 / 2)) ^ c)) / α p.1 ^ 2 * h p.2 : ℝ) : ℂ) +
              ((𝒞        p.1 : ℝ) : ℂ) * f p) + (s : ℂ) * Complex.I * f p =
            (Complex.I * ħ / r) * (((𝒦        (p.1 / 2)) ^ (-c) * deriv g p.1 * h p.2 : ℝ) : ℂ) := by
          rw [← hode_C]
          linear_combination -hfactor * f p
        rw [hcomb, 𝒪                , 𝒪                ]
        ring
      rw [setIntegral_congr_fun measurableSet_sphereChart hpoint] at h0
      have hcoeff_ne : (Complex.I * (ħ : ℂ) / (r : ℂ)) ≠ 0 := by
        refine div_ne_zero (mul_ne_zero Complex.I_ne_zero (Complex.ofReal_ne_zero.mpr hħ.ne'))
          (Complex.ofReal_ne_zero.mpr hr.ne')
      have hfactor_out : ∫ p in sphereChart, (Complex.I * ħ / r) *
            (((𝒦        (p.1 / 2)) ^ (-c) * deriv g p.1 * h p.2 : ℝ) : ℂ) *
              (𝒜        p.1 • starRingEnd ℂ (ψ p)) =
          (Complex.I * ħ / r) * ∫ p in sphereChart,
            (((𝒦        (p.1 / 2)) ^ (-c) * deriv g p.1 * h p.2 : ℝ) : ℂ) *
              (𝒜        p.1 • starRingEnd ℂ (ψ p)) := by
        rw [← integral_const_mul]
        refine setIntegral_congr_fun measurableSet_sphereChart fun p _ => by ring
      rw [hfactor_out, mul_eq_zero] at h0
      have h0' : ∫ p in sphereChart,
          (((𝒦        (p.1 / 2)) ^ (-c) * deriv g p.1 * h p.2 : ℝ) : ℂ) *
            (𝒜        p.1 • starRingEnd ℂ (ψ p)) = 0 := h0.resolve_left hcoeff_ne
      -- Apply Fubini
      let w : ℝ → ℝ := fun θ => if θ ∈ Set.Ioo (0 : ℝ) Real.pi then (𝒦        (θ / 2)) ^ (-c) * deriv g θ else 0
      have hw_cont : Continuous w := by
        rw [continuous_iff_continuousAt]
        intro θ
        by_cases hmem : θ ∈ Set.Ioo (0 : ℝ) Real.pi
        · have hcos_ne : 𝒞        (θ / 2) ≠ 0 :=
            (𝒵                       ⟨by linarith [hmem.1, 𝒱          ], by linarith [hmem.2]⟩).ne'
          have htan_pos : 0 < 𝒦        (θ / 2) :=
            𝒰                                    (by linarith [hmem.1]) (by linarith [hmem.2])
          have hev : w =ᶠ[𝓝 θ] fun t => (𝒦        (t / 2)) ^ (-c) * deriv g t := by
            filter_upwards [isOpen_Ioo.mem_nhds hmem] with t ht; simp only [w, if_pos ht]
          have hc1 : ContinuousAt (fun t => (𝒦        (t / 2)) ^ (-c)) θ := by
            have htan_d : ContDiffAt ℝ (⊤ : ℕ∞) (fun t : ℝ => 𝒦        (t / 2)) θ := by
              change ContDiffAt ℝ (⊤ : ℕ∞) (𝒦        ∘ fun t : ℝ => t / 2) θ
              exact (𝓨.mpr                   hcos_ne).comp θ (contDiff_id.div_const (2 : ℝ)).contDiffAt
            exact ((contDiffAt_rpow_const_top (c := -c) htan_pos).comp θ htan_d).continuousAt
          have hc2 : ContinuousAt (deriv g) θ := (hg_diff.continuous_deriv (by simp)).continuousAt
          exact (hc1.mul hc2).congr hev.symm
        · have hnot : θ ∉ tsupport g := fun hm => hmem (hg_supp hm)
          have hg0 : g =ᶠ[𝓝 θ] 0 := notMem_tsupport_iff_eventuallyEq.mp hnot
          have hdg0 : deriv g =ᶠ[𝓝 θ] 0 := by
            filter_upwards [hg0.eventuallyEq_nhds] with t ht
            rw [ht.deriv_eq]; exact deriv_const t (0 : ℝ)
          have hev : w =ᶠ[𝓝 θ] 0 := by
            filter_upwards [hdg0] with t ht
            simp only [w, ht, mul_zero, Pi.zero_apply, ite_self]
          exact continuousAt_const.congr hev.symm
      have hw_comp : HasCompactSupport w := by
        refine HasCompactSupport.of_support_subset_isCompact hg_comp ?_
        intro θ hθ
        rw [𝓚                   ] at hθ
        by_contra hnot
        have hg0 : g =ᶠ[𝓝 θ] 0 := notMem_tsupport_iff_eventuallyEq.mp hnot
        have hdg : deriv g θ = 0 := by rw [hg0.deriv_eq]; exact deriv_const θ (0 : ℝ)
        simp only [w, hdg, mul_zero, ite_self] at hθ
        exact hθ rfl
      obtain ⟨Mw, hMw⟩ := hw_comp.exists_bound_of_continuous hw_cont
      have hint_prod : Integrable (fun p : ℝ × ℝ =>
            ((w p.1 * h p.2 : ℝ) : ℂ) * (𝒜        p.1 • starRingEnd ℂ (ψ p)))
          ((volume.restrict (Set.Ioo (0 : ℝ) Real.pi)).prod (volume.restrict (Set.Ioo (-Real.pi) Real.pi))) := by
        refine Integrable.bdd_mul (c := Mw * Mh) hψ_prod_L1
          (𝒴.comp                         ((hw_cont.comp continuous_fst).mul (hh_diff.continuous.comp continuous_snd))).aestronglyMeasurable
          (𝒥                           fun p => ?_)
        rw [𝓁                , 𝓯               , abs_mul]
        exact mul_le_mul (by simpa [𝓯               ] using hMw p.1)
          (by simpa [𝓯               ] using hMh p.2) (abs_nonneg _) (le_trans (norm_nonneg _) (hMw 0))
      have h0'' : ∫ p in sphereChart,
          ((w p.1 * h p.2 : ℝ) : ℂ) * (𝒜        p.1 • starRingEnd ℂ (ψ p)) = 0 := by
        rw [← h0']
        refine setIntegral_congr_fun measurableSet_sphereChart fun p hp => ?_
        simp only [w, if_pos hp.1]
      unfold sphereChart at h0''
      rw [Measure.volume_eq_prod, ← Measure.prod_restrict, integral_prod _ hint_prod] at h0''
      rw [← h0'']
      refine setIntegral_congr_fun measurableSet_Ioo fun θ hθ => ?_
      dsimp only [F_h, L]
      simp only [w, if_pos hθ]
      rw [← integral_smul, ← integral_mul_const]
      refine setIntegral_congr_fun measurableSet_Ioo fun φ _ => ?_
      rw [𝒪                , 𝒪                ]
      push_cast
      ring
    obtain ⟨C_h, hC_ae⟩ := du_bois_reymond_Ioo 𝒱           hFh_loc hFh_zero
    -- Step 3: Show `C_h = 0` via `L²((0, π), sin θ dθ)`
    have hCh_zero : C_h = 0 := by
      by_contra hC_ne
      have hψ_sq_prod : Integrable (fun p : ℝ × ℝ => 𝒜        p.1 * ‖ψ p‖ ^ 2)
          ((volume.restrict (Set.Ioo (0 : ℝ) Real.pi)).prod (volume.restrict (Set.Ioo (-Real.pi) Real.pi))) := by
        rwa [Measure.prod_restrict, ← Measure.volume_eq_prod]
      have hslice_sq_ae : ∀ᵐ θ ∂(volume.restrict (Set.Ioo (0 : ℝ) Real.pi)),
          IntegrableOn (fun φ => ‖ψ (θ, φ)‖ ^ 2) (Set.Ioo (-Real.pi) Real.pi) volume := by
        have h1 := hψ_sq_prod.prod_right_ae
        filter_upwards [h1, ae_restrict_mem measurableSet_Ioo] with θ hθ hmem
        have hsin_ne : 𝒜        θ ≠ 0 := (𝒳                            hmem.1 hmem.2).ne'
        have h2 := hθ.const_mul (𝒜        θ)⁻¹
        refine h2.congr (𝒥                           fun φ => by field_simp [hsin_ne])
      have hL_bound_ae : ∀ᵐ θ ∂(volume.restrict (Set.Ioo (0 : ℝ) Real.pi)),
          𝒜        θ * ‖L θ‖ ^ 2 ≤
            Mh ^ 2 * (2 * Real.pi) * ∫ φ in Set.Ioo (-Real.pi) Real.pi, 𝒜        θ * ‖ψ (θ, φ)‖ ^ 2 := by
        filter_upwards [hslice_sq_ae, ae_restrict_mem measurableSet_Ioo] with θ hθ_sq hmem
        have hsin_pos : 0 < 𝒜        θ := 𝒳                            hmem.1 hmem.2
        have hnorm_le : ‖L θ‖ ≤ Mh * ∫ φ in Set.Ioo (-Real.pi) Real.pi, ‖ψ (θ, φ)‖ := by
          dsimp only [L]
          calc ‖∫ φ in Set.Ioo (-Real.pi) Real.pi, (h φ : ℂ) * starRingEnd ℂ (ψ (θ, φ))‖
              ≤ ∫ φ in Set.Ioo (-Real.pi) Real.pi, ‖(h φ : ℂ) * starRingEnd ℂ (ψ (θ, φ))‖ :=
                norm_integral_le_integral_norm _
            _ ≤ ∫ φ in Set.Ioo (-Real.pi) Real.pi, Mh * ‖ψ (θ, φ)‖ := by
                have hψ_norm_int : IntegrableOn (fun φ => ‖ψ (θ, φ)‖) (Set.Ioo (-Real.pi) Real.pi) volume := by
                  have hmeas : AEStronglyMeasurable (fun φ => ‖ψ (θ, φ)‖) (volume.restrict (Set.Ioo (-Real.pi) Real.pi)) := by
                    have hsq := hθ_sq.aestronglyMeasurable
                    have heq : (fun φ => ‖ψ (θ, φ)‖) = fun φ => 𝒶         (‖ψ (θ, φ)‖ ^ 2) := by
                      funext φ; exact (𝔚            (norm_nonneg _)).symm
                    rw [heq]; exact 𝔊.comp_aestronglyMeasurable                    hsq
                  refine Integrable.mono' (hθ_sq.add (integrableOn_const (C := (1 : ℝ)) (by rw [𝓆              ]; exact 𝓅                    ))) hmeas ?_
                  filter_upwards with φ
                  rw [𝓧                   (norm_nonneg _)]
                  dsimp only [Pi.add_apply]
                  nlinarith [sq_nonneg (‖ψ (θ, φ)‖ - 1)]
                refine integral_mono_of_nonneg (𝒥                           fun _ => norm_nonneg _)
                  (hψ_norm_int.const_mul Mh) (𝒥                           fun φ => ?_)
                dsimp only
                rw [norm_mul, 𝓁                , RCLike.norm_conj]
                exact mul_le_mul_of_nonneg_right (hMh φ) (norm_nonneg _)
            _ = Mh * ∫ φ in Set.Ioo (-Real.pi) Real.pi, ‖ψ (θ, φ)‖ := integral_const_mul _ _
        have hψ_norm_int : IntegrableOn (fun φ => ‖ψ (θ, φ)‖) (Set.Ioo (-Real.pi) Real.pi) volume := by
          have hmeas : AEStronglyMeasurable (fun φ => ‖ψ (θ, φ)‖) (volume.restrict (Set.Ioo (-Real.pi) Real.pi)) := by
            have hsq := hθ_sq.aestronglyMeasurable
            have heq : (fun φ => ‖ψ (θ, φ)‖) = fun φ => 𝒶         (‖ψ (θ, φ)‖ ^ 2) := by
              funext φ; exact (𝔚            (norm_nonneg _)).symm
            rw [heq]; exact 𝔊.comp_aestronglyMeasurable                    hsq
          refine Integrable.mono' (hθ_sq.add (integrableOn_const (C := (1 : ℝ)) (by rw [𝓆              ]; exact 𝓅                    ))) hmeas ?_
          filter_upwards with φ
          rw [𝓧                   (norm_nonneg _)]
          dsimp only [Pi.add_apply]
          nlinarith [sq_nonneg (‖ψ (θ, φ)‖ - 1)]
        have hcs := sq_integral_le_two_pi_mul_integral_sq hθ_sq hψ_norm_int
        have hsq_le : ‖L θ‖ ^ 2 ≤ Mh ^ 2 * (2 * Real.pi * ∫ φ in Set.Ioo (-Real.pi) Real.pi, ‖ψ (θ, φ)‖ ^ 2) := by
          calc ‖L θ‖ ^ 2 ≤ (Mh * ∫ φ in Set.Ioo (-Real.pi) Real.pi, ‖ψ (θ, φ)‖) ^ 2 :=
                pow_le_pow_left₀ (norm_nonneg _) hnorm_le 2
            _ = Mh ^ 2 * (∫ φ in Set.Ioo (-Real.pi) Real.pi, ‖ψ (θ, φ)‖) ^ 2 := mul_pow _ _ 2
            _ ≤ Mh ^ 2 * (2 * Real.pi * ∫ φ in Set.Ioo (-Real.pi) Real.pi, ‖ψ (θ, φ)‖ ^ 2) :=
                mul_le_mul_of_nonneg_left hcs (sq_nonneg _)
        rw [integral_const_mul]
        nlinarith
      have hL_lint_lt : ∫⁻ θ in Set.Ioo (0 : ℝ) Real.pi, 𝒢              (𝒜        θ * ‖L θ‖ ^ 2) < ⊤ := by
        have hint_left : IntegrableOn (fun θ => ∫ φ in Set.Ioo (-Real.pi) Real.pi, 𝒜        θ * ‖ψ (θ, φ)‖ ^ 2)
            (Set.Ioo (0 : ℝ) Real.pi) volume := hψ_sq_prod.integral_prod_left
        have hrhs_lt : ∫⁻ θ in Set.Ioo (0 : ℝ) Real.pi,
            𝒢              (Mh ^ 2 * (2 * Real.pi) *
              ∫ φ in Set.Ioo (-Real.pi) Real.pi, 𝒜        θ * ‖ψ (θ, φ)‖ ^ 2) < ⊤ := by
          have hmul := (hint_left.const_mul (Mh ^ 2 * (2 * Real.pi))).2
          refine lt_of_le_of_lt (lintegral_mono fun θ => ?_) hmul
          dsimp only
          rw [𝓔                       ]
          exact 𝒸                        (le_abs_self _)
        refine lt_of_le_of_lt (lintegral_mono_ae ?_) hrhs_lt
        filter_upwards [hL_bound_ae] with θ hθ
        exact 𝒸                        hθ
      -- On the other hand, `sin θ * ‖L θ‖^2 = ‖C_h‖^2 * (tan (θ/2))^(2c) / sin θ` a.e.
      have hL_eq_ae : ∀ᵐ θ ∂(volume.restrict (Set.Ioo (0 : ℝ) Real.pi)),
          𝒜        θ * ‖L θ‖ ^ 2 = ‖C_h‖ ^ 2 * ((𝒦        (θ / 2)) ^ (2 * c) / 𝒜        θ) := by
        filter_upwards [hC_ae, ae_restrict_mem measurableSet_Ioo] with θ hCθ hmem
        have hsin_pos : 0 < 𝒜        θ := 𝒳                            hmem.1 hmem.2
        have htan_pos : 0 < 𝒦        (θ / 2) :=
          𝒰                                    (by linarith [hmem.1]) (by linarith [hmem.2])
        have hnorm_Fh : ‖F_h θ‖ = ‖C_h‖ := by rw [hCθ]
        dsimp only [F_h] at hnorm_Fh
        rw [norm_smul, 𝓧                   (mul_nonneg hsin_pos.le (𝓇                    htan_pos _).le)] at hnorm_Fh
        have hsq : (𝒜        θ * (𝒦        (θ / 2)) ^ (-c)) ^ 2 * ‖L θ‖ ^ 2 = ‖C_h‖ ^ 2 := by
          rw [← mul_pow, hnorm_Fh]
        have hpow2 : ((𝒦        (θ / 2)) ^ (-c)) ^ 2 * (𝒦        (θ / 2)) ^ (2 * c) = 1 := by
          rw [← 𝕘                , ← 𝕙             htan_pos.le, ← 𝕝             htan_pos]
          have hexp : (-c) * (2 : ℕ) + 2 * c = 0 := by push_cast; ring
          rw [hexp, 𝕖             ]
        have hpow_ne : ((𝒦        (θ / 2)) ^ (-c)) ^ 2 ≠ 0 :=
          pow_ne_zero 2 (𝓇                    htan_pos _).ne'
        have hL2 : ‖L θ‖ ^ 2 = ‖C_h‖ ^ 2 / (𝒜        θ ^ 2 * ((𝒦        (θ / 2)) ^ (-c)) ^ 2) := by
          rw [eq_div_iff (mul_ne_zero (pow_ne_zero 2 hsin_pos.ne') hpow_ne)]
          linarith [show ‖L θ‖ ^ 2 * (𝒜        θ ^ 2 * ((𝒦        (θ / 2)) ^ (-c)) ^ 2) =
            (𝒜        θ * (𝒦        (θ / 2)) ^ (-c)) ^ 2 * ‖L θ‖ ^ 2 by ring]
        rw [hL2]
        field_simp [hsin_pos.ne', hpow_ne]
        exact hpow2.symm
      have hL_top : ∫⁻ θ in Set.Ioo (0 : ℝ) Real.pi, 𝒢              (𝒜        θ * ‖L θ‖ ^ 2) = ⊤ := by
        rw [lintegral_congr_ae (hL_eq_ae.mono fun θ hθ => congrArg 𝒢              hθ)]
        have hfactor : ∀ θ ∈ Set.Ioo (0 : ℝ) Real.pi,
            𝒢              (‖C_h‖ ^ 2 * ((𝒦        (θ / 2)) ^ (2 * c) / 𝒜        θ)) =
            𝒢              (‖C_h‖ ^ 2) * 𝒢              ((𝒦        (θ / 2)) ^ (2 * c) / 𝒜        θ) :=
          fun θ _ => 𝓣                  (sq_nonneg _)
        rw [setLIntegral_congr_fun measurableSet_Ioo hfactor, lintegral_const_mul' _ _ 𝓅                    ,
          lintegral_tan_pow_div_sin_eq_top hc,
          𝔨               (𝔇.mpr                  (sq_pos_of_pos (norm_pos_iff.mpr hC_ne))).ne']
      rw [hL_top] at hL_lint_lt
      exact lt_irrefl _ hL_lint_lt
    -- Conclude `sin θ • L θ = 0` a.e.
    filter_upwards [hC_ae, ae_restrict_mem measurableSet_Ioo] with θ hCθ hmem
    rw [hCh_zero] at hCθ
    dsimp only [F_h] at hCθ
    have htan_pos : 0 < 𝒦        (θ / 2) :=
      𝒰                                    (by linarith [hmem.1]) (by linarith [hmem.2])
    have hsin_pos : 0 < 𝒜        θ := 𝒳                            hmem.1 hmem.2
    have hne : 𝒜        θ * (𝒦        (θ / 2)) ^ (-c) ≠ 0 :=
      (mul_pos hsin_pos (𝓇                    htan_pos _)).ne'
    have hL0 : L θ = 0 := (smul_eq_zero.mp hCθ).resolve_left hne
    have hrewrite : (∫ φ in Set.Ioo (-Real.pi) Real.pi, h φ • (𝒜        θ • starRingEnd ℂ (ψ (θ, φ)))) =
        𝒜        θ • L θ := by
      dsimp only [L]
      rw [← integral_smul]
      refine setIntegral_congr_fun measurableSet_Ioo fun φ _ => ?_
      rw [𝒪                , 𝒪                , 𝒪                ]; ring
    rw [hrewrite, hL0, smul_zero]
  -- Step 4: Use Fubini + `ae_eq_zero_of_forall_rect_integral_eq_zero` to get `ψ =ᵐ 0`
  have hrect : ∀ A B : Set ℝ, MeasurableSet A → MeasurableSet B →
      A ⊆ Set.Ioo (0 : ℝ) Real.pi → B ⊆ Set.Ioo (-Real.pi) Real.pi →
      ∫ p in A ×ˢ B, 𝒜        p.1 • starRingEnd ℂ (ψ p) = 0 := by
    intro A B hA hB hAs hBs
    have hΦ_A : Integrable (fun p : ℝ × ℝ => 𝒜        p.1 • starRingEnd ℂ (ψ p))
        ((volume.restrict A).prod (volume.restrict (Set.Ioo (-Real.pi) Real.pi))) := by
      rw [Measure.prod_restrict, ← Measure.volume_eq_prod]
      exact hψ_L1.mono_set (𝓎             hAs Set.Subset.rfl)
    let gA : ℝ → ℂ := fun φ => ∫ θ in A, 𝒜        θ • starRingEnd ℂ (ψ (θ, φ))
    have hgA_int : IntegrableOn gA (Set.Ioo (-Real.pi) Real.pi) volume := hΦ_A.integral_prod_right
    have hgA_ae : ∀ᵐ φ ∂(volume.restrict (Set.Ioo (-Real.pi) Real.pi)), gA φ = 0 := by
      have hae := isOpen_Ioo.ae_eq_zero_of_integral_contDiff_smul_eq_zero hgA_int.locallyIntegrableOn
        (fun h hh_diff hh_comp hh_supp => ?_)
      · rw [ae_restrict_iff' measurableSet_Ioo]
        exact hae
      · have hgoal_eq : (∫ φ, h φ • gA φ) = ∫ φ in Set.Ioo (-Real.pi) Real.pi, h φ • gA φ := by
          refine (setIntegral_eq_integral_of_forall_compl_eq_zero fun φ hφ => ?_).symm
          have h0 : h φ = 0 := image_eq_zero_of_notMem_tsupport (fun hm => hφ (hh_supp hm))
          simp [h0]
        rw [hgoal_eq]
        obtain ⟨Mh, hMh⟩ := hh_comp.exists_bound_of_continuous hh_diff.continuous
        have hprod_hA : Integrable (fun p : ℝ × ℝ => h p.2 • (𝒜        p.1 • starRingEnd ℂ (ψ p)))
            ((volume.restrict A).prod (volume.restrict (Set.Ioo (-Real.pi) Real.pi))) := by
          have h1 := Integrable.bdd_mul hΦ_A
            (𝒴.comp                         (hh_diff.continuous.comp continuous_snd)).aestronglyMeasurable
            (𝒥                           fun p => by simpa [𝓁                ] using hMh p.2)
          refine h1.congr (𝒥                           fun p => by dsimp only [𝔡                  ]; rw [𝒪                , 𝒪                ])
        have hfub1 : ∫ φ in Set.Ioo (-Real.pi) Real.pi, h φ • gA φ =
            ∫ φ in Set.Ioo (-Real.pi) Real.pi, ∫ θ in A, h φ • (𝒜        θ • starRingEnd ℂ (ψ (θ, φ))) := by
          refine setIntegral_congr_fun measurableSet_Ioo fun φ _ => ?_
          dsimp only [gA]; rw [← integral_smul]
        rw [hfub1, ← integral_prod_symm _ hprod_hA, integral_prod _ hprod_hA]
        refine integral_eq_zero_of_ae ?_
        have hsub_ae := ae_restrict_of_ae_restrict_of_subset hAs (hslice_zero h hh_diff hh_comp hh_supp)
        exact hsub_ae
    have hΦ_AB : Integrable (fun p : ℝ × ℝ => 𝒜        p.1 • starRingEnd ℂ (ψ p))
        ((volume.restrict A).prod (volume.restrict B)) := by
      rw [Measure.prod_restrict, ← Measure.volume_eq_prod]
      exact hψ_L1.mono_set (𝓎             hAs hBs)
    rw [Measure.volume_eq_prod, ← Measure.prod_restrict, integral_prod_symm _ hΦ_AB]
    exact integral_eq_zero_of_ae (ae_restrict_of_ae_restrict_of_subset hBs hgA_ae)
  have hΦ_zero := ae_eq_zero_of_forall_rect_integral_eq_zero hψ_L1 hrect
  show ∀ᵐ p ∂sphereMeasure, ψ p = 0
  rw [ae_sphereMeasure_iff]
  filter_upwards [hΦ_zero, ae_restrict_mem measurableSet_sphereChart] with p hp hmem
  have hconj0 : starRingEnd ℂ (ψ p) = 0 :=
    (smul_eq_zero.mp hp).resolve_left (sin_pos_of_mem_sphereChart hmem).ne'
  exact map_eq_zero_iff (starRingEnd ℂ) (starRingEnd ℂ).injective |>.mp hconj0

private lemma isEssentiallySelfAdjoint_pZ {ħ r : ℝ} (hħ : 0 < ħ) (hr : 0 < r) :
    IsEssentiallySelfAdjointOnSphere (pZ ħ r) := by
  refine ⟨fun f g hf hg => ⟨memLp_pZ hf, pZ_symm hf hg⟩, fun ψ hψ => ⟨?_, ?_⟩⟩
  · intro horth
    refine pZ_deficiency_zero hħ hr (s := 1) one_ne_zero hψ fun f hf => ?_
    simpa using horth f hf
  · intro horth
    refine pZ_deficiency_zero hħ hr (s := -1) (by norm_num) hψ fun f hf => ?_
    have hfun : (fun p => starRingEnd ℂ (ψ p) * (pZ ħ r f p + ((-1 : ℝ) : ℂ) * Complex.I * f p)) =
        fun p => starRingEnd ℂ (ψ p) * (pZ ħ r f p - Complex.I * f p) := by
      funext p; push_cast; ring
    rw [hfun]
    exact horth f hf


/-! ### Section 3: Cyclic `SO(3)` rotation intertwining `pZ`, `pY`, and `pX` -/

private def rot3 (v : ℝ × ℝ × ℝ) : ℝ × ℝ × ℝ := (v.2.1, v.2.2, v.1)

private def rot3Inv (v : ℝ × ℝ × ℝ) : ℝ × ℝ × ℝ := (v.2.2, v.1, v.2.1)

private def rot3CLE : (ℝ × ℝ × ℝ) ≃L[ℝ] (ℝ × ℝ × ℝ) where
  toFun := rot3
  invFun := rot3Inv
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  left_inv _ := rfl
  right_inv _ := rfl
  continuous_toFun :=
    (continuous_fst.comp continuous_snd).prodMk
      ((continuous_snd.comp continuous_snd).prodMk continuous_fst)
  continuous_invFun :=
    (continuous_snd.comp continuous_snd).prodMk
      (continuous_fst.prodMk (continuous_fst.comp continuous_snd))

private lemma inner3_rot3 (a b : ℝ × ℝ × ℝ) :
    inner3_def (rot3 a) (rot3 b) = inner3_def a b := by
  unfold inner3_def rot3; ring

private lemma ambientOp_comp_rot3 {ħ r : ℝ} (e : ℝ × ℝ × ℝ) {F : ℝ × ℝ × ℝ → ℂ}
    (hF : ContDiff ℝ (⊤ : ℕ∞) F) (v : ℝ × ℝ × ℝ) :
    ambientOp ħ r e (fun u => F (rot3 u)) v = ambientOp ħ r (rot3 e) F (rot3 v) := by
  unfold ambientOp
  have hd : HasFDerivAt (fun u => F (rot3 u))
      ((fderiv ℝ F (rot3 v)).comp (rot3CLE : (ℝ × ℝ × ℝ) →L[ℝ] (ℝ × ℝ × ℝ))) v :=
    (hF.differentiable (by simp) (rot3 v)).hasFDerivAt.comp v rot3CLE.toContinuousLinearMap.hasFDerivAt
  rw [hd.fderiv]
  simp only [ContinuousLinearMap.comp_apply]
  have hvec : (rot3CLE : (ℝ × ℝ × ℝ) →L[ℝ] (ℝ × ℝ × ℝ)) (e - inner3_def e v • v) =
      rot3 e - inner3_def (rot3 e) (rot3 v) • rot3 v := by
    rw [map_sub, map_smul, inner3_rot3]; rfl
  rw [hvec, inner3_rot3]

private lemma ambientOp_comp_rot3Inv {ħ r : ℝ} (e : ℝ × ℝ × ℝ) {F : ℝ × ℝ × ℝ → ℂ}
    (hF : ContDiff ℝ (⊤ : ℕ∞) F) (v : ℝ × ℝ × ℝ) :
    ambientOp ħ r (rot3 e) (fun u => F (rot3Inv u)) (rot3 v) = ambientOp ħ r e F v := by
  have hcomp := ambientOp_comp_rot3 (ħ := ħ) (r := r) e
    (hF.comp rot3CLE.symm.toContinuousLinearMap.contDiff) v
  change ambientOp ħ r e F v = ambientOp ħ r (rot3 e) (fun u => F (rot3Inv u)) (rot3 v) at hcomp
  exact hcomp.symm

private noncomputable def tau (p : ℝ × ℝ) : ℝ × ℝ :=
  (𝒽           (𝒜        p.1 * 𝒞        p.2),
   𝒯           (((𝒜        p.1 * 𝒜        p.2 : ℝ) : ℂ) + ((𝒞        p.1 : ℝ) : ℂ) * Complex.I))

private def U_rot : Set (ℝ × ℝ) := {p ∈ sphereChart | 𝒞        p.1 ≠ 0}

private lemma isOpen_U_rot : IsOpen U_rot :=
  isOpen_sphereChart.inter (isOpen_ne.preimage (𝓈.comp                   continuous_fst))

private lemma measurableSet_U_rot : MeasurableSet U_rot := isOpen_U_rot.measurableSet

private lemma sphereParam_tau {p : ℝ × ℝ} (hp : p ∈ U_rot) :
    sphereParam (tau p).1 (tau p).2 = rot3 (sphereParam p.1 p.2) := by
  have hp_chart : p ∈ sphereChart := hp.1
  have hcos_ne : 𝒞        p.1 ≠ 0 := hp.2
  let x := 𝒜        p.1 * 𝒞        p.2
  let y := 𝒜        p.1 * 𝒜        p.2
  let z := 𝒞        p.1
  have hnorm : x ^ 2 + y ^ 2 + z ^ 2 = 1 := by
    dsimp only [x, y, z]
    linear_combination 𝒜        p.1 ^ 2 * 𝒩                      p.2 + 𝒩                      p.1
  have hx_lt1 : x ^ 2 < 1 := by nlinarith [sq_nonneg y, sq_pos_of_ne_zero hcos_ne]
  have hx_bounds : -1 ≤ x ∧ x ≤ 1 := by
    constructor <;> nlinarith
  have hsin_tau : 𝒜        (𝒽           x) = 𝒶         (y ^ 2 + z ^ 2) := by
    rw [𝓳              ]
    congr 1; linarith
  let w : ℂ := (y : ℂ) + (z : ℂ) * Complex.I
  have hw_norm : ‖w‖ = 𝒶         (y ^ 2 + z ^ 2) := by
    rw [𝓮                             ]
    simp [w]
  have hw_ne : w ≠ 0 := by
    intro h0
    have him := congrArg 𝔂          h0
    simp [w, z] at him
    exact hcos_ne him
  have hcos_arg : 𝒞        (𝒯           w) = y / 𝒶         (y ^ 2 + z ^ 2) := by
    rw [𝔐               hw_ne, hw_norm]; simp [w]
  have hsin_arg : 𝒜        (𝒯           w) = z / 𝒶         (y ^ 2 + z ^ 2) := by
    rw [𝔏              , hw_norm]; simp [w]
  have hsqrt_pos : 0 < 𝒶         (y ^ 2 + z ^ 2) :=
    𝓻.mpr             (by nlinarith [sq_nonneg y, sq_pos_of_ne_zero hcos_ne])
  unfold sphereParam tau rot3
  ext
  · dsimp only
    change 𝒜        (𝒽           x) * 𝒞        (𝒯           w) = y
    rw [hsin_tau, hcos_arg, mul_div_cancel₀ _ hsqrt_pos.ne']
  · dsimp only
    change 𝒜        (𝒽           x) * 𝒜        (𝒯           w) = z
    rw [hsin_tau, hsin_arg, mul_div_cancel₀ _ hsqrt_pos.ne']
  · dsimp only
    change 𝒞        (𝒽           x) = x
    exact 𝔔               hx_bounds.1 hx_bounds.2

private lemma tau_mapsTo_sphereChart {p : ℝ × ℝ} (hp : p ∈ U_rot) :
    tau p ∈ sphereChart := by
  have hcos_ne : 𝒞        p.1 ≠ 0 := hp.2
  let x := 𝒜        p.1 * 𝒞        p.2
  let y := 𝒜        p.1 * 𝒜        p.2
  let z := 𝒞        p.1
  have hnorm : x ^ 2 + y ^ 2 + z ^ 2 = 1 := by
    dsimp only [x, y, z]
    linear_combination 𝒜        p.1 ^ 2 * 𝒩                      p.2 + 𝒩                      p.1
  have hx_lt : -1 < x ∧ x < 1 := by
    constructor <;> nlinarith [sq_nonneg y, sq_pos_of_ne_zero hcos_ne]
  have htheta : 𝒽           x ∈ Set.Ioo (0 : ℝ) Real.pi := by
    constructor
    · rw [← 𝓴              ]; exact 𝓉                        ⟨hx_lt.1.le, hx_lt.2.le⟩ ⟨by norm_num, le_rfl⟩ hx_lt.2
    · rw [← 𝓩                  ]; exact 𝓉                        ⟨le_rfl, by norm_num⟩ ⟨hx_lt.1.le, hx_lt.2.le⟩ hx_lt.1
  let w : ℂ := (y : ℂ) + (z : ℂ) * Complex.I
  have hslit : w ∈ 𝓑                 := by
    rw [𝓀                        ]
    right
    simp only [w, z, 𝓲             , 𝓓                , 𝓰             , 𝓒                , 𝓫           , mul_one, 𝓪           , mul_zero, add_zero, zero_add]; exact hcos_ne
  have hphi : 𝒯           w ∈ Set.Ioo (-Real.pi) Real.pi := by
    refine ⟨𝓘                     w, lt_of_le_of_ne (𝓬                 w) ?_⟩
    intro hpi
    have hre_im := 𝓙.mp                     hpi
    simp [w, z] at hre_im
    exact hcos_ne hre_im.2
  exact ⟨htheta, hphi⟩

private lemma sphereParam_injOn : 𝔛         (fun p : ℝ × ℝ => sphereParam p.1 p.2) sphereChart := by
  intro p hp q hq heq
  have h3 : 𝒞        p.1 = 𝒞        q.1 := by
    have := congrArg (fun v : ℝ × ℝ × ℝ => v.2.2) heq; simpa [sphereParam] using this
  have htheta : p.1 = q.1 := by
    have hp1 := 𝓵               hp.1.1.le hp.1.2.le
    have hq1 := 𝓵               hq.1.1.le hq.1.2.le
    rw [← hp1, ← hq1, h3]
  have h1 : 𝒜        p.1 * 𝒞        p.2 = 𝒜        q.1 * 𝒞        q.2 := by
    have := congrArg (fun v : ℝ × ℝ × ℝ => v.1) heq; simpa [sphereParam] using this
  have h2 : 𝒜        p.1 * 𝒜        p.2 = 𝒜        q.1 * 𝒜        q.2 := by
    have := congrArg (fun v : ℝ × ℝ × ℝ => v.2.1) heq; simpa [sphereParam] using this
  have hz : ((𝒜        p.1 * 𝒞        p.2 : ℝ) : ℂ) + ((𝒜        p.1 * 𝒜        p.2 : ℝ) : ℂ) * Complex.I =
      ((𝒜        q.1 * 𝒞        q.2 : ℝ) : ℂ) + ((𝒜        q.1 * 𝒜        q.2 : ℝ) : ℂ) * Complex.I := by
    rw [h1, h2]
  have harg_p : 𝒯           (((𝒜        p.1 * 𝒞        p.2 : ℝ) : ℂ) +
      ((𝒜        p.1 * 𝒜        p.2 : ℝ) : ℂ) * Complex.I) = p.2 := by
    have hrew : ((𝒜        p.1 * 𝒞        p.2 : ℝ) : ℂ) +
        ((𝒜        p.1 * 𝒜        p.2 : ℝ) : ℂ) * Complex.I =
        (𝒜        p.1 : ℂ) * (𝔘           p.2 + 𝔗           p.2 * Complex.I) := by
      simp [𝓦                 , 𝓐                 ]; ring
    rw [hrew]
    exact 𝓊                                 (sin_pos_of_mem_sphereChart hp) ⟨hp.2.1, hp.2.2.le⟩
  have harg_q : 𝒯           (((𝒜        q.1 * 𝒞        q.2 : ℝ) : ℂ) +
      ((𝒜        q.1 * 𝒜        q.2 : ℝ) : ℂ) * Complex.I) = q.2 := by
    have hrew : ((𝒜        q.1 * 𝒞        q.2 : ℝ) : ℂ) +
        ((𝒜        q.1 * 𝒜        q.2 : ℝ) : ℂ) * Complex.I =
        (𝒜        q.1 : ℂ) * (𝔘           q.2 + 𝔗           q.2 * Complex.I) := by
      simp [𝓦                 , 𝓐                 ]; ring
    rw [hrew]
    exact 𝓊                                 (sin_pos_of_mem_sphereChart hq) ⟨hq.2.1, hq.2.2.le⟩
  have hphi : p.2 = q.2 := by rw [← harg_p, hz, harg_q]
  exact Prod.ext htheta hphi

private lemma tau_injOn : 𝔛         tau U_rot := by
  intro p hp q hq heq
  have hsp : sphereParam (tau p).1 (tau p).2 = sphereParam (tau q).1 (tau q).2 := by rw [heq]
  rw [sphereParam_tau hp, sphereParam_tau hq] at hsp
  have hsp' : sphereParam p.1 p.2 = sphereParam q.1 q.2 := rot3CLE.injective hsp
  exact sphereParam_injOn hp.1 hq.1 hsp'

private lemma volume_sphereChart_diff_U_rot : volume (sphereChart \ U_rot) = 0 := by
  have hsub : sphereChart \ U_rot ⊆ ({Real.pi / 2} : Set ℝ) ×ˢ Set.Ioo (-Real.pi) Real.pi := by
    intro p hp
    refine ⟨?_, hp.1.2⟩
    have hcos0 : 𝒞        p.1 = 0 := by
      by_contra hne; exact hp.2 ⟨hp.1, hne⟩
    have h1 := hp.1.1
    by_contra hne
    rw [𝔈                    ] at hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · exact (𝒵                       ⟨by linarith [h1.1, 𝒱          ], hlt⟩).ne' hcos0
    · have hneg : 𝒞        p.1 < 0 := by
        have := 𝒵                       (x := Real.pi - p.1) ⟨by linarith [h1.2, 𝒱          ], by linarith⟩
        rw [𝔓              ] at this; linarith
      exact hneg.ne hcos0
  refine measure_mono_null hsub ?_
  rw [Measure.volume_eq_prod, Measure.prod_prod, 𝔄                    , zero_mul]

private lemma volume_sphereChart_diff_image_tau : volume (sphereChart \ tau '' U_rot) = 0 := by
  let L0 : Set (ℝ × ℝ) := Set.Ioo (0 : ℝ) Real.pi ×ˢ {0}
  let L1 : Set (ℝ × ℝ) := Set.Ioo (0 : ℝ) Real.pi ×ˢ {Real.pi / 2}
  let L2 : Set (ℝ × ℝ) := Set.Ioo (0 : ℝ) Real.pi ×ˢ {-(Real.pi / 2)}
  have hsub : sphereChart \ tau '' U_rot ⊆ L0 ∪ (L1 ∪ L2) := by
    intro q hq
    by_contra hnot
    simp only [L0, L1, L2, Set.mem_union, Set.mem_prod, 𝔈                    , not_or, not_and] at hnot
    have hq_chart : q ∈ sphereChart := hq.1
    have hq2_0 : q.2 ≠ 0 := hnot.1 hq_chart.1
    have hq2_p : q.2 ≠ Real.pi / 2 := hnot.2.1 hq_chart.1
    have hq2_m : q.2 ≠ -(Real.pi / 2) := hnot.2.2 hq_chart.1
    -- Construct preimage `p ∈ U_rot` with `tau p = q`
    let u := rot3Inv (sphereParam q.1 q.2)
    -- `u = (cos q.1, sin q.1 cos q.2, sin q.1 sin q.2)`
    have hu_norm : u.1 ^ 2 + u.2.1 ^ 2 + u.2.2 ^ 2 = 1 := by
      dsimp only [u, rot3Inv, sphereParam]
      linear_combination 𝒜        q.1 ^ 2 * 𝒩                      q.2 + 𝒩                      q.1
    have hsin_q_pos : 0 < 𝒜        q.1 := sin_pos_of_mem_sphereChart hq_chart
    have hsin_q2_ne : 𝒜        q.2 ≠ 0 := by
      intro h0
      rcases lt_or_gt_of_ne hq2_0 with hlt | hgt
      · exact (𝕔                                hlt hq_chart.2.1).ne h0
      · exact (𝒳                            hgt hq_chart.2.2).ne' h0
    have hcos_q2_ne : 𝒞        q.2 ≠ 0 := by
      intro h0
      have h1 : q.2 ∈ Set.Ioo (-Real.pi) Real.pi := hq_chart.2
      by_cases hpos : 0 ≤ q.2
      · rcases lt_or_gt_of_ne hq2_p with hlt | hgt
        · exact (𝒵                       ⟨by linarith [𝒱          ], hlt⟩).ne' h0
        · have := 𝒵                       (x := Real.pi - q.2) ⟨by linarith [h1.2, 𝒱          ], by linarith⟩
          rw [𝔓              ] at this; linarith
      · push Not at hpos
        rcases lt_or_gt_of_ne hq2_m with hlt | hgt
        · have := 𝒵                       (x := q.2 + Real.pi) ⟨by linarith [h1.1, 𝒱          ], by linarith⟩
          rw [𝕪              ] at this; linarith
        · exact (𝒵                       ⟨hgt, by linarith [𝒱          ]⟩).ne' h0
    have hu21_ne : u.2.1 ≠ 0 := by
      dsimp only [u, rot3Inv, sphereParam]
      exact mul_ne_zero hsin_q_pos.ne' hcos_q2_ne
    have hu22_ne : u.2.2 ≠ 0 := by
      dsimp only [u, rot3Inv, sphereParam]
      exact mul_ne_zero hsin_q_pos.ne' hsin_q2_ne
    have hu22_lt : -1 < u.2.2 ∧ u.2.2 < 1 := by
      constructor <;> nlinarith [sq_nonneg u.1, sq_pos_of_ne_zero hu21_ne]
    let θ := 𝒽           u.2.2
    let w : ℂ := (u.1 : ℂ) + (u.2.1 : ℂ) * Complex.I
    let φ := 𝒯           w
    have hθ_mem : θ ∈ Set.Ioo (0 : ℝ) Real.pi := by
      constructor
      · rw [← 𝓴              ]; exact 𝓉                        ⟨hu22_lt.1.le, hu22_lt.2.le⟩ ⟨by norm_num, le_rfl⟩ hu22_lt.2
      · rw [← 𝓩                  ]; exact 𝓉                        ⟨le_rfl, by norm_num⟩ ⟨hu22_lt.1.le, hu22_lt.2.le⟩ hu22_lt.1
    have hφ_mem : φ ∈ Set.Ioo (-Real.pi) Real.pi := by
      refine ⟨𝓘                     w, lt_of_le_of_ne (𝓬                 w) ?_⟩
      intro hpi
      have him := (𝓙.mp                     hpi).2
      simp [w] at him
      exact hu21_ne him
    have hcos_θ : 𝒞        θ = u.2.2 := 𝔔               hu22_lt.1.le hu22_lt.2.le
    have hp_U : (θ, φ) ∈ U_rot := ⟨⟨hθ_mem, hφ_mem⟩, by rw [hcos_θ]; exact hu22_ne⟩
    have hsp_p : sphereParam θ φ = u := by
      have hsin_θ : 𝒜        θ = 𝒶         (u.1 ^ 2 + u.2.1 ^ 2) := by
        dsimp only [θ]; rw [𝓳              ]; congr 1; linarith
      have hw_norm : ‖w‖ = 𝒶         (u.1 ^ 2 + u.2.1 ^ 2) := by
        rw [𝓮                             ]; simp [w]
      have hw_ne : w ≠ 0 := by
        intro h0; have him := congrArg 𝔂          h0; simp [w] at him; exact hu21_ne him
      have hsqrt_pos : 0 < 𝒶         (u.1 ^ 2 + u.2.1 ^ 2) :=
        𝓻.mpr             (by nlinarith [sq_nonneg u.1, sq_pos_of_ne_zero hu21_ne])
      unfold sphereParam
      ext
      · dsimp only
        rw [hsin_θ, 𝔐               hw_ne, hw_norm]
        simp only [w, 𝕂             , 𝓒                , 𝔰             , 𝓪           , mul_zero,
          𝓓                , 𝓫           , mul_one, sub_self, add_zero]
        exact mul_div_cancel₀ _ hsqrt_pos.ne'
      · dsimp only
        rw [hsin_θ, 𝔏              , hw_norm]
        simp only [w, 𝓲             , 𝓓                , 𝓰             , 𝓒                ,
          𝓫           , mul_one, 𝓪           , mul_zero, add_zero, zero_add]
        exact mul_div_cancel₀ _ hsqrt_pos.ne'
      · exact hcos_θ
    have htau_p : tau (θ, φ) = q := by
      refine sphereParam_injOn (tau_mapsTo_sphereChart hp_U) hq_chart ?_
      dsimp only
      rw [sphereParam_tau hp_U, hsp_p]
      rfl
    exact hq.2 ⟨(θ, φ), hp_U, htau_p⟩
  have hL : ∀ c : ℝ, volume (Set.Ioo (0 : ℝ) Real.pi ×ˢ ({c} : Set ℝ)) = 0 := fun c => by
    rw [Measure.volume_eq_prod, Measure.prod_prod, 𝔄                    , mul_zero]
  refine measure_mono_null hsub ?_
  exact measure_union_null (hL 0) (measure_union_null (hL (Real.pi / 2)) (hL (-(Real.pi / 2))))

private lemma det_prod_real (L : ℝ × ℝ →L[ℝ] ℝ × ℝ) :
    L.det = (L (1, 0)).1 * (L (0, 1)).2 - (L (0, 1)).1 * (L (1, 0)).2 := by
  let e : (Fin 2 → ℝ) ≃ₗ[ℝ] (ℝ × ℝ) := LinearEquiv.finTwoArrow ℝ ℝ
  let M : Matrix (Fin 2) (Fin 2) ℝ := LinearMap.toMatrix' (e.symm.conj L.toLinearMap)
  have hdet : L.det = M.det := by
    change LinearMap.det L.toLinearMap = _
    rw [← LinearMap.det_conj L.toLinearMap e.symm, LinearMap.det_toMatrix']
    rfl
  rw [hdet, Matrix.det_fin_two]
  have h00 : M 0 0 = (L (1, 0)).1 := by
    simp [M, e, LinearMap.toMatrix'_apply, LinearEquiv.conj_apply]
  have h01 : M 0 1 = (L (0, 1)).1 := by
    simp [M, e, LinearMap.toMatrix'_apply, LinearEquiv.conj_apply]
  have h10 : M 1 0 = (L (1, 0)).2 := by
    simp [M, e, LinearMap.toMatrix'_apply, LinearEquiv.conj_apply]
  have h11 : M 1 1 = (L (0, 1)).2 := by
    simp [M, e, LinearMap.toMatrix'_apply, LinearEquiv.conj_apply]
  rw [h00, h01, h10, h11]

private lemma hasFDerivAt_tau_and_det {p : ℝ × ℝ} (hp : p ∈ U_rot) :
    ∃ L : ℝ × ℝ →L[ℝ] ℝ × ℝ, HasFDerivAt tau L p ∧ |L.det| = 𝒜        p.1 / 𝒜        (tau p).1 := by
  have hp_chart : p ∈ sphereChart := hp.1
  have hcos_ne : 𝒞        p.1 ≠ 0 := hp.2
  have hsin_p_pos : 0 < 𝒜        p.1 := sin_pos_of_mem_sphereChart hp_chart
  have hsin_tau_pos : 0 < 𝒜        (tau p).1 := sin_pos_of_mem_sphereChart (tau_mapsTo_sphereChart hp)
  let x := 𝒜        p.1 * 𝒞        p.2
  let y := 𝒜        p.1 * 𝒜        p.2
  let z := 𝒞        p.1
  have hnorm : x ^ 2 + y ^ 2 + z ^ 2 = 1 := by
    dsimp only [x, y, z]
    linear_combination 𝒜        p.1 ^ 2 * 𝒩                      p.2 + 𝒩                      p.1
  have hx_lt : -1 < x ∧ x < 1 := by
    constructor <;> nlinarith [sq_nonneg y, sq_pos_of_ne_zero hcos_ne]
  have hsin_tau_eq : 𝒜        (tau p).1 = 𝒶         (1 - x ^ 2) := by
    dsimp only [tau]; exact 𝓳               x
  have hsin_tau_sq : 𝒜        (tau p).1 ^ 2 = y ^ 2 + z ^ 2 := by
    rw [hsin_tau_eq, 𝕏            (by nlinarith)]
    linarith
  -- Differentiability of `tau.1`
  let f1 : ℝ × ℝ → ℝ := fun q => 𝒜        q.1 * 𝒞        q.2
  have hf1_d : HasFDerivAt f1
      ((𝒞        p.1 * 𝒞        p.2) • ContinuousLinearMap.fst ℝ ℝ ℝ -
       (𝒜        p.1 * 𝒜        p.2) • ContinuousLinearMap.snd ℝ ℝ ℝ) p := by
    have h1 : HasFDerivAt (fun q : ℝ × ℝ => 𝒜        q.1)
        (𝒞        p.1 • ContinuousLinearMap.fst ℝ ℝ ℝ) p :=
      (𝒷                   p.1).comp_hasFDerivAt p (ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt
    have h2 : HasFDerivAt (fun q : ℝ × ℝ => 𝒞        q.2)
        ((-𝒜        p.2) • ContinuousLinearMap.snd ℝ ℝ ℝ) p :=
      (𝓏                   p.2).comp_hasFDerivAt p (ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt
    have hmul := h1.mul h2
    have hL : 𝒜        p.1 • ((-𝒜        p.2) • ContinuousLinearMap.snd ℝ ℝ ℝ) +
        𝒞        p.2 • (𝒞        p.1 • ContinuousLinearMap.fst ℝ ℝ ℝ) =
        (𝒞        p.1 * 𝒞        p.2) • ContinuousLinearMap.fst ℝ ℝ ℝ -
          (𝒜        p.1 * 𝒜        p.2) • ContinuousLinearMap.snd ℝ ℝ ℝ := by
      ext <;> simp [mul_comm]
    rwa [hL] at hmul
  have htau1_d : HasFDerivAt (fun q => (tau q).1)
      ((-(1 / 𝒜        (tau p).1)) •
        ((𝒞        p.1 * 𝒞        p.2) • ContinuousLinearMap.fst ℝ ℝ ℝ -
         (𝒜        p.1 * 𝒜        p.2) • ContinuousLinearMap.snd ℝ ℝ ℝ)) p := by
    have hacos : HasDerivAt 𝒽           (-(1 / 𝒶         (1 - x ^ 2))) x :=
      𝕥                      hx_lt.1.ne' hx_lt.2.ne
    have hcomp := hacos.comp_hasFDerivAt p hf1_d
    rw [← hsin_tau_eq] at hcomp
    exact hcomp
  -- Differentiability of `tau.2`
  let wmap : ℝ × ℝ → ℂ := fun q => ((𝒜        q.1 * 𝒜        q.2 : ℝ) : ℂ) + ((𝒞        q.1 : ℝ) : ℂ) * Complex.I
  have hw_slit : wmap p ∈ 𝓑                 := by
    rw [𝓀                        ]; right; simp only [wmap, 𝓲             , 𝓓                , 𝓰             , 𝓒                , 𝓫           , mul_one, 𝓪           , mul_zero, add_zero, zero_add]; exact hcos_ne
  have hw_ne : wmap p ≠ 0 := 𝔪                         hw_slit
  have htau2_d : HasFDerivAt (fun q => (tau q).2)
      ((-(𝒜        p.2 / 𝒜        (tau p).1 ^ 2)) • ContinuousLinearMap.fst ℝ ℝ ℝ -
       (𝒞        p.1 * 𝒜        p.1 * 𝒞        p.2 / 𝒜        (tau p).1 ^ 2) • ContinuousLinearMap.snd ℝ ℝ ℝ) p := by
    have hy_d : HasFDerivAt (fun q : ℝ × ℝ => 𝒜        q.1 * 𝒜        q.2)
        ((𝒞        p.1 * 𝒜        p.2) • ContinuousLinearMap.fst ℝ ℝ ℝ +
         (𝒜        p.1 * 𝒞        p.2) • ContinuousLinearMap.snd ℝ ℝ ℝ) p := by
      have h1 := (𝒷                   p.1).comp_hasFDerivAt p (ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt
      have h2 := (𝒷                   p.2).comp_hasFDerivAt p (ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt
      have hmul := h1.mul h2
      have hL : 𝒜        p.1 • (𝒞        p.2 • ContinuousLinearMap.snd ℝ ℝ ℝ) +
          𝒜        p.2 • (𝒞        p.1 • ContinuousLinearMap.fst ℝ ℝ ℝ) =
          (𝒞        p.1 * 𝒜        p.2) • ContinuousLinearMap.fst ℝ ℝ ℝ +
            (𝒜        p.1 * 𝒞        p.2) • ContinuousLinearMap.snd ℝ ℝ ℝ := by
        ext <;> simp [mul_comm]
      change HasFDerivAt (fun q : ℝ × ℝ => 𝒜        q.1 * 𝒜        q.2)
        (𝒜        p.1 • (𝒞        p.2 • ContinuousLinearMap.snd ℝ ℝ ℝ) +
          𝒜        p.2 • (𝒞        p.1 • ContinuousLinearMap.fst ℝ ℝ ℝ)) p at hmul
      rwa [hL] at hmul
    have hz_d : HasFDerivAt (fun q : ℝ × ℝ => 𝒞        q.1)
        ((-𝒜        p.1) • ContinuousLinearMap.fst ℝ ℝ ℝ) p :=
      (𝓏                   p.1).comp_hasFDerivAt p (ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt
    have hw_d : HasFDerivAt wmap
        ((𝒻.comp                 ((𝒞        p.1 * 𝒜        p.2) • ContinuousLinearMap.fst ℝ ℝ ℝ +
          (𝒜        p.1 * 𝒞        p.2) • ContinuousLinearMap.snd ℝ ℝ ℝ)) +
         (ContinuousLinearMap.smulRight ((-𝒜        p.1) • ContinuousLinearMap.fst ℝ ℝ ℝ) Complex.I)) p := by
      have h1 := 𝒻.hasFDerivAt.comp                 p hy_d
      have h2 : HasFDerivAt (fun q : ℝ × ℝ => ((𝒞        q.1 : ℝ) : ℂ) * Complex.I)
          (ContinuousLinearMap.smulRight ((-𝒜        p.1) • ContinuousLinearMap.fst ℝ ℝ ℝ) Complex.I) p := by
        have h2b := hz_d.smul_const Complex.I
        have hfun2 : (fun q : ℝ × ℝ => 𝒞        q.1 • Complex.I) =
            fun q => ((𝒞        q.1 : ℝ) : ℂ) * Complex.I := funext fun q => 𝒪                
        rwa [hfun2] at h2b
      exact h1.add h2
    have hlog_d := ((𝔳                      hw_slit).hasFDerivAt.restrictScalars ℝ).comp p hw_d
    have him_d := 𝓃.hasFDerivAt.comp             p hlog_d
    have hfun_arg : (𝓃             ∘ 𝓛           ∘ wmap) = fun q => (tau q).2 :=
      funext fun q => 𝓱              (wmap q)
    rw [hfun_arg] at him_d
    have hinv : (wmap p)⁻¹ = ((y : ℂ) - (z : ℂ) * Complex.I) / ((y ^ 2 + z ^ 2 : ℝ) : ℂ) := by
      have hdenom : ((y ^ 2 + z ^ 2 : ℝ) : ℂ) ≠ 0 :=
        Complex.ofReal_ne_zero.mpr (by nlinarith [sq_nonneg y, sq_pos_of_ne_zero hcos_ne])
      refine inv_eq_of_mul_eq_one_right ?_
      rw [mul_div_assoc', div_eq_one_iff_eq hdenom]
      dsimp only [wmap, y, z]
      push_cast; ring_nf; rw [𝕃           ]; ring
    suffices hLeq : 𝓃.comp            
        ((ContinuousLinearMap.restrictScalars ℝ (ContinuousLinearMap.toSpanSingleton ℂ (wmap p)⁻¹)).comp
          (𝒻.comp                 ((𝒞        p.1 * 𝒜        p.2) • ContinuousLinearMap.fst ℝ ℝ ℝ +
            (𝒜        p.1 * 𝒞        p.2) • ContinuousLinearMap.snd ℝ ℝ ℝ) +
           ContinuousLinearMap.smulRight ((-𝒜        p.1) • ContinuousLinearMap.fst ℝ ℝ ℝ) Complex.I)) =
        (-(𝒜        p.2 / 𝒜        (tau p).1 ^ 2)) • ContinuousLinearMap.fst ℝ ℝ ℝ -
          (𝒞        p.1 * 𝒜        p.1 * 𝒞        p.2 / 𝒜        (tau p).1 ^ 2) • ContinuousLinearMap.snd ℝ ℝ ℝ by
      rwa [hLeq] at him_d
    have hinv_re : (wmap p)⁻¹.re = y / 𝒜        (tau p).1 ^ 2 := by
      rw [hinv, ← hsin_tau_sq, 𝔵                    ]
      simp
    have hinv_im : (wmap p)⁻¹.im = -z / 𝒜        (tau p).1 ^ 2 := by
      rw [hinv, ← hsin_tau_sq, 𝔶                    ]
      simp
    ext
    · simp [hinv_re, hinv_im, y, z, -𝓐                 ]
      field_simp [hsin_tau_pos.ne']
      linear_combination -(𝒜        p.2 * 𝒩                      p.1)
    · simp [hinv_im, z]
      field_simp [hsin_tau_pos.ne']
  refine ⟨_, htau1_d.prodMk htau2_d, ?_⟩
  rw [det_prod_real]
  simp only [ContinuousLinearMap.prod_apply, smul_apply, sub_apply,
    ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd',
    smul_eq_mul, mul_one, mul_zero, sub_zero, zero_sub]
  have hdet_eq : (-(1 / 𝒜        (tau p).1) * (𝒞        p.1 * 𝒞        p.2)) *
        (-(𝒞        p.1 * 𝒜        p.1 * 𝒞        p.2 / 𝒜        (tau p).1 ^ 2)) -
      (-(1 / 𝒜        (tau p).1) * -(𝒜        p.1 * 𝒜        p.2)) *
        (-(𝒜        p.2 / 𝒜        (tau p).1 ^ 2)) =
      𝒜        p.1 / 𝒜        (tau p).1 := by
    have hnum : 𝒞        p.1 ^ 2 * 𝒞        p.2 ^ 2 + 𝒜        p.2 ^ 2 = 𝒜        (tau p).1 ^ 2 := by
      rw [hsin_tau_sq]
      dsimp only [y, z]
      linear_combination 𝒞        p.1 ^ 2 * 𝒩                      p.2 -
        𝒜        p.2 ^ 2 * 𝒩                      p.1
    field_simp [hsin_tau_pos.ne']
    nlinarith [hnum]
  rw [hdet_eq, abs_of_pos (div_pos hsin_p_pos hsin_tau_pos)]

private lemma U_rot_ae_eq_sphereChart : (U_rot : Set (ℝ × ℝ)) =ᵐ[volume] sphereChart := by
  rw [ae_eq_set]
  refine ⟨?_, volume_sphereChart_diff_U_rot⟩
  rw [𝔒.mpr                  (fun _ hp => hp.1), measure_empty]

private lemma image_tau_ae_eq_sphereChart : (tau '' U_rot : Set (ℝ × ℝ)) =ᵐ[volume] sphereChart := by
  rw [ae_eq_set]
  refine ⟨?_, volume_sphereChart_diff_image_tau⟩
  rw [𝔒.mpr                  (by rintro _ ⟨p, hp, rfl⟩; exact tau_mapsTo_sphereChart hp), measure_empty]

private lemma isAddHaarMeasure_volume_prod_real :
    Measure.IsAddHaarMeasure (volume : Measure (ℝ × ℝ)) := by
  rw [Measure.volume_eq_prod]
  infer_instance

private lemma integral_sphereMeasure_comp_tau (g : ℝ × ℝ → ℂ) :
    ∫ p, g (tau p) ∂sphereMeasure = ∫ q, g q ∂sphereMeasure := by
  classical
  have : Measure.IsAddHaarMeasure (volume : Measure (ℝ × ℝ)) := isAddHaarMeasure_volume_prod_real
  rw [integral_sphereMeasure, integral_sphereMeasure]
  rw [← setIntegral_congr_set U_rot_ae_eq_sphereChart, ← setIntegral_congr_set image_tau_ae_eq_sphereChart]
  choose L hL_d hL_det using fun p (hp : p ∈ U_rot) => hasFDerivAt_tau_and_det hp
  let L' : ℝ × ℝ → (ℝ × ℝ →L[ℝ] ℝ × ℝ) := fun p => if hp : p ∈ U_rot then L p hp else 0
  have hL'_d : ∀ p ∈ U_rot, HasFDerivWithinAt tau (L' p) U_rot p := by
    intro p hp
    simp only [L', dif_pos hp]
    exact (hL_d p hp).hasFDerivWithinAt
  rw [integral_image_eq_integral_abs_det_fderiv_smul volume measurableSet_U_rot hL'_d tau_injOn
    (fun q => 𝒜        q.1 • g q)]
  refine setIntegral_congr_fun measurableSet_U_rot fun p hp => ?_
  simp only [L', dif_pos hp]
  rw [hL_det p hp, smul_smul, div_mul_cancel₀ _ (sin_pos_of_mem_sphereChart (tau_mapsTo_sphereChart hp)).ne']

private lemma lintegral_sphereMeasure_comp_tau (g : ℝ × ℝ → ℝ≥0∞) :
    ∫⁻ p, g (tau p) ∂sphereMeasure = ∫⁻ q, g q ∂sphereMeasure := by
  classical
  have : Measure.IsAddHaarMeasure (volume : Measure (ℝ × ℝ)) := isAddHaarMeasure_volume_prod_real
  have hm : Measurable (fun p : ℝ × ℝ => 𝒢              (𝒜        p.1)) :=
    𝒹.comp                         (𝒲.measurable.comp                   measurable_fst)
  unfold sphereMeasure
  rw [lintegral_withDensity_eq_lintegral_mul_non_measurable _ hm
        (𝒥                           fun _ => 𝒿                    ),
      lintegral_withDensity_eq_lintegral_mul_non_measurable _ hm
        (𝒥                           fun _ => 𝒿                    )]
  rw [← setLIntegral_congr U_rot_ae_eq_sphereChart, ← setLIntegral_congr image_tau_ae_eq_sphereChart]
  choose L hL_d hL_det using fun p (hp : p ∈ U_rot) => hasFDerivAt_tau_and_det hp
  let L' : ℝ × ℝ → (ℝ × ℝ →L[ℝ] ℝ × ℝ) := fun p => if hp : p ∈ U_rot then L p hp else 0
  have hL'_d : ∀ p ∈ U_rot, HasFDerivWithinAt tau (L' p) U_rot p := by
    intro p hp
    simp only [L', dif_pos hp]
    exact (hL_d p hp).hasFDerivWithinAt
  simp only [Pi.mul_apply]
  rw [lintegral_image_eq_lintegral_abs_det_fderiv_mul volume measurableSet_U_rot hL'_d tau_injOn
    (fun q => 𝒢              (𝒜        q.1) * g q)]
  refine setLIntegral_congr_fun measurableSet_U_rot fun p hp => ?_
  simp only [L', dif_pos hp]
  have hsin_p : 0 < 𝒜        p.1 := sin_pos_of_mem_sphereChart hp.1
  have hsin_t : 0 < 𝒜        (tau p).1 := sin_pos_of_mem_sphereChart (tau_mapsTo_sphereChart hp)
  rw [hL_det p hp, ← mul_assoc, ← 𝓣                  (div_pos hsin_p hsin_t).le,
    div_mul_cancel₀ _ hsin_t.ne']

private lemma ae_eq_zero_of_comp_tau_ae_eq_zero {ψ : ℝ × ℝ → ℂ}
    (hψ_meas : AEStronglyMeasurable ψ sphereMeasure)
    (hcomp : (fun p => ψ (tau p)) =ᵐ[sphereMeasure] 0) :
    ψ =ᵐ[sphereMeasure] 0 := by
  have hlint_eq : ∫⁻ q, ‖ψ q‖ₑ ∂sphereMeasure = ∫⁻ p, ‖ψ (tau p)‖ₑ ∂sphereMeasure :=
    (lintegral_sphereMeasure_comp_tau (fun q => ‖ψ q‖ₑ)).symm
  have hlint_zero : ∫⁻ q, ‖ψ q‖ₑ ∂sphereMeasure = 0 := by
    rw [hlint_eq]
    have h0 : ∫⁻ p, (0 : ℝ≥0∞) ∂sphereMeasure = 0 := lintegral_zero
    rw [← h0]
    refine lintegral_congr_ae ?_
    filter_upwards [hcomp] with p hp; simp [hp]
  have hae := (lintegral_eq_zero_iff' hψ_meas.enorm).mp hlint_zero
  filter_upwards [hae] with q hq
  simpa using hq

private lemma memLp_comp_tau_of_memLp {ψ : ℝ × ℝ → ℂ} (hψ : MemLp ψ 2 sphereMeasure) :
    MemLp (fun p => ψ (tau p)) 2 sphereMeasure := by
  have htau_meas : Measurable tau := by
    unfold tau
    have h1 : Measurable (fun p : ℝ × ℝ => 𝒽           (𝒜        p.1 * 𝒞        p.2)) :=
      𝔁.measurable.comp                     
        ((𝒲.comp                   continuous_fst).mul (𝓈.comp                   continuous_snd)).measurable
    have h2 : Measurable (fun p : ℝ × ℝ => 𝒯           (((𝒜        p.1 * 𝒜        p.2 : ℝ) : ℂ) +
        ((𝒞        p.1 : ℝ) : ℂ) * Complex.I)) :=
      𝔱.comp                     
        ((𝒴.comp                         ((𝒲.comp                   continuous_fst).mul
          (𝒲.comp                   continuous_snd))).add
          ((𝒴.comp                         (𝓈.comp                   continuous_fst)).mul continuous_const)).measurable
    exact h1.prodMk h2
  have hqmp : Measure.QuasiMeasurePreserving tau sphereMeasure sphereMeasure := by
    refine ⟨htau_meas, Measure.AbsolutelyContinuous.mk fun s hs hs0 => ?_⟩
    rw [Measure.map_apply htau_meas hs]
    have h1 := lintegral_sphereMeasure_comp_tau (s.indicator (fun _ => (1 : ℝ≥0∞)))
    rw [lintegral_indicator hs, lintegral_one, Measure.restrict_apply_univ, hs0] at h1
    have h2 : (fun p => s.indicator (fun _ => (1 : ℝ≥0∞)) (tau p)) = (tau ⁻¹' s).indicator (fun _ => 1) := by
      funext p; by_cases hp : tau p ∈ s <;> simp [𝓼            , hp]
    rw [h2, lintegral_indicator (htau_meas hs), lintegral_one, Measure.restrict_apply_univ] at h1
    exact h1
  refine ⟨hψ.1.comp_quasiMeasurePreserving hqmp, ?_⟩
  unfold eLpNorm eLpNorm'
  simp only [OfNat.ofNat_ne_zero, ↓reduceIte, 𝓠                   , 𝓜                   ]
  rw [lintegral_sphereMeasure_comp_tau (fun q => ‖ψ q‖ₑ ^ (2 : ℝ))]
  have hlt := hψ.2
  unfold eLpNorm eLpNorm' at hlt
  simp only [OfNat.ofNat_ne_zero, ↓reduceIte, 𝓠                   , 𝓜                   ] at hlt
  exact hlt

private lemma intertwine_isEssentiallySelfAdjoint {ħ r : ℝ}
    {P₁ P₂ : (ℝ × ℝ → ℂ) → (ℝ × ℝ → ℂ)} {e₁ : ℝ × ℝ × ℝ}
    (hP₁_amb : ∀ {f : ℝ × ℝ → ℂ} {F : ℝ × ℝ × ℝ → ℂ},
      ContDiff ℝ (⊤ : ℕ∞) F → (∀ p ∈ sphereChart, f p = F (sphereParam p.1 p.2)) →
      ∀ {p}, p ∈ sphereChart → P₁ f p = ambientOp ħ r e₁ F (sphereParam p.1 p.2))
    (hP₂_amb : ∀ {f : ℝ × ℝ → ℂ} {F : ℝ × ℝ × ℝ → ℂ},
      ContDiff ℝ (⊤ : ℕ∞) F → (∀ p ∈ sphereChart, f p = F (sphereParam p.1 p.2)) →
      ∀ {p}, p ∈ sphereChart → P₂ f p = ambientOp ħ r (rot3 e₁) F (sphereParam p.1 p.2))
    (h1 : IsEssentiallySelfAdjointOnSphere P₁) :
    IsEssentiallySelfAdjointOnSphere P₂ := by
  have hU_ae_sphere : ∀ᵐ p ∂sphereMeasure, p ∈ U_rot := by
    rw [ae_sphereMeasure_iff, ae_restrict_iff' measurableSet_sphereChart]
    rw [ae_iff]
    have hsub : {p | ¬(p ∈ sphereChart → p ∈ U_rot)} = sphereChart \ U_rot := by
      ext p; simp
    rw [hsub]; exact volume_sphereChart_diff_U_rot
  refine ⟨?_, ?_⟩
  · intro f g hf hg
    obtain ⟨F, hF, hf_eq⟩ := hf
    obtain ⟨G, hG, hg_eq⟩ := hg
    refine ⟨?_, ?_⟩
    · refine (memLp_ambientOp_comp (ħ := ħ) (r := r) (rot3 e₁) hF).ae_eq ?_
      show ∀ᵐ p ∂sphereMeasure, ambientOp ħ r (rot3 e₁) F (sphereParam p.1 p.2) = P₂ f p
      rw [ae_sphereMeasure_iff]
      filter_upwards [ae_restrict_mem measurableSet_sphereChart] with p hp
      exact (hP₂_amb hF hf_eq hp).symm
    · let f' : ℝ × ℝ → ℂ := fun p => F (rot3 (sphereParam p.1 p.2))
      let g' : ℝ × ℝ → ℂ := fun p => G (rot3 (sphereParam p.1 p.2))
      have hf' : SmoothOnSphere f' :=
        ⟨fun u => F (rot3 u), hF.comp rot3CLE.toContinuousLinearMap.contDiff, fun _ _ => rfl⟩
      have hg' : SmoothOnSphere g' :=
        ⟨fun u => G (rot3 u), hG.comp rot3CLE.toContinuousLinearMap.contDiff, fun _ _ => rfl⟩
      have hsymm1 := (h1.1 f' g' hf' hg').2
      have hL : ∫ q, starRingEnd ℂ (f q) * P₂ g q ∂sphereMeasure =
          ∫ p, starRingEnd ℂ (f' p) * P₁ g' p ∂sphereMeasure := by
        rw [← integral_sphereMeasure_comp_tau]
        refine integral_congr_ae ?_
        filter_upwards [hU_ae_sphere] with p hp
        have htp := tau_mapsTo_sphereChart hp
        rw [hf_eq _ htp, hP₂_amb hG hg_eq htp, sphereParam_tau hp,
          hP₁_amb (f := g') (F := fun u => G (rot3 u)) (hG.comp rot3CLE.toContinuousLinearMap.contDiff) (fun _ _ => rfl) hp.1,
          ambientOp_comp_rot3 e₁ hG (sphereParam p.1 p.2)]
      have hR : ∫ q, starRingEnd ℂ (P₂ f q) * g q ∂sphereMeasure =
          ∫ p, starRingEnd ℂ (P₁ f' p) * g' p ∂sphereMeasure := by
        rw [← integral_sphereMeasure_comp_tau]
        refine integral_congr_ae ?_
        filter_upwards [hU_ae_sphere] with p hp
        have htp := tau_mapsTo_sphereChart hp
        rw [hg_eq _ htp, hP₂_amb hF hf_eq htp, sphereParam_tau hp,
          hP₁_amb (f := f') (F := fun u => F (rot3 u)) (hF.comp rot3CLE.toContinuousLinearMap.contDiff) (fun _ _ => rfl) hp.1,
          ambientOp_comp_rot3 e₁ hF (sphereParam p.1 p.2)]
      rw [hL, hR, hsymm1]
  · intro ψ hψ
    have hψ' : MemLp (fun p => ψ (tau p)) 2 sphereMeasure := memLp_comp_tau_of_memLp hψ
    refine ⟨?_, ?_⟩
    · intro horth
      have horth' : ∀ f', SmoothOnSphere f' →
          ∫ p, starRingEnd ℂ (ψ (tau p)) * (P₁ f' p + Complex.I * f' p) ∂sphereMeasure = 0 := by
        intro f' ⟨F', hF', hf'_eq⟩
        let f : ℝ × ℝ → ℂ := fun q => F' (rot3Inv (sphereParam q.1 q.2))
        have hf : SmoothOnSphere f :=
          ⟨fun u => F' (rot3Inv u), hF'.comp rot3CLE.symm.toContinuousLinearMap.contDiff, fun _ _ => rfl⟩
        have h0 := horth f hf
        rw [← integral_sphereMeasure_comp_tau] at h0
        rw [← h0]
        refine integral_congr_ae ?_
        filter_upwards [hU_ae_sphere] with p hp
        have htp := tau_mapsTo_sphereChart hp
        have hf_tau : f (tau p) = f' p := by
          dsimp only [f]; rw [sphereParam_tau hp, hf'_eq p hp.1]; rfl
        have hP2_tau : P₂ f (tau p) = P₁ f' p := by
          rw [hP₂_amb (f := f) (F := fun u => F' (rot3Inv u)) (hF'.comp rot3CLE.symm.toContinuousLinearMap.contDiff) (fun _ _ => rfl) htp,
            sphereParam_tau hp, ambientOp_comp_rot3Inv e₁ hF' (sphereParam p.1 p.2),
            hP₁_amb hF' hf'_eq hp.1]
        rw [hf_tau, hP2_tau]
      exact ae_eq_zero_of_comp_tau_ae_eq_zero hψ.1 ((h1.2 _ hψ').1 horth')
    · intro horth
      have horth' : ∀ f', SmoothOnSphere f' →
          ∫ p, starRingEnd ℂ (ψ (tau p)) * (P₁ f' p - Complex.I * f' p) ∂sphereMeasure = 0 := by
        intro f' ⟨F', hF', hf'_eq⟩
        let f : ℝ × ℝ → ℂ := fun q => F' (rot3Inv (sphereParam q.1 q.2))
        have hf : SmoothOnSphere f :=
          ⟨fun u => F' (rot3Inv u), hF'.comp rot3CLE.symm.toContinuousLinearMap.contDiff, fun _ _ => rfl⟩
        have h0 := horth f hf
        rw [← integral_sphereMeasure_comp_tau] at h0
        rw [← h0]
        refine integral_congr_ae ?_
        filter_upwards [hU_ae_sphere] with p hp
        have htp := tau_mapsTo_sphereChart hp
        have hf_tau : f (tau p) = f' p := by
          dsimp only [f]; rw [sphereParam_tau hp, hf'_eq p hp.1]; rfl
        have hP2_tau : P₂ f (tau p) = P₁ f' p := by
          rw [hP₂_amb (f := f) (F := fun u => F' (rot3Inv u)) (hF'.comp rot3CLE.symm.toContinuousLinearMap.contDiff) (fun _ _ => rfl) htp,
            sphereParam_tau hp, ambientOp_comp_rot3Inv e₁ hF' (sphereParam p.1 p.2),
            hP₁_amb hF' hf'_eq hp.1]
        rw [hf_tau, hP2_tau]
      exact ae_eq_zero_of_comp_tau_ae_eq_zero hψ.1 ((h1.2 _ hψ').2 horth')

/-! ### Section 4: Main theorem -/

private lemma main_proof :
    ∀ ħ r : ℝ, 0 < ħ → 0 < r →
      IsEssentiallySelfAdjointOnSphere (pX ħ r) ∧
      IsEssentiallySelfAdjointOnSphere (pY ħ r) ∧
      IsEssentiallySelfAdjointOnSphere (pZ ħ r) := by
  intro ħ r hħ hr
  have hZ : IsEssentiallySelfAdjointOnSphere (pZ ħ r) := isEssentiallySelfAdjoint_pZ hħ hr
  have hY : IsEssentiallySelfAdjointOnSphere (pY ħ r) :=
    intertwine_isEssentiallySelfAdjoint (e₁ := (0, 0, 1))
      (fun {_ _} hF hf {_} hp => pZ_eq_ambient hF hf hp)
      (fun {_ _} hF hf {_} hp => pY_eq_ambient hF hf hp) hZ
  have hX : IsEssentiallySelfAdjointOnSphere (pX ħ r) :=
    intertwine_isEssentiallySelfAdjoint (e₁ := (0, 1, 0))
      (fun {_ _} hF hf {_} hp => pY_eq_ambient hF hf hp)
      (fun {_ _} hF hf {_} hp => pX_eq_ambient hF hf hp) hY
  exact ⟨hX, hY, hZ⟩

end OMA.P_mo_37704

theorem oma_root_main_mo_37704 : type_of% @OMA.S_mo_37704.main :=
  OMA.P_mo_37704.main_proof

/-! ## Step mo-37704.R1.H1: a zonal profile `f = F ∘ cos` on the chart is the restriction of the smooth
function `(x, y, z) ↦ F z`, so the root's `p_z` symmetry statement applies. -/

theorem OMA.solution : OMA.R_mo_37704_R1.H1 := by
  intro ħ r hħ hr f g F G hF hG hfe hge
  have hcF : ContDiff ℝ (⊤ : ℕ∞) (fun q : ℝ × ℝ × ℝ => F q.2.2) := by
    first
    | exact hF.comp (contDiff_snd.comp contDiff_snd)
    | exact hF.comp ((contDiff_snd (𝕜 := ℝ)).comp (contDiff_snd (𝕜 := ℝ)))
    | fun_prop
  have hcG : ContDiff ℝ (⊤ : ℕ∞) (fun q : ℝ × ℝ × ℝ => G q.2.2) := by
    first
    | exact hG.comp (contDiff_snd.comp contDiff_snd)
    | exact hG.comp ((contDiff_snd (𝕜 := ℝ)).comp (contDiff_snd (𝕜 := ℝ)))
    | fun_prop
  have hsf : OMA.S_mo_37704.SmoothOnSphere f := by
    refine ⟨fun q : ℝ × ℝ × ℝ => F q.2.2, hcF, ?_⟩
    intro p hp
    first
    | exact hfe p hp
    | (rw [hfe p hp]; rfl)
    | (rw [hfe p hp]; simp only [OMA.S_mo_37704.sphereParam])
  have hsg : OMA.S_mo_37704.SmoothOnSphere g := by
    refine ⟨fun q : ℝ × ℝ × ℝ => G q.2.2, hcG, ?_⟩
    intro p hp
    first
    | exact hge p hp
    | (rw [hge p hp]; rfl)
    | (rw [hge p hp]; simp only [OMA.S_mo_37704.sphereParam])
  exact (oma_root_main_mo_37704 ħ r hħ hr).2.2.1 f g hsf hsg
