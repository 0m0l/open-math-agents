import OMAStatements.S_mo_351757
import Mathlib
open ArithmeticFunction renaming vonMangoldt → 𝒢,vonMangoldt_nonneg → 𝓘,vonMangoldt_apply_prime → 𝕨,LSeriesSummable_vonMangoldt → 𝕩
open ArithmeticFunction.vonMangoldt renaming residueClass → 𝒪,residueClass_nonneg → 𝓉,residueClass_le → 𝓌,eqOn_LFunctionResidueClassAux → 𝔲,continuousOn_LFunctionResidueClassAux → 𝔳
open Complex renaming cpow_def_of_ne_zero → 𝓠,norm_exp → 𝔈,ofReal_log → 𝕒,re → 𝖒,norm_real → 𝖓,norm_ofNat → 𝖔,norm_natCast_cpow_of_pos → 𝖕,norm_mul → 𝖖,norm_div → 𝖗,ext_iff → 𝖘,exp_sub → 𝖙,exp_add → 𝖚,cpow_add → 𝖛
open ENNReal renaming ofReal_lt_top → 𝔖,ofReal → 𝔮,tsum_mul_right → 𝖋,tsum_coe_ne_top_iff_summable_coe → 𝖌,toReal_ofReal → 𝖍,pow_lt_top → 𝖎,ofReal_pow → 𝖏,mul_ne_top → 𝖐,mul_lt_top → 𝖑
open Filter renaming eventually_atTop → 𝓏,tendsto_atTop_atTop → Ī,eventually_all → ī
open Finset renaming mem_filter → 𝒞,range → 𝒥,mem_Icc → 𝒦,univ → 𝒩,card_le_card → 𝒯,Icc → 𝒰,sum_le_sum → 𝒲,Ioc → 𝒶,prod_le_prod → 𝒷,mem_univ → 𝒻,sum_congr → 𝒾,mem_Ioc → 𝓀,mem_range → 𝓁,mem_biUnion → 𝓂,disjoint_left → 𝓅,Ico → 𝓈,prod_nonneg → 𝓓,sum_mul → 𝓖,sum_sub_distrib → 𝓙,singleton_union → 𝓚,prod_pos → 𝓛,mul_sum → 𝓦,mem_image → 𝓩,card_univ → 𝓪,card_biUnion → 𝓭,sum_div → 𝓰,mem_Ico → 𝓱,sum_insert → 𝓲,mem_insert → 𝓳,not_nonempty_iff_eq_empty → 𝓴,sum_const → 𝓺,mem_singleton → 𝓼,card_insert_of_notMem → 𝓿,card_image_of_injOn → 𝔃,card_empty → 𝔅,mem_insert_of_mem → 𝔇,mem_sdiff → 𝔊,prod_ne_zero_iff → 𝔍,sum_add_distrib → 𝔏,mem_insert_self → 𝔐,card_biUnion_le → 𝔑,mem_union_left → 𝔗,range_add_one → 𝔚,card_union_le → 𝔛,sum_nonneg' → 𝔢,eq_empty_iff_forall_notMem → 𝔣,sum_empty → 𝔧,mem_union → 𝔨,card_bij → 𝔫,mem_map → 𝔰,sum_range_by_parts → 𝔴,sum_Ico_succ_top → 𝔷,prod_div_distrib → 𝔸,mem_union_right → 𝔾,dvd_prod_of_mem → 𝕀,sum_range_succ → 𝕂,sum_singleton → 𝕊,filter_subset → 𝕌,prod_lt_prod → 𝕎,induction_on → 𝕏,card_eq_zero → 𝕐,sum_eq_zero → 𝕓,prod_insert → 𝕔,sum_filter → 𝕙,range_zero → 𝕚,prod_const → 𝕛,range_one → 𝕠,mem_sort → 𝕣,card_pos → 𝕤,univ_eq_empty → 𝖞,sum_union → 𝖟,sum_sdiff → Ā,sum_range_sub' → ā,sum_range_sub → Ă,sum_range_add → ă,sum_nonneg → Ą,sum_neg_distrib → ą,sum_lt_sum → Ć,sum_le_sum_of_subset_of_nonneg → ć,sum_eq_single → Ĉ,sum_biUnion → ĉ,sum_Ico_eq_sum_range → Ċ,subset_univ → ċ,subset_insert → Č,sort_nodup → č,sdiff_subset → Ď,range_eq_Ico → ď,prod_univ_sum → Đ,prod_pair → đ,prod_le_one → Ē,prod_inv_distrib → ē,prod_empty → Ĕ,prod_dvd_prod_of_subset → ĕ,prod_coe_sort → Ė,notMem_singleton → ė,min'_mem → Ę,min'_le → ę,mem_image_of_mem → Ě,mem_coe → ě,max'_mem → Ĝ,le_max' → ĝ,image_insert → Ğ,filter_subset_filter → ğ,filter_insert → Ġ,card_union_of_disjoint → ġ,card_singleton → Ģ,card_range → ģ,card_image_of_injective → Ĥ,card_image_le → ĥ,card_filter_add_card_filter_not → Ħ,abs_sum_le_sum_abs → ħ,Ico_disjoint_Ico_consecutive → Ĩ
open Fintype renaming mem_piFinset → 𝒱,piFinset → 𝓧,card_fin → 𝓨,card → 𝕬,equivOfCardEq → 𝖉,card_perm → 𝖊
open Function renaming Injective → 𝒬,support → 𝒸,comp_apply → 𝓔,onFun → 𝓥,uncurry → 𝔤,support_subset_iff → 𝖁,support_mul → 𝖂,support_comp_eq → 𝖃,mem_support → 𝖄,iterate_succ → 𝖅,iterate_one → 𝖆,HasFiniteSupport → 𝖇,Bijective → 𝖈
open List renaming mem_cons → 𝔹,not_mem_nil → 𝕧,nodup_cons → ņ,mem_cons_self → Ň,mem_cons_of_mem → ň
open MeasureTheory renaming integrable_indicator_iff → 𝓋,integrableOn_const → 𝓒,integral_zero → 𝓸,integral_mono → 𝓹,integral_indicator → 𝔘,setIntegral_const → 𝕱,measureReal_def → 𝕲,integral_nonneg → 𝕳,integral_integral_swap → 𝕴,integral_finsetSum → 𝕵,integral_eq_zero_of_ae → 𝕶,integral_deriv_smul_comp_Ioi → 𝕷,integral_Ici_eq_integral_Ioi → 𝕸
open MeasureTheory.Measure renaming pi_pi → 𝔒
open Nat renaming Prime → 𝒵,mem_primeFactors → 𝒿,lt_floor_add_one → 𝓇,le_floor → 𝓍,cast_one → 𝓎,floor_lt → 𝓜,floor_le → 𝓮,cast_add → 𝓯,one_le_iff_ne_zero → 𝓷,factorization_eq_zero_iff → 𝔀,pos_iff_ne_zero → 𝔂,minFac_prime → 𝔓,le_floor_iff → 𝔔,cast_nonneg → 𝔙,minFac_dvd → 𝔜,floor_mono → 𝔞,primeFactors_mul → 𝔟,prod_primeFactors_of_squarefree → 𝔥,add_sub_cancel → 𝔦,cast_sum → 𝔩,floor_natCast → 𝔪,prime_of_mem_primeFactors → 𝔱,le_of_mem_primeFactors → 𝔶,le_of_dvd → 𝕁,zero_le → 𝕖,primeFactors_pow → 𝕗,div_le_div_right → 𝕘,mul_div_cancel' → 𝕞,ceil_lt_add_one → 𝕟,pos_of_ne_zero → 𝕢,lt_succ_of_le → 𝕥,factorial_pos → 𝕦,lt_succ_iff → 𝕮,ceil_le → 𝕽
open Real renaming log → 𝒜,rpow_le_rpow_of_exponent_le → 𝒳,log_pos → 𝒴,log_nonneg → 𝒹,dist_eq → 𝓃,rpow_one → 𝓊,log_le_log → 𝓐,tendsto_log_atTop → 𝓑,norm_eq_abs → 𝓗,log_rpow → 𝓣,log_div → 𝓬,rpow_lt_rpow_of_exponent_lt → 𝓵,continuousAt_log → 𝓻,rpow_sub → 𝓽,rpow_def_of_pos → 𝓾,exp_log → 𝔁,log_le_sub_one_of_pos → 𝔄,rpow_add → 𝔉,hasDerivAt_log → 𝔡,log_lt_log → 𝔯,log_one → 𝕃,log_exp → 𝕄,tendsto_exp_atTop → 𝕆,fourier_deriv → 𝕝,exp_monotone → 𝕡,volume_Ioo → 𝕪,exp_lt_exp → 𝕫,log_mul → 𝕯,sqrt → 𝕾,exp → 𝕿,zero_at_infty_fourier → Į,volume_Ioc → į,tsum_le_of_sum_range_le → İ,tendsto_sqrt_atTop → ı,tendsto_exp_atBot → Ĳ,summable_nat_pow_inv → ĳ,sqrt_div_self' → Ĵ,rpow_pos_of_pos → ĵ,rpow_nonneg → Ķ,rpow_neg → ķ,rpow_natCast → ĸ,rpow_mul → Ĺ,norm_natCast → ĺ,log_zero → Ļ,log_pow → ļ,hasDerivAt_exp → Ľ,fourier_real_eq_integral_exp_smul → ľ,fourier_real_eq → Ŀ,fourier_eq' → ŀ,fourier_eq → Ł,fourierChar_apply → ł,exp_neg → Ń,exp_le_exp → ń,arctan → Ņ
open Set renaming indicator_of_mem → 𝒽,indicator_of_notMem → 𝓆,EqOn → 𝓫,disjoint_left → 𝓶,indicator → 𝔎,InjOn → 𝔭,mem_iUnion → 𝔵,mem_univ → 𝕍,univ → 𝕕,mem_Ioo → 𝕹,mem_Iic → 𝕺,mem_Ici → 𝕻,mem_Icc → 𝕼


-- Wiener-Ikehara & PNT: ported from PrimeNumberTheoremAnd (Apache 2.0) via Erdos969.
namespace h7_WI

section PNTX_Sobolev

open Real Complex MeasureTheory Filter Topology BoundedContinuousFunction SchwartzMap  BigOperators
open scoped ContDiff

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {n : ℕ}

structure CS (n : ℕ) (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] where
  toFun : ℝ → E
  h1 : ContDiff ℝ n toFun
  h2 : HasCompactSupport toFun

theorem CS.ext {n : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {f g : CS n E}
    (h : f.toFun = g.toFun) : f = g := by
  cases f; cases g; cases h; rfl

structure trunc extends (CS 2 ℝ) where
  h3 : (Set.Icc (-1) (1)).indicator 1 ≤ toFun
  h4 : toFun ≤ 𝔎             (Set.Ioo (-2) (2)) 1

structure W1 (n : ℕ) (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] where
  toFun : ℝ → E
  smooth : ContDiff ℝ n toFun
  integrable : ∀ ⦃k⦄, k ≤ n → Integrable (iteratedDeriv k toFun)

abbrev W21 := W1 2 ℂ

section lemmas

noncomputable def funscale {E : Type*} (g : ℝ → E) (R x : ℝ) : E := g (R⁻¹ • x)

lemma contDiff_ofReal : ContDiff ℝ ∞ ofReal := by
  have key x : HasDerivAt ofReal 1 x := hasDerivAt_id x |>.ofReal_comp
  have key' : deriv ofReal = fun _ => 1 := by ext x ; exact (key x).deriv
  refine contDiff_infty_iff_deriv.mpr ⟨fun x => (key x).differentiableAt, ?_⟩
  simpa [key'] using contDiff_const

omit [NormedSpace ℝ E] in
lemma tendsto_funscale {f : ℝ → E} (hf : ContinuousAt f 0) (x : ℝ) :
    Tendsto (fun R => funscale f R x) atTop (𝓝 (f 0)) :=
  hf.tendsto.comp (by simpa using tendsto_inv_atTop_zero.mul_const x)

end lemmas

namespace CS

variable {f : CS n E} {R x v : ℝ}

instance : CoeFun (CS n E) (fun _ => ℝ → E) where coe := CS.toFun

instance : Coe (CS n ℝ) (CS n ℂ) where coe f := ⟨fun x => f x,
  contDiff_ofReal.of_le (mod_cast le_top) |>.comp f.h1, f.h2.comp_left (g := ofReal) rfl⟩

def neg (f : CS n E) : CS n E where
  toFun := -f
  h1 := f.h1.neg
  h2 := by simpa [HasCompactSupport, tsupport] using f.h2

instance : Neg (CS n E) where neg := neg

@[simp] lemma neg_apply {x : ℝ} : (-f) x = - (f x) := rfl

def smul (R : ℝ) (f : CS n E) : CS n E := ⟨R • f, f.h1.const_smul R, f.h2.smul_left⟩

instance : HSMul ℝ (CS n E) (CS n E) where hSMul := smul

@[simp] lemma smul_apply : (R • f) x = R • f x := rfl

lemma continuous (f : CS n E) : Continuous f := f.h1.continuous

noncomputable def deriv (f : CS (n + 1) E) : CS n E where
  toFun := _root_.deriv f
  h1 := (contDiff_succ_iff_deriv.mp f.h1).2.2
  h2 := f.h2.deriv

lemma hasDerivAt (f : CS (n + 1) E) (x : ℝ) : HasDerivAt f (f.deriv x) x :=
  (f.h1.differentiable (by simp)).differentiableAt.hasDerivAt

lemma deriv_smul {f : CS (n + 1) E} : (R • f).deriv = R • f.deriv := by
  refine CS.ext (funext fun x => ?_) ; exact (f.hasDerivAt x |>.const_smul R).deriv

noncomputable def scale (g : CS n E) (R : ℝ) : CS n E := by
  by_cases h : R = 0
  · exact ⟨0, contDiff_const, by simp [HasCompactSupport, tsupport]⟩
  · refine ⟨fun x => funscale g R x, ?_, ?_⟩
    · exact g.h1.comp (contDiff_const_smul R⁻¹)
    · exact g.h2.comp_smul (inv_ne_zero h)

lemma deriv_scale {f : CS (n + 1) E} : (f.scale R).deriv = R⁻¹ • f.deriv.scale R := by
  refine CS.ext (funext fun v => ?_) ; by_cases hR : R = 0
  · simp [hR, scale, deriv]
  · simp only [scale, hR, ↓reduceDIte, smul_apply]
    exact ((f.hasDerivAt (R⁻¹ • v)).scomp v
      (by simpa using! (hasDerivAt_id v).const_smul R⁻¹)).deriv

lemma deriv_scale' {f : CS (n + 1) E} :
    (f.scale R).deriv v = R⁻¹ • f.deriv (R⁻¹ • v) := by
  rw [deriv_scale, smul_apply]
  by_cases hR : R = 0 <;> simp [hR, scale, funscale]

lemma hasDerivAt_scale (f : CS (n + 1) E) (R x : ℝ) :
    HasDerivAt (f.scale R) (R⁻¹ • _root_.deriv f (R⁻¹ • x)) x := by
  convert hasDerivAt (f.scale R) x ; rw [deriv_scale'] ; rfl

lemma tendsto_scale (f : CS n E) (x : ℝ) : Tendsto (fun R => f.scale R x) atTop (𝓝 (f 0)) := by
  apply (tendsto_funscale f.continuous.continuousAt x).congr'
  filter_upwards [eventually_ne_atTop 0] with R hR ; simp [scale, hR]

lemma bounded : ∃ C, ∀ v, ‖f v‖ ≤ C := by
  obtain ⟨x, hx⟩ :=
    (continuous_norm.comp f.continuous).exists_forall_ge_of_hasCompactSupport f.h2.norm
  exact ⟨_, hx⟩

end CS

namespace trunc

instance : CoeFun trunc (fun _ => ℝ → ℝ) where coe f := f.toFun

instance : Coe trunc (CS 2 ℝ) where coe := trunc.toCS

lemma nonneg (g : trunc) (x : ℝ) : 0 ≤ g x := (Set.indicator_nonneg (by simp) x).trans (g.h3 x)

lemma le_one (g : trunc) (x : ℝ) : g x ≤ 1 :=
  (g.h4 x).trans <| Set.indicator_le_self' (by simp) x

lemma zero (g : trunc) : g =ᶠ[𝓝 0] 1 := by
  have : Set.Icc (-1) 1 ∈ 𝓝 (0 : ℝ) := by apply Icc_mem_nhds <;> linarith
  exact eventually_of_mem this (fun x hx => le_antisymm (g.le_one x) (by simpa [hx] using g.h3 x))

@[simp] lemma zero_at {g : trunc} : g 0 = 1 := g.zero.eq_of_nhds

end trunc

namespace W1

instance : CoeFun (W1 n E) (fun _ => ℝ → E) where coe := W1.toFun

lemma continuous (f : W1 n E) : Continuous f := f.smooth.continuous

lemma differentiable (f : W1 (n + 1) E) : Differentiable ℝ f :=
  f.smooth.differentiable (by simp)

lemma iteratedDeriv_sub {f g : ℝ → E} (hf : ContDiff ℝ n f) (hg : ContDiff ℝ n g) :
    iteratedDeriv n (f - g) = iteratedDeriv n f - iteratedDeriv n g := by
  induction n generalizing f g with
  | zero => rfl
  | succ n ih =>
    have hf' : ContDiff ℝ n (deriv f) := hf.iterate_deriv' n 1
    have hg' : ContDiff ℝ n (deriv g) := hg.iterate_deriv' n 1
    have hfg : deriv (f - g) = deriv f - deriv g := by
      ext x ; apply deriv_sub
      · exact (hf.differentiable (by simp)).differentiableAt
      · exact (hg.differentiable (by simp)).differentiableAt
    simp_rw [iteratedDeriv_succ', ← ih hf' hg', hfg]

noncomputable def deriv (f : W1 (n + 1) E) : W1 n E where
  toFun := _root_.deriv f
  smooth := contDiff_succ_iff_deriv.mp f.smooth |>.2.2
  integrable k hk := by
    simpa [iteratedDeriv_succ'] using f.integrable (Nat.succ_le_succ hk)

lemma hasDerivAt (f : W1 (n + 1) E) (x : ℝ) : HasDerivAt f (f.deriv x) x :=
  f.differentiable.differentiableAt.hasDerivAt

def sub (f g : W1 n E) : W1 n E where
  toFun := f - g
  smooth := f.smooth.sub g.smooth
  integrable k hk := by
    have hf : ContDiff ℝ k f := f.smooth.of_le (by simp [hk])
    have hg : ContDiff ℝ k g := g.smooth.of_le (by simp [hk])
    simpa [iteratedDeriv_sub hf hg] using (f.integrable hk).sub (g.integrable hk)

instance : Sub (W1 n E) where sub := sub

lemma integrable_iteratedDeriv_Schwarz {f : 𝓢(ℝ, ℂ)} : Integrable (iteratedDeriv n f) := by
  induction n generalizing f with
  | zero => exact f.integrable
  | succ n ih => simpa [iteratedDeriv_succ'] using! ih (f := SchwartzMap.derivCLM ℝ ℂ f)

noncomputable def of_Schwartz (f : 𝓢(ℝ, ℂ)) : W1 n ℂ where
  toFun := f
  smooth := f.smooth n
  integrable _ _ := integrable_iteratedDeriv_Schwarz

end W1

namespace W21

variable {f : W21}

noncomputable def norm (f : ℝ → ℂ) : ℝ :=
    (∫ v, ‖f v‖) + (4 * π ^ 2)⁻¹ * (∫ v, ‖deriv (deriv f) v‖)

lemma norm_nonneg {f : ℝ → ℂ} : 0 ≤ norm f :=
  add_nonneg (integral_nonneg (fun t => by simp))
    (mul_nonneg (by positivity) (integral_nonneg (fun t => by simp)))

noncomputable instance : Norm W21 where norm := norm ∘ W1.toFun

noncomputable instance : Coe 𝓢(ℝ, ℂ) W21 where coe := W1.of_Schwartz

def ofCS2 (f : CS 2 ℂ) : W21 := by
  refine ⟨f, f.h1, fun k hk => ?_⟩ ; match k with
  | 0 => exact f.h1.continuous.integrable_of_hasCompactSupport f.h2
  | 1 => simpa using (f.h1.continuous_deriv one_le_two).integrable_of_hasCompactSupport f.h2.deriv
  | 2 => simpa [iteratedDeriv_succ] using
    (f.h1.iterate_deriv' 0 2).continuous.integrable_of_hasCompactSupport f.h2.deriv.deriv

instance : Coe (CS 2 ℂ) W21 where coe := ofCS2

instance : HMul (CS 2 ℂ) W21 (CS 2 ℂ) where
  hMul g f := ⟨g * f, g.h1.mul f.smooth, g.h2.mul_right⟩

instance : HMul (CS 2 ℝ) W21 (CS 2 ℂ) where hMul g f := (g : CS 2 ℂ) * f

lemma hf (f : W21) : Integrable f := f.integrable zero_le_two

lemma hf' (f : W21) : Integrable (deriv f) := by
  simpa [iteratedDeriv_succ] using f.integrable one_le_two

lemma hf'' (f : W21) : Integrable (deriv (deriv f))  := by
  simpa [iteratedDeriv_succ] using f.integrable le_rfl

end W21

theorem W21_approximation (f : W21) (g : trunc) :
    Tendsto (fun R => ‖f - (g.scale R * f : W21)‖) atTop (𝓝 0) := by

  let f' := f.deriv
  let f'' := f'.deriv
  let g' := (g : CS 2 ℝ).deriv
  let g'' := g'.deriv
  let h R v := 1 - g.scale R v
  let h' R := - (g.scale R).deriv
  let h'' R := - (g.scale R).deriv.deriv

  have ch {R} : Continuous (fun v => (h R v : ℂ)) :=
    continuous_ofReal.comp <| continuous_const.sub (CS.continuous _)
  have ch' {R} : Continuous (fun v => (h' R v : ℂ)) := continuous_ofReal.comp (CS.continuous _)
  have ch'' {R} : Continuous (fun v => (h'' R v : ℂ)) := continuous_ofReal.comp (CS.continuous _)
  have dh R v : HasDerivAt (h R) (h' R v) v := by
    convert! CS.hasDerivAt_scale (g : CS 2 ℝ) R v |>.const_sub 1 using 1
    simp [h', CS.deriv_scale', show g.deriv.toFun = deriv g.toFun from rfl]
  have dh' R v : HasDerivAt (h' R) (h'' R v) v := ((g.scale R).deriv.hasDerivAt v).neg
  have hh1 R v : |h R v| ≤ 1 := by
    by_cases hR : R = 0 <;>
      simp only [CS.scale, funscale, smul_eq_mul, hR, ↓reduceDIte, Pi.zero_apply, sub_zero,
        abs_one, le_refl, h]
    rw [abs_le] ; constructor <;>
    linarith [g.le_one (R⁻¹ * v), g.nonneg (R⁻¹ * v)]
  have vR v : Tendsto (fun R : ℝ => v * R⁻¹) atTop (𝓝 0) := by
    simpa using tendsto_inv_atTop_zero.const_mul v

  convert_to Tendsto (fun R => W21.norm (fun v => h R v * f v)) atTop (𝓝 0)
  · ext R ; change W21.norm _ = _ ; congr ; ext v ; simp [h, sub_mul] ; rfl
  rw [show (0 : ℝ) = 0 + ((4 * π ^ 2)⁻¹ : ℝ) * 0 by simp]
  refine Tendsto.add ?_ (Tendsto.const_mul _ ?_)

  · let F R v := ‖h R v * f v‖
    have eh v : ∀ᶠ R in atTop, h R v = 0 := by
      filter_upwards [(vR v).eventually g.zero, eventually_ne_atTop 0] with R hR hR'
      simp [h, hR, CS.scale, hR', funscale, mul_comm R⁻¹]
    have e1 : ∀ᶠ (n : ℝ) in atTop, AEStronglyMeasurable (F n) volume := by
      apply Eventually.of_forall ; intro R
      exact (ch.mul f.continuous).norm.aestronglyMeasurable
    have e2 : ∀ᶠ (n : ℝ) in atTop, ∀ᵐ (a : ℝ), ‖F n a‖ ≤ ‖f a‖ := by
      apply Eventually.of_forall ; intro R
      apply Eventually.of_forall ; intro v
      simpa [F] using mul_le_mul (hh1 R v) le_rfl (by simp) zero_le_one
    have e4 : ∀ᵐ (a : ℝ), Tendsto (fun n ↦ F n a) atTop (𝓝 0) := by
      apply Eventually.of_forall ; intro v
      apply tendsto_nhds_of_eventually_eq ; filter_upwards [eh v] with R hR ; simp [F, hR]
    simpa [F] using tendsto_integral_filter_of_dominated_convergence _ e1 e2 f.hf.norm e4

  · let F R v := ‖h'' R v * f v + 2 * h' R v * f' v + h R v * f'' v‖
    convert_to Tendsto (fun R ↦ ∫ (v : ℝ), F R v) atTop (𝓝 0)
    · have this R v :
        deriv (deriv (fun v => h R v * f v)) v =
          h'' R v * f v + 2 * h' R v * f' v + h R v * f'' v := by
        have df v : HasDerivAt f (f' v) v := f.hasDerivAt v
        have df' v : HasDerivAt f' (f'' v) v := f'.hasDerivAt v
        have l3 v : HasDerivAt (fun v => h R v * f v) (h' R v * f v + h R v * f' v) v :=
          (dh R v).ofReal_comp.mul (df v)
        have l5 : HasDerivAt (fun v => h' R v * f v) (h'' R v * f v + h' R v * f' v) v :=
          (dh' R v).ofReal_comp.mul (df v)
        have l7 : HasDerivAt (fun v => h R v * f' v) (h' R v * f' v + h R v * f'' v) v :=
          (dh R v).ofReal_comp.mul (df' v)
        have d1 : deriv (fun v => h R v * f v) = fun v => h' R v * f v + h R v * f' v :=
          funext (fun v => (l3 v).deriv)
        rw [d1] ; convert! (l5.add l7).deriv using 1 ; ring
      simp_rw [this, F]

    obtain ⟨c1, mg'⟩ := g'.bounded
    obtain ⟨c2, mg''⟩ := g''.bounded
    let bound v := c2 * ‖f v‖ + 2 * c1 * ‖f' v‖ + ‖f'' v‖
    have e1 : ∀ᶠ (n : ℝ) in atTop, AEStronglyMeasurable (F n) volume := by
      apply Eventually.of_forall ; intro R ; apply (Continuous.norm ?_).aestronglyMeasurable
      exact ((ch''.mul f.continuous).add ((continuous_const.mul ch').mul f.deriv.continuous)).add
        (ch.mul f.deriv.deriv.continuous)
    have e2 : ∀ᶠ R in atTop, ∀ᵐ (a : ℝ), ‖F R a‖ ≤ bound a := by
      have hc1 : ∀ᶠ R in atTop, ∀ v, |h' R v| ≤ c1 := by
        filter_upwards [eventually_ge_atTop 1] with R hR v
        have hR' : R ≠ 0 := by linarith
        have : 0 ≤ R := by linarith
        simp only [CS.deriv_scale, CS.neg_apply, CS.smul_apply, smul_eq_mul, abs_neg, abs_mul,
          abs_inv, abs_eq_self.mpr this, ge_iff_le, h']
        simp only [CS.scale, hR', ↓reduceDIte, funscale, smul_eq_mul]
        convert_to _ ≤ c1 * 1
        · simp
        · rw [mul_comm]
          apply mul_le_mul (mg' _)
            (inv_le_of_inv_le₀ (by linarith) (by simpa using hR)) (by positivity)
          exact (abs_nonneg _).trans (mg' 0)
      have hc2 : ∀ᶠ R in atTop, ∀ v, |h'' R v| ≤ c2 := by
        filter_upwards [eventually_ge_atTop 1] with R hR v
        have e1 : 0 ≤ R := by linarith
        have e2 : R⁻¹ ≤ 1 := inv_le_of_inv_le₀ (by linarith) (by simpa using hR)
        have e3 : R ≠ 0 := by linarith
        simp only [CS.deriv_scale, CS.deriv_smul, CS.neg_apply, CS.smul_apply, smul_eq_mul, abs_neg,
          abs_mul, abs_inv, abs_eq_self.mpr e1, ge_iff_le, h'']
        convert_to _ ≤ 1 * (1 * c2)
        · simp
        apply mul_le_mul e2 ?_ (by positivity) zero_le_one
        apply mul_le_mul e2 ?_ (by positivity) zero_le_one
        simp only [CS.scale, e3, ↓reduceDIte, funscale, smul_eq_mul] ; apply mg''
      filter_upwards [hc1, hc2] with R hc1 hc2
      apply Eventually.of_forall ; intro v ; specialize hc1 v ; specialize hc2 v
      simp only [F, bound, norm_norm]
      refine (norm_add_le _ _).trans ?_ ; apply add_le_add
      · refine (norm_add_le _ _).trans ?_ ; apply add_le_add <;> simp only [𝖖               ,
        𝖔                 , norm_real, norm_eq_abs] <;> gcongr
      · simpa using mul_le_mul (hh1 R v) le_rfl (by simp) zero_le_one
    have e3 : Integrable bound volume :=
      (((f.hf.norm).const_mul _).add ((f.hf'.norm).const_mul _)).add f.hf''.norm
    have e4 : ∀ᵐ (a : ℝ), Tendsto (fun n ↦ F n a) atTop (𝓝 0) := by
      apply Eventually.of_forall ; intro v
      have evg' : g' =ᶠ[𝓝 0] 0 := by convert! ← g.zero.deriv ; exact deriv_const' _
      have evg'' : g'' =ᶠ[𝓝 0] 0 := by convert! ← evg'.deriv ; exact deriv_const' _
      refine tendsto_norm_zero.comp <| (ZeroAtFilter.add ?_ ?_).add ?_
      · have eh'' v : ∀ᶠ R in atTop, h'' R v = 0 := by
          filter_upwards [(vR v).eventually evg'', eventually_ne_atTop 0] with R hR hR'
          simp only [CS.deriv_scale, CS.deriv_smul, CS.neg_apply, CS.smul_apply, smul_eq_mul,
            neg_eq_zero, mul_eq_zero, inv_eq_zero, hR', false_or, h'']
          simp only [CS.scale, hR', ↓reduceDIte, funscale, smul_eq_mul, mul_comm R⁻¹]
          exact hR
        apply tendsto_nhds_of_eventually_eq
        filter_upwards [eh'' v] with R hR ; simp [hR]
      · have eh' v : ∀ᶠ R in atTop, h' R v = 0 := by
          filter_upwards [(vR v).eventually evg'] with R hR
          simp [g'] at hR
          simp [h', CS.deriv_scale', mul_comm R⁻¹, hR]
        apply tendsto_nhds_of_eventually_eq
        filter_upwards [eh' v] with R hR ; simp [hR]
      · simpa [h] using! ((g.tendsto_scale v).const_sub 1).ofReal.mul tendsto_const_nhds
    simpa [F] using tendsto_integral_filter_of_dominated_convergence bound e1 e2 e3 e4

end PNTX_Sobolev

section PNTX_Fourier

open FourierTransform Real Complex MeasureTheory Filter Topology BoundedContinuousFunction
  SchwartzMap VectorFourier BigOperators

local instance {E : Type*} : Coe (E → ℝ) (E → ℂ) := ⟨fun f n => f n⟩

section lemmas

@[simp]
theorem nnnorm_eq_of_mem_circle (z : Circle) : ‖z.val‖₊ = 1 :=
  NNReal.coe_eq_one.mp (by simp [Circle.norm_coe])

@[simp]
theorem nnnorm_circle_smul (z : Circle) (s : ℂ) : ‖z • s‖₊ = ‖s‖₊ := by
  simp [show z • s = z.val * s from rfl]

@[simp] lemma F_neg {f : ℝ → ℂ} {u : ℝ} : 𝓕 (fun x => -f x) u = - 𝓕 f u := by
  simp [fourier_eq, integral_neg]

@[simp] lemma F_add {f g : ℝ → ℂ} (hf : Integrable f) (hg : Integrable g) (x : ℝ) :
    𝓕 (fun x => f x + g x) x = 𝓕 f x + 𝓕 g x := by
  have : Continuous fun p : ℝ × ℝ ↦ ((innerₗ ℝ) p.1) p.2 := continuous_inner
  have := fourierIntegral_add continuous_fourierChar this hf hg
  exact congr_fun this x

@[simp] lemma F_sub {f g : ℝ → ℂ} (hf : Integrable f) (hg : Integrable g) (x : ℝ) :
    𝓕 (fun x => f x - g x) x = 𝓕 f x - 𝓕 g x := by
  simpa [sub_eq_add_neg, Pi.neg_def] using F_add hf hg.neg x

@[simp] lemma F_mul {f : ℝ → ℂ} {c : ℂ} {u : ℝ} :
    𝓕 (fun x => c * f x) u = c * 𝓕 f u := by
  exact congr_fun (VectorFourier.fourierIntegral_const_smul 𝐞 _ _ f c) u

end lemmas

theorem fourierIntegral_self_add_deriv_deriv (f : W21) (u : ℝ) :
    (1 + u ^ 2) * 𝓕 (f : ℝ → ℂ) u =
      𝓕 (fun u : ℝ => (f u - (1 / (4 * π ^ 2)) * deriv^[2] f u : ℂ)) u := by
  have l1 : Integrable (fun x => (((π : ℂ) ^ 2)⁻¹ * 4⁻¹) * deriv (deriv f) x) := by
    apply Integrable.const_mul ; simpa [iteratedDeriv_succ] using f.integrable le_rfl
  have l4 : Differentiable ℝ f := f.differentiable
  have l5 : Differentiable ℝ (deriv f) := f.deriv.differentiable
  simp [f.hf, l1, add_mul, 𝕝                  f.hf' l5 f.hf'', 𝕝                  f.hf l4 f.hf']
  field_simp [pi_ne_zero] ; ring_nf ; simp

end PNTX_Fourier

section PNTX_Smooth

open MeasureTheory Set Real
open scoped ContDiff

lemma smooth_urysohn_support_Ioo {a b c d : ℝ} (h1 : a < b) (h3 : c < d) :
    ∃ Ψ : ℝ → ℝ, (ContDiff ℝ ∞ Ψ) ∧ (HasCompactSupport Ψ) ∧
    𝔎             (Set.Icc b c) 1 ≤ Ψ ∧ Ψ ≤ 𝔎             (Set.Ioo a d) 1 ∧
    (𝒸                Ψ = Set.Ioo a d) := by
  have := exists_contMDiff_zero_iff_one_iff_of_isClosed (n := ⊤)
    (modelWithCornersSelf ℝ ℝ) (s := Set.Iic a ∪ Set.Ici d) (t := Set.Icc b c)
    (IsClosed.union isClosed_Iic isClosed_Ici) isClosed_Icc
    (by
      simp_rw [Set.disjoint_union_left, Set.disjoint_iff, Set.subset_def,
        Set.mem_inter_iff, 𝕺          , 𝕼          , Set.mem_empty_iff_false,
        and_imp, imp_false, not_le, 𝕻          ]
      constructor <;> intros <;> linarith)
  obtain ⟨Ψ, hΨSmooth, hΨrange, hΨ0, hΨ1⟩ := this
  simp only [Set.mem_union, 𝕺          , 𝕻          , 𝕼          ] at *
  use Ψ
  simp only [range_subset_iff, mem_Icc] at hΨrange
  refine ⟨ContMDiff.contDiff hΨSmooth, ?_, ?_, ?_, ?_⟩
  · apply HasCompactSupport.of_support_subset_isCompact (K := Set.Icc a d) isCompact_Icc
    simp only [𝖁                          , ne_eq, mem_Icc, ← hΨ0, not_or]
    bound
  · apply Set.indicator_le'
    · intro x hx
      rw [hΨ1 x |>.mp, Pi.one_apply]
      simpa using hx
    · exact fun x _ ↦ (hΨrange x).1
  · intro x
    apply Set.le_indicator_apply
    · exact fun _ ↦ (hΨrange x).2
    · intro hx
      rw [← hΨ0 x |>.mp]
      simpa [-not_and, mem_Ioo, not_and_or, not_lt] using hx
  · ext x
    simp only [𝖄                   , ne_eq, mem_Ioo, ← hΨ0, not_or, not_le]

end PNTX_Smooth

section PNTX_Wiener

open Real BigOperators ArithmeticFunction MeasureTheory Filter Set FourierTransform LSeries
  Asymptotics SchwartzMap
open Complex hiding log
open scoped Topology
open scoped ContDiff
open scoped ComplexConjugate

variable {n : ℕ} {A a b c d u x y t σ' : ℝ} {ψ Ψ : ℝ → ℂ} {F G : ℂ → ℂ} {f : ℕ → ℂ} {𝕜 : Type}
  [RCLike 𝕜]

theorem isBigO_natCast {f g : ℝ → ℝ} (h : f =O[atTop] g) :
    (fun n : ℕ => f n) =O[atTop] fun n : ℕ => g n :=
  h.comp_tendsto tendsto_natCast_atTop_atTop

noncomputable
def nterm (f : ℕ → ℂ) (σ' : ℝ) (n : ℕ) : ℝ := if n = 0 then 0 else ‖f n‖ / n ^ σ'

lemma nterm_eq_norm_term {f : ℕ → ℂ} : nterm f σ' n = ‖term f σ' n‖ := by
  by_cases h : n = 0 <;> simp [nterm, term, h]

theorem norm_term_eq_nterm_re (s : ℂ) :
    ‖term f s n‖ = nterm f (s.re) n := by
  simp only [nterm, term, apply_ite (‖·‖), norm_zero, norm_div]
  apply ite_congr rfl (fun _ ↦ rfl)
  intro h
  congr
  refine norm_natCast_cpow_of_pos (by omega) s

lemma hf_coe1 (hf : ∀ (σ' : ℝ), 1 < σ' → Summable (nterm f σ')) (hσ : 1 < σ') :
    ∑' i, (‖term f σ' i‖₊ : ENNReal) ≠ ⊤ := by
  simp_rw [𝖌                                       , ← norm_toNNReal]
  norm_cast
  apply Summable.toNNReal
  convert hf σ' hσ with i
  simp [nterm_eq_norm_term]

scoped instance instMeasurableSpace : MeasurableSpace Circle :=
  inferInstanceAs <| MeasurableSpace <| Subtype _
scoped instance instBorelSpace : BorelSpace Circle :=
  inferInstanceAs <| BorelSpace <| Subtype (· ∈ Metric.sphere (0 : ℂ) 1)

lemma first_fourier_aux1 (hψ : AEMeasurable ψ) {x : ℝ} (n : ℕ) : AEMeasurable fun (u : ℝ) ↦
    (‖fourierChar (-(u * ((1 : ℝ) / ((2 : ℝ) * π) * (n / x).log))) • ψ u‖ₑ : ENNReal) := by
  fun_prop

lemma first_fourier_aux2a :
    (2 : ℂ) * π * -(y * (1 / (2 * π) * 𝒜        ((n) / x))) = -(y * ((n) / x).log) := by
  calc
    _ = -(y * (((2 : ℂ) * π) / (2 * π) * 𝒜        ((n) / x))) := by ring
    _ = _ := by rw [div_self (by norm_num), one_mul]

lemma first_fourier_aux2 (hx : 0 < x) (n : ℕ) :
    term f σ' n * 𝐞 (-(y * (1 / (2 * π) * 𝒜        (n / x)))) • ψ y =
    term f (σ' + y * I) n • (ψ y * x ^ (y * I)) := by
  by_cases hn : n = 0
  · simp [term, hn]
  simp only [term, hn, ↓reduceIte]
  calc
    _ = (f n * (cexp ((2 * π * -(y * (1 / (2 * π) * 𝒜        (n / x)))) * I) /
        ↑((n : ℝ) ^ σ'))) • ψ y := by
      rw [Circle.smul_def, fourierChar_apply, ofReal_cpow (by norm_num)]
      simp only [one_div, mul_inv_rev, mul_neg, ofReal_neg, ofReal_mul, ofReal_ofNat, ofReal_inv,
        neg_mul, smul_eq_mul, ofReal_natCast]
      ring
    _ = (f n * (x ^ (y * I) / n ^ (σ' + y * I))) • ψ y := by
      congr 2
      have l1 : 0 < (n : ℝ) := by simpa using 𝔂.mpr                   hn
      have l2 : (x : ℂ) ≠ 0 := by simp [hx.ne.symm]
      have l3 : (n : ℂ) ≠ 0 := by simp [hn]
      rw [𝓾                    l1, 𝓠                           l2, 𝓠                           l3]
      push_cast
      simp_rw [← 𝖙              ]
      congr 1
      rw [first_fourier_aux2a, 𝓬            l1.ne.symm hx.ne.symm]
      push_cast
      rw [𝕒                  hx.le]
      ring
    _ = _ := by simp ; group

lemma first_fourier (hf : ∀ (σ' : ℝ), 1 < σ' → Summable (nterm f σ'))
    (hsupp : Integrable ψ) (hx : 0 < x) (hσ : 1 < σ') :
    ∑' n : ℕ, term f σ' n * (𝓕 (ψ : ℝ → ℂ) (1 / (2 * π) * log (n / x))) =
    ∫ t : ℝ, LSeries f (σ' + t * I) * ψ t * x ^ (t * I) := by

  calc
    _ = ∑' n, term f σ' n * ∫ (v : ℝ), 𝐞 (-(v * ((1 : ℝ) /
        ((2 : ℝ) * π) * 𝒜        (n / x)))) • ψ v := by
      simp only [Ł              ]
      simp only [one_div, mul_inv_rev, RCLike.inner_apply', conj_trivial]
    _ = ∑' n, ∫ (v : ℝ), term f σ' n * 𝐞 (-(v * ((1 : ℝ) /
        ((2 : ℝ) * π) * 𝒜        (n / x)))) • ψ v := by
      simp [integral_const_mul]
    _ = ∫ (v : ℝ), ∑' n, term f σ' n * 𝐞 (-(v * ((1 : ℝ) /
        ((2 : ℝ) * π) * 𝒜        (n / x)))) • ψ v := by
      refine (integral_tsum ?_ ?_).symm
      · refine fun _ ↦ AEMeasurable.aestronglyMeasurable ?_
        have := hsupp.aemeasurable
        fun_prop
      · simp only [enorm_mul]
        simp_rw [lintegral_const_mul'' _ (first_fourier_aux1 hsupp.aemeasurable _)]
        calc
          _ = (∑' (i : ℕ), ‖term f σ' i‖ₑ) * ∫⁻ (a : ℝ), ‖ψ a‖ₑ ∂volume := by
            simp [𝖋                     , enorm_eq_nnnorm]
          _ ≠ ⊤ := 𝖐                  (hf_coe1 hf hσ)
            (ne_top_of_lt hsupp.2)
    _ = _ := by
      congr 1; ext y
      simp_rw [mul_assoc (LSeries _ _), ← smul_eq_mul (a := (LSeries _ _)), LSeries]
      rw [← Summable.tsum_smul_const]
      · simp_rw [first_fourier_aux2 hx]
      · apply Summable.of_norm
        convert hf σ' hσ with n
        rw [norm_term_eq_nterm_re]
        simp

lemma second_fourier_integrable_aux1a (hσ : 1 < σ') :
    IntegrableOn (fun (x : ℝ) ↦ cexp (-((x : ℂ) * ((σ' : ℂ) - 1)))) (Ici (-𝒜        x)) := by
  norm_cast
  suffices IntegrableOn (fun (x : ℝ) ↦ (rexp (-(x * (σ' - 1))))) (Ici (-x.log)) _ from this.ofReal
  simp_rw [fun (a x : ℝ) ↦ (by ring : -(x * a) = -a * x)]
  rw [integrableOn_Ici_iff_integrableOn_Ioi]
  apply exp_neg_integrableOn_Ioi
  linarith

lemma second_fourier_integrable_aux1 (hcont : Measurable ψ) (hsupp : Integrable ψ) (hσ : 1 < σ') :
    let ν : Measure (ℝ × ℝ) := (volume.restrict (Ici (-𝒜        x))).prod volume
    Integrable (𝔤                fun (u : ℝ) (a : ℝ) ↦ ((rexp (-u * (σ' - 1))) : ℂ) •
    (𝐞 (Multiplicative.ofAdd (-(a * (u / (2 * π))))) : ℂ) • ψ a) ν := by
  intro ν
  constructor
  · apply Measurable.aestronglyMeasurable
    change Measurable (𝔤                fun (u : ℝ) (a : ℝ) ↦ ((rexp (-u * (σ' - 1))) : ℂ) •
      (𝐞 (-(a * (u / (2 * π)))) : ℂ) • ψ a)
    simp only [neg_mul, ofReal_exp, ofReal_neg, ofReal_mul, ofReal_sub, ofReal_one, smul_eq_mul]
    fun_prop
  · let f1 : ℝ → ENNReal := fun a1 ↦ ‖cexp (-(↑a1 * (↑σ' - 1)))‖ₑ
    let f2 : ℝ → ENNReal := fun a2 ↦ ‖ψ a2‖ₑ
    suffices ∫⁻ (a : ℝ × ℝ), f1 a.1 * f2 a.2 ∂ν < ⊤ by
      simpa [hasFiniteIntegral_iff_enorm, enorm_eq_nnnorm, 𝔤               ]
    refine (lintegral_prod_mul ?_ ?_).trans_lt ?_ <;> try fun_prop
    exact 𝖑                  (second_fourier_integrable_aux1a hσ).2 hsupp.2

lemma second_fourier_integrable_aux2 (hσ : 1 < σ') :
    IntegrableOn (fun (u : ℝ) ↦ cexp ((1 - ↑σ' - ↑t * I) * ↑u)) (Ioi (-𝒜        x)) := by
  refine (integrable_norm_iff (Measurable.aestronglyMeasurable <| by fun_prop)).mp ?_
  suffices IntegrableOn (fun a ↦ rexp (-(σ' - 1) * a)) (Ioi (-x.log)) _ by simpa [𝔈               ]
  apply exp_neg_integrableOn_Ioi
  linarith

lemma second_fourier_aux (hx : 0 < x) :
    -(cexp (-((1 - ↑σ' - ↑t * I) * ↑(𝒜        x))) / (1 - ↑σ' - ↑t * I)) =
    ↑(x ^ (σ' - 1)) * (↑σ' + ↑t * I - 1)⁻¹ * ↑x ^ (↑t * I) := by
  calc
    _ = cexp (↑(𝒜        x) * ((↑σ' - 1) + ↑t * I)) * (↑σ' + ↑t * I - 1)⁻¹ := by
      rw [← div_neg]; ring_nf
    _ = (x ^ ((↑σ' - 1) + ↑t * I)) * (↑σ' + ↑t * I - 1)⁻¹ := by
      rw [𝓠                           (ofReal_ne_zero.mpr (ne_of_gt hx)), 𝕒                  hx.le]
    _ = (x ^ ((σ' : ℂ) - 1)) * (x ^ (↑t * I)) * (↑σ' + ↑t * I - 1)⁻¹ := by
      rw [𝖛                _ _ (ofReal_ne_zero.mpr (ne_of_gt hx))]
    _ = _ := by rw [ofReal_cpow hx.le]; push_cast; ring

lemma second_fourier (hcont : Measurable ψ) (hsupp : Integrable ψ)
    {x σ' : ℝ} (hx : 0 < x) (hσ : 1 < σ') :
    ∫ u in Ici (-log x), 𝕿        (-u * (σ' - 1)) * 𝓕 (ψ : ℝ → ℂ) (u / (2 * π)) =
    (x^(σ' - 1) : ℝ) * ∫ t, (1 / (σ' + t * I - 1)) * ψ t * x^(t * I) ∂ volume := by

  conv in ↑(rexp _) * _ => { rw [Ŀ                   , ← smul_eq_mul, ← integral_smul] }
  rw [𝕴                                   ]
  swap
  · exact second_fourier_integrable_aux1 hcont hsupp hσ
  rw [← integral_const_mul]
  congr 1; ext t
  simp only [Circle.smul_def, ł                     , smul_eq_mul]
  rw [fun (a b d : ℂ) ↦ show a * (b * (ψ t) * d) = (a * b * d) * ψ t by ring]
  simp_rw [← mul_assoc]
  rw [integral_mul_const]
  congr 1
  push_cast
  simp_rw [← 𝖚              ]
  have (u : ℝ) :
      -↑u * (↑σ' - 1) + 2 * ↑π * -(↑t * (↑u / (2 * ↑π))) * I = (1 - σ' - t * I) * u := calc
    _ = -↑u * (↑σ' - 1) + (2 * ↑π) / (2 * ↑π) * -(↑t * ↑u) * I := by ring
    _ = -↑u * (↑σ' - 1) + 1 * -(↑t * ↑u) * I := by rw [div_self (by norm_num)]
    _ = _ := by ring
  simp_rw [this]
  let c : ℂ := (1 - ↑σ' - ↑t * I)
  have : c ≠ 0 := by simp [𝖘              , c, sub_ne_zero.mpr hσ.ne]
  let f' (u : ℝ) := cexp (c * u)
  let f := fun (u : ℝ) ↦ (f' u) / c
  have hderiv : ∀ u ∈ Ici (-𝒜        x), HasDerivAt f (f' u) u := by
    intro u _
    rw [show f' u = cexp (c * u) * (c * 1) / c by simp only [f']; field_simp]
    exact (hasDerivAt_id' u).ofReal_comp.const_mul c |>.cexp.div_const c
  have hf : Tendsto f atTop (𝓝 0) := by
    apply tendsto_zero_iff_norm_tendsto_zero.mpr
    suffices Tendsto (fun (x : ℝ) ↦ ‖cexp (c * ↑x)‖ / ‖c‖) atTop (𝓝 (0 / ‖c‖)) by
      simpa [f, f'] using this
    apply Filter.Tendsto.div_const
    suffices Tendsto (· * (1 - σ')) atTop atBot by simpa [𝔈               , mul_comm (1 - σ'), c]
    exact Tendsto.atTop_mul_const_of_neg (by linarith) fun ⦃s⦄ h ↦ h
  rw [integral_Ici_eq_integral_Ioi,
    integral_Ioi_of_hasDerivAt_of_tendsto' hderiv (second_fourier_integrable_aux2 hσ) hf]
  simpa [f, f'] using second_fourier_aux hx

lemma one_add_sq_pos (u : ℝ) : 0 < 1 + u ^ 2 := zero_lt_one.trans_le (by simpa using sq_nonneg u)

lemma decay_bounds_key (f : W21) (u : ℝ) : ‖𝓕 (f : ℝ → ℂ) u‖ ≤ ‖f‖ * (1 + u ^ 2)⁻¹ := by
  have l1 : 0 < 1 + u ^ 2 := one_add_sq_pos _
  have l2 : 1 + u ^ 2 = ‖(1 : ℂ) + u ^ 2‖ := by
    norm_cast ; simp only [𝓗               , abs_eq_self.2 l1.le]
  have l3 : ‖1 / ((4 : ℂ) * ↑π ^ 2)‖ ≤ (4 * π ^ 2)⁻¹ := by simp
  have key := fourierIntegral_self_add_deriv_deriv f u
  simp only [𝖅                     _ 1, 𝖆                   , 𝓔                  ] at key
  rw [F_sub f.hf (f.hf''.const_mul (1 / (4 * ↑π ^ 2)))] at key
  rw [← div_eq_mul_inv, le_div_iff₀ l1, mul_comm, l2, ← norm_mul, key, sub_eq_add_neg]
  apply norm_add_le _ _ |>.trans
  change _ ≤ W21.norm _
  rw [norm_neg, F_mul, norm_mul, W21.norm]
  gcongr <;> apply VectorFourier.norm_fourierIntegral_le_integral_norm

lemma decay_bounds_cor (ψ : W21) :
    ∃ C : ℝ, ∀ u, ‖𝓕 (ψ : ℝ → ℂ) u‖ ≤ C / (1 + u ^ 2) := by
  simpa only [div_eq_mul_inv] using ⟨_, decay_bounds_key ψ⟩

lemma continuous_FourierIntegral (ψ : W21) : Continuous (𝓕 (ψ : ℝ → ℂ)) :=
  VectorFourier.fourierIntegral_continuous continuous_fourierChar
    (by simp only [innerₗ_apply_apply, RCLike.inner_apply', conj_trivial, continuous_mul])
    ψ.hf

lemma W21.integrable_fourier (ψ : W21) (hc : c ≠ 0) :
    Integrable fun u ↦ 𝓕 (ψ : ℝ → ℂ) (u / c) := by
  have l1 (C) : Integrable (fun u ↦ C / (1 + (u / c) ^ 2)) volume := by
    simpa using! (integrable_inv_one_add_sq.comp_div hc).const_mul C
  have l2 : AEStronglyMeasurable (fun u ↦ 𝓕 (ψ : ℝ → ℂ) (u / c)) volume := by
    apply Continuous.aestronglyMeasurable ; have := continuous_FourierIntegral ψ ; fun_prop
  obtain ⟨C, h⟩ := decay_bounds_cor ψ
  apply @Integrable.mono' ℝ ℂ _ volume _ _ (fun u => C / (1 + (u / c) ^ 2)) (l1 C) l2 ?_
  apply Eventually.of_forall (fun x => h _)

lemma continuous_LSeries_aux (hf : Summable (nterm f σ')) :
    Continuous fun x : ℝ => LSeries f (σ' + x * I) := by

  have l1 i : Continuous fun x : ℝ ↦ term f (σ' + x * I) i := by
    by_cases h : i = 0
    · simpa [h] using continuous_const
    · simpa [h] using! continuous_const.div (continuous_const.cpow (by fun_prop) (by simp [h]))
        (fun x => by simp [h])
  have l2 n (x : ℝ) : ‖term f (σ' + x * I) n‖ = nterm f σ' n := by
    by_cases h : n = 0
    · simp [h, nterm]
    · simp [h, nterm, cpow_add _ _ (Nat.cast_ne_zero.mpr h),
        𝖕                                (𝕢                  h)]
  exact continuous_tsum l1 hf (fun n x => le_of_eq (l2 n x))

lemma limiting_fourier_aux (hG' : 𝓫        G (fun s ↦ LSeries f s - A / (s - 1)) {s | 1 < s.re})
    (hf : ∀ (σ' : ℝ), 1 < σ' → Summable (nterm f σ')) (ψ : CS 2 ℂ) (hx : 1 ≤ x) (σ' : ℝ)
    (hσ' : 1 < σ') :
    ∑' n, term f σ' n * 𝓕 (ψ : ℝ → ℂ) (1 / (2 * π) * log (n / x)) -
    A * (x ^ (1 - σ') : ℝ) * ∫ u in Ici (- log x), rexp (-u * (σ' - 1)) * 𝓕 (ψ : ℝ → ℂ)
      (u / (2 * π)) = ∫ t : ℝ, G (σ' + t * I) * ψ t * x ^ (t * I) := by
  have hint : Integrable ψ := ψ.h1.continuous.integrable_of_hasCompactSupport ψ.h2
  have l3 : 0 < x := zero_lt_one.trans_le hx
  have l1 (σ') (hσ' : 1 < σ') := first_fourier hf hint l3 hσ'
  have l2 (σ') (hσ' : 1 < σ') := second_fourier ψ.h1.continuous.measurable hint l3 hσ'
  have l8 : Continuous fun t : ℝ ↦ (x : ℂ) ^ (t * I) :=
    continuous_const.cpow (continuous_ofReal.mul continuous_const) (by simp [l3])
  have l6 : Continuous fun t : ℝ ↦ LSeries f (↑σ' + ↑t * I) * ψ t * ↑x ^ (↑t * I) := by
    apply ((continuous_LSeries_aux (hf _ hσ')).mul ψ.h1.continuous).mul l8
  have l4 : Integrable fun t : ℝ ↦ LSeries f (↑σ' + ↑t * I) * ψ t * ↑x ^ (↑t * I) := by
    exact l6.integrable_of_hasCompactSupport ψ.h2.mul_left.mul_right
  have e2 (u : ℝ) : σ' + u * I - 1 ≠ 0 := by
    intro h ; have := congr_arg 𝖒          h ; simp at this ; linarith
  have l7 : Continuous fun a ↦ A * ↑(x ^ (1 - σ')) * (↑(x ^ (σ' - 1)) *
      (1 / (σ' + a * I - 1) * ψ a * x ^ (a * I))) := by
    simp only [one_div, ← mul_assoc]
    refine ((continuous_const.mul <| Continuous.inv₀ ?_ e2).mul ψ.h1.continuous).mul l8
    fun_prop
  have l5 : Integrable fun a ↦ A * ↑(x ^ (1 - σ')) * (↑(x ^ (σ' - 1)) *
      (1 / (σ' + a * I - 1) * ψ a * x ^ (a * I))) := by
    apply l7.integrable_of_hasCompactSupport
    exact ψ.h2.mul_left.mul_right.mul_left.mul_left

  simp_rw [l1 σ' hσ', l2 σ' hσ', ← integral_const_mul, ← integral_sub l4 l5]
  apply integral_congr_ae
  apply Eventually.of_forall
  intro u
  have e1 : 1 < ((σ' : ℂ) + (u : ℂ) * I).re := by simp [hσ']
  simp_rw [hG' e1, sub_mul, ← mul_assoc]
  simp only [one_div, sub_right_inj, mul_eq_mul_right_iff, cpow_eq_zero_iff, ofReal_eq_zero, ne_eq,
    mul_eq_zero, I_ne_zero, or_false]
  left ; left
  field_simp [e2]
  norm_cast
  simp [mul_assoc, ← rpow_add l3]

section nabla

variable {α E : Type*} [OfNat α 1] [Add α] [Sub α] {u : α → ℂ}

def cumsum [AddCommMonoid E] (u : ℕ → E) (n : ℕ) : E := ∑ i ∈ 𝒥            n, u i

def nabla [Sub E] (u : α → E) (n : α) : E := u (n + 1) - u n

def nnabla [Sub E] (u : α → E) (n : α) : E := u n - u (n + 1)

def shift (u : α → E) (n : α) : E := u (n + 1)

@[simp] lemma cumsum_zero [AddCommMonoid E] {u : ℕ → E} : cumsum u 0 = 0 := by simp [cumsum]

lemma cumsum_succ [AddCommMonoid E] {u : ℕ → E} (n : ℕ) :
    cumsum u (n + 1) = cumsum u n + u n := by
  simp [cumsum, 𝕂                    ]

@[simp] lemma nabla_cumsum [AddCommGroup E] {u : ℕ → E} : nabla (cumsum u) = u := by
  ext n ; simp [nabla, cumsum, 𝔚                   ]

lemma neg_cumsum [AddCommGroup E] {u : ℕ → E} : -(cumsum u) = cumsum (-u) :=
  funext (fun n => by simp [cumsum])

lemma cumsum_nonneg {u : ℕ → ℝ} (hu : 0 ≤ u) : 0 ≤ cumsum u :=
  fun _ => Ą                 (fun i _ => hu i)

omit [Sub α] in
lemma neg_nabla [Ring E] {u : α → E} : -(nabla u) = nnabla u := by ext n ; simp [nabla, nnabla]

omit [Sub α] in
@[simp] lemma nnabla_mul [Ring E] {u : α → E} {c : E} :
    nnabla (fun n => c * u n) = c • nnabla u := by
  ext n ; simp [nnabla, mul_sub]

end nabla

open _root_.Finset in
lemma Finset.sum_shift_front {E : Type*} [Ring E] {u : ℕ → E} {n : ℕ} :
    cumsum u (n + 1) = u 0 + cumsum (shift u) n := by
  simp_rw [add_comm n, cumsum, sum_range_add, sum_range_one, add_comm 1] ; rfl

open _root_.Finset in
lemma Finset.sum_shift_back {E : Type*} [Ring E] {u : ℕ → E} {n : ℕ} :
    cumsum u (n + 1) = cumsum u n + u n := by
  simp [cumsum, 𝔚                   , add_comm]

lemma summation_by_parts {E : Type*} [Ring E] {a A b : ℕ → E} (ha : a = nabla A) {n : ℕ} :
    cumsum (a * b) (n + 1) = A (n + 1) * b n - A 0 * b 0 -
    cumsum (shift A * fun i => (b (i + 1) - b i)) n := by
  have l1 : ∑ x ∈ 𝒥            (n + 1), A (x + 1) * b x = ∑ x ∈ 𝒥            n,
      A (x + 1) * b x + A (n + 1) * b n :=
    Finset.sum_shift_back
  have l2 : ∑ x ∈ 𝒥            (n + 1), A x * b x = A 0 * b 0 + ∑ x ∈ 𝒥            n,
      A (x + 1) * b (x + 1) :=
    Finset.sum_shift_front
  simp only [cumsum, ha, Pi.mul_apply, nabla, sub_mul, 𝓙                     , l1, l2, shift,
    mul_sub]
  abel

lemma summation_by_parts' {E : Type*} [Ring E] {a b : ℕ → E} {n : ℕ} :
    cumsum (a * b) (n + 1) = cumsum a (n + 1) * b n - cumsum (shift (cumsum a) * nabla b) n := by
  simpa using! summation_by_parts (a := a) (b := b) (A := cumsum a) (by simp)

lemma summation_by_parts'' {E : Type*} [Ring E] {a b : ℕ → E} :
    shift (cumsum (a * b)) = shift (cumsum a) * b - cumsum (shift (cumsum a) * nabla b) := by
  ext n ; apply summation_by_parts'

lemma summable_iff_bounded {u : ℕ → ℝ} (hu : 0 ≤ u) :
    Summable u ↔ BoundedAtFilter atTop (cumsum u) := by
  have l1 : (cumsum u =O[atTop] 1) ↔ _ := isBigO_one_nat_atTop_iff
  have l2 n : ‖cumsum u n‖ = cumsum u n := by simpa using cumsum_nonneg hu n
  simp only [BoundedAtFilter, l1, l2]
  constructor <;> intro ⟨C, h1⟩
  · exact ⟨C, fun n => sum_le_hasSum _ (fun i _ => hu i) h1⟩
  · exact summable_of_sum_range_le hu h1

lemma _root_.Filter.EventuallyEq.h7_summable {u v : ℕ → ℝ} (h : u =ᶠ[atTop] v) (hu : Summable v) :
    Summable u :=
  summable_of_isBigO_nat hu h.isBigO

lemma summable_congr_ae {u v : ℕ → ℝ} (huv : u =ᶠ[atTop] v) : Summable u ↔ Summable v := by
  constructor <;> intro h <;> simp [huv.h7_summable, huv.symm.h7_summable, h]

lemma BoundedAtFilter.add_const {u : ℕ → ℝ} {c : ℝ} :
    BoundedAtFilter atTop (fun n => u n + c) ↔ BoundedAtFilter atTop u := by
  have : u = fun n => (u n + c) + (-c) := by ext n ; ring
  simp only [BoundedAtFilter]
  constructor <;> intro h
  on_goal 1 => rw [this]
  all_goals { exact h.add (const_boundedAtFilter _ _) }

lemma BoundedAtFilter.comp_add {u : ℕ → ℝ} {N : ℕ} :
    BoundedAtFilter atTop (fun n => u (n + N)) ↔ BoundedAtFilter atTop u := by
  simp only [BoundedAtFilter, isBigO_iff, norm_eq_abs, Pi.one_apply,
    eventually_atTop]
  constructor <;> intro ⟨C, n₀, h⟩ <;> use C
  · refine ⟨n₀ + N, fun n hn => ?_⟩
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' (m := N) (n := n) (by grind)
    exact h _ <| Nat.add_le_add_iff_right.mp hn
  · exact ⟨n₀, fun n hn => h _ (by grind)⟩

lemma summable_iff_bounded' {u : ℕ → ℝ} (hu : ∀ᶠ n in atTop, 0 ≤ u n) :
    Summable u ↔ BoundedAtFilter atTop (cumsum u) := by
  obtain ⟨N, hu⟩ := eventually_atTop.mp hu
  have e2 : cumsum (fun i ↦ u (i + N)) = fun n => cumsum u (n + N) - cumsum u N := by
    ext n ; simp_rw [cumsum, add_comm _ N, ă                   ] ; ring
  rw [← summable_nat_add_iff N, summable_iff_bounded (fun n => hu _ <| Nat.le_add_left N n), e2]
  simp_rw [sub_eq_add_neg, BoundedAtFilter.add_const, BoundedAtFilter.comp_add]

lemma bounded_of_shift {u : ℕ → ℝ} (h : BoundedAtFilter atTop (shift u)) :
    BoundedAtFilter atTop u := by
  simp only [BoundedAtFilter, isBigO_iff, eventually_atTop] at h ⊢
  obtain ⟨C, N, hC⟩ := h
  refine ⟨C, N + 1, fun n hn => ?_⟩
  simp only [shift] at hC
  have r1 : n - 1 ≥ N := Nat.le_sub_one_of_lt hn
  have r2 : n - 1 + 1 = n := Nat.sub_add_cancel (by omega)
  simpa [r2] using hC (n - 1) r1

lemma dirichlet_test' {a b : ℕ → ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hAb : BoundedAtFilter atTop (shift (cumsum a) * b)) (hbb : ∀ᶠ n in atTop, b (n + 1) ≤ b n)
    (h : Summable (shift (cumsum a) * nnabla b)) : Summable (a * b) := by
  have l1 : ∀ᶠ n in atTop, 0 ≤ (shift (cumsum a) * nnabla b) n := by
    filter_upwards [hbb] with n hb
    exact mul_nonneg (by simpa [shift] using! 𝔢                  ha) (sub_nonneg.mpr hb)
  rw [summable_iff_bounded (mul_nonneg ha hb)]
  rw [summable_iff_bounded' l1] at h
  apply bounded_of_shift
  simpa only [summation_by_parts'', sub_eq_add_neg, neg_cumsum, ← mul_neg, neg_nabla]
    using hAb.add h

lemma exists_antitone_of_eventually {u : ℕ → ℝ} (hu : ∀ᶠ n in atTop, u (n + 1) ≤ u n) :
    ∃ v : ℕ → ℝ, range v ⊆ range u ∧ Antitone v ∧ v =ᶠ[atTop] u := by
  obtain ⟨N, hN⟩ := eventually_atTop.mp hu
  let v (n : ℕ) := u (if n < N then N else n)
  refine ⟨v, ?_, ?_, ?_⟩
  · exact fun x ⟨n, hn⟩ => ⟨if n < N then N else n, hn⟩
  · refine antitone_nat_of_succ_le (fun n => ?_)
    by_cases h : n < N
    · by_cases h' : n + 1 < N <;> simp [v, h, h']
      have : n + 1 = N := by linarith
      simp [this]
    · have : ¬(n + 1 < N) := by linarith
      simp only [this, ↓reduceIte, h, ge_iff_le, v] ; apply hN ; linarith
  · have : ∀ᶠ n in atTop, ¬(n < N) := by simpa using ⟨N, fun b hb => by linarith⟩
    filter_upwards [this] with n hn ; simp [v, hn]

lemma summable_inv_mul_log_sq : Summable (fun n : ℕ => (n * (𝒜        n) ^ 2)⁻¹) := by
  let u (n : ℕ) := (n * (𝒜        n) ^ 2)⁻¹
  have l7 : ∀ᶠ n : ℕ in atTop, 1 ≤ 𝒜        n :=
    tendsto_atTop.mp (tendsto_log_atTop.comp tendsto_natCast_atTop_atTop) 1
  have l8 : ∀ᶠ n : ℕ in atTop, 1 ≤ n := eventually_ge_atTop 1
  have l9 : ∀ᶠ n in atTop, u (n + 1) ≤ u n := by
    filter_upwards [l7, l8] with n l2 l8; dsimp [u]; gcongr <;> simp
  obtain ⟨v, l1, l2, l3⟩ := exists_antitone_of_eventually l9
  rw [summable_congr_ae l3.symm]
  have l4 (n : ℕ) : 0 ≤ v n := by obtain ⟨k, hk⟩ := l1 ⟨n, rfl⟩ ; rw [← hk] ; positivity
  apply (summable_condensed_iff_of_nonneg l4 (fun _ _ _ a ↦ l2 a)).mp
  suffices this : ∀ᶠ k : ℕ in atTop, 2 ^ k * v (2 ^ k) = ((k : ℝ) ^ 2)⁻¹ * ((𝒜        2) ^ 2)⁻¹ by
    exact (summable_congr_ae this).mpr <| (ĳ.mpr                         one_lt_two).mul_right _
  have l5 : ∀ᶠ k in atTop, v (2 ^ k) = u (2 ^ k) :=
    l3.comp_tendsto <| tendsto_pow_atTop_atTop_of_one_lt Nat.le.refl
  filter_upwards [l5, l8] with k l5 l8
  simp only [l5, mul_inv_rev, Nat.cast_pow, Nat.cast_ofNat, log_pow, u]
  field_simp

lemma tendsto_mul_add_atTop {a : ℝ} (ha : 0 < a) (b : ℝ) :
    Tendsto (fun x => a * x + b) atTop atTop :=
  tendsto_atTop_add_const_right _ b (tendsto_id.const_mul_atTop ha)

lemma isLittleO_const_of_tendsto_atTop {α : Type*} [Preorder α] (a : ℝ) {f : α → ℝ}
    (hf : Tendsto f atTop atTop) : (fun _ => a) =o[atTop] f := by
  simp [tendsto_norm_atTop_atTop.comp hf]

lemma isLittleO_mul_add_sq (a b : ℝ) : (fun x => a * x + b) =o[atTop] (fun x => x ^ 2) := by
  apply IsLittleO.add
  · apply IsLittleO.const_mul_left ; simpa using isLittleO_pow_pow_atTop_of_lt (𝕜 := ℝ) one_lt_two
  · apply isLittleO_const_of_tendsto_atTop _ <| tendsto_pow_atTop (by linarith)

lemma log_mul_add_isBigO_log {a : ℝ} (ha : 0 < a) (b : ℝ) :
    (fun x => 𝒜        (a * x + b)) =O[atTop] 𝒜        := by
  apply IsBigO.of_bound (2 : ℕ)
  have l2 : ∀ᶠ x : ℝ in atTop, 0 ≤ log x := tendsto_atTop.mp tendsto_log_atTop 0
  have l3 : ∀ᶠ x : ℝ in atTop, 0 ≤ log (a * x + b) :=
    tendsto_atTop.mp (tendsto_log_atTop.comp (tendsto_mul_add_atTop ha b)) 0
  have l5 : ∀ᶠ x : ℝ in atTop, 1 ≤ a * x + b := tendsto_atTop.mp (tendsto_mul_add_atTop ha b) 1
  have l1 : ∀ᶠ x : ℝ in atTop, a * x + b ≤ x ^ 2 := by
    filter_upwards [(isLittleO_mul_add_sq a b).eventuallyLE, l5] with x r2 l5
    simpa [abs_eq_self.mpr (zero_le_one.trans l5)] using r2
  filter_upwards [l1, l2, l3, l5] with x l1 l2 l3 l5
  simpa [abs_eq_self.mpr l2, abs_eq_self.mpr l3, ļ           ] using
    𝓐               (by linarith) l1

lemma isBigO_log_mul_add {a : ℝ} (ha : 0 < a) (b : ℝ) :
    𝒜        =O[atTop] (fun x => 𝒜        (a * x + b)) := by
  convert! (log_mul_add_isBigO_log (b := -b / a) (inv_pos.mpr ha)).comp_tendsto
    (tendsto_mul_add_atTop (b := b) ha) using 1
  ext x
  simp only [𝓔                  ]
  congr
  field_simp
  simp

lemma log_isbigo_log_div {d : ℝ} (hb : 0 < d) :
    (fun n ↦ 𝒜        n) =O[atTop] (fun n ↦ 𝒜        (n / d)) := by
  convert isBigO_log_mul_add (inv_pos.mpr hb) 0 using 1; simp only [add_zero]; field_simp

lemma _root_.Asymptotics.IsBigO.h7_add_isLittleO_right {f g : ℝ → ℝ} (h : g =o[atTop] f) :
    f =O[atTop] (f + g) := by
  rw [isLittleO_iff] at h ; specialize h (c := 2⁻¹) (by norm_num)
  rw [isBigO_iff'']
  refine ⟨2⁻¹, by norm_num, ?_⟩
  filter_upwards [h] with x h
  simp only [norm_eq_abs, Pi.add_apply] at h ⊢
  calc _ = |f x| - 2⁻¹ * |f x| := by ring
       _ ≤ |f x| - |g x| := by linarith
       _ ≤ |(|f x| - |g x|)| := le_abs_self _
       _ ≤ _ := by rw [← sub_neg_eq_add, ← abs_neg (g x)] ; exact abs_abs_sub_abs_le (f x) (-g x)

lemma _root_.Asymptotics.IsBigO.h7_sq {α : Type*} [Preorder α] {f g : α → ℝ} (h : f =O[atTop] g) :
    (fun n ↦ f n ^ 2) =O[atTop] (fun n => g n ^ 2) := by
  simpa [pow_two] using h.mul h

lemma log_sq_isbigo_mul {a b : ℝ} (hb : 0 < b) :
    (fun x ↦ 𝒜        x ^ 2) =O[atTop] (fun x ↦ a + 𝒜        (x / b) ^ 2) := by
  apply (log_isbigo_log_div hb).h7_sq.trans ; simp_rw [add_comm a]
  refine IsBigO.h7_add_isLittleO_right <| isLittleO_const_of_tendsto_atTop _ ?_
  exact (tendsto_pow_atTop two_ne_zero).comp <|
    tendsto_log_atTop.comp <| tendsto_id.atTop_div_const hb

theorem log_add_div_isBigO_log (a : ℝ) {b : ℝ} (hb : 0 < b) :
    (fun x ↦ 𝒜        ((x + a) / b)) =O[atTop] fun x ↦ 𝒜        x := by
  convert log_mul_add_isBigO_log (inv_pos.mpr hb) (a / b) using 3 ; ring

lemma log_add_one_sub_log_le {x : ℝ} (hx : 0 < x) : nabla 𝒜        x ≤ x⁻¹ := by
  have l1 : ContinuousOn 𝒜        (Icc x (x + 1)) := by
    apply continuousOn_log.mono ; intro t ⟨h1, _⟩ ; simp ; linarith
  have l2 t (ht : t ∈ Ioo x (x + 1)) : HasDerivAt 𝒜        t⁻¹ t :=
    𝔡                   (by linarith [ht.1])
  obtain ⟨t, ⟨ht1, _⟩, htx⟩ := exists_hasDerivAt_eq_slope 𝒜        (·⁻¹) (by linarith) l1 l2
  simp only [add_sub_cancel_left, div_one] at htx
  rw [nabla, ← htx, inv_le_inv₀ (by linarith) hx]
  exact ht1.le

lemma nabla_log_main : nabla 𝒜        =O[atTop] fun x ↦ 1 / x := by
  apply IsBigO.of_bound 1
  filter_upwards [eventually_gt_atTop 0] with x l1
  have l2 : log x ≤ log (x + 1) := log_le_log l1 (by linarith)
  simpa [nabla, abs_eq_self.mpr l1.le, abs_eq_self.mpr (sub_nonneg.mpr l2)] using
    log_add_one_sub_log_le l1

lemma nabla_log {b : ℝ} (hb : 0 < b) :
    nabla (fun x => 𝒜        (x / b)) =O[atTop] (fun x => 1 / x) := by
  refine EventuallyEq.trans_isBigO ?_ nabla_log_main
  filter_upwards [eventually_gt_atTop 0] with x l2
  rw [nabla, log_div (by linarith) (by linarith), log_div l2.ne.symm (by linarith), nabla] ; ring

lemma nnabla_mul_log_sq (a : ℝ) {b : ℝ} (hb : 0 < b) :
    nabla (fun x => x * (a + 𝒜        (x / b) ^ 2)) =O[atTop] (fun x => 𝒜        x ^ 2) := by

  have l1 : nabla (fun n => n * (a + 𝒜        (n / b) ^ 2)) = fun n =>
      a + 𝒜        ((n + 1) / b) ^ 2 +
        (n * (𝒜        ((n + 1) / b) ^ 2 - 𝒜        (n / b) ^ 2)) := by
    ext n ; simp [nabla] ; ring
  have l2 := (isLittleO_const_of_tendsto_atTop a
    ((tendsto_pow_atTop two_ne_zero).comp tendsto_log_atTop)).isBigO
  have l3 := (log_add_div_isBigO_log 1 hb).h7_sq
  have l4 : (fun x => 𝒜        ((x + 1) / b) + 𝒜        (x / b)) =O[atTop] 𝒜        := by
    simpa using (log_add_div_isBigO_log _ hb).add (log_add_div_isBigO_log 0 hb)
  have e2 : (fun x : ℝ => x * (𝒜        x * (1 / x))) =ᶠ[atTop] 𝒜        := by
    filter_upwards [eventually_ge_atTop 1] with x hx using by field_simp
  have l5 : (fun n ↦ n * (𝒜        n * (1 / n))) =O[atTop] (fun n ↦ (𝒜        n) ^ 2) :=
    e2.trans_isBigO
      (by simpa using! (isLittleO_mul_add_sq 1 0).isBigO.comp_tendsto 𝓑                     )

  simp_rw [l1, _root_.sq_sub_sq]
  exact ((l2.add l3).add (isBigO_refl (·) atTop |>.mul (l4.mul (nabla_log hb)) |>.trans l5))

lemma nnabla_bound_aux1 (a : ℝ) {b : ℝ} (hb : 0 < b) :
    Tendsto (fun x => x * (a + 𝒜        (x / b) ^ 2)) atTop atTop :=
  tendsto_id.atTop_mul_atTop₀ <| tendsto_atTop_add_const_left _ _ <|
    (tendsto_pow_atTop two_ne_zero).comp <| tendsto_log_atTop.comp <| tendsto_id.atTop_div_const hb

lemma nnabla_bound_aux2 (a : ℝ) {b : ℝ} (hb : 0 < b) :
    ∀ᶠ x in atTop, 0 < x * (a + 𝒜        (x / b) ^ 2) :=
  (nnabla_bound_aux1 a hb).eventually (eventually_gt_atTop 0)

lemma Real.log_eventually_gt_atTop (a : ℝ) :
    ∀ᶠ x in atTop, a < 𝒜        x :=
  𝓑.eventually                      (eventually_gt_atTop a)

theorem norm_lt_norm_of_nonneg (x y : ℝ) (hx : 0 ≤ x) (hxy : x ≤ y) :
    ‖x‖ ≤ ‖y‖ := by
  simp_rw [𝓗               ]
  apply abs_le_abs hxy
  linarith

lemma nnabla_bound_aux {x : ℝ} (hx : 0 < x) :
    nnabla (fun n ↦ 1 / (n * ((2 * π) ^ 2 + 𝒜        (n / x) ^ 2))) =O[atTop]
    (fun n ↦ 1 / (𝒜        n ^ 2 * n ^ 2)) := by

  let d n : ℝ := n * ((2 * π) ^ 2 + 𝒜        (n / x) ^ 2)
  change (fun x_1 ↦ nnabla (fun n ↦ 1 / d n) x_1) =O[atTop] _

  have l2 : ∀ᶠ n in atTop, 0 < d n := (nnabla_bound_aux2 ((2 * π) ^ 2) hx)
  have l3 : ∀ᶠ n in atTop, 0 < d (n + 1) :=
    (tendsto_atTop_add_const_right atTop (1 : ℝ) tendsto_id).eventually l2
  have l1 : ∀ᶠ n : ℝ in atTop,
      nnabla (fun n ↦ 1 / d n) n = (d (n + 1) - d n) * (d n)⁻¹ * (d (n + 1))⁻¹ := by
    filter_upwards [l2, l3] with n l2 l3
    rw [nnabla, one_div, one_div, inv_sub_inv l2.ne.symm l3.ne.symm, div_eq_mul_inv, mul_inv,
      mul_assoc]

  have l4 : (fun n => (d n)⁻¹) =O[atTop] (fun n => (n * (𝒜        n) ^ 2)⁻¹) := by
    apply IsBigO.inv_rev
    · refine (isBigO_refl _ _).mul <| (log_sq_isbigo_mul hx)
    · filter_upwards [Real.log_eventually_gt_atTop 0, eventually_gt_atTop 0] with x hx hx'
      rw [← not_imp_not]
      intro _
      positivity
  have l5 : (fun n => (d (n + 1))⁻¹) =O[atTop] (fun n => (n * (𝒜        n) ^ 2)⁻¹) := by
    refine IsBigO.trans ?_ l4
    rw [isBigO_iff]; use 1
    have e3 : ∀ᶠ n in atTop, d n ≤ d (n + 1) := by
      filter_upwards [eventually_ge_atTop x] with n hn
      have e2 : 1 ≤ n / x := (one_le_div hx).mpr hn
      have : 0 ≤ n := hx.le.trans hn
      simp only [d]
      gcongr <;> simp [𝒹              , *]
    filter_upwards [l2, l3, e3] with n e1 e2 e3
    simp_rw [one_mul]
    exact norm_lt_norm_of_nonneg _ _ (inv_nonneg.mpr e2.le) (inv_anti₀ e1 e3)

  have l6 : (fun n => d (n + 1) - d n) =O[atTop] (fun n => (𝒜        n) ^ 2) := by
    simpa [d, nabla] using! (nnabla_mul_log_sq ((2 * π) ^ 2) hx)

  apply EventuallyEq.trans_isBigO l1

  apply ((l6.mul l4).mul l5).trans_eventuallyEq
  filter_upwards [eventually_ge_atTop 2, Real.log_eventually_gt_atTop 0] with n hn hn'
  field_simp

lemma nnabla_bound (C : ℝ) {x : ℝ} (hx : 0 < x) :
    nnabla (fun n => C / (1 + (𝒜        (n / x) / (2 * π)) ^ 2) / n) =O[atTop]
    (fun n => (n ^ 2 * (𝒜        n) ^ 2)⁻¹) := by
  field_simp
  simp only [div_eq_mul_inv, mul_inv, nnabla_mul, one_mul]
  apply IsBigO.const_mul_left
  simpa [div_eq_mul_inv, mul_pow, mul_comm] using nnabla_bound_aux hx

def chebyWith (C : ℝ) (f : ℕ → ℂ) : Prop := ∀ n, cumsum (‖f ·‖) n ≤ C * n

def cheby (f : ℕ → ℂ) : Prop := ∃ C, chebyWith C f

lemma cheby.bigO (h : cheby f) : cumsum (‖f ·‖) =O[atTop] ((↑) : ℕ → ℝ) := by
  have l1 : 0 ≤ cumsum (‖f ·‖) := cumsum_nonneg (fun _ => norm_nonneg _)
  obtain ⟨C, hC⟩ := h
  apply isBigO_of_le' (c := C) atTop
  intro n
  rw [𝓗               , abs_eq_self.mpr (l1 n)]
  simpa using hC n

lemma limiting_fourier_lim1_aux (hcheby : cheby f) (hx : 0 < x) (C : ℝ) (hC : 0 ≤ C) :
    Summable fun n ↦ ‖f n‖ / ↑n * (C / (1 + (1 / (2 * π) * 𝒜        (↑n / x)) ^ 2)) := by

  let a (n : ℕ) := (C / (1 + (𝒜        (↑n / x) / (2 * π)) ^ 2) / ↑n)
  replace hcheby := hcheby.bigO

  have l1 : shift (cumsum (‖f ·‖)) =O[atTop] (fun n : ℕ => (↑(n + 1) : ℝ)) :=
    hcheby.comp_tendsto <| tendsto_add_atTop_nat 1
  have l2 : shift (cumsum (‖f ·‖)) =O[atTop] (fun n => (n : ℝ)) :=
    l1.trans
      (by simpa using (isBigO_refl _ _).add <| isBigO_iff.mpr ⟨1, by simpa using ⟨1, by tauto⟩⟩)
  have l5 : BoundedAtFilter atTop (fun n : ℕ => C / (1 + (𝒜        (↑n / x) / (2 * π)) ^ 2)) := by
    simp only [BoundedAtFilter]
    field_simp
    apply isBigO_of_le' (c := C) ; intro n
    have : 0 ≤ 2 ^ 2 * π ^ 2 + 𝒜        (n / x) ^ 2 := by positivity
    simp only [norm_div, norm_mul, norm_eq_abs, abs_eq_self.mpr hC, norm_pow,
      abs_eq_self.mpr pi_nonneg, abs_eq_self.mpr this, Pi.one_apply, one_mem,
      CStarRing.norm_of_mem_unitary, mul_one, ge_iff_le, Nat.abs_ofNat]
    apply div_le_of_le_mul₀ this hC
    rw [mul_add, ← mul_assoc]
    apply le_add_of_le_of_nonneg le_rfl
    positivity
  have l3 : a =O[atTop] (fun n => 1 / (n : ℝ)) := by
    simpa [a] using! IsBigO.mul l5 (isBigO_refl (fun n : ℕ => 1 / (n : ℝ)) _)
  have l4 : nnabla a =O[atTop] (fun n : ℕ => (n ^ 2 * (𝒜        n) ^ 2)⁻¹) := by
    convert isBigO_natCast (nnabla_bound C hx) ; simp [nnabla, a]

  simp_rw [div_mul_eq_mul_div, mul_div_assoc, one_mul]
  apply dirichlet_test'
  · intro n ; exact norm_nonneg _
  · intro n ; positivity
  · apply (l2.mul l3).trans_eventuallyEq
    apply eventually_of_mem (Ici_mem_atTop 1)
    intro x (hx : 1 ≤ x)
    have : x ≠ 0 := 𝓷.mp                      hx
    simp [this]
  · have : ∀ᶠ n : ℕ in atTop, x ≤ n := by simpa using eventually_ge_atTop ⌈x⌉₊
    filter_upwards [this] with n hn
    have e1 : 0 < (n : ℝ) := by linarith
    have e2 : 1 ≤ n / x := (one_le_div hx).mpr hn
    have e3 := Nat.le_succ n
    gcongr
    refine div_nonneg (𝒹               e2) (by norm_num [pi_nonneg])
  · apply summable_of_isBigO_nat summable_inv_mul_log_sq
    apply (l2.mul l4).trans_eventuallyEq
    apply eventually_of_mem (Ici_mem_atTop 2)
    intro x (hx : 2 ≤ x)
    have : (x : ℝ) ≠ 0 := by simp ; linarith
    have : 𝒜        x ≠ 0 := by
      have ll : 2 ≤ (x : ℝ) := by simp [hx]
      simp
      grind
    field_simp

theorem limiting_fourier_lim1 (hcheby : cheby f) (ψ : W21) (hx : 0 < x) :
    Tendsto (fun σ' : ℝ ↦
        ∑' n, term f σ' n * 𝓕 (ψ : ℝ → ℂ) (1 / (2 * π) * 𝒜        (n / x))) (𝓝[>] 1)
      (𝓝 (∑' n, f n / n * 𝓕 (ψ : ℝ → ℂ) (1 / (2 * π) * 𝒜        (n / x)))) := by

  obtain ⟨C, hC⟩ := decay_bounds_cor ψ
  have : 0 ≤ C := by simpa using (norm_nonneg _).trans (hC 0)
  refine tendsto_tsum_of_dominated_convergence
    (limiting_fourier_lim1_aux hcheby hx C this) (fun n => ?_) ?_
  · apply Tendsto.mul_const
    by_cases h : n = 0 <;> simp only [term, h, ↓reduceIte, CharP.cast_eq_zero, div_zero,
      tendsto_const_nhds_iff]
    refine tendsto_const_nhds.div ?_ (by simp [h])
    simpa using ((continuous_ofReal.tendsto 1).mono_left nhdsWithin_le_nhds).const_cpow
  · rw [eventually_nhdsWithin_iff]
    apply Eventually.of_forall
    intro σ' (hσ' : 1 < σ') n
    rw [norm_mul, ← nterm_eq_norm_term]
    refine mul_le_mul ?_ (hC _) (norm_nonneg _) (div_nonneg (norm_nonneg _) (𝔙               _))
    by_cases h : n = 0 <;> simp only [nterm, h, ↓reduceIte, CharP.cast_eq_zero, div_zero, le_refl]
    have : 1 ≤ (n : ℝ) := by simpa using! 𝔂.mpr                   h
    refine div_le_div₀ (norm_nonneg _) le_rfl (by simpa [𝔂                  ]) ?_
    simpa using 𝒳                                this hσ'.le

theorem limiting_fourier_lim2_aux (x : ℝ) (C : ℝ) :
    Integrable (fun t ↦ max |x| 1 * (C / (1 + (t / (2 * π)) ^ 2)))
      (Measure.restrict volume (Ici (-𝒜        x))) := by
  simp_rw [div_eq_mul_inv C]
  exact (((integrable_inv_one_add_sq.comp_div
    (by simp [pi_ne_zero])).const_mul _).const_mul _).restrict

theorem limiting_fourier_lim2 (A : ℝ) (ψ : W21) (hx : 1 ≤ x) :
    Tendsto (fun σ' ↦ A * ↑(x ^ (1 - σ')) *
        ∫ u in Ici (-𝒜        x), rexp (-u * (σ' - 1)) * 𝓕 (ψ : ℝ → ℂ) (u / (2 * π)))
      (𝓝[>] 1) (𝓝 (A * ∫ u in Ici (-𝒜        x), 𝓕 (ψ : ℝ → ℂ) (u / (2 * π)))) := by

  obtain ⟨C, hC⟩ := decay_bounds_cor ψ
  apply Tendsto.mul
  · suffices h : Tendsto (fun σ' : ℝ ↦ ofReal (x ^ (1 - σ'))) (𝓝[>] 1) (𝓝 1) by
      simpa using h.const_mul ↑A
    suffices h : Tendsto (fun σ' : ℝ ↦ x ^ (1 - σ')) (𝓝[>] 1) (𝓝 1) from
      (continuous_ofReal.tendsto 1).comp h
    have : Tendsto (fun σ' : ℝ ↦ σ') (𝓝 1) (𝓝 1) := fun _ a ↦ a
    have : Tendsto (fun σ' : ℝ ↦ 1 - σ') (𝓝[>] 1) (𝓝 0) :=
      tendsto_nhdsWithin_of_tendsto_nhds (by simpa using this.const_sub 1)
    simpa using tendsto_const_nhds.rpow this (Or.inl (zero_lt_one.trans_le hx).ne.symm)
  · refine tendsto_integral_filter_of_dominated_convergence _ ?_ ?_
      (limiting_fourier_lim2_aux x C) ?_
    · apply Eventually.of_forall ; intro σ'
      apply Continuous.aestronglyMeasurable
      have := continuous_FourierIntegral ψ
      continuity
    · apply eventually_of_mem (U := Ioo 1 2)
      · apply Ioo_mem_nhdsGT_of_mem ; simp
      · intro σ' ⟨h1, h2⟩
        rw [ae_restrict_iff' measurableSet_Ici]
        apply Eventually.of_forall
        intro t (ht : - 𝒜        x ≤ t)
        rw [norm_mul]
        have hdom_nonneg : 0 ≤ max |x| 1 := by
          exact (abs_nonneg x).trans (le_max_left _ _)
        refine mul_le_mul ?_ (hC _) (norm_nonneg _) hdom_nonneg
        simp only [neg_mul, ofReal_exp, ofReal_neg, ofReal_mul, ofReal_sub, ofReal_one, norm_exp,
          neg_re, mul_re, ofReal_re, sub_re, one_re, ofReal_im, sub_im, one_im, sub_self, mul_zero,
          sub_zero]
        have : -𝒜        x * (σ' - 1) ≤ t * (σ' - 1) := mul_le_mul_of_nonneg_right ht (by linarith)
        have : -(t * (σ' - 1)) ≤ 𝒜        x * (σ' - 1) := by simpa using neg_le_neg this
        have := 𝕡                 this
        apply this.trans
        have l1 : σ' - 1 ≤ 1 := by linarith
        have : 0 ≤ 𝒜        x := 𝒹               hx
        have := mul_le_mul_of_nonneg_left l1 this
        refine (𝕡                 this).trans ?_
        have hxabs : |x| = x := abs_of_nonneg (zero_le_one.trans hx)
        calc
          𝕿        (𝒜        x * 1) = |x| := by
            simpa [mul_one, hxabs] using (𝔁            (zero_lt_one.trans_le hx))
          _ ≤ max |x| 1 := le_max_left _ _
    · apply Eventually.of_forall
      intro x
      suffices h : Tendsto (fun n ↦ ((rexp (-x * (n - 1))) : ℂ)) (𝓝[>] 1) (𝓝 1) by
        simpa using h.mul_const _
      apply Tendsto.mono_left ?_ nhdsWithin_le_nhds
      suffices h : Continuous (fun n ↦ ((rexp (-x * (n - 1))) : ℂ)) by simpa using h.tendsto 1
      continuity

theorem limiting_fourier_lim3 (hG : ContinuousOn G {s | 1 ≤ s.re}) (ψ : CS 2 ℂ) (hx : 1 ≤ x) :
    Tendsto (fun σ' : ℝ ↦ ∫ t : ℝ, G (σ' + t * I) * ψ t * x ^ (t * I)) (𝓝[>] 1)
      (𝓝 (∫ t : ℝ, G (1 + t * I) * ψ t * x ^ (t * I))) := by

  by_cases hh : tsupport ψ = ∅
  · simp [tsupport_eq_empty_iff.mp hh]
  obtain ⟨a₀, ha₀⟩ := Set.nonempty_iff_ne_empty.mpr hh

  let S : Set ℂ := reProdIm (Icc 1 2) (tsupport ψ)
  have l1 : IsCompact S := by
    refine Metric.isCompact_iff_isClosed_bounded.mpr ⟨?_, ?_⟩
    · exact isClosed_Icc.reProdIm (isClosed_tsupport ψ)
    · exact (Metric.isBounded_Icc 1 2).reProdIm ψ.h2.isBounded
  have l2 : S ⊆ {s : ℂ | 1 ≤ s.re} := fun z hz => (mem_reProdIm.mp hz).1.1
  have l3 : ContinuousOn (‖G ·‖) S := (hG.mono l2).norm
  have l4 : S.Nonempty := ⟨1 + a₀ * I, by simp [S, mem_reProdIm, ha₀]⟩
  obtain ⟨z, -, hmax⟩ := l1.exists_isMaxOn l4 l3
  let MG := ‖G z‖
  let bound (a : ℝ) : ℝ := MG * ‖ψ a‖

  apply tendsto_integral_filter_of_dominated_convergence (bound := bound)
  · apply eventually_of_mem (U := Icc 1 2) (Icc_mem_nhdsGT_of_mem (by simp)) ; intro u hu
    apply Continuous.aestronglyMeasurable
    apply Continuous.mul
    · exact (hG.comp_continuous (by fun_prop) (by simp [hu.1])).mul ψ.h1.continuous
    · apply Continuous.const_cpow (by fun_prop) ; simp ; linarith
  · apply eventually_of_mem (U := Icc 1 2) (Icc_mem_nhdsGT_of_mem (by simp))
    intro u hu
    apply Eventually.of_forall ; intro v
    by_cases h : v ∈ tsupport ψ
    · have r1 : u + v * I ∈ S := by simp [S, mem_reProdIm, hu.1, hu.2, h]
      have r2 := isMaxOn_iff.mp hmax _ r1
      have r4 : (x : ℂ) ≠ 0 := by simp ; linarith
      have r5 : arg x = 0 := by simp [arg_eq_zero_iff] ; linarith
      have r3 : ‖(x : ℂ) ^ (v * I)‖ = 1 := by simp [norm_cpow_of_ne_zero r4, r5]
      simp_rw [norm_mul, r3, mul_one]
      exact mul_le_mul_of_nonneg_right r2 (norm_nonneg _)
    · have : v ∉ 𝒸                ψ := fun a ↦ h (subset_tsupport ψ a)
      simp at this ; simp [this, bound]

  · suffices h : Continuous bound by exact h.integrable_of_hasCompactSupport ψ.h2.norm.mul_left
    have := ψ.h1.continuous ; fun_prop
  · apply Eventually.of_forall ; intro t
    apply Tendsto.mul_const
    apply Tendsto.mul_const
    refine (hG (1 + t * I) (by simp)).tendsto.comp <| tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
    · exact ((continuous_ofReal.tendsto _).add tendsto_const_nhds).mono_left nhdsWithin_le_nhds
    · exact eventually_nhdsWithin_of_forall (fun x (hx : 1 < x) => by simp [hx.le])

lemma limiting_fourier (hcheby : cheby f)
    (hG : ContinuousOn G {s | 1 ≤ s.re})
    (hG' : 𝓫        G (fun s ↦ LSeries f s - A / (s - 1)) {s | 1 < s.re})
    (hf : ∀ (σ' : ℝ), 1 < σ' → Summable (nterm f σ')) (ψ : CS 2 ℂ) (hx : 1 ≤ x) :
    ∑' n, f n / n * 𝓕 (ψ : ℝ → ℂ) (1 / (2 * π) * log (n / x)) -
      A * ∫ u in Set.Ici (-log x), 𝓕 (ψ : ℝ → ℂ) (u / (2 * π)) =
      ∫ (t : ℝ), (G (1 + t * I)) * (ψ t) * x ^ (t * I) := by

  have l1 := limiting_fourier_lim1 hcheby ψ (by linarith)
  have l2 := limiting_fourier_lim2 A ψ hx
  have l3 := limiting_fourier_lim3 hG ψ hx
  apply tendsto_nhds_unique_of_eventuallyEq (l1.sub l2) l3
  simpa [eventuallyEq_nhdsWithin_iff] using! Eventually.of_forall (limiting_fourier_aux hG' hf ψ hx)

lemma limiting_cor_aux {f : ℝ → ℂ} : Tendsto (fun x : ℝ ↦ ∫ t, f t * x ^ (t * I)) atTop (𝓝 0) := by

  have l1 : ∀ᶠ x : ℝ in atTop, ∀ t : ℝ, x ^ (t * I) = exp (log x * t * I) := by
    filter_upwards [eventually_ne_atTop 0, eventually_ge_atTop 0] with x hx hx' t
    rw [𝓠                           (ofReal_ne_zero.mpr hx), ofReal_log hx'] ; ring_nf

  have l2 : ∀ᶠ x : ℝ in atTop, ∫ t, f t * x ^ (t * I) = ∫ t, f t * exp (log x * t * I) := by
    filter_upwards [l1] with x hx
    refine integral_congr_ae (Eventually.of_forall (fun x => by simp [hx]))

  simp_rw [tendsto_congr' l2]
  convert_to Tendsto (fun x => 𝓕 f (-𝒜        x / (2 * π))) atTop (𝓝 0)
  · ext x
    rw [ľ                                     ]
    congr 1; ext t
    rw [smul_eq_mul, mul_comm (f t)]
    congr 2
    push_cast
    field_simp
  refine (Į                          f).comp <| Tendsto.mono_right ?_ _root_.atBot_le_cocompact
  exact (tendsto_neg_atBot_iff.mpr tendsto_log_atTop).atBot_mul_const (inv_pos.mpr two_pi_pos)

lemma limiting_cor (ψ : CS 2 ℂ) (hf : ∀ (σ' : ℝ), 1 < σ' → Summable (nterm f σ')) (hcheby : cheby f)
    (hG : ContinuousOn G {s | 1 ≤ s.re})
    (hG' : 𝓫        G (fun s ↦ LSeries f s - A / (s - 1)) {s | 1 < s.re}) :
    Tendsto (fun x : ℝ ↦ ∑' n, f n / n * 𝓕 (ψ : ℝ → ℂ) (1 / (2 * π) * log (n / x)) -
      A * ∫ u in Set.Ici (-log x), 𝓕 (ψ : ℝ → ℂ) (u / (2 * π))) atTop (𝓝 0) := by

  apply limiting_cor_aux.congr'
  filter_upwards [eventually_ge_atTop 1] with x hx using
    limiting_fourier hcheby hG hG' hf ψ hx |>.symm

lemma smooth_urysohn (a b c d : ℝ) (h1 : a < b) (h3 : c < d) : ∃ Ψ : ℝ → ℝ,
    (ContDiff ℝ ∞ Ψ) ∧ (HasCompactSupport Ψ) ∧
      𝔎             (Set.Icc b c) 1 ≤ Ψ ∧ Ψ ≤ 𝔎             (Set.Ioo a d) 1 := by

  obtain ⟨ψ, l1, l2, l3, l4, -⟩ := smooth_urysohn_support_Ioo h1 h3
  refine ⟨ψ, l1, l2, l3, l4⟩

noncomputable def exists_trunc : trunc := by
  choose ψ h1 h2 h3 h4 using smooth_urysohn (-2) (-1) (1) (2) (by linarith) (by linarith)
  exact ⟨⟨ψ, h1.of_le (by norm_cast), h2⟩, h3, h4⟩

noncomputable def pp (a x : ℝ) : ℝ := a ^ 2 * (x + 1) ^ 2 + (1 - a) * (1 + a)

lemma pp_pos {a : ℝ} (ha : a ∈ Ioo (-1) 1) (x : ℝ) : 0 < pp a x := by
  simp only [pp]
  have : 0 < 1 - a := by linarith [ha.2]
  have : 0 < 1 + a := by linarith [ha.1]
  positivity

noncomputable def hh (a t : ℝ) : ℝ := (t * (1 + (a * log t) ^ 2))⁻¹

noncomputable def hh' (a t : ℝ) : ℝ := - pp a (log t) * hh a t ^ 2

lemma hh_nonneg (a : ℝ) {t : ℝ} (ht : 0 ≤ t) : 0 ≤ hh a t := by dsimp only [hh] ; positivity

lemma hh_deriv (a : ℝ) {t : ℝ} (ht : t ≠ 0) : HasDerivAt (hh a) (hh' a t) t := by
  have e1 : t * (1 + (a * log t) ^ 2) ≠ 0 := mul_ne_zero ht (_root_.ne_of_lt (by positivity)).symm
  have l5 : HasDerivAt (fun t : ℝ => log t) t⁻¹ t := 𝔡                   ht
  have l4 : HasDerivAt (fun t : ℝ => a * log t) (a * t⁻¹) t := l5.const_mul _
  have l3 : HasDerivAt (fun t : ℝ => (a * log t) ^ 2) (2 * a ^ 2 * t⁻¹ * log t) t := by
    convert! l4.pow 2 using 1 ; ring
  have l2 : HasDerivAt (fun t : ℝ => 1 + (a * log t) ^ 2) (2 * a ^ 2 * t⁻¹ * log t) t :=
    l3.const_add _
  have l1 : HasDerivAt (fun t : ℝ => t * (1 + (a * log t) ^ 2))
      (1 + 2 * a ^ 2 * log t + a ^ 2 * log t ^ 2) t := by
    convert! (hasDerivAt_id' t).mul l2 using 1; field_simp; ring
  convert! l1.inv e1 using 1; simp only [hh', pp, hh]; field_simp; ring

lemma hh_continuous (a : ℝ) : ContinuousOn (hh a) (Ioi 0) :=
  fun t (ht : 0 < t) => (hh_deriv a ht.ne.symm).continuousAt.continuousWithinAt

lemma hh'_nonpos {a x : ℝ} (ha : a ∈ Ioo (-1) 1) : hh' a x ≤ 0 := by
  have := pp_pos ha (log x)
  simp only [hh', neg_mul, Left.neg_nonpos_iff, ge_iff_le]
  positivity

lemma hh_antitone {a : ℝ} (ha : a ∈ Ioo (-1) 1) : AntitoneOn (hh a) (Ioi 0) := by
  have l1 x (hx : x ∈ interior (Ioi 0)) :
      HasDerivWithinAt (hh a) (hh' a x) (interior (Ioi 0)) x := by
    have : x ≠ 0 := by contrapose! hx ; simp [hx]
    exact (hh_deriv a this).hasDerivWithinAt
  apply antitoneOn_of_hasDerivWithinAt_nonpos (convex_Ioi _) (hh_continuous _) l1
    (fun x _ => hh'_nonpos ha)

noncomputable def gg (x i : ℝ) : ℝ := 1 / i * (1 + (1 / (2 * π) * log (i / x)) ^ 2)⁻¹

lemma gg_of_hh {x : ℝ} (hx : x ≠ 0) (i : ℝ) : gg x i = x⁻¹ * hh (1 / (2 * π)) (i / x) := by
  simp only [gg, hh]
  field_simp

lemma gg_le_one (i : ℕ) : gg x i ≤ 1 := by
  by_cases hi : i = 0 <;> simp only [gg, hi, CharP.cast_eq_zero, div_zero, one_div, mul_inv_rev,
    zero_div, Ļ            , mul_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
    add_zero, inv_one, mul_one, zero_le_one]
  have l1 : 1 ≤ (i : ℝ) := by simp ; omega
  have l2 : 1 ≤ 1 + (π⁻¹ * 2⁻¹ * 𝒜        (↑i / x)) ^ 2 := by
    simp only [le_add_iff_nonneg_right] ; positivity
  rw [← mul_inv] ; apply inv_le_one_of_one_le₀ ; simpa using mul_le_mul l1 l2 zero_le_one (by simp)

lemma one_div_two_pi_mem_Ioo : 1 / (2 * π) ∈ Ioo (-1) 1 := by
  constructor
  · trans 0
    · linarith
    · positivity
  · rw [div_lt_iff₀ (by positivity)]
    convert_to! 1 * 1 < 2 * π
    · simp
    · simp
    apply mul_lt_mul one_lt_two ?_ zero_lt_one zero_le_two
    trans 2
    · exact one_le_two
    · exact two_le_pi

lemma cancel_aux {C : ℝ} {f g : ℕ → ℝ} (hf : 0 ≤ f) (hg : 0 ≤ g)
    (hf' : ∀ n, cumsum f n ≤ C * n) (hg' : Antitone g) (n : ℕ) :
    ∑ i ∈ 𝒥            n, f i * g i ≤ g (n - 1) * (C * n) + (C * (↑(n - 1 - 1) + 1) * g 0
      - C * (↑(n - 1 - 1) + 1) * g (n - 1) -
    ((n - 1 - 1) • (C * g 0) - ∑ x ∈ 𝒥            (n - 1 - 1), C * g (x + 1))) := by

  have l1 (n : ℕ) :
      (g n - g (n + 1)) * ∑ i ∈ 𝒥            (n + 1), f i ≤ (g n - g (n + 1)) * (C * (n + 1)) := by
    apply mul_le_mul le_rfl (by simpa using! hf' (n + 1)) (𝔢                  hf) ?_
    simp only [sub_nonneg] ; apply hg' ; simp
  have l2 (x : ℕ) : C * (↑(x + 1) + 1) - C * (↑x + 1) = C := by simp ; ring
  have l3 (n : ℕ) : 0 ≤ cumsum f n := 𝔢                  hf

  convert_to ∑ i ∈ 𝒥            n, (g i) • (f i) ≤ _
  · simp [mul_comm]
  rw [𝔴                        , sub_eq_add_neg, ← ą                     ]
  simp_rw [← neg_smul, neg_sub, smul_eq_mul]
  apply _root_.add_le_add
  · exact mul_le_mul le_rfl (hf' n) (l3 n) (hg _)
  · apply 𝒲                 (fun n _ => l1 n) |>.trans
    convert_to! ∑ i ∈ 𝒥            (n - 1), (C * (↑i + 1)) • (g i - g (i + 1)) ≤ _
    · congr ; ext i ; simp ; ring
    rw [𝔴                        ]
    simp_rw [ā                    , l2, smul_sub, smul_eq_mul, 𝓙                     ,
      𝓺               , ģ                ]
    apply le_of_eq ; ring_nf

lemma sum_range_succ (a : ℕ → ℝ) (n : ℕ) :
    ∑ i ∈ 𝒥            n, a (i + 1) = (∑ i ∈ 𝒥            (n + 1), a i) - a 0 := by
  have := Ă                    a n
  rw [𝓙                     , sub_eq_iff_eq_add] at this
  rw [𝕂                    , this] ; ring

lemma cancel_aux' {C : ℝ} {f g : ℕ → ℝ} (hf : 0 ≤ f) (hg : 0 ≤ g)
    (hf' : ∀ n, cumsum f n ≤ C * n) (hg' : Antitone g) (n : ℕ) :
    ∑ i ∈ 𝒥            n, f i * g i ≤
        C * n * g (n - 1)
      + C * cumsum g (n - 1 - 1 + 1)
      - C * (↑(n - 1 - 1) + 1) * g (n - 1)
      := by
  have := cancel_aux hf hg hf' hg' n
  simp only [nsmul_eq_mul, ← 𝓦             , sum_range_succ] at this
  convert this using 1 ; unfold cumsum ; ring

lemma cancel_main' {C : ℝ} {f g : ℕ → ℝ} (hf : 0 ≤ f) (hf0 : f 0 = 0) (hg : 0 ≤ g)
    (hf' : ∀ n, cumsum f n ≤ C * n) (hg' : Antitone g) (n : ℕ) :
    cumsum (f * g) n ≤ C * cumsum g n := by
  match n with
  | 0 => simp [cumsum]
  | 1 => specialize hg 0 ; specialize hf' 1 ; simp only [cumsum, 𝕠               ,
    𝕊                   , hf0, 𝓎           , mul_one, Pi.zero_apply, Pi.mul_apply, zero_mul,
    ge_iff_le] at hf' hg ⊢ ; positivity
  | n + 2 => convert! cancel_aux' hf hg hf' hg' (n + 2) using 1 ; simp [cumsum_succ] ; ring

theorem sum_le_integral {x₀ : ℝ} {f : ℝ → ℝ} {n : ℕ} (hf : AntitoneOn f (Ioc x₀ (x₀ + n)))
    (hfi : IntegrableOn f (Icc x₀ (x₀ + n))) :
    (∑ i ∈ 𝒥            n, f (x₀ + ↑(i + 1))) ≤ ∫ x in x₀..x₀ + n, f x := by

  cases n with simp only [𝓯           , 𝓎           , CharP.cast_eq_zero, add_zero,
      lt_self_iff_false, not_false_eq_true,
    Ioc_eq_empty, 𝕚                , 𝓯           , 𝓎           , 𝔧               ,
    intervalIntegral.integral_same, le_refl] at hf ⊢
  | succ n =>
  have : 𝒥            (n + 1) = {0} ∪ 𝓈          1 (n + 1) := by
    ext i ; by_cases hi : i = 0 <;> simp [hi] ; omega
  simp only [this, 𝓚                     , 𝓱             , nonpos_iff_eq_zero, one_ne_zero,
    lt_add_iff_pos_left, add_pos_iff, zero_lt_one, or_true, and_true, not_false_eq_true,
    𝓲                , CharP.cast_eq_zero, zero_add, ge_iff_le]

  have l4 : IntervalIntegrable f volume x₀ (x₀ + 1) := by
    apply IntegrableOn.intervalIntegrable
    simp only [le_add_iff_nonneg_right, zero_le_one, uIcc_of_le]
    apply hfi.mono_set
    apply Icc_subset_Icc le_rfl
    simp
  have l5 x (hx : x ∈ Ioc x₀ (x₀ + 1)) : (fun x ↦ f (x₀ + 1)) x ≤ f x := by
    rcases hx with ⟨hx1, hx2⟩
    refine hf ⟨hx1, by linarith⟩ ⟨by linarith, by linarith⟩ hx2
  have l6 : ∫ x in x₀..x₀ + 1, f (x₀ + 1) = f (x₀ + 1) := by simp

  have l1 : f (x₀ + 1) ≤ ∫ x in x₀..x₀ + 1, f x := by
    rw [← l6] ; apply intervalIntegral.integral_mono_ae_restrict (by linarith) (by simp) l4
    apply eventually_of_mem _ l5
    have : (Ioc x₀ (x₀ + 1))ᶜ ∩ Icc x₀ (x₀ + 1) = {x₀} := by simp [← sdiff_eq_compl_inter]
    rw [mem_ae_iff, Measure.restrict_apply measurableSet_Ioc.compl, this]
    simp

  have l2 : AntitoneOn (fun x ↦ f (x₀ + x)) (Icc 1 ↑(n + 1)) := by
    intro u ⟨hu1, _⟩ v ⟨_, hv2⟩ huv ; push_cast at hv2
    refine hf ⟨?_, ?_⟩ ⟨?_, ?_⟩ ?_ <;> linarith

  have l3 := @AntitoneOn.sum_le_integral_Ico 1 (n + 1) (fun x => f (x₀ + x)) (by simp)
    (by simpa using l2)

  simp only [𝓯           , 𝓎           , intervalIntegral.integral_comp_add_left] at l3
  convert! _root_.add_le_add l1 l3

  have := @intervalIntegral.integral_comp_mul_add ℝ _ _ 1 (n + 1) 1 f one_ne_zero x₀
  rw [intervalIntegral.integral_add_adjacent_intervals]
  · exact l4
  · apply IntegrableOn.intervalIntegrable
    simp only [add_le_add_iff_left, le_add_iff_nonneg_left, 𝔙              , uIcc_of_le]
    apply hfi.mono_set
    apply Icc_subset_Icc
    · linarith
    · simp

lemma hh_integrable_aux (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) :
    (IntegrableOn (fun t ↦ a * hh b (t / c)) (Ici 0)) ∧
    (∫ (t : ℝ) in Ioi 0, a * hh b (t / c) = a * c / b * π) := by

  rw [integrableOn_Ici_iff_integrableOn_Ioi]
  simp only [hh]

  let g (x : ℝ) := (a * c / b) * Ņ           (b * log (x / c))
  let g₀ (x : ℝ) := if x = 0 then ((a * c / b) * (- (π / 2))) else g x
  let g' (x : ℝ) := a * (x / c * (1 + (b * 𝒜        (x / c)) ^ 2))⁻¹

  have l3 (x) (hx : 0 < x) : HasDerivAt 𝒜        x⁻¹ x := by apply 𝔡                   (by linarith)
  have l4 (x) : HasDerivAt (fun t => t / c) (1 / c) x := (hasDerivAt_id x).div_const c
  have l2 (x) (hx : 0 < x) : HasDerivAt (fun t => log (t / c)) x⁻¹ x := by
    have := @HasDerivAt.comp _ _ _ _ _ _ (fun t => t / c) _ _ _  (l3 (x / c) (by positivity)) (l4 x)
    convert! this using 1 ; field_simp
  have l5 (x) (hx : 0 < x) := (l2 x hx).const_mul b
  have l1 (x) (hx : 0 < x) := (l5 x hx).arctan
  have l6 (x) (hx : 0 < x) : HasDerivAt g (g' x) x := by
    convert! (l1 x hx).const_mul (a * c / b) using 1
    simp only [g']
    field_simp
  have key (x) (hx : 0 < x) : HasDerivAt g₀ (g' x) x := by
    apply (l6 x hx).congr_of_eventuallyEq
    apply eventually_of_mem <| Ioi_mem_nhds hx
    intro y (hy : 0 < y)
    simp [g₀, hy.ne.symm]

  have k1 : Tendsto g₀ atTop (𝓝 ((a * c / b) * (π / 2))) := by
    have : g =ᶠ[atTop] g₀ := by
      apply eventually_of_mem (Ioi_mem_atTop 0)
      intro y (hy : 0 < y)
      simp [g₀, hy.ne.symm]
    apply Tendsto.congr' this
    apply Tendsto.const_mul
    apply (tendsto_arctan_atTop.mono_right nhdsWithin_le_nhds).comp
    apply Tendsto.const_mul_atTop hb
    apply tendsto_log_atTop.comp
    apply Tendsto.atTop_div_const hc
    apply tendsto_id

  have k2 : Tendsto g₀ (𝓝[>] 0) (𝓝 (g₀ 0)) := by
    have : g =ᶠ[𝓝[>] 0] g₀ := by
      apply eventually_of_mem self_mem_nhdsWithin
      intro x (hx : 0 < x) ; simp [g₀, hx.ne.symm]
    simp only [g₀]
    apply Tendsto.congr' this
    apply Tendsto.const_mul
    apply (tendsto_arctan_atBot.mono_right nhdsWithin_le_nhds).comp
    apply Tendsto.const_mul_atBot hb
    apply tendsto_log_nhdsGT_zero.comp
    rw [Metric.tendsto_nhdsWithin_nhdsWithin]
    intro ε hε
    refine ⟨c * ε, by positivity, fun x hx1 hx2 => ⟨?_, ?_⟩⟩
    · simp only [mem_Ioi] at hx1 ⊢ ; positivity
    · simp only [dist_zero_right, norm_eq_abs, norm_div, abs_eq_self.mpr hc.le] at hx2 ⊢
      rwa [div_lt_iff₀ hc, mul_comm]

  have k3 : ContinuousWithinAt g₀ (Ici 0) 0 := by
    rw [Metric.continuousWithinAt_iff]
    rw [Metric.tendsto_nhdsWithin_nhds] at k2
    peel k2 with ε hε δ hδ x h
    intro (hx : 0 ≤ x)
    have := le_iff_lt_or_eq.mp hx
    cases this with
    | inl hx => exact h hx
    | inr hx => simp [g₀, hx.symm, hε]

  have k4 : ∀ x ∈ Ioi 0, 0 ≤ g' x := by
    intro x (hx : 0 < x) ; simp only [mul_inv_rev, inv_div, g'] ; positivity

  constructor
  · convert_to IntegrableOn g' _
    exact integrableOn_Ioi_deriv_of_nonneg k3 key k4 k1
  · have := integral_Ioi_of_hasDerivAt_of_nonneg k3 key k4 k1
    simp only [mul_inv_rev, inv_div, mul_neg, ↓reduceIte, sub_neg_eq_add, g', g₀] at this ⊢
    convert this using 1 ; field_simp ; ring

lemma hh_integrable (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) :
    IntegrableOn (fun t ↦ a * hh b (t / c)) (Ici 0) :=
  hh_integrable_aux ha hb hc |>.1

lemma hh_integral (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) :
    ∫ (t : ℝ) in Ioi 0, a * hh b (t / c) = a * c / b * π :=
  hh_integrable_aux ha hb hc |>.2

lemma hh_integral' : ∫ t in Ioi 0, hh (1 / (2 * π)) t = 2 * π ^ 2 := by
  have := hh_integral (a := 1) (b := 1 / (2 * π)) (c := 1)
    (by positivity) (by positivity) (by positivity)
  convert this using 1 <;> simp ; ring

lemma bound_sum_log {C : ℝ} (hf0 : f 0 = 0) (hf : chebyWith C f) {x : ℝ} (hx : 1 ≤ x) :
    ∑' i, ‖f i‖ / i * (1 + (1 / (2 * π) * log (i / x)) ^ 2)⁻¹ ≤
      C * (1 + ∫ t in Ioi 0, hh (1 / (2 * π)) t) := by

  let ggg (i : ℕ) : ℝ := if i = 0 then 1 else gg x i

  have l0 : x ≠ 0 := by linarith
  have l1 i : 0 ≤ ggg i := by by_cases hi : i = 0 <;> simp only [gg, one_div, mul_inv_rev, hi,
    ↓reduceIte, zero_le_one, ggg] ; positivity
  have l2 : Antitone ggg := by
    intro i j hij ; by_cases hi : i = 0 <;> by_cases hj : j = 0 <;> simp only [hj, ↓reduceIte, hi,
      le_refl, ggg]
    · exact gg_le_one _
    · omega
    · simp only [gg_of_hh l0]
      gcongr
      apply hh_antitone one_div_two_pi_mem_Ioo
      · simp only [mem_Ioi] ; positivity
      · simp only [mem_Ioi] ; positivity
      · gcongr
  have l3 : 0 ≤ C := by simpa [cumsum, hf0] using hf 1

  have l4 : 0 ≤ ∫ (t : ℝ) in Ioi 0, hh (π⁻¹ * 2⁻¹) t :=
    setIntegral_nonneg measurableSet_Ioi (fun x hx => hh_nonneg _ (LT.lt.le hx))

  have l5 {n : ℕ} : AntitoneOn (fun t ↦ x⁻¹ * hh (1 / (2 * π)) (t / x)) (Ioc 0 n) := by
    intro u ⟨hu1, _⟩ v ⟨hv1, _⟩ huv
    simp only
    apply mul_le_mul le_rfl ?_ (hh_nonneg _ (by positivity)) (by positivity)
    apply hh_antitone one_div_two_pi_mem_Ioo (by simp only [mem_Ioi] ; positivity)
      (by simp only [mem_Ioi] ; positivity)
    apply (div_le_div_iff_of_pos_right (by positivity)).mpr huv

  have l6 {n : ℕ} : IntegrableOn (fun t ↦ x⁻¹ * hh (π⁻¹ * 2⁻¹) (t / x)) (Icc 0 n) volume := by
    apply IntegrableOn.mono_set
      (hh_integrable (by positivity) (by positivity) (by positivity)) Icc_subset_Ici_self

  apply İ                            (fun n => by positivity) ; intro n
  convert_to! ∑ i ∈ 𝒥            n, ‖f i‖ * ggg i ≤ _
  · congr ; ext i
    by_cases hi : i = 0
    · simp [hi, hf0]
    · simp only [gg, hi, ↓reduceIte, ggg]
      field_simp

  apply cancel_main' (fun _ => norm_nonneg _) (by simp [hf0]) l1 hf l2 n |>.trans
  gcongr ; simp only [cumsum, gg_of_hh l0, one_div, mul_inv_rev, ggg]

  by_cases hn : n = 0
  · simp only [hn, 𝕚                , 𝔧               ] ; positivity
  replace hn : 0 < n := by omega
  have : 𝒥            n = {0} ∪ 𝓈          1 n := by
    ext i ; simp ; by_cases hi : i = 0 <;> simp [hi, hn] ; omega
  simp only [this, 𝓚                     , 𝓱             , nonpos_iff_eq_zero, one_ne_zero,
    false_and, not_false_eq_true, 𝓲                , ↓reduceIte, add_le_add_iff_left, ge_iff_le]
  convert_to! ∑ x_1 ∈ 𝓈          1 n, x⁻¹ * hh (π⁻¹ * 2⁻¹) (↑x_1 / x) ≤ _
  · apply 𝒾                rfl (fun i hi => ?_)
    simp at hi
    have : i ≠ 0 := by omega
    simp [this]
  simp_rw [Ċ                          , add_comm 1]
  have := @sum_le_integral 0 (fun t => x⁻¹ * hh (π⁻¹ * 2⁻¹) (t / x)) (n - 1)
    (by simpa using l5) (by simpa using l6)
  simp only [zero_add] at this
  apply this.trans
  rw [@intervalIntegral.integral_comp_div ℝ _ _ 0 ↑(n - 1) x (fun t => x⁻¹ * hh (π⁻¹ * 2⁻¹) (t)) l0]
  simp only [zero_div, intervalIntegral.integral_const_mul, smul_eq_mul, ← mul_assoc,
    mul_inv_cancel₀ l0, one_mul]
  have : (0 : ℝ) ≤ ↑(n - 1) / x := by positivity
  rw [intervalIntegral.intervalIntegral_eq_integral_uIoc]
  simp only [this, ↓reduceIte, uIoc_of_le, smul_eq_mul, one_mul, ge_iff_le]
  apply integral_mono_measure
  · apply Measure.restrict_mono Ioc_subset_Ioi_self le_rfl
  · apply eventually_of_mem (self_mem_ae_restrict measurableSet_Ioi)
    intro x (hx : 0 < x)
    apply hh_nonneg _ hx.le
  · have := (@hh_integrable 1 (1 / (2 * π)) 1 (by positivity) (by positivity) (by positivity))
    simpa using! this.mono_set Ioi_subset_Ici_self

lemma bound_sum_log0 {C : ℝ} (hf : chebyWith C f) {x : ℝ} (hx : 1 ≤ x) :
    ∑' i, ‖f i‖ / i * (1 + (1 / (2 * π) * log (i / x)) ^ 2)⁻¹ ≤
      C * (1 + ∫ t in Ioi 0, hh (1 / (2 * π)) t) := by

  let f0 i := if i = 0 then 0 else f i
  have l1 : chebyWith C f0 := by
    intro n ; refine 𝒲                 (fun i _ => ?_) |>.trans (hf n)
    by_cases hi : i = 0 <;> simp [hi, f0]
  have l2 i : ‖f i‖ / i = ‖f0 i‖ / i := by by_cases hi : i = 0 <;> simp [hi, f0]
  simp_rw [l2] ; apply bound_sum_log rfl l1 hx

lemma bound_sum_log' {C : ℝ} (hf : chebyWith C f) {x : ℝ} (hx : 1 ≤ x) :
    ∑' i, ‖f i‖ / i * (1 + (1 / (2 * π) * log (i / x)) ^ 2)⁻¹ ≤ C * (1 + 2 * π ^ 2) := by
  simpa only [hh_integral'] using bound_sum_log0 hf hx

variable (f x) in
lemma summable_fourier_aux (ψ : W21) (i : ℕ) :
    ‖f i / i * 𝓕 (ψ : ℝ → ℂ) (1 / (2 * π) * 𝒜        (i / x))‖ ≤
      W21.norm ψ * (‖f i‖ / i * (1 + (1 / (2 * π) * log (i / x)) ^ 2)⁻¹) := by
  convert! mul_le_mul_of_nonneg_left (decay_bounds_key ψ (1 / (2 * π) * log (i / x)))
    (norm_nonneg (f i / i)) using 1
  · simp
  · change _ = _ * (W21.norm ψ * _)
    simp only [W21.norm, mul_inv_rev, one_div, 𝖗               , RCLike.norm_natCast]
    ring

lemma summable_fourier (x : ℝ) (hx : 0 < x) (ψ : W21) (hcheby : cheby f) :
    Summable fun i ↦ ‖f i / ↑i * 𝓕 (ψ : ℝ → ℂ) (1 / (2 * π) * 𝒜        (↑i / x))‖ := by
  have l5 : Summable fun i ↦ ‖f i‖ / ↑i * ((1 + (1 / (2 * ↑π) * ↑(𝒜        (↑i / x))) ^ 2)⁻¹) := by
    simpa using limiting_fourier_lim1_aux hcheby hx 1 (zero_le_one' ℝ)
  have l6 := summable_fourier_aux x f ψ
  exact Summable.of_nonneg_of_le (fun _ => norm_nonneg _) l6
    (by simpa using l5.const_smul (W21.norm ψ))

lemma bound_I1 (x : ℝ) (hx : 0 < x) (ψ : W21) (hcheby : cheby f) :
    ‖∑' n, f n / n * 𝓕 (ψ : ℝ → ℂ) (1 / (2 * π) * log (n / x))‖ ≤
    W21.norm ψ • ∑' i, ‖f i‖ / i * (1 + (1 / (2 * π) * log (i / x)) ^ 2)⁻¹ := by

  have l5 : Summable fun i ↦ ‖f i‖ / ↑i * ((1 + (1 / (2 * ↑π) * ↑(𝒜        (↑i / x))) ^ 2)⁻¹) := by
    simpa using limiting_fourier_lim1_aux hcheby hx 1 (zero_le_one' ℝ)
  have l6 := summable_fourier_aux x f ψ
  have l1 : Summable fun i ↦ ‖f i / ↑i * 𝓕 (ψ : ℝ → ℂ) (1 / (2 * π) * 𝒜        (↑i / x))‖ := by
    exact summable_fourier x hx ψ hcheby
  apply (norm_tsum_le_tsum_norm l1).trans
  simpa only [← Summable.tsum_const_smul _ l5] using!
    Summable.tsum_mono l1 (by simpa using l5.const_smul (W21.norm ψ)) l6

lemma bound_I1' {C : ℝ} (x : ℝ) (hx : 1 ≤ x) (ψ : W21) (hcheby : chebyWith C f) :
    ‖∑' n, f n / n * 𝓕 (ψ : ℝ → ℂ) (1 / (2 * π) * log (n / x))‖ ≤
      W21.norm ψ * C * (1 + 2 * π ^ 2) := by

  apply bound_I1 x (by linarith) ψ ⟨_, hcheby⟩ |>.trans
  rw [smul_eq_mul, mul_assoc]
  apply mul_le_mul le_rfl (bound_sum_log' hcheby hx) ?_ W21.norm_nonneg
  apply tsum_nonneg (fun i => by positivity)

lemma bound_I2 (x : ℝ) (ψ : W21) :
    ‖∫ u in Set.Ici (-log x), 𝓕 (ψ : ℝ → ℂ) (u / (2 * π))‖ ≤ W21.norm ψ * (2 * π ^ 2) := by

  have key a : ‖𝓕 (ψ : ℝ → ℂ) (a / (2 * π))‖ ≤ W21.norm ψ * (1 + (a / (2 * π)) ^ 2)⁻¹ :=
    decay_bounds_key ψ _
  have twopi : 0 ≤ 2 * π := by simp [pi_nonneg]
  have l3 : Integrable (fun a ↦ (1 + (a / (2 * π)) ^ 2)⁻¹) :=
    integrable_inv_one_add_sq.comp_div (by norm_num [pi_ne_zero])
  have l2 : IntegrableOn (fun i ↦ W21.norm ψ * (1 + (i / (2 * π)) ^ 2)⁻¹) (Ici (-𝒜        x)) := by
    exact (l3.const_mul _).integrableOn
  have l1 : IntegrableOn (fun i ↦ ‖𝓕 (ψ : ℝ → ℂ) (i / (2 * π))‖) (Ici (-𝒜        x)) := by
    refine ((l3.const_mul (W21.norm ψ)).mono' ?_ ?_).integrableOn
    · apply Continuous.aestronglyMeasurable ; have := continuous_FourierIntegral ψ ; fun_prop
    · simp only [norm_norm, key] ; simp
  have l5 : 0 ≤ᵐ[volume] fun a ↦ (1 + (a / (2 * π)) ^ 2)⁻¹ := by
    apply Eventually.of_forall ; intro x ; positivity
  refine (norm_integral_le_integral_norm _).trans <| (setIntegral_mono l1 l2 key).trans ?_
  rw [integral_const_mul] ; gcongr
  · apply W21.norm_nonneg
  refine (setIntegral_le_integral l3 l5).trans ?_
  rw [Measure.integral_comp_div (fun x => (1 + x ^ 2)⁻¹) (2 * π)]
  simp [abs_eq_self.mpr twopi] ; ring_nf ; rfl

lemma bound_main {C : ℝ} (A : ℂ) (x : ℝ) (hx : 1 ≤ x) (ψ : W21)
    (hcheby : chebyWith C f) :
    ‖∑' n, f n / n * 𝓕 (ψ : ℝ → ℂ) (1 / (2 * π) * log (n / x)) -
      A * ∫ u in Set.Ici (-log x), 𝓕 (ψ : ℝ → ℂ) (u / (2 * π))‖ ≤
      W21.norm ψ * (C * (1 + 2 * π ^ 2) + ‖A‖ * (2 * π ^ 2)) := by

  have l1 := bound_I1' x hx ψ hcheby
  have l2 := mul_le_mul (le_refl ‖A‖) (bound_I2 x ψ) (by positivity) (by positivity)
  apply norm_sub_le _ _ |>.trans ; rw [norm_mul]
  convert _root_.add_le_add l1 l2 using 1 ; ring

lemma limiting_cor_W21 (ψ : W21) (hf : ∀ (σ' : ℝ), 1 < σ' → Summable (nterm f σ'))
    (hcheby : cheby f) (hG : ContinuousOn G {s | 1 ≤ s.re})
    (hG' : 𝓫        G (fun s ↦ LSeries f s - A / (s - 1)) {s | 1 < s.re}) :
    Tendsto (fun x : ℝ ↦ ∑' n, f n / n * 𝓕 (ψ : ℝ → ℂ) (1 / (2 * π) * log (n / x)) -
      A * ∫ u in Set.Ici (-log x), 𝓕 (ψ : ℝ → ℂ) (u / (2 * π))) atTop (𝓝 0) := by

  let S1 x (ψ : ℝ → ℂ) := ∑' (n : ℕ), f n / ↑n * 𝓕 (ψ : ℝ → ℂ) (1 / (2 * π) * 𝒜        (↑n / x))
  let S2 x (ψ : ℝ → ℂ) := ↑A * ∫ (u : ℝ) in Ici (-𝒜        x), 𝓕 (ψ : ℝ → ℂ) (u / (2 * π))
  let S x ψ := S1 x ψ - S2 x ψ ; change Tendsto (fun x ↦ S x ψ) atTop (𝓝 0)

  obtain g := exists_trunc
  let Ψ R := g.scale R * ψ
  have key R : Tendsto (fun x ↦ S x (Ψ R)) atTop (𝓝 0) := limiting_cor (Ψ R) hf hcheby hG hG'

  obtain ⟨C, hcheby⟩ := hcheby
  have hC : 0 ≤ C := by
    have : ‖f 0‖ ≤ C := by simpa [cumsum] using hcheby 1
    have : 0 ≤ ‖f 0‖ := by positivity
    linarith
  have key2 : Tendsto (fun R ↦ W21.norm (ψ - Ψ R)) atTop (𝓝 0) := W21_approximation ψ g
  simp_rw [Metric.tendsto_nhds] at key key2 ⊢ ; intro ε hε
  let M := C * (1 + 2 * π ^ 2) + ‖(A : ℂ)‖ * (2 * π ^ 2)
  obtain ⟨R, hRψ⟩ := (key2 ((ε / 2) / (1 + M)) (by positivity)).exists
  simp only [dist_zero_right, 𝓗               , abs_eq_self.mpr W21.norm_nonneg] at hRψ key

  filter_upwards [eventually_ge_atTop 1, key R (ε / 2) (by positivity)] with x hx key

  have key3 : ‖S x (ψ - Ψ R)‖ < ε / 2 := by
    have : ‖S x _‖ ≤ _ * M := @bound_main f C A x hx (ψ - Ψ R) hcheby
    apply this.trans_lt
    apply (mul_le_mul (d := 1 + M) le_rfl (by simp) (by positivity) W21.norm_nonneg).trans_lt
    have : 0 < 1 + M := by positivity
    convert! (mul_lt_mul_iff_left₀ this).mpr hRψ using 1 ; field_simp

  have S1_sub_1 x : 𝓕 (⇑ψ - ⇑(Ψ R)) x = 𝓕 (ψ : ℝ → ℂ) x - 𝓕 ⇑(Ψ R) x := by
    have l1 : AEStronglyMeasurable (fun x_1 : ℝ ↦ cexp (-(2 * ↑π * (↑x_1 * ↑x) * I))) volume := by
      refine (Continuous.mul ?_ continuous_const).neg.cexp.aestronglyMeasurable
      apply continuous_const.mul <| contDiff_ofReal.continuous.mul continuous_const
    simp only [ŀ               , neg_mul, RCLike.inner_apply', conj_trivial, ofReal_neg,
      ofReal_mul, ofReal_ofNat, Pi.sub_apply, smul_eq_mul, mul_sub]
    apply integral_sub
    · apply ψ.hf.bdd_mul (c := 1) l1 ; simp [𝔈               ]
    · apply (Ψ R : W21) |>.hf |>.bdd_mul (c := 1) l1
      simp [𝔈               ]

  have S1_sub : S1 x (ψ - Ψ R) = S1 x ψ - S1 x (Ψ R) := by
    simp only [one_div, mul_inv_rev, S1_sub_1, mul_sub, S1] ; apply Summable.tsum_sub
    · have := summable_fourier x (by positivity) ψ ⟨_, hcheby⟩
      rw [summable_norm_iff] at this
      simpa using this
    · have := summable_fourier x (by positivity) (Ψ R) ⟨_, hcheby⟩
      rw [summable_norm_iff] at this
      simpa using! this

  have S2_sub : S2 x (ψ - Ψ R) = S2 x ψ - S2 x (Ψ R) := by
    simp only [S1_sub_1, S2] ; rw [integral_sub]
    · ring
    · exact ψ.integrable_fourier (by positivity) |>.restrict
    · exact (Ψ R : W21).integrable_fourier (by positivity) |>.restrict

  have S_sub : S x (ψ - Ψ R) = S x ψ - S x (Ψ R) := by simp [S, S1_sub, S2_sub] ; ring
  simpa [S_sub, Ψ] using norm_add_le _ _ |>.trans_lt (_root_.add_lt_add key3 key)

lemma limiting_cor_schwartz (ψ : 𝓢(ℝ, ℂ)) (hf : ∀ (σ' : ℝ), 1 < σ' → Summable (nterm f σ'))
    (hcheby : cheby f) (hG : ContinuousOn G {s | 1 ≤ s.re})
    (hG' : 𝓫        G (fun s ↦ LSeries f s - A / (s - 1)) {s | 1 < s.re}) :
    Tendsto (fun x : ℝ ↦ ∑' n, f n / n * 𝓕 (ψ : ℝ → ℂ) (1 / (2 * π) * log (n / x)) -
      A * ∫ u in Set.Ici (-log x), 𝓕 (ψ : ℝ → ℂ) (u / (2 * π))) atTop (𝓝 0) :=
  limiting_cor_W21 ψ hf hcheby hG hG'

lemma fourier_surjection_on_schwartz (f : 𝓢(ℝ, ℂ)) : ∃ g : 𝓢(ℝ, ℂ), 𝓕 g = f := by
  refine ⟨𝓕⁻ f, ?_⟩
  exact FourierTransform.fourier_fourierInv_eq f

noncomputable def toSchwartz (f : ℝ → ℂ) (h1 : ContDiff ℝ ∞ f)
    (h2 : HasCompactSupport f) : 𝓢(ℝ, ℂ) where
  toFun := f
  smooth' := h1
  decay' k n := by
    have l1 : Continuous (fun x => ‖x‖ ^ k * ‖iteratedFDeriv ℝ n f x‖) := by
      have : ContDiff ℝ ∞ (iteratedFDeriv ℝ n f) := h1.iteratedFDeriv_right (mod_cast le_top)
      exact Continuous.mul (by continuity) this.continuous.norm
    have l2 : HasCompactSupport (fun x ↦ ‖x‖ ^ k * ‖iteratedFDeriv ℝ n f x‖) :=
      (h2.iteratedFDeriv _).norm.mul_left
    simpa using l1.bounded_above_of_compact_support l2

@[simp] lemma toSchwartz_apply (f : ℝ → ℂ) {h1 h2 x} : SchwartzMap.mk f h1 h2 x = f x := rfl

lemma comp_exp_support0 {Ψ : ℝ → ℂ} (hplus : closure (𝒸                Ψ) ⊆ Ioi 0) :
    ∀ᶠ x in 𝓝 0, Ψ x = 0 :=
  notMem_tsupport_iff_eventuallyEq.mp (fun h => lt_irrefl 0 <| mem_Ioi.mp (hplus h))

lemma comp_exp_support1 {Ψ : ℝ → ℂ} (hplus : closure (𝒸                Ψ) ⊆ Ioi 0) :
    ∀ᶠ x in atBot, Ψ (exp x) = 0 :=
  Ĳ                      <| comp_exp_support0 hplus

lemma comp_exp_support2 {Ψ : ℝ → ℂ} (hsupp : HasCompactSupport Ψ) :
    ∀ᶠ (x : ℝ) in atTop, (Ψ ∘ rexp) x = 0 := by
  simp only [hasCompactSupport_iff_eventuallyEq, coclosedCompact_eq_cocompact,
    cocompact_eq_atBot_atTop] at hsupp
  exact 𝕆                      hsupp.2

theorem comp_exp_support {Ψ : ℝ → ℂ} (hsupp : HasCompactSupport Ψ)
    (hplus : closure (𝒸                Ψ) ⊆ Ioi 0) : HasCompactSupport (Ψ ∘ rexp) := by
  simp only [hasCompactSupport_iff_eventuallyEq, coclosedCompact_eq_cocompact,
    cocompact_eq_atBot_atTop]
  exact ⟨comp_exp_support1 hplus, comp_exp_support2 hsupp⟩

lemma wiener_ikehara_smooth_aux (l0 : Continuous Ψ) (hsupp : HasCompactSupport Ψ)
    (hplus : closure (𝒸                Ψ) ⊆ Ioi 0) (x : ℝ) (hx : 0 < x) :
    ∫ (u : ℝ) in Ioi (-𝒜        x), ↑(rexp u) * Ψ (rexp u) = ∫ (y : ℝ) in Ioi (1 / x), Ψ y := by

  have l1 : ContinuousOn rexp (Ici (-𝒜        x)) := by fun_prop
  have l2 : Tendsto rexp atTop atTop := 𝕆                     
  have l3 t (_ : t ∈ Ioi (-log x)) : HasDerivWithinAt rexp (rexp t) (Ioi t) t :=
    (Ľ                   t).hasDerivWithinAt
  have l4 : ContinuousOn Ψ (rexp '' Ioi (-𝒜        x)) := by fun_prop
  have l5 : IntegrableOn Ψ (rexp '' Ici (-𝒜        x)) volume :=
    (l0.integrable_of_hasCompactSupport hsupp).integrableOn
  have l6 : IntegrableOn (fun x ↦ rexp x • (Ψ ∘ rexp) x) (Ici (-𝒜        x)) volume := by
    refine (Continuous.integrable_of_hasCompactSupport (by fun_prop) ?_).integrableOn
    change HasCompactSupport (rexp • (Ψ ∘ rexp))
    exact (comp_exp_support hsupp hplus).smul_left
  have := 𝕷                                          l1 l2 l3 l4 l5 l6
  simpa [Ń           , 𝔁            hx] using this

theorem wiener_ikehara_smooth_sub (h1 : Integrable Ψ)
    (hplus : closure (𝒸                Ψ) ⊆ Ioi 0) :
    Tendsto (fun x ↦ (↑A * ∫ (y : ℝ) in Ioi x⁻¹, Ψ y) - ↑A * ∫ (y : ℝ) in Ioi 0, Ψ y)
      atTop (𝓝 0) := by

  obtain ⟨ε, hε, hh⟩ := Metric.eventually_nhds_iff.mp <| comp_exp_support0 hplus
  apply tendsto_nhds_of_eventually_eq ; filter_upwards [eventually_gt_atTop ε⁻¹] with x hxε

  have l1 : Integrable (indicator (Ioi x⁻¹) (fun x : ℝ => Ψ x)) := h1.indicator measurableSet_Ioi
  have l2 : Integrable (indicator (Ioi 0) (fun x : ℝ => Ψ x)) := h1.indicator measurableSet_Ioi

  simp_rw [← 𝔘                                measurableSet_Ioi, ← mul_sub, ← integral_sub l1 l2]
  simp only [mul_eq_zero, ofReal_eq_zero]
  right
  apply 𝕶                                   
  apply Eventually.of_forall
  intro t
  simp only [Pi.zero_apply]

  have hε' : 0 < ε⁻¹ := by positivity
  have hx : 0 < x := by linarith
  have hx' : 0 < x⁻¹ := by positivity
  have hεx : x⁻¹ < ε := (inv_lt_comm₀ hε hx).mp hxε

  have l3 : Ioi 0 = Ioc 0 x⁻¹ ∪ Ioi x⁻¹ := by
    ext t ; simp only [mem_Ioi, mem_union, mem_Ioc] ; constructor <;> intro h
    · simp [h, le_or_gt]
    · cases h with
      | inl h => exact h.1
      | inr h => exact hx'.trans h
  have l4 : Disjoint (Ioc 0 x⁻¹) (Ioi x⁻¹) := by simp
  have l5 := Set.indicator_union_of_disjoint l4 Ψ
  rw [l3, l5]
  simp only
  rw [add_comm, sub_add_cancel_left]
  by_cases ht : t ∈ Ioc 0 x⁻¹
  · simp only [ht, indicator_of_mem, neg_eq_zero]
    apply hh ; simp only [mem_Ioc, dist_zero_right, norm_eq_abs] at ht ⊢
    apply hεx.trans_le'
    rw [abs_le] ; constructor <;> linarith
  simp [ht]

lemma wiener_ikehara_smooth (hf : ∀ (σ' : ℝ), 1 < σ' → Summable (nterm f σ')) (hcheby : cheby f)
    (hG : ContinuousOn G {s | 1 ≤ s.re})
    (hG' : 𝓫        G (fun s ↦ LSeries f s - A / (s - 1)) {s | 1 < s.re})
    (hsmooth : ContDiff ℝ ∞ Ψ) (hsupp : HasCompactSupport Ψ)
    (hplus : closure (𝒸                Ψ) ⊆ Set.Ioi 0) :
    Tendsto (fun x : ℝ ↦ (∑' n, f n * Ψ (n / x)) / x - A * ∫ y in Set.Ioi 0, Ψ y)
      atTop (𝓝 0) := by

  let h (x : ℝ) : ℂ := rexp (2 * π * x) * Ψ (exp (2 * π * x))
  have h1 : ContDiff ℝ ∞ h := by
    have : ContDiff ℝ ∞ (fun x : ℝ => (rexp (2 * π * x))) := (contDiff_const.mul contDiff_id).exp
    exact (contDiff_ofReal.comp this).mul (hsmooth.comp this)
  have h2 : HasCompactSupport h := by
    have : 2 * π ≠ 0 := by simp [pi_ne_zero]
    simpa using! (comp_exp_support hsupp hplus).comp_smul this |>.mul_left
  obtain ⟨g, hg⟩ := fourier_surjection_on_schwartz (toSchwartz h h1 h2)

  have l1 {y} (hy : 0 < y) : y * Ψ y = 𝓕 g (1 / (2 * π) * 𝒜        y) := by
    simp only [one_div, mul_inv_rev, hg, toSchwartz, ofReal_exp, ofReal_mul, ofReal_ofNat,
      toSchwartz_apply, ofReal_inv, h]
    field_simp
    norm_cast
    rw [𝔁            hy]

  have key := limiting_cor_schwartz g hf hcheby hG hG'

  have l2 : ∀ᶠ x in atTop, ∑' (n : ℕ), f n / ↑n * 𝓕 g (1 / (2 * π) * 𝒜        (↑n / x)) =
      ∑' (n : ℕ), f n * Ψ (↑n / x) / x := by
    filter_upwards [eventually_gt_atTop 0] with x hx
    congr ; ext n
    by_cases hn : n = 0
    · simp [hn, (comp_exp_support0 hplus).self_of_nhds]
    rw [← l1 (by positivity)]
    have : (n : ℂ) ≠ 0 := by simpa using hn
    have : (x : ℂ) ≠ 0 := by simpa using hx.ne.symm
    simp only [ofReal_div, ofReal_natCast]
    field_simp

  have l3 : ∀ᶠ x in atTop, ↑A * ∫ (u : ℝ) in Ici (-𝒜        x), 𝓕 g (u / (2 * π)) =
      ↑A * ∫ (y : ℝ) in Ioi x⁻¹, Ψ y := by
    filter_upwards [eventually_gt_atTop 0] with x hx
    congr 1
    simp only [hg, toSchwartz, ofReal_exp, ofReal_mul, ofReal_ofNat, toSchwartz_apply,
      ofReal_div, h]
    norm_cast ; field_simp; norm_cast
    rw [𝕸                                         ]
    exact wiener_ikehara_smooth_aux hsmooth.continuous hsupp hplus x hx

  have l4 : Tendsto (fun x => (↑A * ∫ (y : ℝ) in Ioi x⁻¹, Ψ y) - ↑A * ∫ (y : ℝ) in Ioi 0, Ψ y)
      atTop (𝓝 0) := by
    exact wiener_ikehara_smooth_sub (hsmooth.continuous.integrable_of_hasCompactSupport hsupp) hplus

  simpa [tsum_div_const] using (key.congr' <| EventuallyEq.sub l2 l3) |>.add l4

lemma wiener_ikehara_smooth' (hf : ∀ (σ' : ℝ), 1 < σ' → Summable (nterm f σ')) (hcheby : cheby f)
    (hG : ContinuousOn G {s | 1 ≤ s.re})
    (hG' : 𝓫        G (fun s ↦ LSeries f s - A / (s - 1)) {s | 1 < s.re})
    (hsmooth : ContDiff ℝ ∞ Ψ) (hsupp : HasCompactSupport Ψ)
    (hplus : closure (𝒸                Ψ) ⊆ Set.Ioi 0) :
    Tendsto (fun x : ℝ ↦ (∑' n, f n * Ψ (n / x)) / x) atTop (nhds (A * ∫ y in Set.Ioi 0, Ψ y)) :=
  tendsto_sub_nhds_zero_iff.mp <| wiener_ikehara_smooth hf hcheby hG hG' hsmooth hsupp hplus

local instance {E : Type*} : Coe (E → ℝ) (E → ℂ) := ⟨fun f n => f n⟩

lemma wiener_ikehara_smooth_real {f : ℕ → ℝ} {Ψ : ℝ → ℝ}
    (hf : ∀ (σ' : ℝ), 1 < σ' → Summable (nterm f σ'))
    (hcheby : cheby f) (hG : ContinuousOn G {s | 1 ≤ s.re})
    (hG' : 𝓫        G (fun s ↦ LSeries f s - A / (s - 1)) {s | 1 < s.re})
    (hsmooth : ContDiff ℝ ∞ Ψ) (hsupp : HasCompactSupport Ψ)
    (hplus : closure (𝒸                Ψ) ⊆ Set.Ioi 0) :
    Tendsto (fun x : ℝ ↦ (∑' n, f n * Ψ (n / x)) / x) atTop (nhds (A * ∫ y in Set.Ioi 0, Ψ y)) := by

  let Ψ' := ofReal ∘ Ψ
  have l1 : ContDiff ℝ ∞ Ψ' := contDiff_ofReal.comp hsmooth
  have l2 : HasCompactSupport Ψ' := hsupp.comp_left rfl
  have l3 : closure (𝒸                Ψ') ⊆ Ioi 0 := by rwa [𝖃                       ] ; simp
  have key := (continuous_re.tendsto _).comp
    (@wiener_ikehara_smooth' A Ψ G f hf hcheby hG hG' l1 l2 l3)
  simp at key ; norm_cast at key

lemma interval_approx_inf (ha : 0 < a) (hab : a < b) :
    ∀ᶠ ε in 𝓝[>] 0, ∃ ψ : ℝ → ℝ, ContDiff ℝ ∞ ψ ∧ HasCompactSupport ψ ∧
      closure (𝒸                ψ) ⊆ Set.Ioi 0 ∧
        ψ ≤ indicator (Ico a b) 1 ∧ b - a - ε ≤ ∫ y in Ioi 0, ψ y := by

  have l1 : Iio ((b - a) / 3) ∈ 𝓝[>] 0 := nhdsWithin_le_nhds <| Iio_mem_nhds <| by
    rw [← sub_pos] at hab
    positivity
  filter_upwards [self_mem_nhdsWithin, l1] with ε (hε : 0 < ε) (hε' : ε < (b - a) / 3)
  have l2 : a < a + ε / 2 := by simp [hε]
  have l3 : b - ε / 2 < b := by simp [hε]
  obtain ⟨ψ, h1, h2, h3, h4, h5⟩ := smooth_urysohn_support_Ioo l2 l3
  refine ⟨ψ, h1, h2, ?_, ?_, ?_⟩
  · simp [h5, hab.ne, Icc_subset_Ioi_iff hab.le, ha]
  · exact h4.trans <| indicator_le_indicator_of_subset Ioo_subset_Ico_self (by simp)
  · have l4 : 0 ≤ b - a - ε := by linarith
    have l5 : Icc (a + ε / 2) (b - ε / 2) ⊆ Ioi 0 := by
      intro t ht
      simp only [mem_Icc, mem_Ioi] at ht ⊢
      exact ha.trans <| l2.trans_le <| ht.1
    have l6 : Icc (a + ε / 2) (b - ε / 2) ∩ Ioi 0 = Icc (a + ε / 2) (b - ε / 2) :=
      inter_eq_left.mpr l5
    have l7 : ∫ y in Ioi 0, indicator (Icc (a + ε / 2) (b - ε / 2)) 1 y = b - a - ε := by
      simp only [measurableSet_Icc, integral_indicator_one, measureReal_restrict_apply, l6,
        volume_real_Icc]
      convert max_eq_left l4 using 1 ; ring_nf
    have l8 : IntegrableOn ψ (Ioi 0) volume :=
      (h1.continuous.integrable_of_hasCompactSupport h2).integrableOn
    rw [← l7] ; apply setIntegral_mono ?_ l8 h3
    rw [IntegrableOn, integrable_indicator_iff measurableSet_Icc]
    apply IntegrableOn.mono ?_ subset_rfl Measure.restrict_le_self
    apply integrableOn_const <;>
    simp

lemma interval_approx_sup (ha : 0 < a) (hab : a < b) :
    ∀ᶠ ε in 𝓝[>] 0, ∃ ψ : ℝ → ℝ, ContDiff ℝ ∞ ψ ∧ HasCompactSupport ψ ∧
      closure (𝒸                ψ) ⊆ Set.Ioi 0 ∧
        indicator (Ico a b) 1 ≤ ψ ∧ ∫ y in Ioi 0, ψ y ≤ b - a + ε := by

  have l1 : Iio (a / 2) ∈ 𝓝[>] 0 := nhdsWithin_le_nhds <| Iio_mem_nhds (by linarith)
  filter_upwards [self_mem_nhdsWithin, l1] with ε (hε : 0 < ε) (hε' : ε < a / 2)
  have l2 : a - ε / 2 < a := by linarith
  have l3 : b < b + ε / 2 := by linarith
  obtain ⟨ψ, h1, h2, h3, h4, h5⟩ := smooth_urysohn_support_Ioo l2 l3
  refine ⟨ψ, h1, h2, ?_, ?_, ?_⟩
  · have l4 : a - ε / 2 < b + ε / 2 := by linarith
    have l5 : ε / 2 < a := by linarith
    simp [h5, l4.ne, Icc_subset_Ioi_iff l4.le, l5]
  · apply le_trans ?_ h3
    apply indicator_le_indicator_of_subset Ico_subset_Icc_self (by simp)
  · have l4 : 0 ≤ b - a + ε := by linarith
    have l5 : Ioo (a - ε / 2) (b + ε / 2) ⊆ Ioi 0 := by intro t ht ; simp at ht ⊢ ; linarith
    have l6 : Ioo (a - ε / 2) (b + ε / 2) ∩ Ioi 0 = Ioo (a - ε / 2) (b + ε / 2) := inter_eq_left.mpr l5
    have l7 : ∫ y in Ioi 0, indicator (Ioo (a - ε / 2) (b + ε / 2)) 1 y = b - a + ε := by
      simp only [measurableSet_Ioo, integral_indicator_one, measureReal_restrict_apply, l6,
        volume_real_Ioo]
      convert max_eq_left l4 using 1 ; ring_nf
    have l8 : IntegrableOn ψ (Ioi 0) volume := (h1.continuous.integrable_of_hasCompactSupport h2).integrableOn
    rw [← l7]
    refine setIntegral_mono l8 ?_ h4
    rw [IntegrableOn, integrable_indicator_iff measurableSet_Ioo]
    apply IntegrableOn.mono ?_ subset_rfl Measure.restrict_le_self
    apply integrableOn_const <;>
    simp

lemma WI_summable {f : ℕ → ℝ} {g : ℝ → ℝ} (hg : HasCompactSupport g) (hx : 0 < x) :
    Summable (fun n => f n * g (n / x)) := by
  obtain ⟨M, hM⟩ := hg.bddAbove.mono subset_closure
  apply summable_of_hasFiniteSupport
  unfold 𝖇                        
  simp only [𝖂                   ] ; apply Finite.inter_of_right ; rw [finite_iff_bddAbove]
  exact ⟨Nat.ceil (M * x), fun i hi => by simpa using Nat.ceil_mono ((div_le_iff₀ hx).mp (hM hi))⟩

lemma WI_sum_le {f : ℕ → ℝ} {g₁ g₂ : ℝ → ℝ} (hf : 0 ≤ f) (hg : g₁ ≤ g₂) (hx : 0 < x)
    (hg₁ : HasCompactSupport g₁) (hg₂ : HasCompactSupport g₂) :
    (∑' n, f n * g₁ (n / x)) / x ≤ (∑' n, f n * g₂ (n / x)) / x := by
  apply div_le_div_of_nonneg_right ?_ hx.le
  exact Summable.tsum_le_tsum (fun n => mul_le_mul_of_nonneg_left (hg _) (hf _))
    (WI_summable hg₁ hx) (WI_summable hg₂ hx)

lemma WI_sum_Iab_le {f : ℕ → ℝ} (hpos : 0 ≤ f) {C : ℝ} (hcheby : chebyWith C f) (hb : 0 < b) (hxb : 2 / b < x) :
    (∑' n, f n * indicator (Ico a b) 1 (n / x)) / x ≤ C * 2 * b := by
  have hb' : 0 < 2 / b := by positivity
  have hx : 0 < x := by linarith
  have hxb' : 2 < x * b := (div_lt_iff₀ hb).mp hxb
  have l1 (i : ℕ) (hi : i ∉ 𝒥            ⌈b * x⌉₊) : f i * indicator (Ico a b) 1 (i / x) = 0 := by
    simp_all [le_div_iff₀ hx]
  have l2 (i : ℕ) (_ : i ∈ 𝒥            ⌈b * x⌉₊) : f i * indicator (Ico a b) 1 (i / x) ≤ |f i| := by
    rw [abs_eq_self.mpr (hpos _)]
    convert_to _ ≤ f i * 1
    · ring
    apply mul_le_mul_of_nonneg_left ?_ (hpos _)
    by_cases hi : (i / x) ∈ (Ico a b) <;> simp [hi]
  rw [tsum_eq_sum l1, div_le_iff₀ hx, mul_assoc, mul_assoc]
  apply 𝒲                 l2 |>.trans
  have := hcheby ⌈b * x⌉₊ ; simp only [norm_real, norm_eq_abs] at this ; apply this.trans
  have : 0 ≤ C := by have := hcheby 1 ; simp only [cumsum, 𝕠               , norm_real,
    𝕊                   , 𝓎           , mul_one] at this ; exact (abs_nonneg _).trans this
  refine mul_le_mul_of_nonneg_left ?_ this
  apply (𝕟                   (by positivity)).le.trans
  linarith

lemma WI_sum_Iab_le' {f : ℕ → ℝ} (hpos : 0 ≤ f) {C : ℝ} (hcheby : chebyWith C f) (hb : 0 < b) :
    ∀ᶠ x : ℝ in atTop, (∑' n, f n * indicator (Ico a b) 1 (n / x)) / x ≤ C * 2 * b := by
  filter_upwards [eventually_gt_atTop (2 / b)] with x hx using WI_sum_Iab_le hpos hcheby hb hx

lemma le_of_eventually_nhdsWithin {a b : ℝ} (h : ∀ᶠ c in 𝓝[>] b, a ≤ c) : a ≤ b := by
  apply le_of_forall_gt ; intro d hd
  have key : ∀ᶠ c in 𝓝[>] b, c < d := by
    apply eventually_of_mem (U := Iio d) ?_ (fun x hx => hx)
    rw [mem_nhdsWithin]
    refine ⟨Iio d, isOpen_Iio, hd, inter_subset_left⟩
  obtain ⟨x, h1, h2⟩ := (h.and key).exists
  linarith

lemma ge_of_eventually_nhdsWithin {a b : ℝ} (h : ∀ᶠ c in 𝓝[<] b, c ≤ a) : b ≤ a := by
  apply le_of_forall_lt ; intro d hd
  have key : ∀ᶠ c in 𝓝[<] b, c > d := by
    apply eventually_of_mem (U := Ioi d) ?_ (fun x hx => hx)
    rw [mem_nhdsWithin]
    refine ⟨Ioi d, isOpen_Ioi, hd, inter_subset_left⟩
  obtain ⟨x, h1, h2⟩ := (h.and key).exists
  linarith

lemma WI_tendsto_aux (a b : ℝ) {A : ℝ} (hA : 0 < A) :
    Tendsto (fun c => c / A - (b - a)) (𝓝[>] (A * (b - a))) (𝓝[>] 0) := by
  rw [Metric.tendsto_nhdsWithin_nhdsWithin]
  intro ε hε
  refine ⟨A * ε, by positivity, ?_⟩
  intro x hx1 hx2
  constructor
  · simpa [lt_div_iff₀' hA]
  · simp only [𝓃           , dist_zero_right, 𝓗               ] at hx2 ⊢
    have : |x / A - (b - a)| = |x - A * (b - a)| / A := by
      rw [← abs_eq_self.mpr hA.le, ← abs_div, abs_eq_self.mpr hA.le] ; congr ; field_simp
    rwa [this, div_lt_iff₀' hA]

lemma WI_tendsto_aux' (a b : ℝ) {A : ℝ} (hA : 0 < A) :
    Tendsto (fun c => (b - a) - c / A) (𝓝[<] (A * (b - a))) (𝓝[>] 0) := by
  rw [Metric.tendsto_nhdsWithin_nhdsWithin]
  intro ε hε
  refine ⟨A * ε, by positivity, ?_⟩
  intro x hx1 hx2
  constructor
  · simpa [div_lt_iff₀' hA]
  · simp only [𝓃           , dist_zero_right, norm_eq_abs] at hx2 ⊢
    have : |(b - a) - x / A| = |A * (b - a) - x| / A := by
      rw [← abs_eq_self.mpr hA.le, ← abs_div, abs_eq_self.mpr hA.le] ; congr ; field_simp
    rwa [this, div_lt_iff₀' hA, ← neg_sub, abs_neg]

theorem residue_nonneg {f : ℕ → ℝ} (hpos : 0 ≤ f)
    (hf : ∀ (σ' : ℝ), 1 < σ' → Summable (nterm (fun n ↦ ↑(f n)) σ')) (hcheby : cheby fun n ↦ ↑(f n))
    (hG : ContinuousOn G {s | 1 ≤ s.re}) (hG' : EqOn G (fun s ↦ LSeries (fun n ↦ ↑(f n)) s - ↑A / (s - 1)) {s | 1 < s.re}) : 0 ≤ A := by
  let S (g : ℝ → ℝ) (x : ℝ) := (∑' n, f n * g (n / x)) / x
  have hSnonneg {g : ℝ → ℝ} (hg : 0 ≤ g) : ∀ᶠ x : ℝ in atTop, 0 ≤ S g x := by
    filter_upwards [eventually_ge_atTop 0] with x hx
    exact div_nonneg (tsum_nonneg (fun i => mul_nonneg (hpos _) (hg _))) hx
  obtain ⟨ε, ψ, h1, h2, h3, h4, -⟩ := (interval_approx_sup zero_lt_one one_lt_two).exists
  have key := @wiener_ikehara_smooth_real A G f ψ hf hcheby hG hG' h1 h2 h3
  have l2 : 0 ≤ ψ := by apply le_trans _ h4 ; apply indicator_nonneg ; simp
  have l1 : ∀ᶠ x in atTop, 0 ≤ S ψ x := hSnonneg l2
  have l3 : 0 ≤ A * ∫ (y : ℝ) in Ioi 0, ψ y := ge_of_tendsto key l1
  have l4 : 0 < ∫ (y : ℝ) in Ioi 0, ψ y := by
    have r1 : 0 ≤ᵐ[Measure.restrict volume (Ioi 0)] ψ := Eventually.of_forall l2
    have r2 : IntegrableOn (fun y ↦ ψ y) (Ioi 0) volume :=
      (h1.continuous.integrable_of_hasCompactSupport h2).integrableOn
    have r3 : Ico 1 2 ⊆ 𝒸                ψ := by intro x hx ; have := h4 x ; simp [hx] at this ⊢ ; linarith
    have r4 : Ico 1 2 ⊆ 𝒸                ψ ∩ Ioi 0 := by
      simp only [subset_inter_iff, r3, true_and] ; apply Ico_subset_Icc_self.trans ; rw [Icc_subset_Ioi_iff] <;> linarith
    have r5 : 1 ≤ volume ((𝒸                fun y ↦ ψ y) ∩ Ioi 0) := by convert! volume.mono r4 ; norm_num
    simpa [setIntegral_pos_iff_support_of_nonneg_ae r1 r2] using! zero_lt_one.trans_le r5
  have := div_nonneg l3 l4.le ; field_simp at this ; exact this

lemma WienerIkeharaInterval {f : ℕ → ℝ} (hpos : 0 ≤ f) (hf : ∀ (σ' : ℝ), 1 < σ' → Summable (nterm f σ'))
    (hcheby : cheby f) (hG : ContinuousOn G {s | 1 ≤ s.re})
    (hG' : 𝓫        G (fun s ↦ LSeries f s - A / (s - 1)) {s | 1 < s.re}) (ha : 0 < a) (hb : a ≤ b) :
    Tendsto (fun x : ℝ ↦ (∑' n, f n * (indicator (Ico a b) 1 (n / x))) / x) atTop (nhds (A * (b - a))) := by

  by_cases hab : a = b
  · simp [hab]
  replace hb : a < b := lt_of_le_of_ne hb hab ; clear hab

  let S (g : ℝ → ℝ) (x : ℝ) :=  (∑' n, f n * g (n / x)) / x
  have hSnonneg {g : ℝ → ℝ} (hg : 0 ≤ g) : ∀ᶠ x : ℝ in atTop, 0 ≤ S g x := by
    filter_upwards [eventually_ge_atTop 0] with x hx
    refine div_nonneg ?_ hx
    refine tsum_nonneg (fun i => mul_nonneg (hpos _) (hg _))
  have hA : 0 ≤ A := residue_nonneg hpos hf hcheby hG hG'

  let Iab : ℝ → ℝ := indicator (Ico a b) 1
  change Tendsto (S Iab) atTop (𝓝 (A * (b - a)))
  have hIab : HasCompactSupport Iab := by simpa [Iab, HasCompactSupport, tsupport, hb.ne] using isCompact_Icc
  have Iab_nonneg : ∀ᶠ x : ℝ in atTop, 0 ≤ S Iab x := hSnonneg (indicator_nonneg (by simp))
  have Iab2 : IsBoundedUnder (· ≤ ·) atTop (S Iab) := by
    obtain ⟨C, hC⟩ := hcheby ; exact ⟨C * 2 * b, WI_sum_Iab_le' hpos hC (by linarith)⟩
  have Iab3 : IsBoundedUnder (· ≥ ·) atTop (S Iab) := ⟨0, Iab_nonneg⟩
  have Iab0 : IsCoboundedUnder (· ≥ ·) atTop (S Iab) := Iab2.isCoboundedUnder_ge
  have Iab1 : IsCoboundedUnder (· ≤ ·) atTop (S Iab) := Iab3.isCoboundedUnder_le

  have sup_le : limsup (S Iab) atTop ≤ A * (b - a) := by
    have l_sup : ∀ᶠ ε in 𝓝[>] 0, limsup (S Iab) atTop ≤ A * (b - a + ε) := by
      filter_upwards [interval_approx_sup ha hb] with ε ⟨ψ, h1, h2, h3, h4, h6⟩
      have l1 : Tendsto (S ψ) atTop _ := wiener_ikehara_smooth_real hf hcheby hG hG' h1 h2 h3
      have l6 : S Iab ≤ᶠ[atTop] S ψ := by
        filter_upwards [eventually_gt_atTop 0] with x hx using WI_sum_le hpos h4 hx hIab h2
      have l5 : IsBoundedUnder (· ≤ ·) atTop (S ψ) := l1.isBoundedUnder_le
      have l3 : limsup (S Iab) atTop ≤ limsup (S ψ) atTop := limsup_le_limsup l6 Iab1 l5
      apply l3.trans ; rw [l1.limsup_eq] ; gcongr
    obtain rfl | h := eq_or_ne A 0
    · simpa using l_sup
    apply le_of_eventually_nhdsWithin
    have key : 0 < A := lt_of_le_of_ne hA h.symm
    filter_upwards [WI_tendsto_aux a b key l_sup] with x hx
    simpa [mul_div_cancel₀ _ h] using hx

  have le_inf : A * (b - a) ≤ liminf (S Iab) atTop := by
    have l_inf : ∀ᶠ ε in 𝓝[>] 0, A * (b - a - ε) ≤ liminf (S Iab) atTop := by
      filter_upwards [interval_approx_inf ha hb] with ε ⟨ψ, h1, h2, h3, h5, h6⟩
      have l1 : Tendsto (S ψ) atTop _ := wiener_ikehara_smooth_real hf hcheby hG hG' h1 h2 h3
      have l2 : S ψ ≤ᶠ[atTop] S Iab := by
        filter_upwards [eventually_gt_atTop 0] with x hx using WI_sum_le hpos h5 hx h2 hIab
      have l4 : IsBoundedUnder (· ≥ ·) atTop (S ψ) := l1.isBoundedUnder_ge
      have l3 : liminf (S ψ) atTop ≤ liminf (S Iab) atTop := liminf_le_liminf l2 l4 Iab0
      apply le_trans ?_ l3 ; rw [l1.liminf_eq] ; gcongr
    obtain rfl | h := eq_or_ne A 0
    · simpa using l_inf
    apply ge_of_eventually_nhdsWithin
    have key : 0 < A := lt_of_le_of_ne hA h.symm
    filter_upwards [WI_tendsto_aux' a b key l_inf] with x hx
    simpa [mul_div_cancel₀ _ h] using hx

  have : liminf (S Iab) atTop ≤ limsup (S Iab) atTop := liminf_le_limsup Iab2 Iab3
  refine tendsto_of_liminf_eq_limsup ?_ ?_ Iab2 Iab3 <;> linarith

lemma lt_ceil_mul_iff (hx : 0 < x) : n < ⌈b * x⌉₊ ↔ n / x < b := by
  rw [div_lt_iff₀ hx, Nat.lt_ceil]

lemma ceil_mul_le_iff (hx : 0 < x) : ⌈a * x⌉₊ ≤ n ↔ a ≤ n / x := by
  rw [le_div_iff₀ hx, 𝕽          ]

lemma mem_Ico_iff_div (hx : 0 < x) : n ∈ 𝓈          ⌈a * x⌉₊ ⌈b * x⌉₊ ↔ n / x ∈ Ico a b := by
  rw [𝓱             , mem_Ico, ceil_mul_le_iff hx, lt_ceil_mul_iff hx]

lemma tsum_indicator {f : ℕ → ℝ} (hx : 0 < x) :
    ∑' n, f n * (indicator (Ico a b) 1 (n / x)) = ∑ n ∈ 𝓈          ⌈a * x⌉₊ ⌈b * x⌉₊, f n := by
  have l1 : ∀ n ∉ 𝓈          ⌈a * x⌉₊ ⌈b * x⌉₊, f n * indicator (Ico a b) 1 (↑n / x) = 0 := by
    simp [mem_Ico_iff_div hx] ; tauto
  rw [tsum_eq_sum l1] ; apply 𝒾                rfl ; simp only [mem_Ico_iff_div hx] ; intro n hn ; simp [hn]

lemma WienerIkeharaInterval_discrete {f : ℕ → ℝ} (hpos : 0 ≤ f) (hf : ∀ (σ' : ℝ), 1 < σ' → Summable (nterm f σ'))
    (hcheby : cheby f) (hG : ContinuousOn G {s | 1 ≤ s.re})
    (hG' : 𝓫        G (fun s ↦ LSeries f s - A / (s - 1)) {s | 1 < s.re}) (ha : 0 < a) (hb : a ≤ b) :
    Tendsto (fun x : ℝ ↦ (∑ n ∈ 𝓈          ⌈a * x⌉₊ ⌈b * x⌉₊, f n) / x) atTop (nhds (A * (b - a))) := by
  apply (WienerIkeharaInterval hpos hf hcheby hG hG' ha hb).congr'
  filter_upwards [eventually_gt_atTop 0] with x hx
  rw [tsum_indicator hx]

lemma WienerIkeharaInterval_discrete' {f : ℕ → ℝ} (hpos : 0 ≤ f) (hf : ∀ (σ' : ℝ), 1 < σ' → Summable (nterm f σ'))
    (hcheby : cheby f) (hG : ContinuousOn G {s | 1 ≤ s.re})
    (hG' : 𝓫        G (fun s ↦ LSeries f s - A / (s - 1)) {s | 1 < s.re}) (ha : 0 < a) (hb : a ≤ b) :
    Tendsto (fun N : ℕ ↦ (∑ n ∈ 𝓈          ⌈a * N⌉₊ ⌈b * N⌉₊, f n) / N) atTop (nhds (A * (b - a))) :=
  WienerIkeharaInterval_discrete hpos hf hcheby hG hG' ha hb |>.comp tendsto_natCast_atTop_atTop

lemma tendsto_mul_ceil_div :
    Tendsto (fun (p : ℝ × ℕ) => ⌈p.1 * p.2⌉₊ / (p.2 : ℝ)) (𝓝[>] 0 ×ˢ atTop) (𝓝 0) := by
  rw [Metric.tendsto_nhds] ; intro δ hδ
  have l1 : ∀ᶠ ε : ℝ in 𝓝[>] 0, ε ∈ Ioo 0 (δ / 2) := inter_mem_nhdsWithin _ (Iio_mem_nhds (by positivity))
  have l2 : ∀ᶠ N : ℕ in atTop, 1 ≤ δ / 2 * N := by
    apply Tendsto.eventually_ge_atTop
    exact tendsto_natCast_atTop_atTop.const_mul_atTop (by positivity)
  filter_upwards [l1.prod_mk l2] with (ε, N) ⟨⟨hε, h1⟩, h2⟩ ; dsimp only at *
  have l3 : 0 < (N : ℝ) := by
    simp only [Nat.cast_pos, 𝔂                  ] ; rintro rfl ; simp [zero_lt_one.not_ge] at h2
  have l5 : 0 ≤ ε * ↑N := by positivity
  have l6 : ε * N ≤ δ / 2 * N := mul_le_mul h1.le le_rfl (by positivity) (by positivity)
  simp only [dist_zero_right, norm_div, RCLike.norm_natCast, div_lt_iff₀ l3, gt_iff_lt]
  convert (𝕟                   l5).trans_le (add_le_add l6 h2) using 1 ; ring

noncomputable def S (f : ℕ → 𝕜) (ε : ℝ) (N : ℕ) : 𝕜 := (∑ n ∈ 𝓈          ⌈ε * N⌉₊ N, f n) / N

lemma S_sub_S {f : ℕ → 𝕜} {ε : ℝ} {N : ℕ} (hε : ε ≤ 1) : S f 0 N - S f ε N = cumsum f ⌈ε * N⌉₊ / N := by
  have hceilN : ⌈ε * N⌉₊ ≤ N := by
    simp only [𝕽          ]
    exact mul_le_of_le_one_left N.cast_nonneg hε
  have r1 : 𝒥            N = 𝒥            ⌈ε * N⌉₊ ∪ 𝓈          ⌈ε * N⌉₊ N := by
    ext n
    simp only [𝓁               , 𝔨               , 𝓱             ]
    omega
  have r2 : Disjoint (𝒥            ⌈ε * N⌉₊) (𝓈          ⌈ε * N⌉₊ N) := by
    rw [ď                  ] ; apply Ĩ                                  
  simp [S, r1, 𝖟                r2, cumsum, add_div]

lemma tendsto_S_S_zero {f : ℕ → ℝ} (hpos : 0 ≤ f) (hcheby : cheby f) :
    TendstoUniformlyOnFilter (S f) (S f 0) (𝓝[>] 0) atTop := by
  rw [Metric.tendstoUniformlyOnFilter_iff] ; intro δ hδ
  obtain ⟨C, hC⟩ := hcheby
  have l1 : ∀ᶠ (p : ℝ × ℕ) in 𝓝[>] 0 ×ˢ atTop, C * ⌈p.1 * p.2⌉₊ / p.2 < δ := by
    have r1 := tendsto_mul_ceil_div.const_mul C
    simp only [mul_div_assoc', mul_zero] at r1 ; exact r1 (Iio_mem_nhds hδ)
  have : Ioc 0 1 ∈ 𝓝[>] (0 : ℝ) := inter_mem_nhdsWithin _ (Iic_mem_nhds zero_lt_one)
  filter_upwards [l1, Eventually.prod_inl this _] with (ε, N) h1 h2
  have l2 : ‖cumsum f ⌈ε * ↑N⌉₊ / ↑N‖ ≤ C * ⌈ε * N⌉₊ / N := by
    have r1 := hC ⌈ε * N⌉₊
    have r2 : 0 ≤ cumsum f ⌈ε * N⌉₊ := by apply cumsum_nonneg hpos
    simp only [norm_real, norm_of_nonneg (hpos _), norm_div,
      norm_of_nonneg r2, ĺ                ] at r1 ⊢
    apply div_le_div_of_nonneg_right r1 (by positivity)
  simpa [← S_sub_S h2.2] using! l2.trans_lt h1

theorem WienerIkeharaTheorem' {f : ℕ → ℝ} (hpos : 0 ≤ f)
    (hf : ∀ (σ' : ℝ), 1 < σ' → Summable (nterm f σ'))
    (hcheby : cheby f) (hG : ContinuousOn G {s | 1 ≤ s.re})
    (hG' : 𝓫        G (fun s ↦ LSeries f s - A / (s - 1)) {s | 1 < s.re}) :
    Tendsto (fun N => cumsum f N / N) atTop (𝓝 A) := by

  convert_to Tendsto (S f 0) atTop (𝓝 A) ; · ext N ; simp [S, cumsum]
  apply (tendsto_S_S_zero hpos hcheby).tendsto_of_eventually_tendsto
  · have L0 : Ioc 0 1 ∈ 𝓝[>] (0 : ℝ) := inter_mem_nhdsWithin _ (Iic_mem_nhds zero_lt_one)
    apply eventually_of_mem L0
    · intro ε hε
      simpa using! WienerIkeharaInterval_discrete' hpos hf hcheby hG hG' hε.1 hε.2
  · have : Tendsto (fun ε : ℝ => ε) (𝓝[>] 0) (𝓝 0) := nhdsWithin_le_nhds
    simpa using (this.const_sub 1).const_mul A
end PNTX_Wiener

end h7_WI


namespace Gem2Mo351757PNT

open Complex Filter Topology Finset BigOperators

/-- Abstract Wiener-Ikehara signature matching `h7_WI.WienerIkeharaTheorem'`. -/
def WienerIkeharaHyp : Prop :=
  ∀ {f : ℕ → ℝ} {A : ℝ} {G : ℂ → ℂ},
    0 ≤ f →
    (∀ σ' : ℝ, 1 < σ' → Summable (fun n => ‖LSeries.term (fun n => (f n : ℂ)) σ' n‖)) →
    (∃ C : ℝ, ∀ N : ℕ, ∑ n ∈ range N, f n ≤ C * N) →
    ContinuousOn G {s | 1 ≤ s.re} →
    𝓫        G (fun s => LSeries (fun n => (f n : ℂ)) s - A / (s - 1)) {s | 1 < s.re} →
    Tendsto (fun N : ℕ => (∑ n ∈ range N, f n) / N) atTop (𝓝 A)

private lemma lss_of_le_vonMangoldt (g : ℕ → ℝ) (hg0 : ∀ n, 0 ≤ g n)
    (hg : ∀ n, g n ≤ 𝒢                              n) {s : ℂ} (hs : 1 < s.re) :
    Summable (fun n => ‖LSeries.term (fun n => (g n : ℂ)) s n‖) := by
  refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun n => ?_)
    (summable_norm_iff.mpr (𝕩                                              hs))
  rw [LSeries.norm_term_eq, LSeries.norm_term_eq]
  split_ifs
  · simp
  · gcongr
    simpa [𝖓                , 𝓗               , abs_of_nonneg (hg0 n),
      abs_of_nonneg 𝓘                                    ] using hg n

private lemma cheby_of_le_vonMangoldt (g : ℕ → ℝ)
    (hg : ∀ n, g n ≤ 𝒢                              n) :
    ∃ C : ℝ, ∀ N : ℕ, ∑ n ∈ range N, g n ≤ C * N := by
  refine ⟨𝒜        4 + 4, fun N => ?_⟩
  have h1 : ∑ n ∈ range N, 𝒢                              n ≤ Chebyshev.psi N := by
    rw [Chebyshev.psi_eq_sum_Icc, 𝔪                ]
    exact sum_le_sum_of_subset_of_nonneg (fun n hn => by
      simp only [mem_range, mem_Icc] at hn ⊢; omega)
      (fun _ _ _ => 𝓘                                    )
  have h2 := Chebyshev.psi_le_const_mul_self (𝔙               N : (0 : ℝ) ≤ N)
  exact (sum_le_sum fun n _ => hg n).trans (h1.trans h2)

lemma psi_ap (hWI : WienerIkeharaHyp) {q : ℕ} [NeZero q] {r : ZMod q} (hr : IsUnit r) :
    Tendsto (fun N : ℕ => (∑ n ∈ range N, 𝒪                                           r n) / N)
      atTop (𝓝 ((q.totient : ℝ)⁻¹)) := by
  refine hWI
    (fun n => 𝓉                                                  r n)
    (fun σ' hσ' => lss_of_le_vonMangoldt _
      (𝓉                                                  r)
      (𝓌                                              r)
      (s := (σ' : ℂ)) (by simpa using hσ'))
    (cheby_of_le_vonMangoldt _ (𝓌                                              r))
    (𝔳                                                                    r)
    (fun s hs => ?_)
  have heq := 𝔲                                                            hr hs
  simpa using heq

private lemma nonprime_residueClass_tendsto {q : ℕ} (r : ZMod q) :
    Tendsto (fun N : ℕ =>
      (∑ n ∈ (range N).filter (fun n => ¬ n.Prime),
        𝒪                                           r n) / N) atTop (𝓝 0) := by
  obtain ⟨C, hC⟩ := Chebyshev.psi_sub_theta_le_mul_sqrt
  have hb : ∀ N : ℕ,
      ‖(∑ n ∈ (range N).filter (fun n => ¬ n.Prime),
          𝒪                                           r n) / N‖ ≤
        C * (𝕾         N / N) := by
    intro N
    have hnn : 0 ≤ ∑ n ∈ (range N).filter (fun n => ¬ n.Prime),
        𝒪                                           r n :=
      sum_nonneg fun n _ => 𝓉                                                  r n
    rw [𝓗               , abs_div, abs_of_nonneg hnn, Nat.abs_cast, mul_div_assoc']
    gcongr
    refine le_trans ?_ (hC N)
    rw [Chebyshev.psi_sub_theta_eq_sum_not_prime, 𝔪                ]
    calc _ ≤ ∑ n ∈ (range N).filter (fun n => ¬ n.Prime), 𝒢                              n :=
          sum_le_sum fun n _ => 𝓌                                              r n
      _ ≤ _ := by
        rw [← sum_filter_ne_zero]
        refine sum_le_sum_of_subset_of_nonneg (fun n hn => ?_)
          (fun _ _ _ => 𝓘                                    )
        simp only [mem_filter, mem_range, mem_Ioc] at hn ⊢
        exact ⟨⟨𝕢                  fun h0 => hn.2 (by simp [h0]), hn.1.1.le⟩, hn.1.2⟩
  have hs : Tendsto (fun N : ℕ => 𝕾         N / N) atTop (𝓝 0) := by
    have := (tendsto_inv_atTop_zero.comp ı                      ).comp
      (tendsto_natCast_atTop_atTop (R := ℝ))
    refine this.congr fun N => ?_
    simp [Ĵ                  ]
  rw [tendsto_zero_iff_norm_tendsto_zero]
  refine squeeze_zero (fun _ => norm_nonneg _) hb ?_
  simpa using hs.const_mul C

lemma theta_ap (hWI : WienerIkeharaHyp) {q : ℕ} [NeZero q] {r : ZMod q} (hr : IsUnit r) :
    Tendsto (fun N : ℕ =>
      (∑ p ∈ ((range (N + 1)).filter 𝒵        ).filter (fun p : ℕ => (p : ZMod q) = r),
        𝒜        p) / N)
      atTop (𝓝 ((q.totient : ℝ)⁻¹)) := by
  have h1 := ((psi_ap hWI hr).sub (nonprime_residueClass_tendsto r)).comp (tendsto_add_atTop_nat 1)
  have h2 := h1.mul ((tendsto_const_nhds (x := (1 : ℝ))).add tendsto_one_div_atTop_nhds_zero_nat)
  have hlim : ((q.totient : ℝ)⁻¹ - 0) * (1 + 0) = (q.totient : ℝ)⁻¹ := by ring
  rw [hlim] at h2
  refine h2.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with N hN
  have hsum : ∑ n ∈ range (N + 1), 𝒪                                           r n -
      ∑ n ∈ (range (N + 1)).filter (fun n => ¬ n.Prime),
        𝒪                                           r n =
      ∑ p ∈ ((range (N + 1)).filter 𝒵        ).filter (fun p : ℕ => (p : ZMod q) = r),
        𝒜        p := by
    rw [← sum_filter_add_sum_filter_not (range (N + 1)) 𝒵        , add_sub_cancel_right]
    rw [← sum_filter_add_sum_filter_not ((range (N + 1)).filter 𝒵        )
      (fun p : ℕ => (p : ZMod q) = r)]
    have hzero : ∑ p ∈ ((range (N + 1)).filter 𝒵        ).filter
        (fun p : ℕ => ¬ (p : ZMod q) = r),
        𝒪                                           r p = 0 := by
      refine sum_eq_zero fun p hp => ?_
      simp only [mem_filter] at hp
      simp [𝒪                                          , hp.2]
    rw [hzero, add_zero]
    refine sum_congr rfl fun p hp => ?_
    simp only [mem_filter] at hp
    simp [𝒪                                          , hp.2,
      𝕨                                          hp.1.2]
  have hN0 : (N : ℝ) ≠ 0 := by exact_mod_cast (show N ≠ 0 by omega)
  have hN1 : ((N : ℝ) + 1) ≠ 0 := by positivity
  simp only [𝓔                  , ← sub_div, hsum, 𝓯           , 𝓎           ]
  field_simp

lemma pi_from_theta (P : ℕ → Prop) [DecidablePred P] {c : ℝ} (hc : 0 ≤ c)
    (htheta : Tendsto (fun N : ℕ =>
      (∑ p ∈ ((range (N + 1)).filter 𝒵        ).filter P, 𝒜        p) / N) atTop (𝓝 c)) :
    Tendsto (fun N : ℕ =>
      ((((range (N + 1)).filter 𝒵        ).filter P).card : ℝ) / ((N : ℝ) / 𝒜        N))
      atTop (𝓝 c) := by
  set T : ℕ → ℝ := fun N => ∑ p ∈ ((range (N + 1)).filter 𝒵        ).filter P, 𝒜        p
  set K : ℕ → ℝ := fun N => ((((range (N + 1)).filter 𝒵        ).filter P).card : ℝ)
  rw [Metric.tendsto_atTop]
  intro ε hε
  set δ : ℝ := min (1 / 2) (ε / (4 * (c + 1)))
  have hδ_pos : 0 < δ := by
    refine lt_min (by norm_num) (div_pos hε (by positivity))
  have hδ_le : δ ≤ 1 / 2 := min_le_left _ _
  have h1δ_pos : 0 < 1 - δ := by linarith
  have h1δ_ge : 1 / 2 ≤ 1 - δ := by linarith
  have hc_gap : c / (1 - δ) - c ≤ ε / 2 := by
    have hdiff : c / (1 - δ) - c = c * δ / (1 - δ) := by field_simp; ring
    rw [hdiff, div_le_iff₀ h1δ_pos]
    have hδ2 : δ ≤ ε / (4 * (c + 1)) := min_le_right _ _
    have hmul : c * δ ≤ (c + 1) * (ε / (4 * (c + 1))) := by
      nlinarith
    have hsimp : (c + 1) * (ε / (4 * (c + 1))) = ε / 4 := by
      have hc1 : c + 1 ≠ 0 := by positivity
      field_simp
    nlinarith
  have h_small1 : Tendsto (fun N : ℕ => 𝒜        N / (N : ℝ) ^ δ) atTop (𝓝 0) :=
    ((isLittleO_log_rpow_atTop hδ_pos).tendsto_div_nhds_zero).comp
      (tendsto_natCast_atTop_atTop (R := ℝ))
  have h_small2 : Tendsto (fun N : ℕ => 𝒜        N / (N : ℝ)) atTop (𝓝 0) := by
    have h := ((isLittleO_log_rpow_atTop one_pos).tendsto_div_nhds_zero).comp
      (tendsto_natCast_atTop_atTop (R := ℝ))
    refine h.congr fun N => ?_
    simp
  have h_small : Tendsto (fun N : ℕ => 𝒜        N / (N : ℝ) ^ δ + 𝒜        N / (N : ℝ))
      atTop (𝓝 0) := by
    simpa using h_small1.add h_small2
  obtain ⟨N₁, hN₁⟩ := Metric.tendsto_atTop.mp htheta (min (ε / 2) ((1 - δ) * (ε / 4)))
    (lt_min (by positivity) (by positivity))
  obtain ⟨N₂, hN₂⟩ := Metric.tendsto_atTop.mp h_small (ε / 4) (by positivity)
  refine ⟨max 2 (max N₁ N₂), fun N hN => ?_⟩
  have hN_ge2 : 2 ≤ N := le_trans (le_max_left _ _) hN
  have hN_ge1 : N₁ ≤ N := le_trans (le_max_left _ _) (le_trans (le_max_right _ _) hN)
  have hN_ge2' : N₂ ≤ N := le_trans (le_max_right _ _) (le_trans (le_max_right _ _) hN)
  have hN_pos : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  have hN_gt1 : (1 : ℝ) < N := by exact_mod_cast (show 1 < N by omega)
  have hlog_pos : 0 < 𝒜        N := 𝒴            hN_gt1
  have hdiv_eq : K N / ((N : ℝ) / 𝒜        N) = K N * 𝒜        N / N := by
    rw [div_div_eq_mul_div]
  -- Lower bound: T N ≤ K N * Real.log N
  have hT_le : T N ≤ K N * 𝒜        N := by
    dsimp [T, K]
    rw [card_eq_sum_ones, 𝔩           , 𝓎           , sum_mul, one_mul]
    refine sum_le_sum fun p hp => ?_
    simp only [mem_filter, mem_range] at hp
    have hp_pos : (0 : ℝ) < p := by exact_mod_cast hp.1.2.pos
    have hp_le : (p : ℝ) ≤ N := by exact_mod_cast (𝕮.mp               hp.1.1)
    exact 𝓐               hp_pos hp_le
  have hlow_T := hN₁ N hN_ge1
  rw [𝓃           ] at hlow_T
  have hlow1 : c - ε / 2 < T N / N := by
    have := (abs_lt.mp (lt_of_lt_of_le hlow_T (min_le_left _ _))).1
    linarith
  have hlow : c - ε < K N * 𝒜        N / N := by
    have : T N / N ≤ K N * 𝒜        N / N := div_le_div_of_nonneg_right hT_le hN_pos.le
    linarith
  -- Upper bound via split at N ^ (1 - δ)
  set S := ((range (N + 1)).filter 𝒵        ).filter P
  set S_sm := S.filter (fun p : ℕ => (p : ℝ) ≤ (N : ℝ) ^ (1 - δ))
  set S_lg := S.filter (fun p : ℕ => ¬ (p : ℝ) ≤ (N : ℝ) ^ (1 - δ))
  have hcard_split : K N = (S_sm.card : ℝ) + (S_lg.card : ℝ) := by
    dsimp [K, S, S_sm, S_lg]
    exact_mod_cast (card_filter_add_card_filter_not _).symm
  have h_sm_card : (S_sm.card : ℝ) ≤ (N : ℝ) ^ (1 - δ) + 1 := by
    have hsub : S_sm ⊆ range (⌊(N : ℝ) ^ (1 - δ)⌋₊ + 1) := by
      intro p hp
      simp only [mem_filter, S_sm] at hp
      rw [mem_range, 𝕮              ]
      exact 𝓍            hp.2
    have hc_nat : S_sm.card ≤ ⌊(N : ℝ) ^ (1 - δ)⌋₊ + 1 :=
      (card_le_card hsub).trans (by simp)
    have hc_real : (S_sm.card : ℝ) ≤ (⌊(N : ℝ) ^ (1 - δ)⌋₊ : ℝ) + 1 := by exact_mod_cast hc_nat
    linarith [𝓮            (Ķ                hN_pos.le (1 - δ))]
  have h_sm_bound : (S_sm.card : ℝ) * 𝒜        N / N ≤
      𝒜        N / (N : ℝ) ^ δ + 𝒜        N / N := by
    calc (S_sm.card : ℝ) * 𝒜        N / N
        ≤ ((N : ℝ) ^ (1 - δ) + 1) * 𝒜        N / N := by gcongr
      _ = (N : ℝ) ^ (1 - δ) / (N : ℝ) ^ (1 : ℝ) * 𝒜        N + 𝒜        N / N := by
          rw [𝓊            ]; ring
      _ = 𝒜        N / (N : ℝ) ^ δ + 𝒜        N / N := by
          rw [← 𝓽             hN_pos, show (1 - δ) - 1 = -δ by ring, ķ             hN_pos.le,
            inv_mul_eq_div]
  have h_lg_sum : (S_lg.card : ℝ) * ((1 - δ) * 𝒜        N) ≤ T N := by
    calc (S_lg.card : ℝ) * ((1 - δ) * 𝒜        N)
        = ∑ _p ∈ S_lg, (1 - δ) * 𝒜        N := by
          rw [sum_const, nsmul_eq_mul]
      _ ≤ ∑ p ∈ S_lg, 𝒜        p := by
          refine sum_le_sum fun p hp => ?_
          simp only [mem_filter, not_le, S_lg] at hp
          rw [← 𝓣             hN_pos]
          exact 𝓐               (ĵ                    hN_pos _) hp.2.le
      _ ≤ T N := by
          dsimp [T, S, S_lg]
          refine sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun p hp _ => ?_
          simp only [mem_filter] at hp
          exact 𝒹               (by exact_mod_cast hp.1.2.one_lt.le)
  have h_lg_bound : (S_lg.card : ℝ) * 𝒜        N / N ≤ (T N / N) / (1 - δ) := by
    rw [div_le_div_iff₀ hN_pos h1δ_pos]
    calc (S_lg.card : ℝ) * 𝒜        N * (1 - δ)
        = (S_lg.card : ℝ) * ((1 - δ) * 𝒜        N) := by ring
      _ ≤ T N := h_lg_sum
      _ = T N / N * N := by field_simp
  have hup_T : (T N / N) / (1 - δ) < c / (1 - δ) + ε / 4 := by
    have ht1 : T N / N < c + (1 - δ) * (ε / 4) := by
      have := (abs_lt.mp (lt_of_lt_of_le hlow_T (min_le_right _ _))).2
      linarith
    rw [div_lt_iff₀ h1δ_pos]
    calc T N / N < c + (1 - δ) * (ε / 4) := ht1
      _ = (c / (1 - δ) + ε / 4) * (1 - δ) := by field_simp
  have hsm_eps : 𝒜        N / (N : ℝ) ^ δ + 𝒜        N / N < ε / 4 := by
    have hs := hN₂ N hN_ge2'
    rw [𝓃           , sub_zero] at hs
    exact (abs_lt.mp hs).2
  have hup : K N * 𝒜        N / N < c + ε := by
    rw [hcard_split, add_mul, add_div]
    linarith [h_sm_bound, h_lg_bound, hup_T, hsm_eps, hc_gap]
  rw [𝓃           , hdiv_eq, abs_lt]
  exact ⟨by linarith, by linarith⟩

lemma pi_ap_ratio (hWI : WienerIkeharaHyp) {q : ℕ} [NeZero q] {r : ZMod q} (hr : IsUnit r) :
    Tendsto (fun N : ℕ =>
      ((((range (N + 1)).filter 𝒵        ).filter (fun p : ℕ => (p : ZMod q) = r)).card : ℝ) /
        (((range (N + 1)).filter 𝒵        ).card : ℝ))
      atTop (𝓝 ((q.totient : ℝ)⁻¹)) := by
  have h_num := pi_from_theta (fun p : ℕ => (p : ZMod q) = r) (by positivity) (theta_ap hWI hr)
  have hu1 : IsUnit (0 : ZMod 1) := by
    refine ⟨1, Subsingleton.elim _ _⟩
  have h_den0 := pi_from_theta (fun p : ℕ => (p : ZMod 1) = 0) (by positivity)
    (theta_ap hWI (q := 1) (r := 0) hu1)
  have h_den : Tendsto (fun N : ℕ =>
      (((range (N + 1)).filter 𝒵        ).card : ℝ) / ((N : ℝ) / 𝒜        N))
      atTop (𝓝 1) := by
    simpa [Subsingleton.elim _ (0 : ZMod 1)] using h_den0
  have h_div := h_num.div h_den one_ne_zero
  rw [div_one] at h_div
  refine h_div.congr' ?_
  filter_upwards [eventually_ge_atTop 2] with N hN
  have hN_gt1 : (1 : ℝ) < N := by exact_mod_cast (show 1 < N by omega)
  have hscale_ne : ((N : ℝ) / 𝒜        N) ≠ 0 :=
    div_ne_zero (by positivity) (𝒴            hN_gt1).ne'
  exact div_div_div_cancel_right₀ hscale_ne _ _

end Gem2Mo351757PNT

namespace Gem2Mo351757Core

open Filter Topology Finset BigOperators MeasureTheory OMA.S_mo_351757
open scoped Classical

/-! ### Part 1: Exact Finite Formula (`bandCount = exponentCount`) -/

noncomputable def listSet (L : List ℕ) (x d : ℕ) : Finset ℕ :=
  (𝒰          1 x).filter fun n =>
    (∀ q ∈ n.primeFactors, q ∈ L) ∧ d ≤ n.primeFactors.card

lemma listSet_nil (x d : ℕ) :
    (listSet [] x d).card = if 1 ≤ x ∧ d = 0 then 1 else 0 := by
  split_ifs with h
  · rcases h with ⟨hx, hd⟩
    subst hd
    have heq : listSet [] x 0 = {1} := by
      ext n
      simp only [listSet, 𝒞                , 𝒦             , 𝕧               ,
        zero_le, and_true, 𝓼                   ]
      constructor
      · rintro ⟨⟨hn1, _⟩, hemp⟩
        by_contra hne
        have hmin : n.minFac ∈ n.primeFactors := by
          rw [𝒿                   ]
          exact ⟨𝔓                (by omega), 𝔜              n, by omega⟩
        exact hemp n.minFac hmin
      · rintro rfl
        exact ⟨⟨le_rfl, hx⟩, by simp⟩
    rw [heq, Ģ                    ]
  · rw [𝕐                  , 𝔣                                ]
    intro n hn
    simp only [listSet, 𝒞                , 𝒦             , 𝕧               ] at hn
    rcases hn with ⟨⟨hn1, hnx⟩, hemp, hd⟩
    have hn_eq : n = 1 := by
      by_contra hne
      have hmin : n.minFac ∈ n.primeFactors := by
        rw [𝒿                   ]
        exact ⟨𝔓                (by omega), 𝔜              n, by omega⟩
      exact hemp n.minFac hmin
    subst hn_eq
    simp only [Nat.primeFactors_one, 𝔅                , nonpos_iff_eq_zero] at hd
    exact h ⟨hnx, hd⟩

lemma listSet_cons_zero_fiber {p : ℕ} {ps : List ℕ} (hp_not_mem : p ∉ ps) (x d : ℕ) :
    ((listSet (p :: ps) x d).filter (fun n => n.factorization p = 0)) = listSet ps x d := by
  ext n
  simp only [listSet, 𝒞                , 𝒦             , 𝔹            ]
  constructor
  · rintro ⟨⟨⟨hn1, hnx⟩, hsub, hd⟩, hfac0⟩
    refine ⟨⟨hn1, hnx⟩, fun q hq => ?_, hd⟩
    rcases hsub q hq with rfl | hqps
    · exfalso
      rw [𝒿                   ] at hq
      have := (𝔀                             n q).mp hfac0
      rcases this with hnp | hnd | hnz
      · exact hnp hq.1
      · exact hnd hq.2.1
      · exact hq.2.2 hnz
    · exact hqps
  · rintro ⟨⟨hn1, hnx⟩, hsub, hd⟩
    refine ⟨⟨⟨hn1, hnx⟩, fun q hq => Or.inr (hsub q hq), hd⟩, ?_⟩
    rw [𝔀                            ]
    by_cases hp : p.Prime
    · right; left
      intro hdvd
      have hmem : p ∈ n.primeFactors := 𝒿.mpr                    ⟨hp, hdvd, by omega⟩
      exact hp_not_mem (hsub p hmem)
    · exact Or.inl hp

lemma listSet_cons_pos_fiber {p : ℕ} {ps : List ℕ} (hp : p.Prime) (hp_not_mem : p ∉ ps)
    (x d e : ℕ) (he : 1 ≤ e) :
    ((listSet (p :: ps) x d).filter (fun n => n.factorization p = e)).card =
      (listSet ps (x / p ^ e) (d - 1)).card := by
  have hp_pos : 0 < p ^ e := pow_pos hp.pos e
  symm
  refine 𝔫               (fun m _ => p ^ e * m) ?_ ?_ ?_
  · intro m hm
    simp only [listSet, 𝒞                , 𝒦             , 𝔹            ] at hm ⊢
    rcases hm with ⟨⟨hm1, hmx⟩, hsub, hd⟩
    have hm_ne : m ≠ 0 := by omega
    have hpe_ne : p ^ e ≠ 0 := by positivity
    have hp_not_dvd_m : ¬ p ∣ m := by
      intro hdvd
      exact hp_not_mem (hsub p (𝒿.mpr                    ⟨hp, hdvd, hm_ne⟩))
    have hp_not_pf : p ∉ m.primeFactors := by
      rw [𝒿                   ]
      rintro ⟨_, hdvd, _⟩
      exact hp_not_dvd_m hdvd
    have hpf_eq : (p ^ e * m).primeFactors = insert p m.primeFactors := by
      rw [𝔟                    hpe_ne hm_ne, 𝕗                    p (by omega),
        hp.primeFactors, 𝓚                     ]
    have hcard_eq : (p ^ e * m).primeFactors.card = m.primeFactors.card + 1 := by
      rw [hpf_eq, 𝓿                            hp_not_pf]
    have hfac_m : m.factorization p = 0 :=
      (𝔀                             m p).mpr (Or.inr (Or.inl hp_not_dvd_m))
    have hfac_prod : (p ^ e * m).factorization p = e := by
      rw [Nat.factorization_mul hpe_ne hm_ne, Finsupp.add_apply,
        𝒵.factorization_pow         hp, Finsupp.single_eq_same, hfac_m, add_zero]
    refine ⟨⟨⟨?_, ?_⟩, ?_, ?_⟩, hfac_prod⟩
    · exact 𝓷.mpr                      (mul_ne_zero hpe_ne hm_ne)
    · have hmul_le : m * p ^ e ≤ x := (Nat.le_div_iff_mul_le hp_pos).mp hmx
      linarith
    · intro q hq
      rw [hpf_eq, 𝓳                ] at hq
      rcases hq with rfl | hqm
      · exact Or.inl rfl
      · exact Or.inr (hsub q hqm)
    · omega
  · intro m₁ _ m₂ _ heq
    exact Nat.eq_of_mul_eq_mul_left hp_pos heq
  · intro n hn
    simp only [listSet, 𝒞                , 𝒦             , 𝔹            ] at hn
    rcases hn with ⟨⟨⟨hn1, hnx⟩, hsub, hd⟩, hfac⟩
    have hn_ne : n ≠ 0 := by omega
    let m := n / p ^ e
    have hmul : p ^ e * m = n := by
      simpa [m, hfac] using Nat.ordProj_mul_ordCompl_eq_self n p
    have hm_ne : m ≠ 0 := by
      intro h0
      rw [h0, mul_zero] at hmul
      exact hn_ne hmul.symm
    have hp_not_dvd_m : ¬ p ∣ m := by
      simpa [m, hfac] using Nat.not_dvd_ordCompl hp hn_ne
    have hp_not_pf : p ∉ m.primeFactors := by
      rw [𝒿                   ]
      rintro ⟨_, hdvd, _⟩
      exact hp_not_dvd_m hdvd
    have hpf_eq : n.primeFactors = insert p m.primeFactors := by
      rw [← hmul, 𝔟                    (by positivity) hm_ne,
        𝕗                    p (by omega), hp.primeFactors, 𝓚                     ]
    refine ⟨m, ?_, hmul⟩
    simp only [listSet, 𝒞                , 𝒦             ]
    refine ⟨⟨𝓷.mpr                      hm_ne, ?_⟩, ?_, ?_⟩
    · exact 𝕘                    hnx
    · intro q hq
      have hqn : q ∈ n.primeFactors := by
        rw [hpf_eq, 𝓳                ]
        exact Or.inr hq
      rcases hsub q hqn with rfl | hqps
      · exact (hp_not_pf hq).elim
      · exact hqps
    · have hcard : n.primeFactors.card = m.primeFactors.card + 1 := by
        rw [hpf_eq, 𝓿                            hp_not_pf]
      omega

lemma listSet_card_eq_exponentCount (L : List ℕ) (hnd : L.Nodup) (hpr : ∀ p ∈ L, p.Prime)
    (x d : ℕ) :
    (listSet L x d).card = exponentCount L x d := by
  induction L generalizing x d with
  | nil =>
    simpa [exponentCount] using listSet_nil x d
  | cons p ps ih =>
    rw [ņ              ] at hnd
    rcases hnd with ⟨hp_not_mem, hnd_ps⟩
    have hp : p.Prime := hpr p Ň                 
    have hpr_ps : ∀ q ∈ ps, q.Prime := fun q hq => hpr q (ň                    p hq)
    have hpart : listSet (p :: ps) x d =
        ((𝒥            (Nat.log p x + 1)).biUnion fun e =>
          (listSet (p :: ps) x d).filter (fun n => n.factorization p = e)) := by
      ext n
      simp only [𝓂                 , 𝓁               , 𝒞                ]
      constructor
      · intro hn
        refine ⟨n.factorization p, ?_, hn, rfl⟩
        have hnx : 1 ≤ n ∧ n ≤ x := by
          simp only [listSet, 𝒞                , 𝒦             ] at hn
          exact hn.1
        have hpow_le : p ^ (n.factorization p) ≤ x :=
          (𝕁             (by omega) (Nat.ordProj_dvd n p)).trans hnx.2
        exact 𝕥                 (Nat.le_log_of_pow_le hp.one_lt hpow_le)
      · rintro ⟨_, _, hn, _⟩
        exact hn
    have hdisj : (↑(𝒥            (Nat.log p x + 1)) : Set ℕ).PairwiseDisjoint
        (fun e => (listSet (p :: ps) x d).filter (fun n => n.factorization p = e)) := by
      intro e₁ _ e₂ _ hne
      dsimp [𝓥             ]
      rw [𝓅                   ]
      intro n hn1 hn2
      simp only [𝒞                ] at hn1 hn2
      exact hne (hn1.2.symm.trans hn2.2)
    rw [hpart, 𝓭                   hdisj]
    have hrange : 𝒥            (Nat.log p x + 1) = insert 0 (𝒰          1 (Nat.log p x)) := by
      ext e
      simp only [𝓁               , 𝓳                , 𝒦             ]
      omega
    rw [hrange, 𝓲                 (by simp), listSet_cons_zero_fiber hp_not_mem,
      ih hnd_ps hpr_ps x d]
    simp only [exponentCount]
    congr 1
    refine 𝒾                rfl fun e he => ?_
    rw [𝒦             ] at he
    rw [listSet_cons_pos_fiber hp hp_not_mem x d e he.1, ih hnd_ps hpr_ps]

lemma conjunct1_proof (x : ℕ) (b c : ℝ) (d : ℕ) :
    let allowed := ((𝒰          2 x).filter fun (p : ℕ) =>
      p.Prime ∧ c < (p : ℝ) ∧ (p : ℝ) < b).sort (· ≤ ·)
    bandCount x b c d = exponentCount allowed x d := by
  intro allowed
  let F := (𝒰          2 x).filter fun (p : ℕ) => p.Prime ∧ c < (p : ℝ) ∧ (p : ℝ) < b
  have hnd : allowed.Nodup := č                 F (· ≤ ·)
  have hpr : ∀ p ∈ allowed, p.Prime := by
    intro p hp
    have hpF : p ∈ F := (𝕣               (· ≤ ·)).mp hp
    exact (𝒞.mp                 hpF).2.1
  rw [← listSet_card_eq_exponentCount allowed hnd hpr x d]
  unfold bandCount listSet
  congr 1
  ext n
  simp only [𝒞                , 𝒦             ]
  refine and_congr_right fun hn => and_congr_left fun _ => forall₂_congr fun p hp => ?_
  rw [𝕣              ]
  simp only [𝒞                , 𝒦             ]
  have hp_pr : p.Prime := 𝔱                             hp
  have hp_le_n : p ≤ n := 𝔶                          hp
  exact ⟨fun h => ⟨⟨hp_pr.two_le, hp_le_n.trans hn.2⟩, hp_pr, h⟩, fun h => h.2.2⟩

/-! ### Part 2: Prime Number Theorem Helpers & Harmonic Sum on Power Bands -/

def PNT_Hyp : Prop :=
  Tendsto (fun N : ℕ =>
    (((𝒥            (N + 1)).filter 𝒵        ).card : ℝ) / ((N : ℝ) / 𝒜        N))
    atTop (𝓝 1)

noncomputable def piNat (N : ℕ) : ℕ :=
  ((𝒥            (N + 1)).filter 𝒵        ).card

lemma piNat_mono {m n : ℕ} (h : m ≤ n) : piNat m ≤ piNat n := by
  apply 𝒯                  
  apply ğ                          
  intro k hk
  rw [𝓁               ] at hk ⊢
  omega

lemma piNat_le_self (N : ℕ) : piNat N ≤ N := by
  have hsub : (𝒥            (N + 1)).filter 𝒵         ⊆ 𝒰          1 N := by
    intro p hp
    rw [𝒞                , 𝓁               ] at hp
    rw [𝒦             ]
    exact ⟨hp.2.pos, by omega⟩
  exact (𝒯                   hsub).trans (by simp)

lemma piNat_succ_sub (n : ℕ) :
    (piNat (n + 1) : ℝ) - (piNat n : ℝ) = if (n + 1).Prime then 1 else 0 := by
  unfold piNat
  rw [𝔚                   , Ġ                   ]
  split_ifs with hp
  · rw [𝓿                           ]
    · push_cast; ring
    · simp
  · ring

lemma pnt_upper_eventually (hPNT : PNT_Hyp) :
    ∃ N₀ : ℕ, 3 ≤ N₀ ∧ ∀ N : ℕ, N₀ ≤ N →
      (piNat N : ℝ) ≤ 2 * (N : ℝ) / 𝒜        N := by
  have h1 : ∀ᶠ N : ℕ in atTop,
      |((piNat N : ℝ) / ((N : ℝ) / 𝒜        N)) - 1| < 1 := by
    have h := (Metric.tendsto_nhds.mp hPNT) 1 zero_lt_one
    simpa [𝓃           , piNat] using h
  rw [𝓏                      ] at h1
  obtain ⟨M, hM⟩ := h1
  refine ⟨max M 3, le_max_right M 3, fun N hN => ?_⟩
  have hNM : M ≤ N := (le_max_left M 3).trans hN
  have hN3 : 3 ≤ N := (le_max_right M 3).trans hN
  have hN_gt1 : (1 : ℝ) < N := by exact_mod_cast (show 1 < N by omega)
  have hlog : 0 < 𝒜        N := 𝒴            hN_gt1
  have hN_pos : (0 : ℝ) < N := by positivity
  have hscale : 0 < (N : ℝ) / 𝒜        N := div_pos hN_pos hlog
  have habs := (abs_lt.mp (hM N hNM)).2
  have hlt : (piNat N : ℝ) / ((N : ℝ) / 𝒜        N) < 2 := by linarith
  have hmul := (div_lt_iff₀ hscale).mp hlt
  linarith [show 2 * ((N : ℝ) / 𝒜        N) = 2 * (N : ℝ) / 𝒜        N by ring]

lemma tendsto_nat_floor_atTop_real : Tendsto (fun Y : ℝ => ⌊Y⌋₊) atTop atTop := by
  rw [Ī                         ]
  intro b
  refine ⟨(b : ℝ), fun a ha => 𝓍            ha⟩

lemma tendsto_pi_floor_div (hPNT : PNT_Hyp) :
    Tendsto (fun Y : ℝ => (piNat ⌊Y⌋₊ : ℝ) / (Y / 𝒜        Y)) atTop (𝓝 1) := by
  have h_floor_atTop : Tendsto (fun Y : ℝ => ⌊Y⌋₊) atTop atTop :=
    tendsto_nat_floor_atTop_real
  have h1 : Tendsto (fun Y : ℝ =>
      (piNat ⌊Y⌋₊ : ℝ) / ((⌊Y⌋₊ : ℝ) / 𝒜        (⌊Y⌋₊ : ℝ))) atTop (𝓝 1) :=
    hPNT.comp h_floor_atTop
  have h2 : Tendsto (fun Y : ℝ => (⌊Y⌋₊ : ℝ) / Y) atTop (𝓝 1) := by
    have h_lo : (fun Y : ℝ => 1 - 1 / Y) ≤ᶠ[atTop] (fun Y : ℝ => (⌊Y⌋₊ : ℝ) / Y) := by
      filter_upwards [eventually_gt_atTop (1 : ℝ)] with Y hY
      have hY_pos : 0 < Y := zero_lt_one.trans hY
      have hlt := (𝓇                    Y).le
      rw [show (1 : ℝ) - 1 / Y = (Y - 1) / Y by field_simp]
      exact div_le_div_of_nonneg_right (by linarith) hY_pos.le
    have h_hi : (fun Y : ℝ => (⌊Y⌋₊ : ℝ) / Y) ≤ᶠ[atTop] (fun _ : ℝ => (1 : ℝ)) := by
      filter_upwards [eventually_gt_atTop (1 : ℝ)] with Y hY
      have hY_pos : 0 < Y := zero_lt_one.trans hY
      exact (div_le_one hY_pos).mpr (𝓮            hY_pos.le)
    have h_sub : Tendsto (fun Y : ℝ => 1 - 1 / Y) atTop (𝓝 1) := by
      simpa [one_div] using (tendsto_const_nhds (x := (1 : ℝ))).sub tendsto_inv_atTop_zero
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le' h_sub tendsto_const_nhds h_lo h_hi
  have h3 : Tendsto (fun Y : ℝ => 𝒜        Y / 𝒜        (⌊Y⌋₊ : ℝ)) atTop (𝓝 1) := by
    have h_inv : Tendsto (fun Y : ℝ => 𝒜        (⌊Y⌋₊ : ℝ) / 𝒜        Y) atTop (𝓝 1) := by
      have h_eq : (fun Y : ℝ => 1 + 𝒜        ((⌊Y⌋₊ : ℝ) / Y) / 𝒜        Y) =ᶠ[atTop]
          (fun Y : ℝ => 𝒜        (⌊Y⌋₊ : ℝ) / 𝒜        Y) := by
        filter_upwards [eventually_gt_atTop (3 : ℝ)] with Y hY
        have hY_pos : 0 < Y := by linarith
        have hfl_pos : (0 : ℝ) < ⌊Y⌋₊ := by
          have := 𝓇                    Y
          linarith
        have hlogY : 𝒜        Y ≠ 0 := (𝒴            (by linarith)).ne'
        have hprod : (⌊Y⌋₊ : ℝ) = Y * ((⌊Y⌋₊ : ℝ) / Y) := by field_simp
        symm
        conv_lhs => rw [hprod]
        rw [𝕯            hY_pos.ne' (div_pos hfl_pos hY_pos).ne', add_div, div_self hlogY]
      refine Tendsto.congr' h_eq ?_
      have hlog_rat : Tendsto (fun Y : ℝ => 𝒜        ((⌊Y⌋₊ : ℝ) / Y)) atTop (𝓝 0) := by
        have hc := (𝓻                     one_ne_zero).tendsto.comp h2
        rwa [𝕃           ] at hc
      simpa using tendsto_const_nhds.add (hlog_rat.div_atTop 𝓑                     )
    simpa using h_inv.inv₀ one_ne_zero
  have h_prod := (h1.mul h2).mul h3
  rw [mul_one, mul_one] at h_prod
  refine h_prod.congr' ?_
  filter_upwards [eventually_gt_atTop (3 : ℝ)] with Y hY
  have hY_pos : 0 < Y := by linarith
  have hfl_gt1 : (1 : ℝ) < ⌊Y⌋₊ := by
    have := 𝓇                    Y
    linarith
  have hfl_pos : (0 : ℝ) < ⌊Y⌋₊ := zero_lt_one.trans hfl_gt1
  have hlogY : 𝒜        Y ≠ 0 := (𝒴            (by linarith)).ne'
  have hlogfl : 𝒜        (⌊Y⌋₊ : ℝ) ≠ 0 := (𝒴            hfl_gt1).ne'
  field_simp

/-- Two-sided elementary bound on `log (y / x)` for `0 < x ≤ y`. -/
lemma sub_div_le_log_div_le {x y : ℝ} (hx : 0 < x) (hxy : x ≤ y) :
    (y - x) / y ≤ 𝒜        (y / x) ∧ 𝒜        (y / x) ≤ (y - x) / x := by
  have hy : 0 < y := hx.trans_le hxy
  constructor
  · have h1 := 𝔄                          (div_pos hx hy)
    rw [𝓬            hx.ne' hy.ne'] at h1
    rw [𝓬            hy.ne' hx.ne']
    have h2 : (y - x) / y = 1 - x / y := by field_simp
    linarith
  · have h1 := 𝔄                          (div_pos hy hx)
    have h2 : y / x - 1 = (y - x) / x := by field_simp
    linarith

lemma log_log_step_bounds {n : ℕ} (hn : 3 ≤ n) :
    1 / (((n : ℝ) + 1) * 𝒜        ((n : ℝ) + 1)) ≤
      𝒜        (𝒜        ((n : ℝ) + 1)) - 𝒜        (𝒜        (n : ℝ)) ∧
    𝒜        (𝒜        ((n : ℝ) + 1)) - 𝒜        (𝒜        (n : ℝ)) ≤
      1 / ((n : ℝ) * 𝒜        (n : ℝ)) := by
  have hn_pos : (0 : ℝ) < n := by positivity
  have hn1_pos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  have hn_gt1 : (1 : ℝ) < n := by exact_mod_cast (show 1 < n by omega)
  have hlog_pos : 0 < 𝒜        (n : ℝ) := 𝒴            hn_gt1
  have hlog_le : 𝒜        (n : ℝ) ≤ 𝒜        ((n : ℝ) + 1) :=
    𝓐               hn_pos (by linarith)
  have hlog1_pos : 0 < 𝒜        ((n : ℝ) + 1) := hlog_pos.trans_le hlog_le
  have hstep1 := sub_div_le_log_div_le hn_pos (show (n : ℝ) ≤ (n : ℝ) + 1 by linarith)
  rw [𝓬            hn1_pos.ne' hn_pos.ne', show (n : ℝ) + 1 - (n : ℝ) = 1 by ring] at hstep1
  have hstep2 := sub_div_le_log_div_le hlog_pos hlog_le
  rw [𝓬            hlog1_pos.ne' hlog_pos.ne'] at hstep2
  constructor
  · calc 1 / (((n : ℝ) + 1) * 𝒜        ((n : ℝ) + 1))
        = (1 / ((n : ℝ) + 1)) / 𝒜        ((n : ℝ) + 1) := by field_simp
      _ ≤ (𝒜        ((n : ℝ) + 1) - 𝒜        (n : ℝ)) / 𝒜        ((n : ℝ) + 1) :=
          div_le_div_of_nonneg_right hstep1.1 hlog1_pos.le
      _ ≤ 𝒜        (𝒜        ((n : ℝ) + 1)) - 𝒜        (𝒜        (n : ℝ)) := hstep2.1
  · calc 𝒜        (𝒜        ((n : ℝ) + 1)) - 𝒜        (𝒜        (n : ℝ))
        ≤ (𝒜        ((n : ℝ) + 1) - 𝒜        (n : ℝ)) / 𝒜        (n : ℝ) := hstep2.2
      _ ≤ (1 / (n : ℝ)) / 𝒜        (n : ℝ) :=
          div_le_div_of_nonneg_right hstep1.2 hlog_pos.le
      _ = 1 / ((n : ℝ) * 𝒜        (n : ℝ)) := by field_simp

lemma sum_Ico_telescope (g : ℕ → ℝ) {A B : ℕ} (hAB : A ≤ B) :
    ∑ n ∈ 𝓈          A B, (g (n + 1) - g n) = g B - g A := by
  induction B with
  | zero =>
    have : A = 0 := by omega
    subst this; simp
  | succ B ih =>
    rcases eq_or_lt_of_le hAB with rfl | hlt
    · simp
    · rw [𝔷                       (by omega), ih (by omega)]
      ring

lemma sum_Ioc_abel (f : ℕ → ℝ) {A B : ℕ} (hA : 1 ≤ A) (hAB : A ≤ B) :
    ∑ n ∈ 𝒶          A B, (f n - f (n - 1)) / (n : ℝ) =
      f B / (B : ℝ) - f A / (A : ℝ) +
        ∑ n ∈ 𝓈          A B, f n * (1 / ((n : ℝ) * ((n : ℝ) + 1))) := by
  induction B with
  | zero => omega
  | succ B ih =>
    rcases eq_or_lt_of_le hAB with rfl | hlt
    · simp
    · have hle : A ≤ B := by omega
      have hIoc : 𝒶          A (B + 1) = insert (B + 1) (𝒶          A B) := by
        ext k; simp only [𝓀             , 𝓳                ]; omega
      rw [hIoc, 𝓲                 (by simp), ih hle, 𝔷                       hle]
      have hB_pos : (0 : ℝ) < B := by exact_mod_cast (hA.trans hle)
      have hB1_pos : (0 : ℝ) < (B : ℝ) + 1 := by positivity
      push_cast
      field_simp
      ring

lemma prime_harmonic_Ioc_eq_abel {A B : ℕ} (hA : 1 ≤ A) (hAB : A ≤ B) :
    (∑ p ∈ (𝒶          A B).filter 𝒵        , (1 : ℝ) / (p : ℝ)) =
      (piNat B : ℝ) / (B : ℝ) - (piNat A : ℝ) / (A : ℝ) +
        ∑ n ∈ 𝓈          A B, (piNat n : ℝ) * (1 / ((n : ℝ) * ((n : ℝ) + 1))) := by
  rw [𝕙                , ← sum_Ioc_abel (fun n => (piNat n : ℝ)) hA hAB]
  refine 𝒾                rfl fun n hn => ?_
  rw [𝓀             ] at hn
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  have hdiff := piNat_succ_sub m
  simp only [𝔦                 ]
  rw [hdiff]
  split_ifs <;> ring

lemma tendsto_log_log_floor_rpow {ℓ : ℝ} (hℓ : 0 < ℓ) :
    Tendsto (fun x : ℕ => 𝒜        (𝒜        (⌊(x : ℝ) ^ ℓ⌋₊ : ℝ)) - 𝒜        (𝒜        (x : ℝ)))
      atTop (𝓝 (𝒜        ℓ)) := by
  have h_rpow : Tendsto (fun x : ℕ => (x : ℝ) ^ ℓ) atTop atTop :=
    (tendsto_rpow_atTop hℓ).comp tendsto_natCast_atTop_atTop
  have h_ratio : Tendsto (fun x : ℕ => 𝒜        (⌊(x : ℝ) ^ ℓ⌋₊ : ℝ) / 𝒜        (x : ℝ))
      atTop (𝓝 ℓ) := by
    have h_fl_ratio : Tendsto (fun Y : ℝ => 𝒜        (⌊Y⌋₊ : ℝ) / 𝒜        Y) atTop (𝓝 1) := by
      have h2 : Tendsto (fun Y : ℝ => (⌊Y⌋₊ : ℝ) / Y) atTop (𝓝 1) := by
        have h_lo : (fun Y : ℝ => 1 - 1 / Y) ≤ᶠ[atTop] (fun Y : ℝ => (⌊Y⌋₊ : ℝ) / Y) := by
          filter_upwards [eventually_gt_atTop (1 : ℝ)] with Y hY
          have hY_pos : 0 < Y := zero_lt_one.trans hY
          have hlt := (𝓇                    Y).le
          rw [show (1 : ℝ) - 1 / Y = (Y - 1) / Y by field_simp]
          exact div_le_div_of_nonneg_right (by linarith) hY_pos.le
        have h_hi : (fun Y : ℝ => (⌊Y⌋₊ : ℝ) / Y) ≤ᶠ[atTop] (fun _ : ℝ => (1 : ℝ)) := by
          filter_upwards [eventually_gt_atTop (1 : ℝ)] with Y hY
          exact (div_le_one (zero_lt_one.trans hY)).mpr (𝓮            (by positivity))
        have h_sub : Tendsto (fun Y : ℝ => 1 - 1 / Y) atTop (𝓝 1) := by
          simpa [one_div] using (tendsto_const_nhds (x := (1 : ℝ))).sub tendsto_inv_atTop_zero
        exact tendsto_of_tendsto_of_tendsto_of_le_of_le' h_sub tendsto_const_nhds h_lo h_hi
      have h_eq : (fun Y : ℝ => 1 + 𝒜        ((⌊Y⌋₊ : ℝ) / Y) / 𝒜        Y) =ᶠ[atTop]
          (fun Y : ℝ => 𝒜        (⌊Y⌋₊ : ℝ) / 𝒜        Y) := by
        filter_upwards [eventually_gt_atTop (3 : ℝ)] with Y hY
        have hY_pos : 0 < Y := by linarith
        have hfl_pos : (0 : ℝ) < ⌊Y⌋₊ := by
          have := 𝓇                    Y; linarith
        have hlogY : 𝒜        Y ≠ 0 := (𝒴            (by linarith)).ne'
        have hprod : (⌊Y⌋₊ : ℝ) = Y * ((⌊Y⌋₊ : ℝ) / Y) := by field_simp
        symm; conv_lhs => rw [hprod]
        rw [𝕯            hY_pos.ne' (div_pos hfl_pos hY_pos).ne', add_div, div_self hlogY]
      refine Tendsto.congr' h_eq ?_
      have hlog_rat : Tendsto (fun Y : ℝ => 𝒜        ((⌊Y⌋₊ : ℝ) / Y)) atTop (𝓝 0) := by
        have hc := (𝓻                     one_ne_zero).tendsto.comp h2
        rwa [𝕃           ] at hc
      simpa using tendsto_const_nhds.add (hlog_rat.div_atTop 𝓑                     )
    have hcomp := (h_fl_ratio.comp h_rpow).mul_const ℓ
    rw [one_mul] at hcomp
    refine hcomp.congr' ?_
    have h_ev : ∀ᶠ x : ℕ in atTop, (3 : ℝ) < (x : ℝ) ^ ℓ :=
      h_rpow.eventually (eventually_gt_atTop 3)
    filter_upwards [eventually_ge_atTop 3, h_ev] with x hx3 hxr
    dsimp only [𝓔                  ]
    have hx_pos : (0 : ℝ) < x := by positivity
    have hlogx : 𝒜        (x : ℝ) ≠ 0 := (𝒴            (by exact_mod_cast (show 1 < x by omega))).ne'
    rw [𝓣             hx_pos]
    have hlogr : ℓ * 𝒜        (x : ℝ) ≠ 0 := mul_ne_zero hℓ.ne' hlogx
    field_simp
  have hlog_comp := (𝓻                     hℓ.ne').tendsto.comp h_ratio
  refine hlog_comp.congr' ?_
  have h_ev : ∀ᶠ x : ℕ in atTop, (3 : ℝ) < (x : ℝ) ^ ℓ :=
    h_rpow.eventually (eventually_gt_atTop 3)
  filter_upwards [eventually_ge_atTop 3, h_ev] with x hx3 hxr
  have hfl_gt1 : (1 : ℝ) < ⌊(x : ℝ) ^ ℓ⌋₊ := by
    have := 𝓇                    ((x : ℝ) ^ ℓ); linarith
  have hlog_fl_pos : 0 < 𝒜        (⌊(x : ℝ) ^ ℓ⌋₊ : ℝ) := 𝒴            hfl_gt1
  have hlog_x_pos : 0 < 𝒜        (x : ℝ) := 𝒴            (by exact_mod_cast (show 1 < x by omega))
  rw [𝓔                  , 𝓬            hlog_fl_pos.ne' hlog_x_pos.ne']

lemma tendsto_prime_harmonic_Ioc (hPNT : PNT_Hyp) {ℓ u : ℝ} (hℓ : 0 < ℓ) (hℓu : ℓ < u) :
    Tendsto (fun x : ℕ =>
      ∑ p ∈ (𝒶          ⌊(x : ℝ) ^ ℓ⌋₊ ⌊(x : ℝ) ^ u⌋₊).filter 𝒵        , (1 : ℝ) / (p : ℝ))
      atTop (𝓝 (𝒜        (u / ℓ))) := by
  have hu : 0 < u := hℓ.trans hℓu
  rw [Metric.tendsto_atTop]
  intro ε hε
  have hlog_pos : 0 < 𝒜        (u / ℓ) := 𝒴            ((one_lt_div hℓ).mpr hℓu)
  let η : ℝ := min (1 / 4) (ε / (12 * (𝒜        (u / ℓ) + 1)))
  have hη_pos : 0 < η := by positivity
  have hη_le : η ≤ 1 / 4 := min_le_left _ _
  have hη_eps : η * (𝒜        (u / ℓ) + 1) ≤ ε / 12 := by
    have : η ≤ ε / (12 * (𝒜        (u / ℓ) + 1)) := min_le_right _ _
    have hpos : 0 < 𝒜        (u / ℓ) + 1 := by linarith
    calc η * (𝒜        (u / ℓ) + 1)
        ≤ (ε / (12 * (𝒜        (u / ℓ) + 1))) * (𝒜        (u / ℓ) + 1) :=
          mul_le_mul_of_nonneg_right this hpos.le
      _ = ε / 12 := by field_simp
  have hpnt_ev : ∀ᶠ n : ℕ in atTop,
      (1 - η) * ((n : ℝ) / 𝒜        n) ≤ (piNat n : ℝ) ∧
      (piNat n : ℝ) ≤ (1 + η) * ((n : ℝ) / 𝒜        n) := by
    have h := (Metric.tendsto_nhds.mp hPNT) η hη_pos
    filter_upwards [eventually_ge_atTop 3, h] with n hn3 hn
    have hn' : |((piNat n : ℝ) / ((n : ℝ) / 𝒜        n)) - 1| < η := by
      simpa [𝓃           , piNat] using hn
    rw [abs_lt] at hn'
    have hscale : 0 < (n : ℝ) / 𝒜        n :=
      div_pos (by positivity) (𝒴            (by exact_mod_cast (show 1 < n by omega)))
    constructor
    · exact (le_div_iff₀ hscale).mp (by linarith [hn'.1])
    · exact (div_le_iff₀ hscale).mp (by linarith [hn'.2])
  rw [𝓏                      ] at hpnt_ev
  obtain ⟨N₁, hN₁⟩ := hpnt_ev
  have h_n_lim : Tendsto (fun n : ℕ => ((n : ℝ) + 1) / (n : ℝ)) atTop (𝓝 1) := by
    have h_eq : (fun n : ℕ => 1 + 1 / (n : ℝ)) =ᶠ[atTop] (fun n : ℕ => ((n : ℝ) + 1) / (n : ℝ)) := by
      filter_upwards [eventually_ge_atTop 1] with n hn
      have : (n : ℝ) ≠ 0 := by positivity
      field_simp
    refine Tendsto.congr' h_eq ?_
    have h0 : Tendsto (fun n : ℕ => 1 / (n : ℝ)) atTop (𝓝 0) :=
      (tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop).congr (fun _ => by simp [one_div])
    simpa using (tendsto_const_nhds (x := (1 : ℝ))).add h0
  have hrat_lim : Tendsto (fun n : ℕ =>
      (((n : ℝ) + 1) * 𝒜        ((n : ℝ) + 1)) / ((n : ℝ) * 𝒜        (n : ℝ))) atTop (𝓝 1) := by
    have h_l : Tendsto (fun n : ℕ => 𝒜        ((n : ℝ) + 1) / 𝒜        (n : ℝ)) atTop (𝓝 1) := by
      have h_eq : (fun n : ℕ => 1 + (𝒜        ((n : ℝ) + 1) - 𝒜        (n : ℝ)) / 𝒜        (n : ℝ)) =ᶠ[atTop]
          (fun n : ℕ => 𝒜        ((n : ℝ) + 1) / 𝒜        (n : ℝ)) := by
        filter_upwards [eventually_ge_atTop 3] with n hn
        have hlog : 𝒜        (n : ℝ) ≠ 0 := (𝒴            (by exact_mod_cast (show 1 < n by omega))).ne'
        field_simp; ring
      refine Tendsto.congr' h_eq ?_
      have hdiff_zero : Tendsto (fun n : ℕ => 𝒜        ((n : ℝ) + 1) - 𝒜        (n : ℝ)) atTop (𝓝 0) := by
        have hc := (𝓻                     one_ne_zero).tendsto.comp h_n_lim
        rw [𝕃           ] at hc
        refine hc.congr' ?_
        filter_upwards [eventually_ge_atTop 1] with n hn
        dsimp only [𝓔                  ]
        exact 𝓬            (by positivity) (by positivity)
      simpa using (tendsto_const_nhds (x := (1 : ℝ))).add
        (hdiff_zero.div_atTop (𝓑.comp                      tendsto_natCast_atTop_atTop))
    simpa [mul_div_mul_comm] using h_n_lim.mul h_l
  have hrat_ev : ∀ᶠ n : ℕ in atTop,
      (((n : ℝ) + 1) * 𝒜        ((n : ℝ) + 1)) / ((n : ℝ) * 𝒜        (n : ℝ)) ≤ 1 + η ∧
      ((n : ℝ) + 1) / (n : ℝ) ≤ 1 + η := by
    filter_upwards [(Metric.tendsto_nhds.mp hrat_lim) η hη_pos,
        (Metric.tendsto_nhds.mp h_n_lim) η hη_pos] with n hn1 hn2
    rw [𝓃           , abs_lt] at hn1 hn2
    exact ⟨by linarith, by linarith⟩
  rw [𝓏                      ] at hrat_ev
  obtain ⟨N₂, hN₂⟩ := hrat_ev
  have htel_lim : Tendsto (fun x : ℕ =>
      𝒜        (𝒜        (⌊(x : ℝ) ^ u⌋₊ : ℝ)) - 𝒜        (𝒜        (⌊(x : ℝ) ^ ℓ⌋₊ : ℝ)))
      atTop (𝓝 (𝒜        (u / ℓ))) := by
    have hdiff := (tendsto_log_log_floor_rpow hu).sub (tendsto_log_log_floor_rpow hℓ)
    rw [← 𝓬            hu.ne' hℓ.ne'] at hdiff
    refine hdiff.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with x _; ring
  have hpi_over_n : Tendsto (fun N : ℕ => (piNat N : ℝ) / (N : ℝ)) atTop (𝓝 0) := by
    have h_eq : (fun N : ℕ => ((piNat N : ℝ) / ((N : ℝ) / 𝒜        N)) * (1 / 𝒜        N)) =ᶠ[atTop]
        (fun N : ℕ => (piNat N : ℝ) / (N : ℝ)) := by
      filter_upwards [eventually_ge_atTop 3] with N hN
      have hN_pos : (N : ℝ) ≠ 0 := by positivity
      have hlog : 𝒜        (N : ℝ) ≠ 0 := (𝒴            (by exact_mod_cast (show 1 < N by omega))).ne'
      field_simp
    refine Tendsto.congr' h_eq ?_
    have hinv_log : Tendsto (fun N : ℕ => 1 / 𝒜        (N : ℝ)) atTop (𝓝 0) :=
      (tendsto_inv_atTop_zero.comp (𝓑.comp                      tendsto_natCast_atTop_atTop)).congr
        (fun _ => by simp [one_div])
    have hPNT' : Tendsto (fun N : ℕ => (piNat N : ℝ) / ((N : ℝ) / 𝒜        N)) atTop (𝓝 1) := hPNT
    simpa using hPNT'.mul hinv_log
  have hfl_ℓ : Tendsto (fun x : ℕ => ⌊(x : ℝ) ^ ℓ⌋₊) atTop atTop :=
    tendsto_nat_floor_atTop_real.comp ((tendsto_rpow_atTop hℓ).comp tendsto_natCast_atTop_atTop)
  have hfl_u : Tendsto (fun x : ℕ => ⌊(x : ℝ) ^ u⌋₊) atTop atTop :=
    tendsto_nat_floor_atTop_real.comp ((tendsto_rpow_atTop hu).comp tendsto_natCast_atTop_atTop)
  have hbnd_lim : Tendsto (fun x : ℕ =>
      (piNat ⌊(x : ℝ) ^ u⌋₊ : ℝ) / (⌊(x : ℝ) ^ u⌋₊ : ℝ) -
        (piNat ⌊(x : ℝ) ^ ℓ⌋₊ : ℝ) / (⌊(x : ℝ) ^ ℓ⌋₊ : ℝ)) atTop (𝓝 0) := by
    simpa using (hpi_over_n.comp hfl_u).sub (hpi_over_n.comp hfl_ℓ)
  have h_all : ∀ᶠ x : ℕ in atTop,
      max 3 (max N₁ N₂) ≤ ⌊(x : ℝ) ^ ℓ⌋₊ ∧
      ⌊(x : ℝ) ^ ℓ⌋₊ ≤ ⌊(x : ℝ) ^ u⌋₊ ∧
      |(𝒜        (𝒜        (⌊(x : ℝ) ^ u⌋₊ : ℝ)) - 𝒜        (𝒜        (⌊(x : ℝ) ^ ℓ⌋₊ : ℝ))) -
        𝒜        (u / ℓ)| < min 1 (ε / 4) ∧
      |(piNat ⌊(x : ℝ) ^ u⌋₊ : ℝ) / (⌊(x : ℝ) ^ u⌋₊ : ℝ) -
        (piNat ⌊(x : ℝ) ^ ℓ⌋₊ : ℝ) / (⌊(x : ℝ) ^ ℓ⌋₊ : ℝ)| < ε / 4 := by
    refine (hfl_ℓ.eventually (eventually_ge_atTop (max 3 (max N₁ N₂)))).and ?_
    refine ((eventually_ge_atTop 2).mono fun x hx => ?_).and ?_
    · exact 𝔞              (𝒳                                (by exact_mod_cast (show 1 ≤ x by omega)) hℓu.le)
    · exact ((Metric.tendsto_nhds.mp htel_lim) (min 1 (ε / 4)) (by positivity)).and
        (by simpa [𝓃           ] using (Metric.tendsto_nhds.mp hbnd_lim) (ε / 4) (by positivity))
  rw [𝓏                      ] at h_all
  obtain ⟨X₀, hX₀⟩ := h_all
  refine ⟨X₀, fun x hx => ?_⟩
  rcases hX₀ x hx with ⟨hA_ge, hAB, htel_close, hbnd_close⟩
  set A := ⌊(x : ℝ) ^ ℓ⌋₊
  set B := ⌊(x : ℝ) ^ u⌋₊
  have hA3 : 3 ≤ A := (le_max_left _ _).trans hA_ge
  have hAN1 : N₁ ≤ A := ((le_max_left _ _).trans (le_max_right _ _)).trans hA_ge
  have hAN2 : N₂ ≤ A := ((le_max_right _ _).trans (le_max_right _ _)).trans hA_ge
  rw [𝓃           , prime_harmonic_Ioc_eq_abel (by omega) hAB]
  let T := 𝒜        (𝒜        (B : ℝ)) - 𝒜        (𝒜        (A : ℝ))
  have hT_nonneg : 0 ≤ T := by
    dsimp [T]
    have hA_gt1 : (1 : ℝ) < A := by exact_mod_cast (show 1 < A by omega)
    have hlogA_pos : 0 < 𝒜        (A : ℝ) := 𝒴            hA_gt1
    have hAB_r : (A : ℝ) ≤ B := by exact_mod_cast hAB
    exact sub_nonneg.mpr (𝓐               hlogA_pos (𝓐               (by positivity) hAB_r))
  have hT_eq : T = ∑ n ∈ 𝓈          A B,
      (𝒜        (𝒜        ((n : ℝ) + 1)) - 𝒜        (𝒜        (n : ℝ))) := by
    have := sum_Ico_telescope (fun n : ℕ => 𝒜        (𝒜        (n : ℝ))) hAB
    simpa [T, 𝓯           , 𝓎           ] using this.symm
  have hsum_upper : (∑ n ∈ 𝓈          A B, (piNat n : ℝ) * (1 / ((n : ℝ) * ((n : ℝ) + 1)))) ≤
      (1 + η) ^ 2 * T := by
    rw [hT_eq, 𝓦             ]
    refine 𝒲                 fun n hn => ?_
    rw [𝓱             ] at hn
    have hn3 : 3 ≤ n := hA3.trans hn.1
    have hpnt_u := (hN₁ n (hAN1.trans hn.1)).2
    have hrat_u := (hN₂ n (hAN2.trans hn.1)).1
    have hstep_l := (log_log_step_bounds hn3).1
    have hn_pos : (0 : ℝ) < n := by positivity
    have hn1_pos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
    have hlog_pos : 0 < 𝒜        (n : ℝ) := 𝒴            (by exact_mod_cast (show 1 < n by omega))
    have hlog1_pos : 0 < 𝒜        ((n : ℝ) + 1) :=
      𝒴            (by exact_mod_cast (show 1 < n + 1 by omega))
    have hid : ((1 + η) * ((n : ℝ) / 𝒜        (n : ℝ))) * (1 / ((n : ℝ) * ((n : ℝ) + 1))) ≤
        (1 + η) * ((((n : ℝ) + 1) * 𝒜        ((n : ℝ) + 1)) / ((n : ℝ) * 𝒜        (n : ℝ))) *
          (1 / (((n : ℝ) + 1) * 𝒜        ((n : ℝ) + 1))) := by
      have h1 : ((1 + η) * ((n : ℝ) / 𝒜        (n : ℝ))) * (1 / ((n : ℝ) * ((n : ℝ) + 1))) =
          (1 + η) / (((n : ℝ) + 1) * 𝒜        (n : ℝ)) := by field_simp
      have h2 : (1 + η) * ((((n : ℝ) + 1) * 𝒜        ((n : ℝ) + 1)) / ((n : ℝ) * 𝒜        (n : ℝ))) *
          (1 / (((n : ℝ) + 1) * 𝒜        ((n : ℝ) + 1))) =
          (1 + η) / ((n : ℝ) * 𝒜        (n : ℝ)) := by field_simp
      rw [h1, h2]
      exact div_le_div_of_nonneg_left (by linarith) (by positivity)
        (mul_le_mul_of_nonneg_right (by linarith) hlog_pos.le)
    calc (piNat n : ℝ) * (1 / ((n : ℝ) * ((n : ℝ) + 1)))
        ≤ ((1 + η) * ((n : ℝ) / 𝒜        (n : ℝ))) * (1 / ((n : ℝ) * ((n : ℝ) + 1))) :=
          mul_le_mul_of_nonneg_right hpnt_u (by positivity)
      _ ≤ (1 + η) * ((((n : ℝ) + 1) * 𝒜        ((n : ℝ) + 1)) / ((n : ℝ) * 𝒜        (n : ℝ))) *
            (1 / (((n : ℝ) + 1) * 𝒜        ((n : ℝ) + 1))) := hid
      _ ≤ (1 + η) * (1 + η) * (1 / (((n : ℝ) + 1) * 𝒜        ((n : ℝ) + 1))) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hrat_u (by positivity)) (by positivity)
      _ = (1 + η) ^ 2 * (1 / (((n : ℝ) + 1) * 𝒜        ((n : ℝ) + 1))) := by ring
      _ ≤ (1 + η) ^ 2 * (𝒜        (𝒜        ((n : ℝ) + 1)) - 𝒜        (𝒜        (n : ℝ))) :=
          mul_le_mul_of_nonneg_left hstep_l (by positivity)
  have hsum_lower : ((1 - η) / (1 + η)) * T ≤
      ∑ n ∈ 𝓈          A B, (piNat n : ℝ) * (1 / ((n : ℝ) * ((n : ℝ) + 1))) := by
    rw [hT_eq, 𝓦             ]
    refine 𝒲                 fun n hn => ?_
    rw [𝓱             ] at hn
    have hn3 : 3 ≤ n := hA3.trans hn.1
    have hpnt_l := (hN₁ n (hAN1.trans hn.1)).1
    have hn_rat := (hN₂ n (hAN2.trans hn.1)).2
    have hstep_u := (log_log_step_bounds hn3).2
    have hn_pos : (0 : ℝ) < n := by positivity
    have hn1_pos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
    have hlog_pos : 0 < 𝒜        (n : ℝ) := 𝒴            (by exact_mod_cast (show 1 < n by omega))
    have h1η_pos : 0 < 1 + η := by linarith
    have h1mη_nn : 0 ≤ 1 - η := by linarith
    have hinv_le : 1 / ((1 + η) * (n : ℝ) * 𝒜        (n : ℝ)) ≤
        ((n : ℝ) / 𝒜        (n : ℝ)) * (1 / ((n : ℝ) * ((n : ℝ) + 1))) := by
      have hden1 : 0 < (1 + η) * (n : ℝ) * 𝒜        (n : ℝ) := by positivity
      have hden2 : 0 < ((n : ℝ) + 1) * 𝒜        (n : ℝ) := by positivity
      have heq2 : ((n : ℝ) / 𝒜        (n : ℝ)) * (1 / ((n : ℝ) * ((n : ℝ) + 1))) =
          1 / (((n : ℝ) + 1) * 𝒜        (n : ℝ)) := by field_simp
      rw [heq2, one_div_le_one_div hden1 hden2]
      have hle_n : (n : ℝ) + 1 ≤ (1 + η) * (n : ℝ) := (div_le_iff₀ hn_pos).mp hn_rat
      exact mul_le_mul_of_nonneg_right hle_n hlog_pos.le
    calc ((1 - η) / (1 + η)) * (𝒜        (𝒜        ((n : ℝ) + 1)) - 𝒜        (𝒜        (n : ℝ)))
        ≤ ((1 - η) / (1 + η)) * (1 / ((n : ℝ) * 𝒜        (n : ℝ))) :=
          mul_le_mul_of_nonneg_left hstep_u (div_nonneg h1mη_nn h1η_pos.le)
      _ = (1 - η) * (1 / ((1 + η) * (n : ℝ) * 𝒜        (n : ℝ))) := by field_simp
      _ ≤ (1 - η) * (((n : ℝ) / 𝒜        (n : ℝ)) * (1 / ((n : ℝ) * ((n : ℝ) + 1)))) :=
          mul_le_mul_of_nonneg_left hinv_le h1mη_nn
      _ = ((1 - η) * ((n : ℝ) / 𝒜        (n : ℝ))) * (1 / ((n : ℝ) * ((n : ℝ) + 1))) := by ring
      _ ≤ (piNat n : ℝ) * (1 / ((n : ℝ) * ((n : ℝ) + 1))) :=
          mul_le_mul_of_nonneg_right hpnt_l (by positivity)
  have hT_lt1 : |T - 𝒜        (u / ℓ)| < 1 := lt_of_lt_of_le htel_close (min_le_left _ _)
  have hT_lt_eps : |T - 𝒜        (u / ℓ)| < ε / 4 := lt_of_lt_of_le htel_close (min_le_right _ _)
  have hT_bound : T ≤ 𝒜        (u / ℓ) + 1 := by linarith [(abs_lt.mp hT_lt1).2]
  have h_up_diff : (1 + η) ^ 2 * T - T ≤ 3 * η * (𝒜        (u / ℓ) + 1) := by
    have hsq : η ^ 2 ≤ η := by nlinarith
    calc (1 + η) ^ 2 * T - T = (2 * η + η ^ 2) * T := by ring
      _ ≤ (3 * η) * T := mul_le_mul_of_nonneg_right (by linarith) hT_nonneg
      _ ≤ 3 * η * (𝒜        (u / ℓ) + 1) := by nlinarith
  have h_lo_diff : T - ((1 - η) / (1 + η)) * T ≤ 2 * η * (𝒜        (u / ℓ) + 1) := by
    have h1η_pos : 0 < 1 + η := by linarith
    have hfrac : 1 - (1 - η) / (1 + η) ≤ 2 * η := by
      have heq : 1 - (1 - η) / (1 + η) = (2 * η) / (1 + η) := by field_simp; ring
      rw [heq, div_le_iff₀ h1η_pos]
      nlinarith
    calc T - ((1 - η) / (1 + η)) * T = (1 - (1 - η) / (1 + η)) * T := by ring
      _ ≤ (2 * η) * T := mul_le_mul_of_nonneg_right hfrac hT_nonneg
      _ ≤ 2 * η * (𝒜        (u / ℓ) + 1) := by nlinarith
  rw [abs_lt] at hT_lt_eps hbnd_close ⊢
  constructor <;> linarith

/-- Variant of `tendsto_prime_harmonic_Ioc` with strict upper inequality `(p : ℝ) < (x : ℝ) ^ u`. -/
lemma tendsto_prime_harmonic_strict_upper (hPNT : PNT_Hyp) {ℓ u : ℝ} (hℓ : 0 < ℓ) (hℓu : ℓ < u) :
    Tendsto (fun x : ℕ =>
      ∑ p ∈ (𝒰          (1 : ℕ) ⌊(x : ℝ) ^ u⌋₊).filter
        (fun p : ℕ => p.Prime ∧ (x : ℝ) ^ ℓ < (p : ℝ) ∧ (p : ℝ) < (x : ℝ) ^ u), (1 : ℝ) / (p : ℝ))
      atTop (𝓝 (𝒜        (u / ℓ))) := by
  have hIoc := tendsto_prime_harmonic_Ioc hPNT hℓ hℓu
  have hdiff_zero : Tendsto (fun x : ℕ =>
      (∑ p ∈ (𝒶          ⌊(x : ℝ) ^ ℓ⌋₊ ⌊(x : ℝ) ^ u⌋₊).filter 𝒵        , (1 : ℝ) / (p : ℝ)) -
      (∑ p ∈ (𝒰          (1 : ℕ) ⌊(x : ℝ) ^ u⌋₊).filter
        (fun p : ℕ => p.Prime ∧ (x : ℝ) ^ ℓ < (p : ℝ) ∧ (p : ℝ) < (x : ℝ) ^ u), (1 : ℝ) / (p : ℝ)))
      atTop (𝓝 0) := by
    have h_lo : (fun _ : ℕ => (0 : ℝ)) ≤ᶠ[atTop] fun x : ℕ =>
        (∑ p ∈ (𝒶          ⌊(x : ℝ) ^ ℓ⌋₊ ⌊(x : ℝ) ^ u⌋₊).filter 𝒵        , (1 : ℝ) / (p : ℝ)) -
        (∑ p ∈ (𝒰          (1 : ℕ) ⌊(x : ℝ) ^ u⌋₊).filter
          (fun p : ℕ => p.Prime ∧ (x : ℝ) ^ ℓ < (p : ℝ) ∧ (p : ℝ) < (x : ℝ) ^ u), (1 : ℝ) / (p : ℝ)) := by
      filter_upwards [eventually_ge_atTop 2] with x hx
      have hsub : (𝒰          (1 : ℕ) ⌊(x : ℝ) ^ u⌋₊).filter
            (fun p : ℕ => p.Prime ∧ (x : ℝ) ^ ℓ < (p : ℝ) ∧ (p : ℝ) < (x : ℝ) ^ u) ⊆
          (𝒶          ⌊(x : ℝ) ^ ℓ⌋₊ ⌊(x : ℝ) ^ u⌋₊).filter 𝒵         := by
        intro p hp
        rw [𝒞                , 𝒦             ] at hp
        rw [𝒞                , 𝓀             ]
        exact ⟨⟨(𝓜            (by positivity)).mpr hp.2.2.1, hp.1.2⟩, hp.2.1⟩
      exact sub_nonneg.mpr (ć                                     hsub fun _ _ _ => by positivity)
    have h_hi : (fun x : ℕ =>
        (∑ p ∈ (𝒶          ⌊(x : ℝ) ^ ℓ⌋₊ ⌊(x : ℝ) ^ u⌋₊).filter 𝒵        , (1 : ℝ) / (p : ℝ)) -
        (∑ p ∈ (𝒰          (1 : ℕ) ⌊(x : ℝ) ^ u⌋₊).filter
          (fun p : ℕ => p.Prime ∧ (x : ℝ) ^ ℓ < (p : ℝ) ∧ (p : ℝ) < (x : ℝ) ^ u), (1 : ℝ) / (p : ℝ))) ≤ᶠ[atTop]
        (fun x : ℕ => 1 / (x : ℝ) ^ ℓ) := by
      have h_rpow : Tendsto (fun x : ℕ => (x : ℝ) ^ ℓ) atTop atTop :=
        (tendsto_rpow_atTop hℓ).comp tendsto_natCast_atTop_atTop
      filter_upwards [eventually_ge_atTop 2, h_rpow.eventually (eventually_gt_atTop 2)] with x hx hxr
      let S₁ := (𝒰          (1 : ℕ) ⌊(x : ℝ) ^ u⌋₊).filter
        (fun p : ℕ => p.Prime ∧ (x : ℝ) ^ ℓ < (p : ℝ) ∧ (p : ℝ) < (x : ℝ) ^ u)
      let S₂ := (𝒶          ⌊(x : ℝ) ^ ℓ⌋₊ ⌊(x : ℝ) ^ u⌋₊).filter 𝒵        
      have hsub : S₁ ⊆ S₂ := by
        intro p hp
        dsimp only [S₁, S₂] at hp ⊢
        rw [𝒞                , 𝒦             ] at hp
        rw [𝒞                , 𝓀             ]
        exact ⟨⟨(𝓜            (by positivity)).mpr hp.2.2.1, hp.1.2⟩, hp.2.1⟩
      rw [← Ā                hsub]
      have hsdiff_sub : S₂ \ S₁ ⊆ {⌊(x : ℝ) ^ u⌋₊} := by
        intro p hp
        dsimp only [S₁, S₂] at hp
        rw [𝔊               , 𝒞                , 𝓀             , 𝒞                ,
          𝒦             ] at hp
        rw [𝓼                   ]
        rcases hp with ⟨⟨⟨hpA, hpB⟩, hpr⟩, hnot⟩
        have hgt : (x : ℝ) ^ ℓ < (p : ℝ) := (𝓜            (by positivity)).mp hpA
        have hle : (p : ℝ) ≤ (x : ℝ) ^ u := (𝔔                (by positivity)).mp hpB
        rcases lt_or_eq_of_le hle with hlt | heq
        · exfalso; exact hnot ⟨⟨hpr.pos, hpB⟩, hpr, hgt, hlt⟩
        · rw [← heq, 𝔪                ]
      have hle1 : ∑ p ∈ S₂ \ S₁, (1 : ℝ) / (p : ℝ) ≤
          ∑ p ∈ S₂ \ S₁, 1 / (x : ℝ) ^ ℓ := by
        refine 𝒲                 fun p hp => ?_
        have hp2 : p ∈ S₂ := (𝔊.mp                hp).1
        rw [𝒞                , 𝓀             ] at hp2
        have hgt : (x : ℝ) ^ ℓ < (p : ℝ) := (𝓜            (by positivity)).mp hp2.1.1
        exact one_div_le_one_div_of_le (by positivity) hgt.le
      calc (∑ p ∈ S₂ \ S₁, (1 : ℝ) / (p : ℝ)) + ∑ p ∈ S₁, (1 : ℝ) / (p : ℝ) -
              ∑ p ∈ S₁, (1 : ℝ) / (p : ℝ)
          = ∑ p ∈ S₂ \ S₁, (1 : ℝ) / (p : ℝ) := by ring
        _ ≤ ∑ p ∈ S₂ \ S₁, 1 / (x : ℝ) ^ ℓ := hle1
        _ = ((S₂ \ S₁).card : ℝ) * (1 / (x : ℝ) ^ ℓ) := by simp
        _ ≤ 1 * (1 / (x : ℝ) ^ ℓ) := by
            refine mul_le_mul_of_nonneg_right ?_ (by positivity)
            exact_mod_cast (𝒯                   hsdiff_sub).trans (by simp)
        _ = 1 / (x : ℝ) ^ ℓ := one_mul _
    have h_inv_zero : Tendsto (fun x : ℕ => 1 / (x : ℝ) ^ ℓ) atTop (𝓝 0) :=
      (tendsto_inv_atTop_zero.comp
        ((tendsto_rpow_atTop hℓ).comp tendsto_natCast_atTop_atTop)).congr
        (fun _ => by simp [one_div])
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h_inv_zero h_lo h_hi
  simpa using hIoc.sub hdiff_zero

end Gem2Mo351757Core

namespace Gem2Mo351757Part2

open Filter Topology Finset BigOperators MeasureTheory OMA.S_mo_351757
open scoped Classical

noncomputable def primeBand (a b : ℝ) (x : ℕ) : Finset ℕ :=
  (𝒰          1 x).filter fun p : ℕ => p.Prime ∧ (x : ℝ) ^ a < (p : ℝ) ∧ (p : ℝ) < (x : ℝ) ^ b

noncomputable def tupleSet (a b : ℝ) (r x : ℕ) : Finset (Fin (r + 1) → ℕ) :=
  (𝓧                fun _ : Fin (r + 1) => primeBand a b x).filter fun q => (∏ j, q j) ≤ x

noncomputable def sqTailSet (a : ℝ) (x : ℕ) : Finset ℕ :=
  (𝒰          1 x).filter fun n : ℕ =>
    ¬ Squarefree n ∧ ∀ p ∈ n.primeFactors, (x : ℝ) ^ a < (p : ℝ)

noncomputable def sqfreeBand (a b : ℝ) (r x : ℕ) : Finset ℕ :=
  (𝒰          2 x).filter fun n : ℕ =>
    Squarefree n ∧
      (∀ p ∈ n.primeFactors, (x : ℝ) ^ a < (p : ℝ) ∧ (p : ℝ) < (x : ℝ) ^ b) ∧
      n.primeFactors.card = r + 1

/-! ### 1. Squarefree Tail Estimate `O(x^{1 - a})` -/

lemma card_divisible_sq_le (x q : ℕ) (hq : 1 ≤ q) :
    ((𝒰          1 x).filter (fun n : ℕ => q * q ∣ n)).card ≤ x / (q * q) := by
  have hqq_pos : 0 < q * q := mul_pos hq hq
  have hsub : ((𝒰          1 x).filter (fun n : ℕ => q * q ∣ n)).image (fun n => n / (q * q)) ⊆
      𝒰          1 (x / (q * q)) := by
    intro m hm
    rw [𝓩               ] at hm
    rcases hm with ⟨n, hn, rfl⟩
    rw [𝒞                , 𝒦             ] at hn
    rw [𝒦             ]
    refine ⟨?_, 𝕘                    hn.1.2⟩
    rcases hn.2 with ⟨k, rfl⟩
    have hk_pos : 1 ≤ k := by
      by_contra hk0
      have hk_zero : k = 0 := by omega
      subst hk_zero
      omega
    simpa [Nat.mul_div_cancel_left k hqq_pos] using hk_pos
  have hinj : 𝔭         (fun n : ℕ => n / (q * q))
      ((𝒰          1 x).filter (fun n : ℕ => q * q ∣ n)) := by
    intro n₁ hn₁ n₂ hn₂ heq
    dsimp only at heq
    rw [ě             , 𝒞                ] at hn₁ hn₂
    calc n₁ = q * q * (n₁ / (q * q)) := (𝕞                   hn₁.2).symm
      _ = q * q * (n₂ / (q * q)) := by rw [heq]
      _ = n₂ := 𝕞                   hn₂.2
  calc ((𝒰          1 x).filter (fun n : ℕ => q * q ∣ n)).card
      = (((𝒰          1 x).filter (fun n : ℕ => q * q ∣ n)).image (fun n => n / (q * q))).card :=
        (𝔃                          hinj).symm
    _ ≤ (𝒰          1 (x / (q * q))).card := 𝒯                   hsub
    _ = x / (q * q) := by simp

lemma sum_Ioc_inv_sq_le {A B : ℕ} (hA : 1 ≤ A) (hAB : A ≤ B) :
    (∑ q ∈ 𝒶          A B, (1 : ℝ) / ((q : ℝ) * (q : ℝ))) ≤ 1 / (A : ℝ) := by
  have hle : ∑ q ∈ 𝒶          A B, (1 : ℝ) / ((q : ℝ) * (q : ℝ)) ≤
      ∑ q ∈ 𝒶          A B, (1 / ((q - 1 : ℕ) : ℝ) - 1 / (q : ℝ)) := by
    refine 𝒲                 fun q hq => ?_
    rw [𝓀             ] at hq
    obtain ⟨m, rfl⟩ : ∃ m, q = m + 1 := ⟨q - 1, by omega⟩
    have hm_pos : (0 : ℝ) < m := by exact_mod_cast (show 0 < m by omega)
    have hm1_pos : (0 : ℝ) < (m : ℝ) + 1 := by positivity
    simp only [𝔦                 , 𝓯           , 𝓎           ]
    have hdiff : 1 / (m : ℝ) - 1 / ((m : ℝ) + 1) = 1 / ((m : ℝ) * ((m : ℝ) + 1)) := by
      field_simp; ring
    rw [hdiff]
    exact one_div_le_one_div_of_le (by positivity) (by nlinarith)
  have htel : ∑ q ∈ 𝒶          A B, (1 / ((q - 1 : ℕ) : ℝ) - 1 / (q : ℝ)) =
      1 / (A : ℝ) - 1 / (B : ℝ) := by
    clear hle
    induction B with
    | zero => omega
    | succ B ih =>
      rcases eq_or_lt_of_le hAB with rfl | hlt
      · simp
      · have hIoc : 𝒶          A (B + 1) = insert (B + 1) (𝒶          A B) := by
          ext k; simp only [𝓀             , 𝓳                ]; omega
        rw [hIoc, 𝓲                 (by simp), ih (by omega)]
        simp only [𝔦                 , 𝓯           , 𝓎           ]
        ring
  calc (∑ q ∈ 𝒶          A B, (1 : ℝ) / ((q : ℝ) * (q : ℝ)))
      ≤ 1 / (A : ℝ) - 1 / (B : ℝ) := hle.trans (le_of_eq htel)
    _ ≤ 1 / (A : ℝ) := sub_le_self _ (by positivity)

lemma card_sqTailSet_le {a : ℝ} {x : ℕ} (hx : 1 ≤ x)
    (hA : 1 ≤ ⌊(x : ℝ) ^ a⌋₊) (hAx : ⌊(x : ℝ) ^ a⌋₊ ≤ x) :
    ((sqTailSet a x).card : ℝ) ≤ (x : ℝ) / (⌊(x : ℝ) ^ a⌋₊ : ℝ) := by
  set A := ⌊(x : ℝ) ^ a⌋₊
  have hsub : sqTailSet a x ⊆
      (𝒶          A x).biUnion (fun q => (𝒰          1 x).filter (fun n : ℕ => q * q ∣ n)) := by
    intro n hn
    simp only [sqTailSet, 𝒞                , 𝒦             ] at hn
    rcases hn with ⟨⟨hn1, hnx⟩, hnsf, hband⟩
    rw [Squarefree] at hnsf
    push Not at hnsf
    rcases hnsf with ⟨d, hdd, hnu⟩
    have hd_ne1 : d ≠ 1 := fun h1 => hnu (h1 ▸ isUnit_one)
    let q := d.minFac
    have hq_pr : q.Prime := 𝔓                hd_ne1
    have hqd : q ∣ d := 𝔜              d
    have hqq_n : q * q ∣ n := (mul_dvd_mul hqd hqd).trans hdd
    have hq_pf : q ∈ n.primeFactors :=
      𝒿.mpr                    ⟨hq_pr, dvd_mul_left q q |>.trans hqq_n, by omega⟩
    have hq_gt : (x : ℝ) ^ a < (q : ℝ) := hband q hq_pf
    have hq_A : A < q := (𝓜            (by positivity)).mpr hq_gt
    have hq_le_x : q ≤ x := (𝕁             (by omega) (dvd_mul_left q q |>.trans hqq_n)).trans hnx
    rw [𝓂                 ]
    exact ⟨q, 𝓀.mpr              ⟨hq_A, hq_le_x⟩,
      𝒞.mpr                 ⟨𝒦.mpr              ⟨hn1, hnx⟩, hqq_n⟩⟩
  have hcard_nat : (sqTailSet a x).card ≤ ∑ q ∈ 𝒶          A x, (x / (q * q)) := by
    calc (sqTailSet a x).card
        ≤ ((𝒶          A x).biUnion
            (fun q => (𝒰          1 x).filter (fun n : ℕ => q * q ∣ n))).card :=
          𝒯                   hsub
      _ ≤ ∑ q ∈ 𝒶          A x, ((𝒰          1 x).filter (fun n : ℕ => q * q ∣ n)).card :=
          𝔑                     
      _ ≤ ∑ q ∈ 𝒶          A x, (x / (q * q)) :=
          𝒲                 fun q hq => card_divisible_sq_le x q (by rw [𝓀             ] at hq; omega)
  calc ((sqTailSet a x).card : ℝ)
      ≤ ∑ q ∈ 𝒶          A x, ((x / (q * q) : ℕ) : ℝ) := by exact_mod_cast hcard_nat
    _ ≤ ∑ q ∈ 𝒶          A x, (x : ℝ) * (1 / ((q : ℝ) * (q : ℝ))) := by
        refine 𝒲                 fun q hq => ?_
        rw [𝓀             ] at hq
        have hq_pos : (0 : ℝ) < q := by exact_mod_cast (show 0 < q by omega)
        have hqq_pos : (0 : ℝ) < (q : ℝ) * (q : ℝ) := mul_pos hq_pos hq_pos
        have hdiv : ((x / (q * q) : ℕ) : ℝ) ≤ (x : ℝ) / ((q : ℝ) * (q : ℝ)) := by
          rw [le_div_iff₀ hqq_pos]
          exact_mod_cast Nat.div_mul_le_self x (q * q)
        calc ((x / (q * q) : ℕ) : ℝ)
            ≤ (x : ℝ) / ((q : ℝ) * (q : ℝ)) := hdiv
          _ = (x : ℝ) * (1 / ((q : ℝ) * (q : ℝ))) := by ring
    _ = (x : ℝ) * ∑ q ∈ 𝒶          A x, (1 : ℝ) / ((q : ℝ) * (q : ℝ)) := by
        rw [𝓦             ]
    _ ≤ (x : ℝ) * (1 / (A : ℝ)) :=
        mul_le_mul_of_nonneg_left (sum_Ioc_inv_sq_le hA hAx) (by positivity)
    _ = (x : ℝ) / (A : ℝ) := by ring

lemma tendsto_log_div_rpow_zero {a : ℝ} (ha : 0 < a) :
    Tendsto (fun x : ℕ => 𝒜        (x : ℝ) / (x : ℝ) ^ a) atTop (𝓝 0) := by
  have h_lo : (fun _ : ℕ => (0 : ℝ)) ≤ᶠ[atTop] (fun x : ℕ => 𝒜        (x : ℝ) / (x : ℝ) ^ a) := by
    filter_upwards [eventually_ge_atTop 2] with x hx
    exact div_nonneg (𝒹               (by exact_mod_cast (show 1 ≤ x by omega))) (by positivity)
  have h_hi : (fun x : ℕ => 𝒜        (x : ℝ) / (x : ℝ) ^ a) ≤ᶠ[atTop]
      (fun x : ℕ => (2 / a) * (1 / (x : ℝ) ^ (a / 2))) := by
    filter_upwards [eventually_ge_atTop 2] with x hx
    have hx_pos : (0 : ℝ) < x := by positivity
    have hy_pos : 0 < (x : ℝ) ^ (a / 2) := by positivity
    have hlog_le : (a / 2) * 𝒜        (x : ℝ) ≤ (x : ℝ) ^ (a / 2) := by
      have h1 := 𝔄                          hy_pos
      rw [𝓣             hx_pos] at h1
      linarith
    have hlog_le2 : 𝒜        (x : ℝ) ≤ (2 / a) * (x : ℝ) ^ (a / 2) := by
      have ha2 : 0 < a / 2 := by positivity
      calc 𝒜        (x : ℝ) = (2 / a) * ((a / 2) * 𝒜        (x : ℝ)) := by field_simp
        _ ≤ (2 / a) * (x : ℝ) ^ (a / 2) := mul_le_mul_of_nonneg_left hlog_le (by positivity)
    have hpow_split : (x : ℝ) ^ a = (x : ℝ) ^ (a / 2) * (x : ℝ) ^ (a / 2) := by
      rw [← 𝔉             hx_pos]; ring_nf
    calc 𝒜        (x : ℝ) / (x : ℝ) ^ a
        ≤ ((2 / a) * (x : ℝ) ^ (a / 2)) / ((x : ℝ) ^ (a / 2) * (x : ℝ) ^ (a / 2)) := by
          rw [← hpow_split]
          exact div_le_div_of_nonneg_right hlog_le2 (by positivity)
      _ = (2 / a) * (1 / (x : ℝ) ^ (a / 2)) := by field_simp
  have h_lim : Tendsto (fun x : ℕ => (2 / a) * (1 / (x : ℝ) ^ (a / 2))) atTop (𝓝 0) := by
    have h0 : Tendsto (fun x : ℕ => 1 / (x : ℝ) ^ (a / 2)) atTop (𝓝 0) :=
      (tendsto_inv_atTop_zero.comp
        ((tendsto_rpow_atTop (by positivity : 0 < a / 2)).comp tendsto_natCast_atTop_atTop)).congr
        (fun _ => by simp [one_div])
    simpa using h0.const_mul (2 / a)
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h_lim h_lo h_hi

lemma tendsto_sqTailSet_zero {a : ℝ} (ha : 0 < a) (ha1 : a < 1) :
    Tendsto (fun x : ℕ => ((sqTailSet a x).card : ℝ) * 𝒜        (x : ℝ) / (x : ℝ)) atTop (𝓝 0) := by
  have h_rpow : Tendsto (fun x : ℕ => (x : ℝ) ^ a) atTop atTop :=
    (tendsto_rpow_atTop ha).comp tendsto_natCast_atTop_atTop
  have h_lo : (fun _ : ℕ => (0 : ℝ)) ≤ᶠ[atTop]
      (fun x : ℕ => ((sqTailSet a x).card : ℝ) * 𝒜        (x : ℝ) / (x : ℝ)) := by
    filter_upwards [eventually_ge_atTop 2] with x hx
    have hlog_nn : 0 ≤ 𝒜        (x : ℝ) := 𝒹               (by exact_mod_cast (show 1 ≤ x by omega))
    positivity
  have h_hi : (fun x : ℕ => ((sqTailSet a x).card : ℝ) * 𝒜        (x : ℝ) / (x : ℝ)) ≤ᶠ[atTop]
      (fun x : ℕ => 2 * (𝒜        (x : ℝ) / (x : ℝ) ^ a)) := by
    filter_upwards [eventually_ge_atTop 2, h_rpow.eventually (eventually_gt_atTop 2)] with x hx hxr
    have hA1 : 1 ≤ ⌊(x : ℝ) ^ a⌋₊ := 𝓍            (by norm_num; linarith : ((1 : ℕ) : ℝ) ≤ (x : ℝ) ^ a)
    have hAx : ⌊(x : ℝ) ^ a⌋₊ ≤ x := by
      have hle : (x : ℝ) ^ a ≤ (x : ℝ) ^ (1 : ℝ) :=
        𝒳                                (by exact_mod_cast (show 1 ≤ x by omega)) ha1.le
      rw [𝓊            ] at hle
      exact (𝔞              hle).trans (by simp)
    have hcard := card_sqTailSet_le (by omega) hA1 hAx
    have hfl_half : (x : ℝ) ^ a / 2 ≤ (⌊(x : ℝ) ^ a⌋₊ : ℝ) := by
      have := 𝓇                    ((x : ℝ) ^ a)
      linarith
    have hx_pos : (0 : ℝ) < x := by positivity
    have hlog_nn : 0 ≤ 𝒜        (x : ℝ) := 𝒹               (by exact_mod_cast (show 1 ≤ x by omega))
    calc ((sqTailSet a x).card : ℝ) * 𝒜        (x : ℝ) / (x : ℝ)
        ≤ ((x : ℝ) / (⌊(x : ℝ) ^ a⌋₊ : ℝ)) * 𝒜        (x : ℝ) / (x : ℝ) := by
          exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hcard hlog_nn) hx_pos.le
      _ = 𝒜        (x : ℝ) / (⌊(x : ℝ) ^ a⌋₊ : ℝ) := by field_simp
      _ ≤ 𝒜        (x : ℝ) / ((x : ℝ) ^ a / 2) :=
          div_le_div_of_nonneg_left hlog_nn (by positivity) hfl_half
      _ = 2 * (𝒜        (x : ℝ) / (x : ℝ) ^ a) := by ring
  have h_lim : Tendsto (fun x : ℕ => 2 * (𝒜        (x : ℝ) / (x : ℝ) ^ a)) atTop (𝓝 0) := by
    simpa using (tendsto_log_div_rpow_zero ha).const_mul 2
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h_lim h_lo h_hi

/-! ### 2. Relating Squarefree Band Integers to Prime Tuples -/

lemma prod_primeFactors_eq_image {ι : Type*} (s : Finset ι) (q : ι → ℕ)
    (hpr : ∀ j ∈ s, (q j).Prime) :
    (∏ j ∈ s, q j).primeFactors = s.image q := by
  induction s using 𝕏                   with
  | empty => simp
  | @insert j s hj ih =>
    have hqj : (q j).Prime := hpr j (𝔐                      j s)
    have hs_pr : ∀ k ∈ s, (q k).Prime := fun k hk => hpr k (𝔇                        hk)
    have hprod_ne : (∏ k ∈ s, q k) ≠ 0 :=
      𝔍.mpr                       fun k hk => (hs_pr k hk).ne_zero
    rw [𝕔                  hj, 𝔟                    hqj.ne_zero hprod_ne,
      hqj.primeFactors, ih hs_pr, Ğ                  , 𝓚                     ]

lemma prod_squarefree_of_inj {ι : Type*} (s : Finset ι) (q : ι → ℕ)
    (hpr : ∀ j ∈ s, (q j).Prime) (hinj : 𝔭         q s) :
    Squarefree (∏ j ∈ s, q j) := by
  induction s using 𝕏                   with
  | empty => simp
  | @insert j s hj ih =>
    have hqj : (q j).Prime := hpr j (𝔐                      j s)
    have hs_pr : ∀ k ∈ s, (q k).Prime := fun k hk => hpr k (𝔇                        hk)
    have hs_inj : 𝔭         q s := hinj.mono (Č                    j s)
    rw [𝕔                  hj, Nat.squarefree_mul_iff]
    refine ⟨?_, hqj.squarefree, ih hs_pr hs_inj⟩
    rw [hqj.coprime_iff_not_dvd]
    intro hdvd
    have hprod_ne : (∏ k ∈ s, q k) ≠ 0 :=
      𝔍.mpr                       fun k hk => (hs_pr k hk).ne_zero
    have hmem : q j ∈ (∏ k ∈ s, q k).primeFactors :=
      𝒿.mpr                    ⟨hqj, hdvd, hprod_ne⟩
    rw [prod_primeFactors_eq_image s q hs_pr, 𝓩               ] at hmem
    rcases hmem with ⟨k, hk, hqk⟩
    have hjk : j = k := hinj (𝔐                      j s) (𝔇                        hk) hqk.symm
    exact hj (hjk ▸ hk)

lemma card_inj_tupleSet (a b : ℝ) (r x : ℕ) :
    ((tupleSet a b r x).filter 𝒬                 ).card =
      (r + 1).factorial * (sqfreeBand a b r x).card := by
  let InjT := (tupleSet a b r x).filter 𝒬                 
  have hpart : InjT = (sqfreeBand a b r x).biUnion
      (fun n => InjT.filter (fun q => (∏ j, q j) = n)) := by
    ext q
    simp only [𝓂                 , 𝒞                ]
    constructor
    · intro hq
      have hq_tup : q ∈ tupleSet a b r x := (𝒞.mp                 hq).1
      have hq_inj : 𝒬                  q := (𝒞.mp                 hq).2
      rw [tupleSet, 𝒞                , 𝒱                   ] at hq_tup
      rcases hq_tup with ⟨hq_mem, hprod_le⟩
      have hpr : ∀ j : Fin (r + 1), (q j).Prime := fun j =>
        (𝒞.mp                 (hq_mem j)).2.1
      let n := ∏ j, q j
      have hn_sf : Squarefree n :=
        prod_squarefree_of_inj 𝒩           q (fun j _ => hpr j) (hq_inj.injOn)
      have hn_pf : n.primeFactors = 𝒩.image           q :=
        prod_primeFactors_eq_image 𝒩           q (fun j _ => hpr j)
      have hn_ge2 : 2 ≤ n := by
        have hq0 : 2 ≤ q 0 := (hpr 0).two_le
        have hdvd : q 0 ∣ n := 𝕀                      q (𝒻               0)
        have hn_pos : 0 < n := 𝓛               fun j _ => (hpr j).pos
        exact hq0.trans (𝕁             hn_pos hdvd)
      refine ⟨n, ?_, hq, rfl⟩
      simp only [sqfreeBand, 𝒞                , 𝒦             ]
      refine ⟨⟨hn_ge2, hprod_le⟩, hn_sf, ?_, ?_⟩
      · intro p hp
        rw [hn_pf, 𝓩               ] at hp
        rcases hp with ⟨j, _, rfl⟩
        exact (𝒞.mp                 (hq_mem j)).2.2
      · rw [hn_pf, Ĥ                              _ hq_inj, 𝓪               , 𝓨               ]
    · rintro ⟨_, _, hq, _⟩
      exact hq
  have hdisj : (↑(sqfreeBand a b r x) : Set ℕ).PairwiseDisjoint
      (fun n => InjT.filter (fun q => (∏ j, q j) = n)) := by
    intro n₁ _ n₂ _ hne
    dsimp [𝓥             ]
    rw [𝓅                   ]
    intro q hq1 hq2
    rw [𝒞                ] at hq1 hq2
    exact hne (hq1.2.symm.trans hq2.2)
  change InjT.card = (r + 1).factorial * (sqfreeBand a b r x).card
  rw [hpart, 𝓭                   hdisj]
  have hfib : ∀ n ∈ sqfreeBand a b r x,
      (InjT.filter (fun q => (∏ j, q j) = n)).card = (r + 1).factorial := by
    intro n hn
    simp only [sqfreeBand, 𝒞                , 𝒦             ] at hn
    rcases hn with ⟨⟨hn2, hnx⟩, hn_sf, hn_band, hn_card⟩
    have hcard_eq : 𝕬            (Fin (r + 1)) = 𝕬            ↥n.primeFactors := by
      simp [hn_card]
    let e : Fin (r + 1) ≃ ↥n.primeFactors := 𝖉                     hcard_eq
    have hcard_perm : (𝒩           : Finset (Equiv.Perm (Fin (r + 1)))).card = (r + 1).factorial := by
      rw [𝓪               , 𝖊                , 𝓨               ]
    rw [← hcard_perm]
    symm
    refine 𝔫               (fun (σ : Equiv.Perm (Fin (r + 1))) _ => fun j => (e (σ j)).val) ?_ ?_ ?_
    · intro σ _
      have hq_inj : 𝒬                  (fun j => (e (σ j)).val) :=
        Subtype.val_injective.comp (e.injective.comp σ.injective)
      have hprod_eq : (∏ j : Fin (r + 1), (e (σ j)).val) = n := by
        calc (∏ j : Fin (r + 1), (e (σ j)).val)
            = ∏ j : Fin (r + 1), (e j).val := Equiv.prod_comp σ (fun j => (e j).val)
          _ = ∏ p : ↥n.primeFactors, p.val := Equiv.prod_comp e Subtype.val
          _ = ∏ p ∈ n.primeFactors, p := Ė                    n.primeFactors id
          _ = n := 𝔥                                   hn_sf
      simp only [InjT, tupleSet, 𝒞                , 𝒱                   ]
      refine ⟨⟨⟨fun j => ?_, hprod_eq.le.trans hnx⟩, hq_inj⟩, hprod_eq⟩
      have hp_mem : (e (σ j)).val ∈ n.primeFactors := (e (σ j)).property
      have hp_pr : (e (σ j)).val.Prime := 𝔱                             hp_mem
      have hp_le : (e (σ j)).val ≤ x := (𝔶                          hp_mem).trans hnx
      exact 𝒞.mpr                 ⟨𝒦.mpr              ⟨hp_pr.pos, hp_le⟩, hp_pr, hn_band _ hp_mem⟩
    · intro σ₁ _ σ₂ _ heq
      ext1 j
      have hj := congr_fun heq j
      exact e.injective (Subtype.ext hj)
    · intro q hq
      simp only [InjT, tupleSet, 𝒞                , 𝒱                   ] at hq
      rcases hq with ⟨⟨⟨hq_mem, _⟩, hq_inj⟩, hprod_eq⟩
      have hpr : ∀ j, (q j).Prime := fun j => (𝒞.mp                 (hq_mem j)).2.1
      have hpf_q : n.primeFactors = 𝒩.image           q := by
        rw [← hprod_eq]
        exact prod_primeFactors_eq_image 𝒩           q (fun j _ => hpr j)
      let qSub : Fin (r + 1) → ↥n.primeFactors := fun j =>
        ⟨q j, by rw [hpf_q]; exact Ě                       q (𝒻               j)⟩
      have hqSub_inj : 𝒬                  (e.symm ∘ qSub) :=
        e.symm.injective.comp fun i j hij => hq_inj (congr_arg Subtype.val hij)
      have hbij : 𝖈                  (e.symm ∘ qSub) :=
        Finite.injective_iff_bijective.mp hqSub_inj
      let σ : Equiv.Perm (Fin (r + 1)) := Equiv.ofBijective (e.symm ∘ qSub) hbij
      refine ⟨σ, 𝒻               σ, ?_⟩
      ext j
      have happ : e (σ j) = qSub j := by
        change e (e.symm (qSub j)) = qSub j
        exact e.apply_symm_apply (qSub j)
      exact congr_arg Subtype.val happ
  rw [𝒾                rfl hfib, 𝓺               , smul_eq_mul, mul_comm]

lemma card_noninj_tupleSet_le (a b : ℝ) (r x : ℕ) :
    ((tupleSet a b r x).filter (fun q => ¬ 𝒬                  q)).card ≤
      (sqTailSet a x).card * (r + 1) ^ (r + 1) := by
  let NonInj := (tupleSet a b r x).filter (fun q => ¬ 𝒬                  q)
  have hsub : NonInj ⊆ (sqTailSet a x).biUnion
      (fun n => NonInj.filter (fun q => (∏ j, q j) = n)) := by
    intro q hq
    simp only [NonInj, tupleSet, 𝒞                , 𝒱                   ] at hq
    rcases hq with ⟨⟨hq_mem, hprod_le⟩, hnot_inj⟩
    have hpr : ∀ j, (q j).Prime := fun j => (𝒞.mp                 (hq_mem j)).2.1
    let n := ∏ j, q j
    have hn_pos : 0 < n := 𝓛               fun j _ => (hpr j).pos
    rw [𝒬                 ] at hnot_inj
    push Not at hnot_inj
    rcases hnot_inj with ⟨i, j, hqij, hij⟩
    have hpair_dvd : q i * q j ∣ n := by
      have hsub2 : ({i, j} : Finset (Fin (r + 1))) ⊆ 𝒩           := ċ                  _
      have hdvd := ĕ                              ({i, j} : Finset (Fin (r + 1))) 𝒩           q hsub2
      rwa [đ                hij] at hdvd
    rw [← hqij] at hpair_dvd
    have hnsf : ¬ Squarefree n := by
      intro hsf
      exact (hpr i).ne_one (Nat.isUnit_iff.mp (hsf (q i) hpair_dvd))
    have hpf : n.primeFactors = 𝒩.image           q :=
      prod_primeFactors_eq_image 𝒩           q (fun k _ => hpr k)
    rw [𝓂                 ]
    refine ⟨n, ?_, ?_⟩
    · simp only [sqTailSet, 𝒞                , 𝒦             ]
      refine ⟨⟨hn_pos, hprod_le⟩, hnsf, fun p hp => ?_⟩
      rw [hpf, 𝓩               ] at hp
      rcases hp with ⟨k, _, rfl⟩
      exact (𝒞.mp                 (hq_mem k)).2.2.1
    · simp only [NonInj, tupleSet, 𝒞                , 𝒱                   ]
      refine ⟨⟨⟨hq_mem, hprod_le⟩, ?_⟩, rfl⟩
      intro hinj
      exact hij (hinj hqij)
  calc NonInj.card
      ≤ ((sqTailSet a x).biUnion (fun n => NonInj.filter (fun q => (∏ j, q j) = n))).card :=
        𝒯                   hsub
    _ ≤ ∑ n ∈ sqTailSet a x, (NonInj.filter (fun q => (∏ j, q j) = n)).card :=
        𝔑                     
    _ ≤ ∑ _n ∈ sqTailSet a x, (r + 1) ^ (r + 1) := by
        refine 𝒲                 fun n _ => ?_
        by_cases hemp : (NonInj.filter (fun q => (∏ j, q j) = n)).Nonempty
        · rcases hemp with ⟨q₀, hq₀⟩
          simp only [NonInj, tupleSet, 𝒞                , 𝒱                   ] at hq₀
          have hpr₀ : ∀ j, (q₀ j).Prime := fun j => (𝒞.mp                 (hq₀.1.1.1 j)).2.1
          have hpf₀ : n.primeFactors = 𝒩.image           q₀ := by
            rw [← hq₀.2]
            exact prod_primeFactors_eq_image 𝒩           q₀ (fun k _ => hpr₀ k)
          have hpf_card : n.primeFactors.card ≤ r + 1 := by
            rw [hpf₀]
            exact ĥ.trans                    (by simp)
          have hfib_sub : NonInj.filter (fun q => (∏ j, q j) = n) ⊆
              𝓧                (fun _ : Fin (r + 1) => n.primeFactors) := by
            intro q hq
            simp only [NonInj, tupleSet, 𝒞                , 𝒱                   ] at hq ⊢
            intro j
            have hpr_j : (q j).Prime := (𝒞.mp                 (hq.1.1.1 j)).2.1
            have hn_ne : n ≠ 0 := by
              rw [← hq.2]
              exact 𝔍.mpr                       fun k _ =>
                ((𝒞.mp                 (hq.1.1.1 k)).2.1).ne_zero
            have hdvd : q j ∣ n := by
              rw [← hq.2]
              exact 𝕀                      q (𝒻               j)
            exact 𝒿.mpr                    ⟨hpr_j, hdvd, hn_ne⟩
          calc (NonInj.filter (fun q => (∏ j, q j) = n)).card
              ≤ (𝓧                (fun _ : Fin (r + 1) => n.primeFactors)).card :=
                𝒯                   hfib_sub
            _ = n.primeFactors.card ^ (r + 1) := by simp
            _ ≤ (r + 1) ^ (r + 1) := Nat.pow_le_pow_left hpf_card (r + 1)
        · rw [𝓴.mp                                hemp, 𝔅                ]
          exact 𝕖           _
    _ = (sqTailSet a x).card * (r + 1) ^ (r + 1) := by simp

lemma sqfree_bandCount_decomp {a b : ℝ} (ha : 0 < a) {x d : ℕ} (hx : 2 ≤ x) :
    let B := (𝒰          1 x).filter fun n : ℕ =>
      (∀ p ∈ n.primeFactors, (x : ℝ) ^ a < (p : ℝ) ∧ (p : ℝ) < (x : ℝ) ^ b) ∧
        d ≤ n.primeFactors.card
    (B.filter Squarefree) \ {1} =
      (𝒥            ⌊1 / a⌋₊).biUnion
        (fun r => if d ≤ r + 1 then sqfreeBand a b r x else ∅) := by
  intro B
  ext n
  simp only [B, sqfreeBand, 𝔊               , 𝓼                   , 𝓂                 ,
    𝓁               , 𝒞                , 𝒦             ]
  constructor
  · rintro ⟨⟨⟨⟨hn1, hnx⟩, hband, hd⟩, hsf⟩, hne1⟩
    have hn2 : 2 ≤ n := by omega
    have hcard_pos : 1 ≤ n.primeFactors.card := by
      have hmin : n.minFac ∈ n.primeFactors :=
        𝒿.mpr                    ⟨𝔓                (by omega), 𝔜              n, by omega⟩
      exact 𝕤.mpr               ⟨n.minFac, hmin⟩
    obtain ⟨r, hr_eq⟩ : ∃ r, n.primeFactors.card = r + 1 := ⟨n.primeFactors.card - 1, by omega⟩
    have hr_lt : r < ⌊1 / a⌋₊ := by
      have hprod_eq : (∏ p ∈ n.primeFactors, (p : ℝ)) = (n : ℝ) := by
        rw [← Nat.cast_prod, 𝔥                                   hsf]
      have hpow_lt : ((x : ℝ) ^ a) ^ (r + 1) < ∏ p ∈ n.primeFactors, (p : ℝ) := by
        have hnonempty : n.primeFactors.Nonempty := 𝕤.mp               hcard_pos
        calc ((x : ℝ) ^ a) ^ (r + 1)
            = ∏ _p ∈ n.primeFactors, (x : ℝ) ^ a := by simp [hr_eq]
          _ < ∏ p ∈ n.primeFactors, (p : ℝ) := by
              refine 𝕎                   (fun _ _ => by positivity)
                (fun p hp => (hband p hp).1.le) ?_
              rcases hnonempty with ⟨p₀, hp₀⟩
              exact ⟨p₀, hp₀, (hband p₀ hp₀).1⟩
      have hrpow_mul : ((x : ℝ) ^ a) ^ (r + 1) = (x : ℝ) ^ (a * ((r + 1 : ℕ) : ℝ)) := by
        rw [← ĸ                 ((x : ℝ) ^ a) (r + 1), ← Ĺ             (by positivity)]
      have hx_gt1 : (1 : ℝ) < x := by exact_mod_cast (show 1 < x by omega)
      have hexp_lt : a * ((r + 1 : ℕ) : ℝ) < 1 := by
        have hlt_x : (x : ℝ) ^ (a * ((r + 1 : ℕ) : ℝ)) < (x : ℝ) ^ (1 : ℝ) := by
          rw [𝓊            , ← hrpow_mul]
          exact hpow_lt.trans_le (hprod_eq.le.trans (by exact_mod_cast hnx))
        by_contra hge
        have hge' : 1 ≤ a * ((r + 1 : ℕ) : ℝ) := le_of_not_gt hge
        exact not_lt_of_ge (𝒳                                hx_gt1.le hge') hlt_x
      have hr1_le : ((r + 1 : ℕ) : ℝ) ≤ 1 / a := by
        rw [le_div_iff₀ ha, mul_comm]
        exact hexp_lt.le
      have hfl : r + 1 ≤ ⌊1 / a⌋₊ := 𝓍            hr1_le
      omega
    refine ⟨r, hr_lt, ?_⟩
    have hd_r : d ≤ r + 1 := hr_eq ▸ hd
    rw [if_pos hd_r]
    simp only [𝒞                , 𝒦             ]
    exact ⟨⟨hn2, hnx⟩, hsf, hband, hr_eq⟩
  · rintro ⟨r, _, hmem⟩
    split_ifs at hmem with hd_r
    · simp only [𝒞                , 𝒦             ] at hmem
      rcases hmem with ⟨⟨hn2, hnx⟩, hsf, hband, hr_eq⟩
      exact ⟨⟨⟨⟨by omega, hnx⟩, hband, hr_eq ▸ hd_r⟩, hsf⟩, by omega⟩
    · simp at hmem

lemma tendsto_bandCount_from_tuples {a b : ℝ} (ha : 0 < a) (hab : a < b) (hb1 : b < 1) (d : ℕ)
    (htup : ∀ r ∈ 𝒥            ⌊1 / a⌋₊,
      Tendsto (fun x : ℕ =>
        ((tupleSet a b r x).card : ℝ) / ((r + 1).factorial : ℝ) * 𝒜        (x : ℝ) / (x : ℝ))
        atTop (𝓝 (bandCoefficient a b r))) :
    Tendsto
      (fun x : ℕ =>
        (bandCount x ((x : ℝ) ^ b) ((x : ℝ) ^ a) d : ℝ) * 𝒜        (x : ℝ) / (x : ℝ))
      atTop
      (𝓝 (∑ r ∈ 𝒥            ⌊1 / a⌋₊,
        if d ≤ r + 1 then bandCoefficient a b r else 0)) := by
  have ha1 : a < 1 := hab.trans hb1
  -- Step 1: From `htup` and `card_noninj_tupleSet_le`, get limit of `(sqfreeBand a b r x).card`
  have hsqf : ∀ r ∈ 𝒥            ⌊1 / a⌋₊,
      Tendsto (fun x : ℕ =>
        ((sqfreeBand a b r x).card : ℝ) * 𝒜        (x : ℝ) / (x : ℝ))
        atTop (𝓝 (bandCoefficient a b r)) := by
    intro r hr
    have hr_tup := htup r hr
    have hnoninj_zero : Tendsto (fun x : ℕ =>
        (((tupleSet a b r x).filter (fun q => ¬ 𝒬                  q)).card : ℝ) /
          ((r + 1).factorial : ℝ) * 𝒜        (x : ℝ) / (x : ℝ)) atTop (𝓝 0) := by
      have h_lo : (fun _ : ℕ => (0 : ℝ)) ≤ᶠ[atTop] fun x : ℕ =>
          (((tupleSet a b r x).filter (fun q => ¬ 𝒬                  q)).card : ℝ) /
            ((r + 1).factorial : ℝ) * 𝒜        (x : ℝ) / (x : ℝ) := by
        filter_upwards [eventually_ge_atTop 2] with x hx
        have hlog_nn : 0 ≤ 𝒜        (x : ℝ) := 𝒹               (by exact_mod_cast (show 1 ≤ x by omega))
        positivity
      have h_hi : (fun x : ℕ =>
          (((tupleSet a b r x).filter (fun q => ¬ 𝒬                  q)).card : ℝ) /
            ((r + 1).factorial : ℝ) * 𝒜        (x : ℝ) / (x : ℝ)) ≤ᶠ[atTop]
          (fun x : ℕ => (((r + 1) ^ (r + 1) : ℕ) : ℝ) / ((r + 1).factorial : ℝ) *
            (((sqTailSet a x).card : ℝ) * 𝒜        (x : ℝ) / (x : ℝ))) := by
        filter_upwards [eventually_ge_atTop 2] with x hx
        have hle : (((tupleSet a b r x).filter (fun q => ¬ 𝒬                  q)).card : ℝ) ≤
            ((sqTailSet a x).card : ℝ) * (((r + 1) ^ (r + 1) : ℕ) : ℝ) := by
          exact_mod_cast card_noninj_tupleSet_le a b r x
        have hlog_nn : 0 ≤ 𝒜        (x : ℝ) := 𝒹               (by exact_mod_cast (show 1 ≤ x by omega))
        have hfact_pos : (0 : ℝ) < (r + 1).factorial := by exact_mod_cast 𝕦                 (r + 1)
        have hx_pos : (0 : ℝ) < x := by positivity
        calc (((tupleSet a b r x).filter (fun q => ¬ 𝒬                  q)).card : ℝ) /
              ((r + 1).factorial : ℝ) * 𝒜        (x : ℝ) / (x : ℝ)
            ≤ (((sqTailSet a x).card : ℝ) * (((r + 1) ^ (r + 1) : ℕ) : ℝ)) /
              ((r + 1).factorial : ℝ) * 𝒜        (x : ℝ) / (x : ℝ) := by
              exact div_le_div_of_nonneg_right
                (mul_le_mul_of_nonneg_right
                  (div_le_div_of_nonneg_right hle hfact_pos.le) hlog_nn) hx_pos.le
          _ = (((r + 1) ^ (r + 1) : ℕ) : ℝ) / ((r + 1).factorial : ℝ) *
              (((sqTailSet a x).card : ℝ) * 𝒜        (x : ℝ) / (x : ℝ)) := by ring
      have h_lim : Tendsto (fun x : ℕ => (((r + 1) ^ (r + 1) : ℕ) : ℝ) / ((r + 1).factorial : ℝ) *
          (((sqTailSet a x).card : ℝ) * 𝒜        (x : ℝ) / (x : ℝ))) atTop (𝓝 0) := by
        simpa using (tendsto_sqTailSet_zero ha ha1).const_mul _
      exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h_lim h_lo h_hi
    have hdiff := hr_tup.sub hnoninj_zero
    rw [sub_zero] at hdiff
    refine hdiff.congr' ?_
    filter_upwards [eventually_ge_atTop 2] with x _
    have hsplit : (tupleSet a b r x).card =
        ((tupleSet a b r x).filter 𝒬                 ).card +
          ((tupleSet a b r x).filter (fun q => ¬ 𝒬                  q)).card :=
      (Ħ                                      _).symm
    have hinj_eq := card_inj_tupleSet a b r x
    have hfact_ne : ((r + 1).factorial : ℝ) ≠ 0 := by
      exact_mod_cast (𝕦                 (r + 1)).ne'
    have hcast : ((tupleSet a b r x).card : ℝ) -
        (((tupleSet a b r x).filter (fun q => ¬ 𝒬                  q)).card : ℝ) =
        ((r + 1).factorial : ℝ) * ((sqfreeBand a b r x).card : ℝ) := by
      have h1 : ((tupleSet a b r x).card : ℝ) =
          (((tupleSet a b r x).filter 𝒬                 ).card : ℝ) +
          (((tupleSet a b r x).filter (fun q => ¬ 𝒬                  q)).card : ℝ) := by
        exact_mod_cast hsplit
      have h2 : (((tupleSet a b r x).filter 𝒬                 ).card : ℝ) =
          ((r + 1).factorial : ℝ) * ((sqfreeBand a b r x).card : ℝ) := by
        exact_mod_cast hinj_eq
      linarith
    calc ((tupleSet a b r x).card : ℝ) / ((r + 1).factorial : ℝ) * 𝒜        (x : ℝ) / (x : ℝ) -
          (((tupleSet a b r x).filter (fun q => ¬ 𝒬                  q)).card : ℝ) /
            ((r + 1).factorial : ℝ) * 𝒜        (x : ℝ) / (x : ℝ)
        = (((tupleSet a b r x).card : ℝ) -
            (((tupleSet a b r x).filter (fun q => ¬ 𝒬                  q)).card : ℝ)) /
            ((r + 1).factorial : ℝ) * 𝒜        (x : ℝ) / (x : ℝ) := by ring
      _ = (((r + 1).factorial : ℝ) * ((sqfreeBand a b r x).card : ℝ)) /
            ((r + 1).factorial : ℝ) * 𝒜        (x : ℝ) / (x : ℝ) := by rw [hcast]
      _ = ((sqfreeBand a b r x).card : ℝ) * 𝒜        (x : ℝ) / (x : ℝ) := by
            field_simp
  -- Step 2: Sum over `r ∈ Finset.range ⌊1 / a⌋₊` and add the `O(1) + sqTailSet` remainder
  have hsum_sqf : Tendsto (fun x : ℕ =>
      (∑ r ∈ 𝒥            ⌊1 / a⌋₊,
        if d ≤ r + 1 then ((sqfreeBand a b r x).card : ℝ) * 𝒜        (x : ℝ) / (x : ℝ) else 0))
      atTop
      (𝓝 (∑ r ∈ 𝒥            ⌊1 / a⌋₊,
        if d ≤ r + 1 then bandCoefficient a b r else 0)) := by
    refine tendsto_finsetSum _ fun r hr => ?_
    split_ifs
    · exact hsqf r hr
    · exact tendsto_const_nhds
  have hrem_zero : Tendsto (fun x : ℕ =>
      (bandCount x ((x : ℝ) ^ b) ((x : ℝ) ^ a) d : ℝ) * 𝒜        (x : ℝ) / (x : ℝ) -
        (∑ r ∈ 𝒥            ⌊1 / a⌋₊,
          if d ≤ r + 1 then ((sqfreeBand a b r x).card : ℝ) * 𝒜        (x : ℝ) / (x : ℝ) else 0))
      atTop (𝓝 0) := by
    have h_lo : (fun _ : ℕ => (0 : ℝ)) ≤ᶠ[atTop] fun x : ℕ =>
        (bandCount x ((x : ℝ) ^ b) ((x : ℝ) ^ a) d : ℝ) * 𝒜        (x : ℝ) / (x : ℝ) -
          (∑ r ∈ 𝒥            ⌊1 / a⌋₊,
            if d ≤ r + 1 then ((sqfreeBand a b r x).card : ℝ) * 𝒜        (x : ℝ) / (x : ℝ) else 0) := by
      filter_upwards [eventually_ge_atTop 2] with x hx
      let B := (𝒰          1 x).filter fun n : ℕ =>
        (∀ p ∈ n.primeFactors, (x : ℝ) ^ a < (p : ℝ) ∧ (p : ℝ) < (x : ℝ) ^ b) ∧
          d ≤ n.primeFactors.card
      have hdisj : (↑(𝒥            ⌊1 / a⌋₊) : Set ℕ).PairwiseDisjoint
          (fun r => if d ≤ r + 1 then sqfreeBand a b r x else ∅) := by
        intro r₁ _ r₂ _ hne
        dsimp [𝓥             ]
        rw [𝓅                   ]
        intro n hn1 hn2
        split_ifs at hn1 hn2
        · simp only [sqfreeBand, 𝒞                ] at hn1 hn2
          have : r₁ + 1 = r₂ + 1 := hn1.2.2.2.symm.trans hn2.2.2.2
          omega
        · simp at hn2
        · simp at hn1
        · simp at hn1
      have hdecomp := sqfree_bandCount_decomp (b := b) ha (d := d) hx
      have hcard_bi : ((B.filter Squarefree) \ {1}).card =
          ∑ r ∈ 𝒥            ⌊1 / a⌋₊, (if d ≤ r + 1 then (sqfreeBand a b r x).card else 0) := by
        rw [hdecomp, 𝓭                   hdisj]
        refine 𝒾                rfl fun r _ => ?_
        split_ifs <;> simp
      have hle_card : ((B.filter Squarefree) \ {1}).card ≤ B.card :=
        𝒯                   ((Ď                  ).trans (𝕌                    _ _))
      have hsum_eq : (∑ r ∈ 𝒥            ⌊1 / a⌋₊,
          if d ≤ r + 1 then ((sqfreeBand a b r x).card : ℝ) * 𝒜        (x : ℝ) / (x : ℝ) else 0) =
          (((B.filter Squarefree) \ {1}).card : ℝ) * 𝒜        (x : ℝ) / (x : ℝ) := by
        rw [hcard_bi, 𝔩           , 𝓖             , 𝓰             ]
        refine 𝒾                rfl fun r _ => ?_
        split_ifs <;> simp
      rw [hsum_eq]
      have hB_eq : bandCount x ((x : ℝ) ^ b) ((x : ℝ) ^ a) d = B.card := rfl
      rw [hB_eq]
      have hlog_nn : 0 ≤ 𝒜        (x : ℝ) := 𝒹               (by exact_mod_cast (show 1 ≤ x by omega))
      have hx_pos : (0 : ℝ) < x := by positivity
      have hcast_le : (((B.filter Squarefree) \ {1}).card : ℝ) ≤ (B.card : ℝ) := by
        exact_mod_cast hle_card
      exact sub_nonneg.mpr
        (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hcast_le hlog_nn) hx_pos.le)
    have h_hi : (fun x : ℕ =>
        (bandCount x ((x : ℝ) ^ b) ((x : ℝ) ^ a) d : ℝ) * 𝒜        (x : ℝ) / (x : ℝ) -
          (∑ r ∈ 𝒥            ⌊1 / a⌋₊,
            if d ≤ r + 1 then ((sqfreeBand a b r x).card : ℝ) * 𝒜        (x : ℝ) / (x : ℝ) else 0)) ≤ᶠ[atTop]
        (fun x : ℕ => 𝒜        (x : ℝ) / (x : ℝ) +
          ((sqTailSet a x).card : ℝ) * 𝒜        (x : ℝ) / (x : ℝ)) := by
      filter_upwards [eventually_ge_atTop 2] with x hx
      let B := (𝒰          1 x).filter fun n : ℕ =>
        (∀ p ∈ n.primeFactors, (x : ℝ) ^ a < (p : ℝ) ∧ (p : ℝ) < (x : ℝ) ^ b) ∧
          d ≤ n.primeFactors.card
      have hdisj : (↑(𝒥            ⌊1 / a⌋₊) : Set ℕ).PairwiseDisjoint
          (fun r => if d ≤ r + 1 then sqfreeBand a b r x else ∅) := by
        intro r₁ _ r₂ _ hne
        dsimp [𝓥             ]
        rw [𝓅                   ]
        intro n hn1 hn2
        split_ifs at hn1 hn2
        · simp only [sqfreeBand, 𝒞                ] at hn1 hn2
          have : r₁ + 1 = r₂ + 1 := hn1.2.2.2.symm.trans hn2.2.2.2
          omega
        · simp at hn2
        · simp at hn1
        · simp at hn1
      have hdecomp := sqfree_bandCount_decomp (b := b) ha (d := d) hx
      have hcard_bi : ((B.filter Squarefree) \ {1}).card =
          ∑ r ∈ 𝒥            ⌊1 / a⌋₊, (if d ≤ r + 1 then (sqfreeBand a b r x).card else 0) := by
        rw [hdecomp, 𝓭                   hdisj]
        refine 𝒾                rfl fun r _ => ?_
        split_ifs <;> simp
      have hsum_eq : (∑ r ∈ 𝒥            ⌊1 / a⌋₊,
          if d ≤ r + 1 then ((sqfreeBand a b r x).card : ℝ) * 𝒜        (x : ℝ) / (x : ℝ) else 0) =
          (((B.filter Squarefree) \ {1}).card : ℝ) * 𝒜        (x : ℝ) / (x : ℝ) := by
        rw [hcard_bi, 𝔩           , 𝓖             , 𝓰             ]
        refine 𝒾                rfl fun r _ => ?_
        split_ifs <;> simp
      rw [hsum_eq]
      have hB_sub : B ⊆ (((B.filter Squarefree) \ {1}) ∪ {1}) ∪ sqTailSet a x := by
        intro n hn
        by_cases hsf : Squarefree n
        · by_cases hn1 : n = 1
          · exact 𝔗                     _ (𝔾                      _ (𝓼.mpr                    hn1))
          · exact 𝔗                     _ (𝔗                     _
              (𝔊.mpr                ⟨𝒞.mpr                 ⟨hn, hsf⟩,
                ė.mpr                       hn1⟩))
        · refine 𝔾                      _ ?_
          simp only [B, sqTailSet, 𝒞                ] at hn ⊢
          exact ⟨hn.1, hsf, fun p hp => (hn.2.1 p hp).1⟩
      have hcard_ub : B.card ≤ ((B.filter Squarefree) \ {1}).card + 1 + (sqTailSet a x).card := by
        calc B.card ≤ ((((B.filter Squarefree) \ {1}) ∪ {1}) ∪ sqTailSet a x).card :=
              𝒯                   hB_sub
          _ ≤ (((B.filter Squarefree) \ {1}) ∪ {1}).card + (sqTailSet a x).card :=
              𝔛                    _ _
          _ ≤ ((B.filter Squarefree) \ {1}).card + ({1} : Finset ℕ).card + (sqTailSet a x).card :=
              Nat.add_le_add_right (𝔛                    _ _) _
          _ = ((B.filter Squarefree) \ {1}).card + 1 + (sqTailSet a x).card := by simp
      have hB_eq : bandCount x ((x : ℝ) ^ b) ((x : ℝ) ^ a) d = B.card := rfl
      rw [hB_eq]
      have hcast_diff : (B.card : ℝ) - (((B.filter Squarefree) \ {1}).card : ℝ) ≤
          1 + ((sqTailSet a x).card : ℝ) := by
        have : (B.card : ℝ) ≤ (((B.filter Squarefree) \ {1}).card : ℝ) + 1 + ((sqTailSet a x).card : ℝ) := by
          exact_mod_cast hcard_ub
        linarith
      have hlog_nn : 0 ≤ 𝒜        (x : ℝ) := 𝒹               (by exact_mod_cast (show 1 ≤ x by omega))
      have hx_pos : (0 : ℝ) < x := by positivity
      calc (B.card : ℝ) * 𝒜        (x : ℝ) / (x : ℝ) -
            (((B.filter Squarefree) \ {1}).card : ℝ) * 𝒜        (x : ℝ) / (x : ℝ)
          = ((B.card : ℝ) - (((B.filter Squarefree) \ {1}).card : ℝ)) * 𝒜        (x : ℝ) / (x : ℝ) := by ring
        _ ≤ (1 + ((sqTailSet a x).card : ℝ)) * 𝒜        (x : ℝ) / (x : ℝ) :=
            div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hcast_diff hlog_nn) hx_pos.le
        _ = 𝒜        (x : ℝ) / (x : ℝ) + ((sqTailSet a x).card : ℝ) * 𝒜        (x : ℝ) / (x : ℝ) := by ring
    have hlog_over_x : Tendsto (fun x : ℕ => 𝒜        (x : ℝ) / (x : ℝ)) atTop (𝓝 0) := by
      have h1 := tendsto_log_div_rpow_zero zero_lt_one
      refine h1.congr' ?_
      filter_upwards [eventually_ge_atTop 1] with x _
      rw [𝓊            ]
    have h_lim : Tendsto (fun x : ℕ => 𝒜        (x : ℝ) / (x : ℝ) +
        ((sqTailSet a x).card : ℝ) * 𝒜        (x : ℝ) / (x : ℝ)) atTop (𝓝 0) := by
      simpa using hlog_over_x.add (tendsto_sqTailSet_zero ha ha1)
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h_lim h_lo h_hi
  simpa using hsum_sqf.add hrem_zero

end Gem2Mo351757Part2

namespace Gem2Mo351757Part3

open Filter Topology Finset BigOperators MeasureTheory OMA.S_mo_351757
open scoped Classical

/-! ### Imported Interfaces from Part 1 & Part 2 -/

def PNT_Hyp : Prop :=
  Tendsto (fun N : ℕ =>
    (((𝒥            (N + 1)).filter 𝒵        ).card : ℝ) / ((N : ℝ) / 𝒜        N))
    atTop (𝓝 1)

noncomputable def piNat (N : ℕ) : ℕ :=
  ((𝒥            (N + 1)).filter 𝒵        ).card

noncomputable def primeBand (a b : ℝ) (x : ℕ) : Finset ℕ :=
  (𝒰          1 x).filter fun p : ℕ => p.Prime ∧ (x : ℝ) ^ a < (p : ℝ) ∧ (p : ℝ) < (x : ℝ) ^ b

noncomputable def tupleSet (a b : ℝ) (r x : ℕ) : Finset (Fin (r + 1) → ℕ) :=
  (𝓧                fun _ : Fin (r + 1) => primeBand a b x).filter fun q => (∏ j, q j) ≤ x

structure Part12Deps (hPNT : PNT_Hyp) : Prop where
  pnt_upper : ∃ N₀ : ℕ, 3 ≤ N₀ ∧ ∀ N : ℕ, N₀ ≤ N →
    (piNat N : ℝ) ≤ 2 * (N : ℝ) / 𝒜        N
  pi_floor_div : Tendsto (fun Y : ℝ => (piNat ⌊Y⌋₊ : ℝ) / (Y / 𝒜        Y)) atTop (𝓝 1)
  harm_Ioc : ∀ {ℓ u : ℝ}, 0 < ℓ → ℓ < u →
    Tendsto (fun x : ℕ =>
      ∑ p ∈ (𝒶          ⌊(x : ℝ) ^ ℓ⌋₊ ⌊(x : ℝ) ^ u⌋₊).filter 𝒵        , (1 : ℝ) / (p : ℝ))
      atTop (𝓝 (𝒜        (u / ℓ)))
  harm_strict : ∀ {ℓ u : ℝ}, 0 < ℓ → ℓ < u →
    Tendsto (fun x : ℕ =>
      ∑ p ∈ (𝒰          (1 : ℕ) ⌊(x : ℝ) ^ u⌋₊).filter
        (fun p : ℕ => p.Prime ∧ (x : ℝ) ^ ℓ < (p : ℝ) ∧ (p : ℝ) < (x : ℝ) ^ u), (1 : ℝ) / (p : ℝ))
      atTop (𝓝 (𝒜        (u / ℓ)))
  log_div_rpow : ∀ {a : ℝ}, 0 < a →
    Tendsto (fun x : ℕ => 𝒜        (x : ℝ) / (x : ℝ) ^ a) atTop (𝓝 0)
  log_div_bounds : ∀ {x y : ℝ}, 0 < x → x ≤ y →
    (y - x) / y ≤ 𝒜        (y / x) ∧ 𝒜        (y / x) ≤ (y - x) / x

/-! ### Integrand and Case `r = 0` -/

noncomputable def integrandFn (a b : ℝ) (r : ℕ) (u : Fin r → ℝ) : ℝ :=
  let last := 1 - ∑ i, u i
  if (∀ i, a < u i ∧ u i < b) ∧ a < last ∧ last < b then
    (last * ∏ i, u i)⁻¹
  else 0

noncomputable def rawIntegral (a b : ℝ) (r : ℕ) : ℝ :=
  ∫ u : Fin r → ℝ, integrandFn a b r u

lemma bandCoefficient_eq_raw (a b : ℝ) (r : ℕ) :
    bandCoefficient a b r = rawIntegral a b r / ((r + 1).factorial : ℝ) := rfl

lemma tendsto_tupleSet_zero_case {hPNT : PNT_Hyp} (deps : Part12Deps hPNT)
    {a b : ℝ} (hb1 : b < 1) :
    Tendsto (fun x : ℕ =>
      ((tupleSet a b 0 x).card : ℝ) / ((0 + 1).factorial : ℝ) * 𝒜        (x : ℝ) / (x : ℝ))
      atTop (𝓝 (bandCoefficient a b 0)) := by
  have hraw0 : rawIntegral a b 0 = 0 := by
    unfold rawIntegral integrandFn
    have hfun : (fun u : Fin 0 → ℝ =>
        let last := 1 - ∑ i, u i
        if (∀ i, a < u i ∧ u i < b) ∧ a < last ∧ last < b then (last * ∏ i, u i)⁻¹ else 0) =
        fun _ => (0 : ℝ) := by
      ext u
      simp only [𝖞                   , 𝔧               , sub_zero, Ĕ                , mul_one]
      rw [if_neg]
      rintro ⟨_, _, h1b⟩
      linarith
    rw [hfun, 𝓸                          ]
  rw [bandCoefficient_eq_raw, hraw0, zero_div]
  have h_lo : (fun _ : ℕ => (0 : ℝ)) ≤ᶠ[atTop] fun x : ℕ =>
      ((tupleSet a b 0 x).card : ℝ) / ((0 + 1).factorial : ℝ) * 𝒜        (x : ℝ) / (x : ℝ) := by
    filter_upwards [eventually_ge_atTop 2] with x hx
    have hlog_nn : 0 ≤ 𝒜        (x : ℝ) := 𝒹               (by exact_mod_cast (show 1 ≤ x by omega))
    positivity
  have h_hi : (fun x : ℕ =>
      ((tupleSet a b 0 x).card : ℝ) / ((0 + 1).factorial : ℝ) * 𝒜        (x : ℝ) / (x : ℝ)) ≤ᶠ[atTop]
      (fun x : ℕ => 𝒜        (x : ℝ) / (x : ℝ) ^ (1 - b)) := by
    filter_upwards [eventually_ge_atTop 2] with x hx
    have hcard_le : (tupleSet a b 0 x).card ≤ ⌊(x : ℝ) ^ b⌋₊ := by
      have hinj : 𝔭         (fun q : Fin 1 → ℕ => q 0) (tupleSet a b 0 x) := by
        intro q₁ _ q₂ _ h0
        ext j
        fin_cases j
        exact h0
      have hsub : (tupleSet a b 0 x).image (fun q : Fin 1 → ℕ => q 0) ⊆
          𝒰          1 ⌊(x : ℝ) ^ b⌋₊ := by
        intro p hp
        rw [𝓩               ] at hp
        rcases hp with ⟨q, hq, rfl⟩
        simp only [tupleSet, primeBand, 𝒞                , 𝒱                   ,
          𝒦             ] at hq
        have h0 := hq.1 0
        exact 𝒦.mpr              ⟨h0.1.1, 𝓍            h0.2.2.2.le⟩
      calc (tupleSet a b 0 x).card
          = ((tupleSet a b 0 x).image (fun q : Fin 1 → ℕ => q 0)).card :=
            (𝔃                          hinj).symm
        _ ≤ (𝒰          1 ⌊(x : ℝ) ^ b⌋₊).card := 𝒯                   hsub
        _ = ⌊(x : ℝ) ^ b⌋₊ := by simp
    have hcast_le : ((tupleSet a b 0 x).card : ℝ) ≤ (x : ℝ) ^ b := by
      calc ((tupleSet a b 0 x).card : ℝ)
          ≤ (⌊(x : ℝ) ^ b⌋₊ : ℝ) := by exact_mod_cast hcard_le
        _ ≤ (x : ℝ) ^ b := 𝓮            (by positivity)
    have hx_pos : (0 : ℝ) < x := by positivity
    have hlog_nn : 0 ≤ 𝒜        (x : ℝ) := 𝒹               (by exact_mod_cast (show 1 ≤ x by omega))
    have hpow_eq : (x : ℝ) ^ b / (x : ℝ) = 1 / (x : ℝ) ^ (1 - b) := by
      rw [𝓽             hx_pos, 𝓊            ]
      field_simp
    simp only [Nat.zero_add, Nat.factorial_one, 𝓎           , div_one]
    calc ((tupleSet a b 0 x).card : ℝ) * 𝒜        (x : ℝ) / (x : ℝ)
        ≤ (x : ℝ) ^ b * 𝒜        (x : ℝ) / (x : ℝ) :=
          div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hcast_le hlog_nn) hx_pos.le
      _ = 𝒜        (x : ℝ) * ((x : ℝ) ^ b / (x : ℝ)) := by ring
      _ = 𝒜        (x : ℝ) / (x : ℝ) ^ (1 - b) := by rw [hpow_eq]; ring
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    (deps.log_div_rpow (sub_pos.mpr hb1)) h_lo h_hi

/-! ### Grid Partition & Integrability for `r ≥ 1` -/

noncomputable def mesh (a b : ℝ) (N : ℕ) : ℝ := (b - a) / (N : ℝ)

noncomputable def gridPt (a b : ℝ) (N k : ℕ) : ℝ := a + (k : ℝ) * mesh a b N

lemma mesh_pos {a b : ℝ} (hab : a < b) {N : ℕ} (hN : 1 ≤ N) : 0 < mesh a b N := by
  unfold mesh; positivity

lemma gridPt_zero (a b : ℝ) (N : ℕ) : gridPt a b N 0 = a := by simp [gridPt]

lemma gridPt_self (a b : ℝ) {N : ℕ} (hN : 1 ≤ N) : gridPt a b N N = b := by
  unfold gridPt mesh
  have hN_ne : (N : ℝ) ≠ 0 := by positivity
  field_simp; ring

lemma gridPt_succ_sub (a b : ℝ) (N k : ℕ) :
    gridPt a b N (k + 1) - gridPt a b N k = mesh a b N := by
  unfold gridPt; push_cast; ring

lemma gridPt_mono {a b : ℝ} (hab : a < b) {N : ℕ} (hN : 1 ≤ N) {j k : ℕ} (hjk : j ≤ k) :
    gridPt a b N j ≤ gridPt a b N k := by
  unfold gridPt
  have hm := (mesh_pos hab hN).le
  have hjkr : (j : ℝ) ≤ k := by exact_mod_cast hjk
  nlinarith

lemma gridPt_strictMono {a b : ℝ} (hab : a < b) {N : ℕ} (hN : 1 ≤ N) {j k : ℕ} (hjk : j < k) :
    gridPt a b N j < gridPt a b N k := by
  unfold gridPt
  have hm := mesh_pos hab hN
  have hjkr : (j : ℝ) < k := by exact_mod_cast hjk
  nlinarith

lemma gridPt_bounds {a b : ℝ} (ha : 0 < a) (hab : a < b) {N : ℕ} (hN : 1 ≤ N) (k : Fin N) :
    0 < gridPt a b N k.val ∧ a ≤ gridPt a b N k.val ∧
      gridPt a b N k.val < gridPt a b N (k.val + 1) ∧ gridPt a b N (k.val + 1) ≤ b := by
  have h1 : a ≤ gridPt a b N k.val :=
    (gridPt_zero a b N).symm.le.trans (gridPt_mono hab hN (𝕖           _))
  have h2 : gridPt a b N k.val < gridPt a b N (k.val + 1) :=
    gridPt_strictMono hab hN (Nat.lt_succ_self _)
  have h3 : gridPt a b N (k.val + 1) ≤ b :=
    (gridPt_mono hab hN (Nat.succ_le_of_lt k.isLt)).trans (gridPt_self a b hN).le
  exact ⟨ha.trans_le h1, h1, h2, h3⟩

def subInterval (a b : ℝ) (N : ℕ) (k : Fin N) : Set ℝ :=
  if k.val + 1 = N then Set.Ioo (gridPt a b N k.val) b
  else Set.Ioc (gridPt a b N k.val) (gridPt a b N (k.val + 1))

lemma measurableSet_subInterval (a b : ℝ) (N : ℕ) (k : Fin N) :
    MeasurableSet (subInterval a b N k) := by
  unfold subInterval
  split_ifs
  · exact measurableSet_Ioo
  · exact measurableSet_Ioc

lemma volume_subInterval {a b : ℝ} (_hab : a < b) {N : ℕ} (hN : 1 ≤ N) (k : Fin N) :
    volume (subInterval a b N k) = 𝔮              (mesh a b N) := by
  unfold subInterval
  split_ifs with hk
  · rw [𝕪              ]
    have hb_eq : b - gridPt a b N k.val = mesh a b N := by
      calc b - gridPt a b N k.val
          = gridPt a b N N - gridPt a b N k.val := by rw [gridPt_self a b hN]
        _ = gridPt a b N (k.val + 1) - gridPt a b N k.val := by rw [hk]
        _ = mesh a b N := gridPt_succ_sub a b N k.val
    rw [hb_eq]
  · rw [į              , gridPt_succ_sub]

lemma subInterval_disjoint {a b : ℝ} (hab : a < b) {N : ℕ} (hN : 1 ≤ N) :
    Pairwise (fun j k : Fin N => Disjoint (subInterval a b N j) (subInterval a b N k)) := by
  intro j k hjk
  rw [𝓶                ]
  intro t htj htk
  wlog hlt : j.val < k.val generalizing j k
  · have hgt : k.val < j.val := by
      have : j.val ≠ k.val := fun h => hjk (Fin.ext h)
      omega
    exact this hjk.symm htk htj hgt
  have hj_not_last : j.val + 1 ≠ N := by
    have hklt := k.isLt
    omega
  have htj' : t ≤ gridPt a b N (j.val + 1) := by
    unfold subInterval at htj
    rw [if_neg hj_not_last] at htj
    exact htj.2
  have htk' : gridPt a b N k.val < t := by
    unfold subInterval at htk
    split_ifs at htk <;> exact htk.1
  have hle_grid : gridPt a b N (j.val + 1) ≤ gridPt a b N k.val :=
    gridPt_mono hab hN (by omega)
  linarith

lemma iUnion_subInterval {a b : ℝ} (hab : a < b) {N : ℕ} (hN : 1 ≤ N) :
    (⋃ k : Fin N, subInterval a b N k) = Set.Ioo a b := by
  ext t
  simp only [𝔵             , 𝕹          ]
  constructor
  · rintro ⟨k, hk⟩
    have hbnd1 : a ≤ gridPt a b N k.val :=
      (gridPt_zero a b N).symm.le.trans (gridPt_mono hab hN (𝕖           _))
    have hklt := k.isLt
    unfold subInterval at hk
    split_ifs at hk with hlast
    · exact ⟨hbnd1.trans_lt hk.1, hk.2⟩
    · have hlt_b : gridPt a b N (k.val + 1) < b :=
        (gridPt_strictMono hab hN (by omega)).trans_eq (gridPt_self a b hN)
      exact ⟨hbnd1.trans_lt hk.1, hk.2.trans_lt hlt_b⟩
  · rintro ⟨hat, htb⟩
    let S := (𝒥            N).filter (fun m => gridPt a b N m < t)
    have h0_mem : 0 ∈ S := by
      rw [𝒞                , 𝓁               ]
      exact ⟨hN, by rwa [gridPt_zero]⟩
    let m := S.max' ⟨0, h0_mem⟩
    have hm_mem : m ∈ S := Ĝ               S ⟨0, h0_mem⟩
    rw [𝒞                , 𝓁               ] at hm_mem
    refine ⟨⟨m, hm_mem.1⟩, ?_⟩
    unfold subInterval
    dsimp only
    split_ifs with hlast
    · exact ⟨hm_mem.2, htb⟩
    · refine ⟨hm_mem.2, ?_⟩
      by_contra hgt
      have hlt_next : gridPt a b N (m + 1) < t := lt_of_not_ge hgt
      have hm1_mem : m + 1 ∈ S := by
        rw [𝒞                , 𝓁               ]
        exact ⟨by omega, hlt_next⟩
      have hle := ĝ              S (m + 1) hm1_mem
      omega

def boxSet (a b : ℝ) (N : ℕ) {r : ℕ} (κ : Fin r → Fin N) : Set (Fin r → ℝ) :=
  Set.pi 𝕕        (fun i => subInterval a b N (κ i))

lemma measurableSet_boxSet (a b : ℝ) (N : ℕ) {r : ℕ} (κ : Fin r → Fin N) :
    MeasurableSet (boxSet a b N κ) :=
  MeasurableSet.univ_pi fun i => measurableSet_subInterval a b N (κ i)

lemma volume_boxSet {a b : ℝ} (hab : a < b) {N : ℕ} (hN : 1 ≤ N) {r : ℕ} (κ : Fin r → Fin N) :
    volume (boxSet a b N κ) = 𝔮              ((mesh a b N) ^ r) ∧
    volume.real (boxSet a b N κ) = (mesh a b N) ^ r := by
  have hm_pos := mesh_pos hab hN
  have hvol : volume (boxSet a b N κ) = 𝔮              ((mesh a b N) ^ r) := by
    unfold boxSet
    change Measure.pi (fun _ : Fin r => (volume : Measure ℝ))
      (Set.pi 𝕕        fun i => subInterval a b N (κ i)) = _
    rw [𝔒                          ]
    simp only [volume_subInterval hab hN, 𝕛                , 𝓪               , 𝓨               ]
    rw [𝖏                  hm_pos.le]
  refine ⟨hvol, ?_⟩
  rw [𝕲                            , hvol, 𝖍                     (pow_nonneg hm_pos.le r)]

lemma boxSet_disjoint {a b : ℝ} (hab : a < b) {N : ℕ} (hN : 1 ≤ N) {r : ℕ} :
    Pairwise (fun κ₁ κ₂ : Fin r → Fin N => Disjoint (boxSet a b N κ₁) (boxSet a b N κ₂)) := by
  intro κ₁ κ₂ hne
  have hex : ∃ i : Fin r, κ₁ i ≠ κ₂ i := by
    by_contra hall
    push Not at hall
    exact hne (funext hall)
  rcases hex with ⟨i, hi⟩
  rw [𝓶                ]
  intro u hu1 hu2
  exact 𝓶.mp                 (subInterval_disjoint hab hN hi)
    (hu1 i (𝕍            i)) (hu2 i (𝕍            i))

lemma integrandFn_sum_boxes {a b : ℝ} (hab : a < b) {N : ℕ} (hN : 1 ≤ N) {r : ℕ} (u : Fin r → ℝ) :
    integrandFn a b r u =
      ∑ κ : Fin r → Fin N, (boxSet a b N κ).indicator (integrandFn a b r) u := by
  by_cases hu : ∀ i : Fin r, a < u i ∧ u i < b
  · have hmem_i : ∀ i : Fin r, ∃ k : Fin N, u i ∈ subInterval a b N k := by
      intro i
      have hmem : u i ∈ Set.Ioo a b := hu i
      rw [← iUnion_subInterval hab hN, 𝔵             ] at hmem
      exact hmem
    choose κ₀ hκ₀ using hmem_i
    have hu_box : u ∈ boxSet a b N κ₀ := fun i _ => hκ₀ i
    rw [Ĉ                    κ₀]
    · exact (𝒽                    hu_box _).symm
    · intro κ _ hne
      have hnot : u ∉ boxSet a b N κ :=
        𝓶.mp                 (boxSet_disjoint hab hN hne.symm) hu_box
      exact 𝓆                       hnot _
    · intro hnot; exact (hnot (𝒻               κ₀)).elim
  · have hzero : integrandFn a b r u = 0 := by
      unfold integrandFn
      dsimp only
      rw [if_neg]
      rintro ⟨h1, _⟩
      exact hu h1
    rw [hzero]
    symm
    refine 𝕓                  fun κ _ => ?_
    by_cases hmem : u ∈ boxSet a b N κ
    · rw [𝒽                    hmem, hzero]
    · exact 𝓆                       hmem _

lemma integrable_integrandFn {a b : ℝ} (ha : 0 < a) (_hab : a < b) (r : ℕ) :
    Integrable (integrandFn a b r) volume := by
  let P : Set (Fin r → ℝ) :=
    {u | (∀ i, a < u i ∧ u i < b) ∧ a < 1 - ∑ i, u i ∧ 1 - ∑ i, u i < b}
  let Q : Set (Fin r → ℝ) := Set.pi 𝕕        (fun _ : Fin r => Set.Ioo a b)
  have hP_open : IsOpen P := by
    have h1 : IsOpen {u : Fin r → ℝ | ∀ i, a < u i ∧ u i < b} :=
      isOpen_pi_iff.mpr fun u hu =>
        ⟨𝒩          , fun _ => Set.Ioo a b, fun _ _ => ⟨isOpen_Ioo, hu _⟩,
          fun v hv i => hv i (𝒻               i)⟩
    have hcont_last : Continuous (fun u : Fin r → ℝ => 1 - ∑ i, u i) :=
      continuous_const.sub (continuous_finsetSum 𝒩           fun i _ => continuous_apply i)
    exact h1.inter (isOpen_Ioo.preimage hcont_last)
  have hfn_eq : integrandFn a b r =
      P.indicator (fun u => ((1 - ∑ i, u i) * ∏ i, u i)⁻¹) := by
    ext u
    by_cases h : u ∈ P
    · have hcond : (∀ i, a < u i ∧ u i < b) ∧ a < 1 - ∑ i, u i ∧ 1 - ∑ i, u i < b := h
      rw [𝒽                    h]
      unfold integrandFn
      dsimp only
      exact if_pos hcond
    · have hcond : ¬ ((∀ i, a < u i ∧ u i < b) ∧ a < 1 - ∑ i, u i ∧ 1 - ∑ i, u i < b) := h
      rw [𝓆                       h]
      unfold integrandFn
      dsimp only
      exact if_neg hcond
  have haesm : AEStronglyMeasurable (integrandFn a b r) volume := by
    rw [hfn_eq]
    have hcont : Continuous (fun u : Fin r → ℝ => (1 - ∑ i, u i) * ∏ i, u i) :=
      (continuous_const.sub (continuous_finsetSum 𝒩           fun i _ => continuous_apply i)).mul
        (continuous_finsetProd 𝒩           fun i _ => continuous_apply i)
    exact (hcont.measurable.inv.indicator hP_open.measurableSet).aestronglyMeasurable
  have hQ_meas : MeasurableSet Q := MeasurableSet.univ_pi fun _ => measurableSet_Ioo
  have hQ_vol : volume Q < ⊤ := by
    change Measure.pi (fun _ : Fin r => (volume : Measure ℝ))
      (Set.pi 𝕕        fun _ => Set.Ioo a b) < ⊤
    rw [𝔒                          ]
    simp only [𝕪              , 𝕛                , 𝓪               , 𝓨               ]
    exact 𝖎                  𝔖                    
  let dom : (Fin r → ℝ) → ℝ := Q.indicator (fun _ => (a ^ (r + 1))⁻¹)
  have hdom_int : Integrable dom volume :=
    (𝓋                                      hQ_meas).mpr
      (𝓒                                (hs := hQ_vol.ne))
  refine hdom_int.mono haesm (Filter.Eventually.of_forall fun u => ?_)
  by_cases huP : u ∈ P
  · have huQ : u ∈ Q := fun i _ => huP.1 i
    have hden_ge : a ^ (r + 1) ≤ (1 - ∑ i, u i) * ∏ i, u i := by
      have hprod_ge : a ^ r ≤ ∏ i, u i := by
        calc a ^ r = ∏ _i : Fin r, a := by simp
          _ ≤ ∏ i : Fin r, u i := 𝒷                   (fun _ _ => ha.le) fun i _ => (huP.1 i).1.le
      calc a ^ (r + 1) = a * a ^ r := by ring
        _ ≤ (1 - ∑ i, u i) * ∏ i, u i :=
          mul_le_mul huP.2.1.le hprod_ge (pow_nonneg ha.le r) (ha.trans huP.2.1).le
    have hval_le : ((1 - ∑ i, u i) * ∏ i, u i)⁻¹ ≤ (a ^ (r + 1))⁻¹ :=
      inv_anti₀ (pow_pos ha (r + 1)) hden_ge
    have hval_pos : 0 ≤ ((1 - ∑ i, u i) * ∏ i, u i)⁻¹ :=
      inv_nonneg.mpr (le_trans (pow_nonneg ha.le (r + 1)) hden_ge)
    rw [hfn_eq, 𝒽                    huP]
    dsimp [dom]
    rw [𝒽                    huQ, abs_of_nonneg hval_pos, abs_of_nonneg (by positivity)]
    exact hval_le
  · rw [hfn_eq, 𝓆                       huP, norm_zero]
    exact norm_nonneg _

lemma rawIntegral_eq_sum_boxes {a b : ℝ} (ha : 0 < a) (hab : a < b) {N : ℕ} (hN : 1 ≤ N) (r : ℕ) :
    rawIntegral a b r =
      ∑ κ : Fin r → Fin N, ∫ u, (boxSet a b N κ).indicator (integrandFn a b r) u := by
  unfold rawIntegral
  have hint : Integrable (integrandFn a b r) volume := integrable_integrandFn ha hab r
  have hsum_fn : integrandFn a b r =
      fun u => ∑ κ : Fin r → Fin N, (boxSet a b N κ).indicator (integrandFn a b r) u :=
    funext (integrandFn_sum_boxes hab hN)
  conv_lhs => rw [hsum_fn]
  rw [𝕵                               ]
  intro κ _
  exact hint.indicator (measurableSet_boxSet a b N κ)

lemma integral_box_const {a b : ℝ} (hab : a < b) {N : ℕ} (hN : 1 ≤ N) {r : ℕ}
    (κ : Fin r → Fin N) (c : ℝ) :
    (∫ u, (boxSet a b N κ).indicator (fun _ => c) u) = c * (mesh a b N) ^ r := by
  rw [𝔘                                (measurableSet_boxSet a b N κ),
    𝕱                              , (volume_boxSet hab hN κ).2, smul_eq_mul, mul_comm]

/-! ### Arithmetic Sub-bands & Box Decomposition -/

noncomputable def subBand (a b : ℝ) (N : ℕ) (k : Fin N) (x : ℕ) : Finset ℕ :=
  (primeBand a b x).filter fun p : ℕ =>
    (x : ℝ) ^ (gridPt a b N k.val) < (p : ℝ) ∧
      if k.val + 1 = N then (p : ℝ) < (x : ℝ) ^ b
      else (p : ℝ) ≤ (x : ℝ) ^ (gridPt a b N (k.val + 1))

lemma mem_subBand_iff_subInterval {a b : ℝ} {N : ℕ} (k : Fin N) {x p : ℕ}
    (hx : 2 ≤ x) (hp : p ∈ primeBand a b x) :
    p ∈ subBand a b N k x ↔
      𝒜        (p : ℝ) / 𝒜        (x : ℝ) ∈ subInterval a b N k := by
  have hx_pos : (0 : ℝ) < x := by positivity
  have hx_gt1 : (1 : ℝ) < x := by exact_mod_cast (show 1 < x by omega)
  have hlogx_pos : 0 < 𝒜        (x : ℝ) := 𝒴            hx_gt1
  have hp_pr : p.Prime := (𝒞.mp                 hp).2.1
  have hp_pos : (0 : ℝ) < p := by exact_mod_cast hp_pr.pos
  have hlt_iff : ∀ t : ℝ, (x : ℝ) ^ t < (p : ℝ) ↔ t < 𝒜        (p : ℝ) / 𝒜        (x : ℝ) := by
    intro t
    rw [lt_div_iff₀ hlogx_pos, 𝓾                    hx_pos, ← 𝔁            hp_pos,
      𝕫              , 𝕄           ]
    constructor <;> intro h <;> linarith
  have hle_iff : ∀ t : ℝ, (p : ℝ) ≤ (x : ℝ) ^ t ↔ 𝒜        (p : ℝ) / 𝒜        (x : ℝ) ≤ t := by
    intro t
    rw [div_le_iff₀ hlogx_pos, 𝓾                    hx_pos, ← 𝔁            hp_pos,
      ń              , 𝕄           ]
    constructor <;> intro h <;> linarith
  have hgt_iff : ∀ t : ℝ, (p : ℝ) < (x : ℝ) ^ t ↔ 𝒜        (p : ℝ) / 𝒜        (x : ℝ) < t := by
    intro t
    rw [div_lt_iff₀ hlogx_pos, 𝓾                    hx_pos, ← 𝔁            hp_pos,
      𝕫              , 𝕄           ]
    constructor <;> intro h <;> linarith
  simp only [subBand, 𝒞                , hp, true_and, subInterval]
  split_ifs with hlast
  · simp only [𝕹          , hlt_iff, hgt_iff]
  · simp only [Set.mem_Ioc, hlt_iff, hle_iff]

lemma primeBand_biUnion_subBand {a b : ℝ} (hab : a < b) {N : ℕ} (hN : 1 ≤ N)
    {x : ℕ} (hx : 2 ≤ x) :
    primeBand a b x = 𝒩.biUnion           (fun k : Fin N => subBand a b N k x) ∧
    (↑(𝒩           : Finset (Fin N)) : Set (Fin N)).PairwiseDisjoint
      (fun k : Fin N => subBand a b N k x) := by
  have hx_pos : (0 : ℝ) < x := by positivity
  have hx_gt1 : (1 : ℝ) < x := by exact_mod_cast (show 1 < x by omega)
  have hlogx_pos : 0 < 𝒜        (x : ℝ) := 𝒴            hx_gt1
  constructor
  · ext p
    simp only [𝓂                 , 𝒻              , true_and]
    constructor
    · intro hp
      have hp_f := (𝒞.mp                 hp).2
      have hp_pos : (0 : ℝ) < p := by exact_mod_cast hp_f.1.pos
      have h_in_Ioo : 𝒜        (p : ℝ) / 𝒜        (x : ℝ) ∈ Set.Ioo a b := by
        refine ⟨?_, ?_⟩
        · rw [lt_div_iff₀ hlogx_pos]
          have := 𝔯               (by positivity) hp_f.2.1
          rw [𝓣             hx_pos] at this
          linarith
        · rw [div_lt_iff₀ hlogx_pos]
          have := 𝔯               hp_pos hp_f.2.2
          rw [𝓣             hx_pos] at this
          linarith
      rw [← iUnion_subInterval hab hN, 𝔵             ] at h_in_Ioo
      rcases h_in_Ioo with ⟨k, hk⟩
      exact ⟨k, (mem_subBand_iff_subInterval k hx hp).mpr hk⟩
    · rintro ⟨k, hk⟩
      exact (𝒞.mp                 hk).1
  · intro j _ k _ hjk
    dsimp [𝓥             ]
    rw [𝓅                   ]
    intro p hpj hpk
    have hp : p ∈ primeBand a b x := (𝒞.mp                 hpj).1
    exact 𝓶.mp                 (subInterval_disjoint hab hN hjk)
      ((mem_subBand_iff_subInterval j hx hp).mp hpj)
      ((mem_subBand_iff_subInterval k hx hp).mp hpk)

lemma tendsto_subBand_harmonic {hPNT : PNT_Hyp} (deps : Part12Deps hPNT)
    {a b : ℝ} (ha : 0 < a) (hab : a < b) (hb1 : b < 1) {N : ℕ} (hN : 1 ≤ N) (k : Fin N) :
    Tendsto (fun x : ℕ => ∑ p ∈ subBand a b N k x, (1 : ℝ) / (p : ℝ))
      atTop (𝓝 (𝒜        (gridPt a b N (k.val + 1) / gridPt a b N k.val))) := by
  have hbnds := gridPt_bounds ha hab hN k
  set ℓ := gridPt a b N k.val
  set u := gridPt a b N (k.val + 1)
  by_cases hlast : k.val + 1 = N
  · have hu_eq : u = b := by
      dsimp [u]; rw [hlast, gridPt_self a b hN]
    have hlt_b : ℓ < b := by rw [← hu_eq]; exact hbnds.2.2.1
    have hlim := deps.harm_strict hbnds.1 hlt_b
    rw [← hu_eq] at hlim
    refine hlim.congr' ?_
    filter_upwards [eventually_ge_atTop 2] with x hx
    rw [hu_eq]
    congr 1
    ext p
    simp only [subBand, primeBand, if_pos hlast, 𝒞                , 𝒦             ]
    have hub_x : ⌊(x : ℝ) ^ b⌋₊ ≤ x := by
      have hle : (x : ℝ) ^ b ≤ (x : ℝ) ^ (1 : ℝ) :=
        𝒳                                (by exact_mod_cast (show 1 ≤ x by omega)) hb1.le
      rw [𝓊            ] at hle
      exact (𝔞              hle).trans (by simp)
    constructor
    · rintro ⟨⟨hp1, hpfl⟩, hp_pr, hpℓ, hpb⟩
      have hpa : (x : ℝ) ^ a < (p : ℝ) :=
        (𝒳                                (by exact_mod_cast (show 1 ≤ x by omega)) hbnds.2.1).trans_lt hpℓ
      exact ⟨⟨⟨hp1, hpfl.trans hub_x⟩, hp_pr, hpa, hpb⟩, hpℓ, hpb⟩
    · rintro ⟨⟨hp1, hp_pr, _, hpb⟩, hpℓ, _⟩
      exact ⟨⟨hp1.1, 𝓍            hpb.le⟩, hp_pr, hpℓ, hpb⟩
  · have hu_lt_b : u < b :=
      (gridPt_strictMono hab hN (by have := k.isLt; omega)).trans_eq (gridPt_self a b hN)
    have hlim := deps.harm_Ioc hbnds.1 hbnds.2.2.1
    refine hlim.congr' ?_
    filter_upwards [eventually_ge_atTop 2] with x hx
    have hx_gt1 : (1 : ℝ) < x := by exact_mod_cast (show 1 < x by omega)
    congr 1
    ext p
    simp only [subBand, primeBand, if_neg hlast, 𝒞                , 𝓀             , 𝒦             ]
    have hu_le_x : (x : ℝ) ^ u ≤ (x : ℝ) := by
      have hle : (x : ℝ) ^ u ≤ (x : ℝ) ^ (1 : ℝ) :=
        𝒳                                hx_gt1.le (hu_lt_b.trans hb1).le
      rwa [𝓊            ] at hle
    constructor
    · rintro ⟨⟨hpA, hpB⟩, hp_pr⟩
      have hpℓ : (x : ℝ) ^ ℓ < (p : ℝ) := (𝓜            (by positivity)).mp hpA
      have hpu : (p : ℝ) ≤ (x : ℝ) ^ u := (𝔔                (by positivity)).mp hpB
      have hpa : (x : ℝ) ^ a < (p : ℝ) :=
        (𝒳                                hx_gt1.le hbnds.2.1).trans_lt hpℓ
      have hpb : (p : ℝ) < (x : ℝ) ^ b :=
        hpu.trans_lt (𝓵                                hx_gt1 hu_lt_b)
      have hpx : p ≤ x := by exact_mod_cast hpu.trans hu_le_x
      exact ⟨⟨⟨hp_pr.pos, hpx⟩, hp_pr, hpa, hpb⟩, hpℓ, hpu⟩
    · rintro ⟨⟨_, hp_pr, _, _⟩, hpℓ, hpu⟩
      exact ⟨⟨(𝓜            (by positivity)).mpr hpℓ,
        (𝔔                (by positivity)).mpr hpu⟩, hp_pr⟩

noncomputable def boxProd (a b : ℝ) (N : ℕ) {r : ℕ} (κ : Fin r → Fin N) (x : ℕ) :
    Finset (Fin r → ℕ) :=
  𝓧                fun i => subBand a b N (κ i) x

noncomputable def boxArith (a b : ℝ) (N : ℕ) {r : ℕ} (κ : Fin r → Fin N) (x : ℕ) : ℝ :=
  (∑ q ∈ boxProd a b N κ x,
    (((primeBand a b x).filter (fun p => (∏ i, q i) * p ≤ x)).card : ℝ)) *
      𝒜        (x : ℝ) / (x : ℝ)

noncomputable def boxHarmonic (a b : ℝ) (N : ℕ) {r : ℕ} (κ : Fin r → Fin N) (x : ℕ) : ℝ :=
  ∑ q ∈ boxProd a b N κ x, (1 : ℝ) / (∏ i, (q i : ℝ))

lemma boxHarmonic_eq_prod (a b : ℝ) (N : ℕ) {r : ℕ} (κ : Fin r → Fin N) (x : ℕ) :
    boxHarmonic a b N κ x =
      ∏ i : Fin r, (∑ p ∈ subBand a b N (κ i) x, (1 : ℝ) / (p : ℝ)) := by
  unfold boxHarmonic boxProd
  rw [Đ                   ]
  refine 𝒾                rfl fun q _ => ?_
  simp only [one_div, ē                      ]

lemma tendsto_boxHarmonic {hPNT : PNT_Hyp} (deps : Part12Deps hPNT)
    {a b : ℝ} (ha : 0 < a) (hab : a < b) (hb1 : b < 1) {N : ℕ} (hN : 1 ≤ N)
    {r : ℕ} (κ : Fin r → Fin N) :
    Tendsto (boxHarmonic a b N κ) atTop
      (𝓝 (∏ i : Fin r, 𝒜        (gridPt a b N ((κ i).val + 1) / gridPt a b N (κ i).val))) := by
  have hprod := tendsto_finsetProd (𝒩           : Finset (Fin r)) fun i _ =>
    tendsto_subBand_harmonic deps ha hab hb1 hN (κ i)
  exact hprod.congr fun x => (boxHarmonic_eq_prod a b N κ x).symm

lemma tupleSet_card_eq_sum_boxArith {a b : ℝ} (hab : a < b) {N : ℕ} (hN : 1 ≤ N)
    (r : ℕ) {x : ℕ} (hx : 2 ≤ x) :
    ((tupleSet a b r x).card : ℝ) * 𝒜        (x : ℝ) / (x : ℝ) =
      ∑ κ : Fin r → Fin N, boxArith a b N κ x := by
  -- Step 1: Split `tupleSet a b r x` into `(q : Fin r → ℕ) × (p : ℕ)` via `Fin.snoc`
  let Outer := 𝓧                (fun _ : Fin r => primeBand a b x)
  have hsnoc_card : (tupleSet a b r x).card =
      ∑ q ∈ Outer, ((primeBand a b x).filter (fun p => (∏ i, q i) * p ≤ x)).card := by
    let Pairs := Outer.biUnion fun q =>
      ((primeBand a b x).filter (fun p => (∏ i, q i) * p ≤ x)).map
        ⟨fun p => (q, p), fun _ _ h => (Prod.mk.inj h).2⟩
    have hdisj_pairs : (↑Outer : Set (Fin r → ℕ)).PairwiseDisjoint fun q =>
        ((primeBand a b x).filter (fun p => (∏ i, q i) * p ≤ x)).map
          ⟨fun p => (q, p), fun _ _ h => (Prod.mk.inj h).2⟩ := by
      intro q₁ _ q₂ _ hne
      dsimp [𝓥             ]
      rw [𝓅                   ]
      intro qp h1 h2
      rw [𝔰             ] at h1 h2
      rcases h1 with ⟨_, _, heq1⟩
      rcases h2 with ⟨_, _, heq2⟩
      exact hne (congr_arg Prod.fst (heq1.trans heq2.symm))
    have hcard_pairs : Pairs.card =
        ∑ q ∈ Outer, ((primeBand a b x).filter (fun p => (∏ i, q i) * p ≤ x)).card := by
      rw [𝓭                   hdisj_pairs]
      simp
    rw [← hcard_pairs]
    refine 𝔫               (fun w _ => (Fin.init w, w (Fin.last r))) ?_ ?_ ?_
    · intro w hw
      simp only [tupleSet, 𝒞                , 𝒱                   ] at hw
      have hprod_w : (∏ i : Fin r, Fin.init w i) * w (Fin.last r) = ∏ j : Fin (r + 1), w j :=
        (Fin.prod_univ_castSucc w).symm
      simp only [Pairs, 𝓂                 , 𝔰             ]
      refine ⟨Fin.init w, 𝒱.mpr                    (fun i => hw.1 i.castSucc),
        w (Fin.last r), 𝒞.mpr                 ⟨hw.1 (Fin.last r), hprod_w.le.trans hw.2⟩, rfl⟩
    · intro w₁ _ w₂ _ heq
      have h1 : Fin.init w₁ = Fin.init w₂ := congr_arg Prod.fst heq
      have h2 : w₁ (Fin.last r) = w₂ (Fin.last r) := congr_arg Prod.snd heq
      calc w₁ = Fin.snoc (Fin.init w₁) (w₁ (Fin.last r)) := (Fin.snoc_init_self w₁).symm
        _ = Fin.snoc (Fin.init w₂) (w₂ (Fin.last r)) := by rw [h1, h2]
        _ = w₂ := Fin.snoc_init_self w₂
    · intro qp hqp
      simp only [Pairs, 𝓂                 , 𝔰             ] at hqp
      rcases hqp with ⟨q, hq, p, hp, rfl⟩
      rw [𝒱                   ] at hq
      rw [𝒞                ] at hp
      let w : Fin (r + 1) → ℕ := Fin.snoc q p
      have hw_init : Fin.init w = q := by
        ext i
        simp [w, Fin.init, Fin.snoc_castSucc]
      have hw_last : w (Fin.last r) = p := by simp [w, Fin.snoc_last]
      have hw_prod : (∏ j : Fin (r + 1), w j) = (∏ i : Fin r, q i) * p := by
        rw [Fin.prod_univ_castSucc]
        have : (fun i : Fin r => w i.castSucc) = q := by
          ext i
          simp [w, Fin.snoc_castSucc]
        rw [this, hw_last]
      refine ⟨w, ?_, Prod.ext hw_init hw_last⟩
      simp only [tupleSet, 𝒞                , 𝒱                   ]
      refine ⟨?_, hw_prod.le.trans hp.2⟩
      intro j
      refine Fin.lastCases ?_ ?_ j
      · simpa [w, Fin.snoc_last] using hp.1
      · intro i
        simpa [w, Fin.snoc_castSucc] using hq i
  -- Step 2: Partition `Outer` into `boxProd a b N κ x` over `κ : Fin r → Fin N`
  have hsubBand_part := primeBand_biUnion_subBand hab hN hx
  have hOuter_part : Outer = 𝒩.biUnion           (fun κ : Fin r → Fin N => boxProd a b N κ x) := by
    ext q
    simp only [Outer, boxProd, 𝓂                 , 𝒻              , true_and,
      𝒱                   ]
    constructor
    · intro hq
      have hex : ∀ i : Fin r, ∃ k : Fin N, q i ∈ subBand a b N k x := by
        intro i
        have hmem := hq i
        rw [hsubBand_part.1, 𝓂                 ] at hmem
        rcases hmem with ⟨k, _, hk⟩
        exact ⟨k, hk⟩
      choose κ hκ using hex
      exact ⟨κ, hκ⟩
    · rintro ⟨κ, hκ⟩ i
      exact (𝒞.mp                 (hκ i)).1
  have hOuter_disj : (↑(𝒩           : Finset (Fin r → Fin N)) : Set (Fin r → Fin N)).PairwiseDisjoint
      (fun κ : Fin r → Fin N => boxProd a b N κ x) := by
    intro κ₁ _ κ₂ _ hne
    dsimp [𝓥             ]
    have hex : ∃ i : Fin r, κ₁ i ≠ κ₂ i := by
      by_contra hall
      push Not at hall
      exact hne (funext hall)
    rcases hex with ⟨i, hi⟩
    rw [𝓅                   ]
    intro q hq1 hq2
    rw [boxProd, 𝒱                   ] at hq1 hq2
    exact 𝓅.mp                   
      (hsubBand_part.2 (𝒻               _) (𝒻               _) hi) (hq1 i) (hq2 i)
  rw [hsnoc_card, hOuter_part, ĉ                  hOuter_disj, 𝔩           ,
    𝓖             , 𝓰             ]
  refine 𝒾                rfl fun κ _ => ?_
  simp [boxArith]

/-! ### Elementary Product Oscillation & Boundary Box Counting -/

lemma prod_sub_prod_le {m : ℕ} {f g : Fin m → ℝ} {Δ : ℝ} (hΔ : 0 ≤ Δ)
    (hfg : ∀ j : Fin m, 0 ≤ f j ∧ f j ≤ g j ∧ g j ≤ 1 ∧ g j - f j ≤ Δ) :
    (∏ j : Fin m, g j) - (∏ j : Fin m, f j) ≤ (m : ℝ) * Δ := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Fin.prod_univ_succ, Fin.prod_univ_succ]
    have h0 := hfg 0
    have htail : ∀ j : Fin m, 0 ≤ f j.succ ∧ f j.succ ≤ g j.succ ∧
        g j.succ ≤ 1 ∧ g j.succ - f j.succ ≤ Δ := fun j => hfg j.succ
    have hiht := ih htail
    have hprod_g_le1 : ∏ j : Fin m, g j.succ ≤ 1 :=
      Ē                  (fun j _ => (hfg j.succ).1.trans (hfg j.succ).2.1)
        (fun j _ => (hfg j.succ).2.2.1)
    have hprod_g_nn : 0 ≤ ∏ j : Fin m, g j.succ :=
      𝓓                  fun j _ => (hfg j.succ).1.trans (hfg j.succ).2.1
    have hprod_diff_nn : 0 ≤ (∏ j : Fin m, g j.succ) - (∏ j : Fin m, f j.succ) :=
      sub_nonneg.mpr (𝒷                   (fun j _ => (hfg j.succ).1) fun j _ => (hfg j.succ).2.1)
    calc g 0 * (∏ j : Fin m, g j.succ) - f 0 * (∏ j : Fin m, f j.succ)
        = (g 0 - f 0) * (∏ j : Fin m, g j.succ) +
            f 0 * ((∏ j : Fin m, g j.succ) - (∏ j : Fin m, f j.succ)) := by ring
      _ ≤ Δ * 1 + 1 * ((m : ℝ) * Δ) := by
          refine add_le_add ?_ ?_
          · exact mul_le_mul h0.2.2.2 hprod_g_le1 hprod_g_nn hΔ
          · exact mul_le_mul (h0.2.1.trans h0.2.2.1) hiht hprod_diff_nn zero_le_one
      _ = ((m + 1 : ℕ) : ℝ) * Δ := by push_cast; ring

lemma card_boundary_slice_le (m N : ℕ) (α : ℝ) :
    ((𝒩           : Finset (Fin (m + 1) → Fin N)).filter (fun κ =>
      α ≤ (∑ i : Fin (m + 1), (κ i).val : ℝ) ∧
      (∑ i : Fin (m + 1), (κ i).val : ℝ) ≤ α + ((m + 1 : ℕ) : ℝ))).card ≤
      (m + 2) * N ^ m := by
  let S := (𝒩           : Finset (Fin (m + 1) → Fin N)).filter (fun κ =>
    α ≤ (∑ i : Fin (m + 1), (κ i).val : ℝ) ∧
    (∑ i : Fin (m + 1), (κ i).val : ℝ) ≤ α + ((m + 1 : ℕ) : ℝ))
  have hpart : S ⊆ (𝒩           : Finset (Fin m → Fin N)).biUnion
      (fun κ₀ => S.filter (fun κ => Fin.init κ = κ₀)) := by
    intro κ hκ
    rw [𝓂                 ]
    exact ⟨Fin.init κ, 𝒻               _, 𝒞.mpr                 ⟨hκ, rfl⟩⟩
  calc S.card
      ≤ ((𝒩           : Finset (Fin m → Fin N)).biUnion
          (fun κ₀ => S.filter (fun κ => Fin.init κ = κ₀))).card := 𝒯                   hpart
    _ ≤ ∑ κ₀ ∈ (𝒩           : Finset (Fin m → Fin N)),
          (S.filter (fun κ => Fin.init κ = κ₀)).card := 𝔑                     
    _ ≤ ∑ _κ₀ ∈ (𝒩           : Finset (Fin m → Fin N)), (m + 2) := by
        refine 𝒲                 fun κ₀ _ => ?_
        let Fib := S.filter (fun κ => Fin.init κ = κ₀)
        let LastSet := Fib.image (fun κ => (κ (Fin.last m)).val)
        have hinj_last : 𝔭         (fun κ : Fin (m + 1) → Fin N => (κ (Fin.last m)).val) Fib := by
          intro κ₁ h1 κ₂ h2 heq
          dsimp only at heq
          have hi1 : Fin.init κ₁ = κ₀ := (𝒞.mp                 h1).2
          have hi2 : Fin.init κ₂ = κ₀ := (𝒞.mp                 h2).2
          have hl : κ₁ (Fin.last m) = κ₂ (Fin.last m) := Fin.ext heq
          calc κ₁ = Fin.snoc (Fin.init κ₁) (κ₁ (Fin.last m)) := (Fin.snoc_init_self κ₁).symm
            _ = Fin.snoc κ₀ (κ₂ (Fin.last m)) := by rw [hi1, hl]
            _ = Fin.snoc (Fin.init κ₂) (κ₂ (Fin.last m)) := by rw [hi2]
            _ = κ₂ := Fin.snoc_init_self κ₂
        have hcard_eq : Fib.card = LastSet.card := (𝔃                          hinj_last).symm
        rw [hcard_eq]
        by_cases hne : LastSet.Nonempty
        · let k₀ := LastSet.min' hne
          have hk₀_mem : k₀ ∈ LastSet := Ę               LastSet hne
          let β := α - (∑ j : Fin m, (κ₀ j).val : ℝ)
          have hβ_bounds : ∀ k ∈ LastSet, β ≤ (k : ℝ) ∧ (k : ℝ) ≤ β + ((m + 1 : ℕ) : ℝ) := by
            intro k hk
            rw [𝓩               ] at hk
            rcases hk with ⟨κ, hκ, rfl⟩
            have hκS := (𝒞.mp                 hκ).1
            have hκ_init : Fin.init κ = κ₀ := (𝒞.mp                 hκ).2
            rw [𝒞                ] at hκS
            have hsum_split : (∑ i : Fin (m + 1), (κ i).val : ℝ) =
                (∑ j : Fin m, (κ₀ j).val : ℝ) + ((κ (Fin.last m)).val : ℝ) := by
              have hnat : ∑ i : Fin (m + 1), (κ i).val =
                  (∑ j : Fin m, (Fin.init κ j).val) + (κ (Fin.last m)).val :=
                Fin.sum_univ_castSucc fun i => (κ i).val
              rw [hκ_init] at hnat
              exact_mod_cast hnat
            dsimp [β]
            constructor <;> linarith [hκS.2.1, hκS.2.2, hsum_split]
          have hsub_Icc : LastSet ⊆ 𝒰          k₀ (k₀ + m + 1) := by
            intro k hk
            rw [𝒦             ]
            refine ⟨ę              LastSet k hk, ?_⟩
            have h1 := (hβ_bounds k₀ hk₀_mem).1
            have h2 := (hβ_bounds k hk).2
            push_cast at h2
            have hle_r : (k : ℝ) ≤ ((k₀ + m + 1 : ℕ) : ℝ) := by push_cast; linarith
            exact_mod_cast hle_r
          calc LastSet.card ≤ (𝒰          k₀ (k₀ + m + 1)).card := 𝒯                   hsub_Icc
            _ = m + 2 := by simp; omega
        · rw [𝓴.mp                                hne, 𝔅                ]
          omega
    _ = (m + 2) * N ^ m := by simp [mul_comm]

/-! ### Four-Case Box Estimates & Final Asymptotic Theorem -/

noncomputable def boxLo (a b : ℝ) (N : ℕ) {r : ℕ} (κ : Fin r → Fin N) : ℝ :=
  1 - ∑ i : Fin r, gridPt a b N ((κ i).val + 1)

noncomputable def boxHi (a b : ℝ) (N : ℕ) {r : ℕ} (κ : Fin r → Fin N) : ℝ :=
  1 - ∑ i : Fin r, gridPt a b N (κ i).val

lemma boxHi_sub_boxLo (a b : ℝ) (N : ℕ) {r : ℕ} (κ : Fin r → Fin N) :
    boxHi a b N κ - boxLo a b N κ = (r : ℝ) * mesh a b N := by
  unfold boxHi boxLo
  have hdiff : (∑ i : Fin r, gridPt a b N ((κ i).val + 1)) -
      (∑ i : Fin r, gridPt a b N (κ i).val) = (r : ℝ) * mesh a b N := by
    rw [← 𝓙                     ]
    simp [gridPt_succ_sub]
  linarith

lemma mem_boxSet_coord_bounds {a b : ℝ} (ha : 0 < a) (hab : a < b) {N : ℕ} (hN : 1 ≤ N)
    {r : ℕ} {κ : Fin r → Fin N} {t : Fin r → ℝ} (ht : t ∈ boxSet a b N κ) (i : Fin r) :
    gridPt a b N (κ i).val < t i ∧ t i ≤ gridPt a b N ((κ i).val + 1) ∧
    a < t i ∧ t i < b := by
  have hi : t i ∈ subInterval a b N (κ i) := ht i (𝕍            i)
  have hbnds := gridPt_bounds ha hab hN (κ i)
  have hklt := (κ i).isLt
  unfold subInterval at hi
  split_ifs at hi with hlast
  · have hu_eq : gridPt a b N ((κ i).val + 1) = b := by
      rw [hlast, gridPt_self a b hN]
    have hle_u : t i ≤ gridPt a b N ((κ i).val + 1) := by rw [hu_eq]; exact hi.2.le
    exact ⟨hi.1, hle_u, hbnds.2.1.trans_lt hi.1, hi.2⟩
  · have hu_lt : gridPt a b N ((κ i).val + 1) < b :=
      (gridPt_strictMono hab hN (by omega)).trans_eq (gridPt_self a b hN)
    exact ⟨hi.1, hi.2, hbnds.2.1.trans_lt hi.1, hi.2.trans_lt hu_lt⟩

lemma mem_subBand_rpow_bounds {a b : ℝ} (_hab : a < b) {N : ℕ} (hN : 1 ≤ N)
    (k : Fin N) {x p : ℕ} (_hx : 2 ≤ x) (hp : p ∈ subBand a b N k x) :
    (x : ℝ) ^ (gridPt a b N k.val) < (p : ℝ) ∧
    (p : ℝ) ≤ (x : ℝ) ^ (gridPt a b N (k.val + 1)) := by
  simp only [subBand, 𝒞                ] at hp
  refine ⟨hp.2.1, ?_⟩
  split_ifs at hp with hlast
  · have hu_eq : gridPt a b N (k.val + 1) = b := by
      rw [hlast, gridPt_self a b hN]
    rw [hu_eq]
    exact hp.2.2.le
  · exact hp.2.2

/-- Case 1 (Below `a`): `boxHi ≤ a` implies both integral and arithmetic count are identically 0. -/
lemma box_below_zero {a b : ℝ} (ha : 0 < a) (hab : a < b) {N : ℕ} (hN : 1 ≤ N)
    {r : ℕ} (hr : 1 ≤ r) {κ : Fin r → Fin N} (hU : boxHi a b N κ ≤ a) :
    (∫ u, (boxSet a b N κ).indicator (integrandFn a b r) u) = 0 ∧
    ∀ x : ℕ, 2 ≤ x → boxArith a b N κ x = 0 := by
  constructor
  · have hzero_fn : (boxSet a b N κ).indicator (integrandFn a b r) = fun _ => (0 : ℝ) := by
      ext t
      by_cases ht : t ∈ boxSet a b N κ
      · rw [𝒽                    ht]
        have hsum_gt : ∑ i : Fin r, gridPt a b N (κ i).val < ∑ i : Fin r, t i := by
          refine Ć                 (fun i _ => (mem_boxSet_coord_bounds ha hab hN ht i).1.le) ?_
          exact ⟨⟨0, hr⟩, 𝒻               _, (mem_boxSet_coord_bounds ha hab hN ht ⟨0, hr⟩).1⟩
        have hlast_lt : 1 - ∑ i : Fin r, t i < a := by
          unfold boxHi at hU; linarith
        unfold integrandFn
        dsimp only
        rw [if_neg]
        rintro ⟨_, hal, _⟩
        linarith
      · exact 𝓆                       ht _
    rw [hzero_fn, 𝓸                          ]
  · intro x hx
    unfold boxArith
    have hsum_zero : ∑ q ∈ boxProd a b N κ x,
        (((primeBand a b x).filter (fun p => (∏ i, q i) * p ≤ x)).card : ℝ) = 0 := by
      refine 𝕓                  fun q hq => ?_
      simp only [Nat.cast_eq_zero, 𝕐                  , 𝔣                                ]
      intro p hp
      rw [𝒞                ] at hp
      have hpa : (x : ℝ) ^ a < (p : ℝ) := (𝒞.mp                 hp.1).2.2.1
      rw [boxProd, 𝒱                   ] at hq
      have hq_gt : (x : ℝ) ^ (∑ i : Fin r, gridPt a b N (κ i).val) < ∏ i : Fin r, (q i : ℝ) := by
        have hx_pos : (0 : ℝ) < x := by positivity
        have hrpow_sum : (x : ℝ) ^ (∑ i : Fin r, gridPt a b N (κ i).val) =
            ∏ i : Fin r, (x : ℝ) ^ (gridPt a b N (κ i).val) := by
          clear hr hU hq hp hpa
          induction r with
          | zero => simp
          | succ m ih =>
            rw [Fin.sum_univ_castSucc, 𝔉             hx_pos, Fin.prod_univ_castSucc]
            congr 1
            exact ih (fun j : Fin m => κ j.castSucc)
        rw [hrpow_sum]
        refine 𝕎                   (fun _ _ => by positivity)
          (fun i _ => (mem_subBand_rpow_bounds hab hN (κ i) hx (hq i)).1.le) ?_
        exact ⟨⟨0, hr⟩, 𝒻               _,
          (mem_subBand_rpow_bounds hab hN (κ ⟨0, hr⟩) hx (hq ⟨0, hr⟩)).1⟩
      have hx_pos : (0 : ℝ) < x := by positivity
      have hx_gt1 : (1 : ℝ) < x := by exact_mod_cast (show 1 < x by omega)
      have hprod_gt_x : (x : ℝ) < (∏ i : Fin r, (q i : ℝ)) * (p : ℝ) := by
        have hexp_ge1 : 1 ≤ (∑ i : Fin r, gridPt a b N (κ i).val) + a := by
          unfold boxHi at hU; linarith
        calc (x : ℝ) = (x : ℝ) ^ (1 : ℝ) := (𝓊             _).symm
          _ ≤ (x : ℝ) ^ ((∑ i : Fin r, gridPt a b N (κ i).val) + a) :=
              𝒳                                hx_gt1.le hexp_ge1
          _ = (x : ℝ) ^ (∑ i : Fin r, gridPt a b N (κ i).val) * (x : ℝ) ^ a :=
              𝔉             hx_pos _ _
          _ < (∏ i : Fin r, (q i : ℝ)) * (p : ℝ) :=
              mul_lt_mul'' hq_gt hpa (by positivity) (by positivity)
      have hprod_le_x : (∏ i : Fin r, (q i : ℝ)) * (p : ℝ) ≤ (x : ℝ) := by
        exact_mod_cast hp.2
      linarith
    rw [hsum_zero, zero_mul, zero_div]

lemma rpow_finset_sum {x : ℝ} (hx : 0 < x) {r : ℕ} (f : Fin r → ℝ) :
    x ^ (∑ i : Fin r, f i) = ∏ i : Fin r, x ^ (f i) := by
  induction r with
  | zero => simp
  | succ m ih =>
    rw [Fin.sum_univ_castSucc, 𝔉             hx, Fin.prod_univ_castSucc, ih]

/-- Case 2 (Above `b`): `b < boxLo` implies integral is 0 and `boxArith → 0`. -/
lemma box_above_eventually {hPNT : PNT_Hyp} (deps : Part12Deps hPNT)
    {a b : ℝ} (ha : 0 < a) (hab : a < b) {N : ℕ} (hN : 1 ≤ N)
    {r : ℕ} {κ : Fin r → Fin N} (hL : b < boxLo a b N κ) :
    (∫ u, (boxSet a b N κ).indicator (integrandFn a b r) u) = 0 ∧
    Tendsto (boxArith a b N κ) atTop (𝓝 0) := by
  constructor
  · have hzero_fn : (boxSet a b N κ).indicator (integrandFn a b r) = fun _ => (0 : ℝ) := by
      ext t
      by_cases ht : t ∈ boxSet a b N κ
      · rw [𝒽                    ht]
        have hsum_le : ∑ i : Fin r, t i ≤ ∑ i : Fin r, gridPt a b N ((κ i).val + 1) :=
          𝒲                 fun i _ => (mem_boxSet_coord_bounds ha hab hN ht i).2.1
        have hlast_gt : b < 1 - ∑ i : Fin r, t i := by
          unfold boxLo at hL; linarith
        unfold integrandFn
        dsimp only
        rw [if_neg]
        rintro ⟨_, _, hlb⟩
        linarith
      · exact 𝓆                       ht _
    rw [hzero_fn, 𝓸                          ]
  · let σ := boxLo a b N κ - b
    have hσ : 0 < σ := sub_pos.mpr hL
    have h_lo : (fun _ : ℕ => (0 : ℝ)) ≤ᶠ[atTop] boxArith a b N κ := by
      filter_upwards [eventually_ge_atTop 2] with x hx
      unfold boxArith
      have hlog_nn : 0 ≤ 𝒜        (x : ℝ) := 𝒹               (by exact_mod_cast (show 1 ≤ x by omega))
      positivity
    have h_hi : boxArith a b N κ ≤ᶠ[atTop] (fun x : ℕ => 𝒜        (x : ℝ) / (x : ℝ) ^ σ) := by
      filter_upwards [eventually_ge_atTop 2] with x hx
      have hx_pos : (0 : ℝ) < x := by positivity
      have hlog_nn : 0 ≤ 𝒜        (x : ℝ) := 𝒹               (by exact_mod_cast (show 1 ≤ x by omega))
      have hpb_le : ((primeBand a b x).card : ℝ) ≤ (x : ℝ) ^ b := by
        have hsub : primeBand a b x ⊆ 𝒰          1 ⌊(x : ℝ) ^ b⌋₊ := by
          intro p hp
          simp only [primeBand, 𝒞                , 𝒦             ] at hp ⊢
          exact ⟨hp.1.1, 𝓍            hp.2.2.2.le⟩
        calc ((primeBand a b x).card : ℝ)
            ≤ ((𝒰          1 ⌊(x : ℝ) ^ b⌋₊).card : ℝ) := by exact_mod_cast 𝒯                   hsub
          _ = (⌊(x : ℝ) ^ b⌋₊ : ℝ) := by simp
          _ ≤ (x : ℝ) ^ b := 𝓮            (by positivity)
      have hsb_le : ∀ i : Fin r, ((subBand a b N (κ i) x).card : ℝ) ≤
          (x : ℝ) ^ (gridPt a b N ((κ i).val + 1)) := by
        intro i
        have hsub : subBand a b N (κ i) x ⊆ 𝒰          1 ⌊(x : ℝ) ^ (gridPt a b N ((κ i).val + 1))⌋₊ := by
          intro p hp
          have hpb := (𝒞.mp                 hp).1
          have h1 : 1 ≤ p := (𝒦.mp              (𝒞.mp                 hpb).1).1
          have h2 := (mem_subBand_rpow_bounds hab hN (κ i) hx hp).2
          exact 𝒦.mpr              ⟨h1, 𝓍            h2⟩
        calc ((subBand a b N (κ i) x).card : ℝ)
            ≤ ((𝒰          1 ⌊(x : ℝ) ^ (gridPt a b N ((κ i).val + 1))⌋₊).card : ℝ) := by
              exact_mod_cast 𝒯                   hsub
          _ = (⌊(x : ℝ) ^ (gridPt a b N ((κ i).val + 1))⌋₊ : ℝ) := by simp
          _ ≤ (x : ℝ) ^ (gridPt a b N ((κ i).val + 1)) := 𝓮            (by positivity)
      have hbox_card : ((boxProd a b N κ x).card : ℝ) ≤
          (x : ℝ) ^ (∑ i : Fin r, gridPt a b N ((κ i).val + 1)) := by
        rw [rpow_finset_sum hx_pos]
        have h1 : ((boxProd a b N κ x).card : ℝ) =
            ∏ i : Fin r, ((subBand a b N (κ i) x).card : ℝ) := by
          simp [boxProd]
        rw [h1]
        exact 𝒷                   (fun _ _ => by positivity) fun i _ => hsb_le i
      have hsum_le : (∑ q ∈ boxProd a b N κ x,
          (((primeBand a b x).filter (fun p => (∏ i, q i) * p ≤ x)).card : ℝ)) ≤
          (x : ℝ) ^ (1 - σ) := by
        have hexp_eq : (∑ i : Fin r, gridPt a b N ((κ i).val + 1)) + b = 1 - σ := by
          dsimp [σ, boxLo]; ring
        calc (∑ q ∈ boxProd a b N κ x,
              (((primeBand a b x).filter (fun p => (∏ i, q i) * p ≤ x)).card : ℝ))
            ≤ ∑ _q ∈ boxProd a b N κ x, ((primeBand a b x).card : ℝ) := by
              refine 𝒲                 fun q _ => ?_
              exact_mod_cast 𝒯                   (𝕌                    _ _)
          _ = ((boxProd a b N κ x).card : ℝ) * ((primeBand a b x).card : ℝ) := by simp
          _ ≤ (x : ℝ) ^ (∑ i : Fin r, gridPt a b N ((κ i).val + 1)) * (x : ℝ) ^ b :=
              mul_le_mul hbox_card hpb_le (by positivity) (by positivity)
          _ = (x : ℝ) ^ ((∑ i : Fin r, gridPt a b N ((κ i).val + 1)) + b) :=
              (𝔉             hx_pos _ _).symm
          _ = (x : ℝ) ^ (1 - σ) := by rw [hexp_eq]
      have hrpow_div : (x : ℝ) ^ (1 - σ) / (x : ℝ) = 1 / (x : ℝ) ^ σ := by
        rw [𝓽             hx_pos, 𝓊            ]; field_simp
      unfold boxArith
      calc (∑ q ∈ boxProd a b N κ x,
            (((primeBand a b x).filter (fun p => (∏ i, q i) * p ≤ x)).card : ℝ)) *
              𝒜        (x : ℝ) / (x : ℝ)
          ≤ (x : ℝ) ^ (1 - σ) * 𝒜        (x : ℝ) / (x : ℝ) :=
            div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hsum_le hlog_nn) hx_pos.le
        _ = 𝒜        (x : ℝ) * ((x : ℝ) ^ (1 - σ) / (x : ℝ)) := by ring
        _ = 𝒜        (x : ℝ) / (x : ℝ) ^ σ := by rw [hrpow_div]; ring
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
      (deps.log_div_rpow hσ) h_lo h_hi

/-- Case 3 (Uniform bound for any box, used on Boundary Boxes):
both integral and `boxArith` lie in `[0, (3 / a ^ (r + 1)) * δ ^ r]` eventually. -/
lemma box_bnd_eventually {hPNT : PNT_Hyp} (deps : Part12Deps hPNT)
    {a b : ℝ} (ha : 0 < a) (hab : a < b) (hb1 : b < 1) {N : ℕ} (hN : 1 ≤ N)
    {r : ℕ} (κ : Fin r → Fin N) :
    let δ := mesh a b N
    (0 ≤ ∫ u, (boxSet a b N κ).indicator (integrandFn a b r) u) ∧
    ((∫ u, (boxSet a b N κ).indicator (integrandFn a b r) u) ≤ (a ^ (r + 1))⁻¹ * δ ^ r) ∧
    ∀ᶠ x : ℕ in atTop, 0 ≤ boxArith a b N κ x ∧ boxArith a b N κ x ≤ (3 / a ^ (r + 1)) * δ ^ r := by
  intro δ
  have hδ_pos := mesh_pos hab hN
  have hint : Integrable (integrandFn a b r) volume := integrable_integrandFn ha hab r
  have hbox_meas := measurableSet_boxSet a b N κ
  have hbox_vol : volume (boxSet a b N κ) < ⊤ := by
    rw [(volume_boxSet hab hN κ).1]
    exact 𝔖                    
  have hfn_bounds : ∀ u : Fin r → ℝ,
      0 ≤ (boxSet a b N κ).indicator (integrandFn a b r) u ∧
      (boxSet a b N κ).indicator (integrandFn a b r) u ≤
        (boxSet a b N κ).indicator (fun _ => (a ^ (r + 1))⁻¹) u := by
    intro u
    by_cases hu : u ∈ boxSet a b N κ
    · rw [𝒽                    hu, 𝒽                    hu]
      unfold integrandFn; dsimp only
      split_ifs with h
      · have hprod_ge : a ^ r ≤ ∏ i : Fin r, u i := by
          calc a ^ r = ∏ _i : Fin r, a := by simp
            _ ≤ ∏ i : Fin r, u i := 𝒷                   (fun _ _ => ha.le) fun i _ => (h.1 i).1.le
        have hden : a ^ (r + 1) ≤ (1 - ∑ i, u i) * ∏ i, u i := by
          calc a ^ (r + 1) = a * a ^ r := by ring
            _ ≤ (1 - ∑ i, u i) * ∏ i, u i :=
              mul_le_mul h.2.1.le hprod_ge (pow_nonneg ha.le r) (ha.trans h.2.1).le
        exact ⟨inv_nonneg.mpr ((pow_nonneg ha.le _).trans hden), inv_anti₀ (pow_pos ha _) hden⟩
      · exact ⟨le_rfl, by positivity⟩
    · simp [𝓆                       hu]
  have hint_const : Integrable ((boxSet a b N κ).indicator (fun _ => (a ^ (r + 1))⁻¹)) volume :=
    (𝓋                                      hbox_meas).mpr
      (𝓒                                (hs := hbox_vol.ne))
  have hint_ind : Integrable ((boxSet a b N κ).indicator (integrandFn a b r)) volume :=
    hint.indicator hbox_meas
  have hint_nn : 0 ≤ ∫ u, (boxSet a b N κ).indicator (integrandFn a b r) u :=
    𝕳                             fun u => (hfn_bounds u).1
  have hint_ub : (∫ u, (boxSet a b N κ).indicator (integrandFn a b r) u) ≤ (a ^ (r + 1))⁻¹ * δ ^ r := by
    calc (∫ u, (boxSet a b N κ).indicator (integrandFn a b r) u)
        ≤ ∫ u, (boxSet a b N κ).indicator (fun _ => (a ^ (r + 1))⁻¹) u :=
          𝓹                           hint_ind hint_const fun u => (hfn_bounds u).2
      _ = (a ^ (r + 1))⁻¹ * δ ^ r := integral_box_const hab hN κ _
  refine ⟨hint_nn, hint_ub, ?_⟩
  obtain ⟨N₀, hN₀3, hN₀⟩ := deps.pnt_upper
  let H_lim := ∏ i : Fin r, 𝒜        (gridPt a b N ((κ i).val + 1) / gridPt a b N (κ i).val)
  have hH_le : H_lim ≤ δ ^ r / a ^ r := by
    have h1 : H_lim ≤ ∏ _i : Fin r, (δ / a) := by
      refine 𝒷                   ?_ ?_
      · intro i _
        have hb := gridPt_bounds ha hab hN (κ i)
        exact 𝒹               ((one_le_div hb.1).mpr hb.2.2.1.le)
      · intro i _
        have hb := gridPt_bounds ha hab hN (κ i)
        have hstep := (deps.log_div_bounds hb.1 hb.2.2.1.le).2
        rw [gridPt_succ_sub] at hstep
        exact hstep.trans (div_le_div_of_nonneg_left hδ_pos.le ha hb.2.1)
    calc H_lim ≤ ∏ _i : Fin r, (δ / a) := h1
      _ = δ ^ r / a ^ r := by simp
  have hharm_ev : ∀ᶠ x : ℕ in atTop,
      boxHarmonic a b N κ x ≤ H_lim + (1 / (2 * a ^ r)) * δ ^ r := by
    have hpos_eps : 0 < (1 / (2 * a ^ r)) * δ ^ r := by positivity
    filter_upwards [(Metric.tendsto_nhds.mp (tendsto_boxHarmonic deps ha hab hb1 hN κ)) _ hpos_eps]
      with x hx
    rw [𝓃           , abs_lt] at hx
    linarith [hx.2]
  have hrpow_a : Tendsto (fun x : ℕ => (x : ℝ) ^ a) atTop atTop :=
    (tendsto_rpow_atTop ha).comp tendsto_natCast_atTop_atTop
  filter_upwards [eventually_ge_atTop 3, hrpow_a.eventually (eventually_gt_atTop (N₀ : ℝ)),
      hharm_ev] with x hx3 hxN₀ hharm
  have hx_pos : (0 : ℝ) < x := by positivity
  have hx_gt1 : (1 : ℝ) < x := by exact_mod_cast (show 1 < x by omega)
  have hlogx_pos : 0 < 𝒜        (x : ℝ) := 𝒴            hx_gt1
  constructor
  · unfold boxArith; positivity
  · have hinner_ub : ∀ q ∈ boxProd a b N κ x,
        (((primeBand a b x).filter (fun p => (∏ i, q i) * p ≤ x)).card : ℝ) ≤
          (2 / a) * (x : ℝ) / (𝒜        (x : ℝ) * ∏ i : Fin r, (q i : ℝ)) := by
      intro q hq
      let F := (primeBand a b x).filter (fun p => (∏ i, q i) * p ≤ x)
      by_cases hemp : F.Nonempty
      · rcases hemp with ⟨p₀, hp₀⟩
        rw [𝒞                ] at hp₀
        have hp₀_a : (x : ℝ) ^ a < (p₀ : ℝ) := (𝒞.mp                 hp₀.1).2.2.1
        have hprod_pos : (0 : ℝ) < ∏ i : Fin r, (q i : ℝ) := by
          rw [boxProd, 𝒱                   ] at hq
          refine 𝓛               fun i _ => ?_
          have hp_pr := (𝒞.mp                 (𝒞.mp                 (hq i)).1).2.1
          exact_mod_cast hp_pr.pos
        let Y := (x : ℝ) / (∏ i : Fin r, (q i : ℝ))
        have hp₀_le_Y : (p₀ : ℝ) ≤ Y := by
          dsimp [Y]
          rw [le_div_iff₀ hprod_pos]
          have hnat : (∏ i : Fin r, q i) * p₀ ≤ x := hp₀.2
          have hcast : (∏ i : Fin r, (q i : ℝ)) * (p₀ : ℝ) ≤ (x : ℝ) := by exact_mod_cast hnat
          linarith
        have hY_gt_xa : (x : ℝ) ^ a < Y := hp₀_a.trans_le hp₀_le_Y
        have hN₀_le_flY : N₀ ≤ ⌊Y⌋₊ :=
          𝓍            (hxN₀.le.trans hY_gt_xa.le)
        have hF_sub : F ⊆ (𝒥            (⌊Y⌋₊ + 1)).filter 𝒵         := by
          intro p hp
          rw [𝒞                ] at hp ⊢
          have hp_pr := (𝒞.mp                 hp.1).2.1
          have hp_le_Y : (p : ℝ) ≤ Y := by
            dsimp [Y]
            rw [le_div_iff₀ hprod_pos]
            have hcast : (∏ i : Fin r, (q i : ℝ)) * (p : ℝ) ≤ (x : ℝ) := by exact_mod_cast hp.2
            linarith
          exact ⟨𝓁.mpr                (𝕥                 (𝓍            hp_le_Y)), hp_pr⟩
        have hcard_pi : (F.card : ℝ) ≤ (piNat ⌊Y⌋₊ : ℝ) := by
          exact_mod_cast 𝒯                   hF_sub
        have hpi_ub := hN₀ ⌊Y⌋₊ hN₀_le_flY
        have hflY_le_Y : (⌊Y⌋₊ : ℝ) ≤ Y := 𝓮            (by positivity)
        have hY_gt_N₀ : (3 : ℝ) < Y := (by exact_mod_cast hN₀3 : (3 : ℝ) ≤ N₀).trans_lt (hxN₀.trans hY_gt_xa)
        have hflY_gt1 : (1 : ℝ) < ⌊Y⌋₊ := by
          have := 𝓇                    Y; linarith
        -- Bound `piNat ⌊Y⌋₊` directly using `Y > x^a` and `⌊Y⌋₊ ≥ x^a` (since `p₀ ≤ ⌊Y⌋₊` and `p₀ > x^a`!)
        have hp₀_le_flY : p₀ ≤ ⌊Y⌋₊ := 𝓍            hp₀_le_Y
        have hxa_lt_flY : (x : ℝ) ^ a < (⌊Y⌋₊ : ℝ) :=
          hp₀_a.trans_le (by exact_mod_cast hp₀_le_flY)
        have hlog_flY_gt : a * 𝒜        (x : ℝ) < 𝒜        (⌊Y⌋₊ : ℝ) := by
          have := 𝔯               (by positivity) hxa_lt_flY
          rwa [𝓣             hx_pos] at this
        calc (F.card : ℝ) ≤ (piNat ⌊Y⌋₊ : ℝ) := hcard_pi
          _ ≤ 2 * (⌊Y⌋₊ : ℝ) / 𝒜        (⌊Y⌋₊ : ℝ) := hpi_ub
          _ ≤ 2 * Y / (a * 𝒜        (x : ℝ)) := by
              exact div_le_div₀ (by positivity) (by linarith) (by positivity) hlog_flY_gt.le
          _ = (2 / a) * (x : ℝ) / (𝒜        (x : ℝ) * ∏ i : Fin r, (q i : ℝ)) := by
              dsimp [Y]; field_simp
      · change (F.card : ℝ) ≤ (2 / a) * (x : ℝ) / (𝒜        (x : ℝ) * ∏ i : Fin r, (q i : ℝ))
        rw [𝓴.mp                                hemp, 𝔅                , Nat.cast_zero]
        have hprod_nn : (0 : ℝ) ≤ ∏ i : Fin r, (q i : ℝ) :=
          𝓓                  fun _ _ => 𝔙               _
        positivity
    calc boxArith a b N κ x
        ≤ ((∑ q ∈ boxProd a b N κ x,
            (2 / a) * (x : ℝ) / (𝒜        (x : ℝ) * ∏ i : Fin r, (q i : ℝ))) *
              𝒜        (x : ℝ) / (x : ℝ)) := by
          unfold boxArith
          exact div_le_div_of_nonneg_right
            (mul_le_mul_of_nonneg_right (𝒲                 hinner_ub) hlogx_pos.le) hx_pos.le
      _ = (2 / a) * boxHarmonic a b N κ x := by
          unfold boxHarmonic
          rw [𝓦             , 𝓖             , 𝓰             ]
          refine 𝒾                rfl fun q _ => ?_
          field_simp
      _ ≤ (2 / a) * (H_lim + (1 / (2 * a ^ r)) * δ ^ r) :=
          mul_le_mul_of_nonneg_left hharm (by positivity)
      _ ≤ (2 / a) * (δ ^ r / a ^ r + (1 / (2 * a ^ r)) * δ ^ r) :=
          mul_le_mul_of_nonneg_left (by linarith [hH_le]) (by positivity)
      _ = (3 / a ^ (r + 1)) * δ ^ r := by
          have : a ^ (r + 1) = a * a ^ r := by ring
          rw [this]; field_simp; ring

/-- Case 4 (Interior Good Boxes): `a < boxLo` and `boxHi < b`. -/
lemma box_good_eventually {hPNT : PNT_Hyp} (deps : Part12Deps hPNT)
    {a b : ℝ} (ha : 0 < a) (hab : a < b) (hb1 : b < 1) {N : ℕ} (hN : 1 ≤ N)
    {r : ℕ} (κ : Fin r → Fin N)
    (hL : a < boxLo a b N κ) (hU : boxHi a b N κ < b)
    {η : ℝ} (hη_pos : 0 < η) (hη_le : η ≤ 1 / 4) :
    let δ := mesh a b N
    ∀ᶠ x : ℕ in atTop,
      |boxArith a b N κ x - ∫ u, (boxSet a b N κ).indicator (integrandFn a b r) u| ≤
        (((r + 1 : ℕ) : ℝ) * (r : ℝ) / a ^ (2 * r + 2)) * δ ^ (r + 1) +
          5 * η * (a ^ (r + 1))⁻¹ * δ ^ r := by
  intro δ
  have hδ_pos := mesh_pos hab hN
  let ℓ : Fin r → ℝ := fun i => gridPt a b N (κ i).val
  let u : Fin r → ℝ := fun i => gridPt a b N ((κ i).val + 1)
  let L := boxLo a b N κ
  let U := boxHi a b N κ
  have hL_pos : 0 < L := ha.trans hL
  have hLU : L ≤ U := by
    have := boxHi_sub_boxLo a b N κ
    have : 0 ≤ (r : ℝ) * δ := by positivity
    dsimp [L, U]; linarith
  have hU_pos : 0 < U := hL_pos.trans_le hLU
  have hℓ_pos : ∀ i, 0 < ℓ i := fun i => (gridPt_bounds ha hab hN (κ i)).1
  have hu_pos : ∀ i, 0 < u i := fun i => (hℓ_pos i).trans (gridPt_bounds ha hab hN (κ i)).2.2.1
  let m_val : ℝ := (U * ∏ i : Fin r, u i)⁻¹
  let M_val : ℝ := (L * ∏ i : Fin r, ℓ i)⁻¹
  have hm_nn : 0 ≤ m_val :=
    inv_nonneg.mpr (mul_nonneg hU_pos.le (𝓓                  fun i _ => (hu_pos i).le))
  have hM_le_amax : M_val ≤ (a ^ (r + 1))⁻¹ := by
    dsimp [M_val]
    refine inv_anti₀ (pow_pos ha (r + 1)) ?_
    have hprod_ge : a ^ r ≤ ∏ i : Fin r, ℓ i := by
      calc a ^ r = ∏ _i : Fin r, a := by simp
        _ ≤ ∏ i : Fin r, ℓ i :=
          𝒷                   (fun _ _ => ha.le) fun i _ => (gridPt_bounds ha hab hN (κ i)).2.1
    calc a ^ (r + 1) = a * a ^ r := by ring
      _ ≤ L * ∏ i : Fin r, ℓ i := mul_le_mul hL.le hprod_ge (pow_nonneg ha.le r) hL_pos.le
  -- Bound `M_val - m_val` via `prod_sub_prod_le` on `Fin (r + 1)`
  have hMm_diff : M_val - m_val ≤ (((r + 1 : ℕ) : ℝ) * (r : ℝ) / a ^ (2 * r + 2)) * δ := by
    dsimp [M_val, m_val]
    let f_vec : Fin (r + 1) → ℝ := Fin.cons L ℓ
    let g_vec : Fin (r + 1) → ℝ := Fin.cons U u
    have hprod_f : ∏ j : Fin (r + 1), f_vec j = L * ∏ i : Fin r, ℓ i := Fin.prod_univ_succ f_vec
    have hprod_g : ∏ j : Fin (r + 1), g_vec j = U * ∏ i : Fin r, u i := Fin.prod_univ_succ g_vec
    have hfg_cond : ∀ j : Fin (r + 1),
        0 ≤ f_vec j ∧ f_vec j ≤ g_vec j ∧ g_vec j ≤ 1 ∧ g_vec j - f_vec j ≤ (r : ℝ) * δ := by
      intro j
      refine Fin.cases ?_ ?_ j
      · simp only [f_vec, g_vec, Fin.cons_zero]
        exact ⟨hL_pos.le, hLU, (hU.trans hb1).le, (boxHi_sub_boxLo a b N κ).le⟩
      · intro i
        simp only [f_vec, g_vec, Fin.cons_succ]
        have hb := gridPt_bounds ha hab hN (κ i)
        have hdiff_i : u i - ℓ i = δ := gridPt_succ_sub a b N (κ i).val
        have hle_rδ : δ ≤ (r : ℝ) * δ := by
          by_cases hr0 : r = 0
          · subst hr0; exact Fin.elim0 i
          · have hr1 : (1 : ℝ) ≤ r := by exact_mod_cast 𝓷.mpr                      hr0
            nlinarith
        exact ⟨hb.1.le, hb.2.2.1.le, (hb.2.2.2.trans hb1.le), hdiff_i.le.trans hle_rδ⟩
    have hnum_le := prod_sub_prod_le (by positivity : 0 ≤ (r : ℝ) * δ) hfg_cond
    rw [hprod_g, hprod_f] at hnum_le
    have hden_f : a ^ (r + 1) ≤ L * ∏ i : Fin r, ℓ i := by
      have hp : a ^ r ≤ ∏ i : Fin r, ℓ i := by
        calc a ^ r = ∏ _i : Fin r, a := by simp
          _ ≤ ∏ i : Fin r, ℓ i :=
            𝒷                   (fun _ _ => ha.le) fun i _ => (gridPt_bounds ha hab hN (κ i)).2.1
      calc a ^ (r + 1) = a * a ^ r := by ring
        _ ≤ L * ∏ i : Fin r, ℓ i := mul_le_mul hL.le hp (pow_nonneg ha.le r) hL_pos.le
    have hden_g : a ^ (r + 1) ≤ U * ∏ i : Fin r, u i := by
      refine hden_f.trans (mul_le_mul hLU ?_ (𝓓                  fun i _ => (hℓ_pos i).le) hU_pos.le)
      exact 𝒷                   (fun i _ => (hℓ_pos i).le)
        fun i _ => (gridPt_bounds ha hab hN (κ i)).2.2.1.le
    have hden_prod : a ^ (2 * r + 2) ≤ (L * ∏ i : Fin r, ℓ i) * (U * ∏ i : Fin r, u i) := by
      calc a ^ (2 * r + 2) = a ^ (r + 1) * a ^ (r + 1) := by ring
        _ ≤ (L * ∏ i : Fin r, ℓ i) * (U * ∏ i : Fin r, u i) :=
          mul_le_mul hden_f hden_g (pow_nonneg ha.le _) (le_trans (pow_nonneg ha.le _) hden_f)
    have hpos_f : 0 < L * ∏ i : Fin r, ℓ i := lt_of_lt_of_le (pow_pos ha _) hden_f
    have hpos_g : 0 < U * ∏ i : Fin r, u i := lt_of_lt_of_le (pow_pos ha _) hden_g
    have hsub_inv : (L * ∏ i : Fin r, ℓ i)⁻¹ - (U * ∏ i : Fin r, u i)⁻¹ =
        ((U * ∏ i : Fin r, u i) - (L * ∏ i : Fin r, ℓ i)) /
          ((L * ∏ i : Fin r, ℓ i) * (U * ∏ i : Fin r, u i)) := by
      set Pf := L * ∏ i : Fin r, ℓ i
      set Pg := U * ∏ i : Fin r, u i
      have hf_ne : Pf ≠ 0 := hpos_f.ne'
      have hg_ne : Pg ≠ 0 := hpos_g.ne'
      field_simp
    have hnum_nn : 0 ≤ (U * ∏ i : Fin r, u i) - (L * ∏ i : Fin r, ℓ i) := by
      have : L * ∏ i : Fin r, ℓ i ≤ U * ∏ i : Fin r, u i :=
        mul_le_mul hLU (𝒷                   (fun i _ => (hℓ_pos i).le)
          fun i _ => (gridPt_bounds ha hab hN (κ i)).2.2.1.le)
          (𝓓                  fun i _ => (hℓ_pos i).le) hU_pos.le
      linarith
    rw [hsub_inv]
    calc ((U * ∏ i : Fin r, u i) - (L * ∏ i : Fin r, ℓ i)) /
            ((L * ∏ i : Fin r, ℓ i) * (U * ∏ i : Fin r, u i))
        ≤ (((r + 1 : ℕ) : ℝ) * ((r : ℝ) * δ)) / a ^ (2 * r + 2) :=
          div_le_div₀ (by positivity) hnum_le (pow_pos ha _) hden_prod
      _ = (((r + 1 : ℕ) : ℝ) * (r : ℝ) / a ^ (2 * r + 2)) * δ := by ring
  -- Integral sandwich: `m_val * δ^r ≤ boxInt ≤ M_val * δ^r`
  have hint_sandwich : m_val * δ ^ r ≤ (∫ v, (boxSet a b N κ).indicator (integrandFn a b r) v) ∧
      (∫ v, (boxSet a b N κ).indicator (integrandFn a b r) v) ≤ M_val * δ ^ r := by
    have hmeas := measurableSet_boxSet a b N κ
    have hvol_lt : volume (boxSet a b N κ) < ⊤ := by
      rw [(volume_boxSet hab hN κ).1]; exact 𝔖                    
    have hint_f := (integrable_integrandFn ha hab r).indicator hmeas
    have hint_m : Integrable ((boxSet a b N κ).indicator (fun _ => m_val)) volume :=
      (𝓋                                      hmeas).mpr
        (𝓒                                (hs := hvol_lt.ne))
    have hint_M : Integrable ((boxSet a b N κ).indicator (fun _ => M_val)) volume :=
      (𝓋                                      hmeas).mpr
        (𝓒                                (hs := hvol_lt.ne))
    have hpt : ∀ t : Fin r → ℝ,
        (boxSet a b N κ).indicator (fun _ => m_val) t ≤
          (boxSet a b N κ).indicator (integrandFn a b r) t ∧
        (boxSet a b N κ).indicator (integrandFn a b r) t ≤
          (boxSet a b N κ).indicator (fun _ => M_val) t := by
      intro t
      by_cases ht : t ∈ boxSet a b N κ
      · rw [𝒽                    ht, 𝒽                    ht, 𝒽                    ht]
        have hcb := fun i => mem_boxSet_coord_bounds ha hab hN ht i
        have hsum_lo : ∑ i : Fin r, ℓ i ≤ ∑ i : Fin r, t i :=
          𝒲                 fun i _ => (hcb i).1.le
        have hsum_hi : ∑ i : Fin r, t i ≤ ∑ i : Fin r, u i :=
          𝒲                 fun i _ => (hcb i).2.1
        have hlast_lo : L ≤ 1 - ∑ i : Fin r, t i := by dsimp [L, boxLo]; linarith
        have hlast_hi : 1 - ∑ i : Fin r, t i ≤ U := by dsimp [U, boxHi]; linarith
        -- Wait: for `1 - ∑ t i < b`, note `U < b` and `1 - ∑ t i ≤ U < b`!
        have hcond : (∀ i, a < t i ∧ t i < b) ∧ a < 1 - ∑ i, t i ∧ 1 - ∑ i, t i < b :=
          ⟨fun i => ⟨(hcb i).2.2.1, (hcb i).2.2.2⟩, hL.trans_le hlast_lo, hlast_hi.trans_lt hU⟩
        unfold integrandFn; dsimp only
        rw [if_pos hcond]
        have hprod_lo : ∏ i : Fin r, ℓ i ≤ ∏ i : Fin r, t i :=
          𝒷                   (fun i _ => (hℓ_pos i).le) fun i _ => (hcb i).1.le
        have hprod_hi : ∏ i : Fin r, t i ≤ ∏ i : Fin r, u i :=
          𝒷                   (fun i _ => (hℓ_pos i).le.trans (hcb i).1.le) fun i _ => (hcb i).2.1
        have hpos_L : 0 < L * ∏ i : Fin r, ℓ i := mul_pos hL_pos (𝓛               fun i _ => hℓ_pos i)
        have hpos_t : 0 < (1 - ∑ i, t i) * ∏ i, t i :=
          mul_pos (hL_pos.trans_le hlast_lo) (𝓛               fun i _ => (hℓ_pos i).trans (hcb i).1)
        exact ⟨inv_anti₀ hpos_t (mul_le_mul hlast_hi hprod_hi
            (𝓓                  fun i _ => ((hℓ_pos i).trans (hcb i).1).le) hU_pos.le),
          inv_anti₀ hpos_L (mul_le_mul hlast_lo hprod_lo
            (𝓓                  fun i _ => (hℓ_pos i).le) (hL_pos.trans_le hlast_lo).le)⟩
      · simp [𝓆                       ht]
    exact ⟨(integral_box_const hab hN κ m_val).symm.le.trans
        (𝓹                           hint_m hint_f fun t => (hpt t).1),
      (𝓹                           hint_f hint_M fun t => (hpt t).2).trans
        (integral_box_const hab hN κ M_val).le⟩
  -- Arithmetic sandwich as `x → ∞`
  let H_lim := ∏ i : Fin r, 𝒜        (u i / ℓ i)
  have hH_pos : 0 < H_lim := by
    refine 𝓛               fun i _ => ?_
    have hb := gridPt_bounds ha hab hN (κ i)
    exact 𝒴            ((one_lt_div hb.1).mpr hb.2.2.1)
  have hH_sandwich : δ ^ r / (∏ i : Fin r, u i) ≤ H_lim ∧ H_lim ≤ δ ^ r / (∏ i : Fin r, ℓ i) := by
    have hlo : (∏ i : Fin r, (δ / u i)) ≤ H_lim := by
      refine 𝒷                   (fun i _ => div_nonneg hδ_pos.le (hu_pos i).le) fun i _ => ?_
      have hb := gridPt_bounds ha hab hN (κ i)
      have hs := (deps.log_div_bounds hb.1 hb.2.2.1.le).1
      rwa [gridPt_succ_sub] at hs
    have hhi : H_lim ≤ ∏ i : Fin r, (δ / ℓ i) := by
      refine 𝒷                   (fun i _ => ?_) fun i _ => ?_
      · have hb := gridPt_bounds ha hab hN (κ i)
        exact 𝒹               ((one_le_div hb.1).mpr hb.2.2.1.le)
      · have hb := gridPt_bounds ha hab hN (κ i)
        have hs := (deps.log_div_bounds hb.1 hb.2.2.1.le).2
        rwa [gridPt_succ_sub] at hs
    constructor
    · calc δ ^ r / (∏ i : Fin r, u i)
          = ∏ i : Fin r, (δ / u i) := by simp [𝔸                      ]
        _ ≤ H_lim := hlo
    · calc H_lim ≤ ∏ i : Fin r, (δ / ℓ i) := hhi
        _ = δ ^ r / (∏ i : Fin r, ℓ i) := by simp [𝔸                      ]
  -- PNT threshold for `Y ≥ Y₀`: `(1 - η/2) * (Y / log Y) ≤ piNat ⌊Y⌋₊ ≤ (1 + η) * (Y / log Y)`
  have hpnt_Y : ∀ᶠ Y : ℝ in atTop,
      (1 - η / 2) * (Y / 𝒜        Y) ≤ (piNat ⌊Y⌋₊ : ℝ) ∧
      (piNat ⌊Y⌋₊ : ℝ) ≤ (1 + η) * (Y / 𝒜        Y) := by
    filter_upwards [eventually_gt_atTop (3 : ℝ),
        (Metric.tendsto_nhds.mp deps.pi_floor_div) (η / 2) (by positivity)] with Y hY3 hY
    rw [𝓃           , abs_lt] at hY
    have hscale : 0 < Y / 𝒜        Y := div_pos (by linarith) (𝒴            (by linarith))
    exact ⟨(le_div_iff₀ hscale).mp (by linarith [hY.1]),
      (div_le_iff₀ hscale).mp (by linarith [hY.2, hη_pos])⟩
  rw [𝓏                      ] at hpnt_Y
  obtain ⟨Y₀, hY₀⟩ := hpnt_Y
  have hrpow_L : Tendsto (fun x : ℕ => (x : ℝ) ^ L) atTop atTop :=
    (tendsto_rpow_atTop hL_pos).comp tendsto_natCast_atTop_atTop
  have hsub_xa_zero : Tendsto (fun x : ℕ => 𝒜        (x : ℝ) / (x : ℝ) ^ (L - a)) atTop (𝓝 0) :=
    deps.log_div_rpow (sub_pos.mpr hL)
  have hharm_ev : ∀ᶠ x : ℕ in atTop,
      (1 - η) * H_lim ≤ boxHarmonic a b N κ x ∧ boxHarmonic a b N κ x ≤ (1 + η) * H_lim := by
    have hpos_e : 0 < η * H_lim := mul_pos hη_pos hH_pos
    filter_upwards [(Metric.tendsto_nhds.mp (tendsto_boxHarmonic deps ha hab hb1 hN κ)) _ hpos_e]
      with x hx
    rw [𝓃           , abs_lt] at hx
    exact ⟨by linarith [hx.1], by linarith [hx.2]⟩
  filter_upwards [eventually_ge_atTop 3,
      hrpow_L.eventually (eventually_gt_atTop (max Y₀ 3)),
      (Metric.tendsto_nhds.mp hsub_xa_zero) (η / 2) (by positivity),
      hharm_ev] with x hx3 hxY₀ hxa_small hharm
  rw [𝓃           , sub_zero, abs_lt] at hxa_small
  have hx_pos : (0 : ℝ) < x := by positivity
  have hx_gt1 : (1 : ℝ) < x := by exact_mod_cast (show 1 < x by omega)
  have hlogx_pos : 0 < 𝒜        (x : ℝ) := 𝒴            hx_gt1
  -- Inner prime count bounds for every `q ∈ boxProd a b N κ x`
  have hinner_bounds : ∀ q ∈ boxProd a b N κ x,
      (1 - η) * ((x : ℝ) / (U * 𝒜        (x : ℝ) * ∏ i : Fin r, (q i : ℝ))) ≤
        (((primeBand a b x).filter (fun p => (∏ i, q i) * p ≤ x)).card : ℝ) ∧
      (((primeBand a b x).filter (fun p => (∏ i, q i) * p ≤ x)).card : ℝ) ≤
        (1 + η) * ((x : ℝ) / (L * 𝒜        (x : ℝ) * ∏ i : Fin r, (q i : ℝ))) := by
    intro q hq
    rw [boxProd, 𝒱                   ] at hq
    have hprod_pos : (0 : ℝ) < ∏ i : Fin r, (q i : ℝ) := by
      refine 𝓛               fun i _ => ?_
      have hp_pr := (𝒞.mp                 (𝒞.mp                 (hq i)).1).2.1
      exact_mod_cast hp_pr.pos
    have hprod_lo : (x : ℝ) ^ (∑ i : Fin r, ℓ i) ≤ ∏ i : Fin r, (q i : ℝ) := by
      rw [rpow_finset_sum hx_pos]
      exact 𝒷                   (fun _ _ => by positivity)
        fun i _ => (mem_subBand_rpow_bounds hab hN (κ i) (by omega) (hq i)).1.le
    have hprod_hi : ∏ i : Fin r, (q i : ℝ) ≤ (x : ℝ) ^ (∑ i : Fin r, u i) := by
      rw [rpow_finset_sum hx_pos]
      exact 𝒷                   (fun _ _ => by positivity)
        fun i _ => (mem_subBand_rpow_bounds hab hN (κ i) (by omega) (hq i)).2
    let Y := (x : ℝ) / (∏ i : Fin r, (q i : ℝ))
    have hY_lo : (x : ℝ) ^ L ≤ Y := by
      dsimp [Y, L, boxLo]
      rw [𝓽             hx_pos, 𝓊            ]
      exact div_le_div_of_nonneg_left hx_pos.le hprod_pos hprod_hi
    have hY_hi : Y ≤ (x : ℝ) ^ U := by
      dsimp [Y, U, boxHi]
      rw [𝓽             hx_pos, 𝓊            ]
      exact div_le_div_of_nonneg_left hx_pos.le (by positivity) hprod_lo
    have hY_ge_Y₀ : Y₀ ≤ Y := ((le_max_left Y₀ 3).trans hxY₀.le).trans hY_lo
    have hY_gt3 : (3 : ℝ) < Y := ((le_max_right Y₀ 3).trans_lt hxY₀).trans_le hY_lo
    have hlogY_lo : L * 𝒜        (x : ℝ) ≤ 𝒜        Y := by
      have := 𝓐               (by positivity) hY_lo
      rwa [𝓣             hx_pos] at this
    have hlogY_hi : 𝒜        Y ≤ U * 𝒜        (x : ℝ) := by
      have := 𝓐               (by linarith) hY_hi
      rwa [𝓣             hx_pos] at this
    -- Identify the inner filtered Finset with `(Ioc ⌊x^a⌋₊ ⌊Y⌋₊).filter Nat.Prime`
    have hY_lt_xb : Y < (x : ℝ) ^ b :=
      hY_hi.trans_lt (𝓵                                hx_gt1 hU)
    have hY_le_x : Y ≤ (x : ℝ) :=
      hY_lt_xb.le.trans ((𝒳                                hx_gt1.le hb1.le).trans_eq (𝓊             _))
    have hfilter_eq : (primeBand a b x).filter (fun p => (∏ i, q i) * p ≤ x) =
        (𝒶          ⌊(x : ℝ) ^ a⌋₊ ⌊Y⌋₊).filter 𝒵         := by
      ext p
      simp only [primeBand, 𝒞                , 𝒦             , 𝓀             ]
      constructor
      · rintro ⟨⟨_, hp_pr, hpa, _⟩, hmul⟩
        have hp_le_Y : (p : ℝ) ≤ Y := by
          dsimp [Y]
          rw [le_div_iff₀ hprod_pos]
          have hcast : (∏ i : Fin r, (q i : ℝ)) * (p : ℝ) ≤ (x : ℝ) := by exact_mod_cast hmul
          linarith
        exact ⟨⟨(𝓜            (by positivity)).mpr hpa, 𝓍            hp_le_Y⟩, hp_pr⟩
      · rintro ⟨⟨hpA, hpB⟩, hp_pr⟩
        have hpa : (x : ℝ) ^ a < (p : ℝ) := (𝓜            (by positivity)).mp hpA
        have hp_le_Y : (p : ℝ) ≤ Y := (𝔔                (by linarith)).mp hpB
        have hpb : (p : ℝ) < (x : ℝ) ^ b := hp_le_Y.trans_lt hY_lt_xb
        have hpx : p ≤ x := by exact_mod_cast hp_le_Y.trans hY_le_x
        have hmul : (∏ i, q i) * p ≤ x := by
          have h0 := (le_div_iff₀ hprod_pos).mp hp_le_Y
          have h1 : (∏ i : Fin r, (q i : ℝ)) * (p : ℝ) ≤ (x : ℝ) := by linarith
          exact_mod_cast h1
        exact ⟨⟨⟨hp_pr.pos, hpx⟩, hp_pr, hpa, hpb⟩, hmul⟩
    rw [hfilter_eq]
    have hA_le_B : ⌊(x : ℝ) ^ a⌋₊ ≤ ⌊Y⌋₊ :=
      𝔞              ((𝓵                                hx_gt1 hL).le.trans hY_lo)
    have hcard_diff : (((𝒶          ⌊(x : ℝ) ^ a⌋₊ ⌊Y⌋₊).filter 𝒵        ).card : ℝ) =
        (piNat ⌊Y⌋₊ : ℝ) - (piNat ⌊(x : ℝ) ^ a⌋₊ : ℝ) := by
      have hunion : (𝒥            (⌊Y⌋₊ + 1)).filter 𝒵         =
          (𝒥            (⌊(x : ℝ) ^ a⌋₊ + 1)).filter 𝒵         ∪
            (𝒶          ⌊(x : ℝ) ^ a⌋₊ ⌊Y⌋₊).filter 𝒵         := by
        ext p
        simp only [𝔨               , 𝒞                , 𝓁               , 𝓀             ]
        constructor
        · intro h
          by_cases hp : p ≤ ⌊(x : ℝ) ^ a⌋₊
          · exact Or.inl ⟨by omega, h.2⟩
          · exact Or.inr ⟨⟨by omega, by omega⟩, h.2⟩
        · intro h
          rcases h with h1 | h2
          · exact ⟨by omega, h1.2⟩
          · exact ⟨by omega, h2.2⟩
      have hdisj : Disjoint ((𝒥            (⌊(x : ℝ) ^ a⌋₊ + 1)).filter 𝒵        )
          ((𝒶          ⌊(x : ℝ) ^ a⌋₊ ⌊Y⌋₊).filter 𝒵        ) := by
        rw [𝓅                   ]
        intro p hp1 hp2
        simp only [𝒞                , 𝓁               , 𝓀             ] at hp1 hp2
        omega
      have hcard_u : piNat ⌊Y⌋₊ = piNat ⌊(x : ℝ) ^ a⌋₊ +
          ((𝒶          ⌊(x : ℝ) ^ a⌋₊ ⌊Y⌋₊).filter 𝒵        ).card := by
        unfold piNat
        rw [hunion, ġ                             hdisj]
      have hcast : (piNat ⌊Y⌋₊ : ℝ) = (piNat ⌊(x : ℝ) ^ a⌋₊ : ℝ) +
          (((𝒶          ⌊(x : ℝ) ^ a⌋₊ ⌊Y⌋₊).filter 𝒵        ).card : ℝ) := by
        exact_mod_cast hcard_u
      linarith
    rw [hcard_diff]
    have hpY := hY₀ Y hY_ge_Y₀
    -- Upper bound: `piNat ⌊Y⌋₊ - piNat ⌊x^a⌋₊ ≤ piNat ⌊Y⌋₊ ≤ (1 + η) * Y / (L * log x)`
    refine ⟨?_, ?_⟩
    · -- Lower bound: `piNat ⌊x^a⌋₊ ≤ x^a ≤ (η/2) * (Y / log Y)`
      have hpi_xa_le : (piNat ⌊(x : ℝ) ^ a⌋₊ : ℝ) ≤ (η / 2) * (Y / 𝒜        Y) := by
        have h1 : (piNat ⌊(x : ℝ) ^ a⌋₊ : ℝ) ≤ (x : ℝ) ^ a := by
          have hsub_p : (𝒥            (⌊(x : ℝ) ^ a⌋₊ + 1)).filter 𝒵         ⊆
              𝒰          1 ⌊(x : ℝ) ^ a⌋₊ := by
            intro p hp
            rw [𝒞                , 𝓁               ] at hp
            exact 𝒦.mpr              ⟨hp.2.pos, by omega⟩
          calc (piNat ⌊(x : ℝ) ^ a⌋₊ : ℝ)
              ≤ ((𝒰          1 ⌊(x : ℝ) ^ a⌋₊).card : ℝ) := by
                exact_mod_cast 𝒯                   hsub_p
            _ = (⌊(x : ℝ) ^ a⌋₊ : ℝ) := by simp
            _ ≤ (x : ℝ) ^ a := 𝓮            (by positivity)
        have hlogY_le_logx : 𝒜        Y ≤ 𝒜        (x : ℝ) :=
          𝓐               (by linarith) hY_le_x
        have hxa_div : (x : ℝ) ^ a * 𝒜        Y / Y ≤ 𝒜        (x : ℝ) / (x : ℝ) ^ (L - a) := by
          have hsub_rpow : (x : ℝ) ^ a / (x : ℝ) ^ L = 1 / (x : ℝ) ^ (L - a) := by
            rw [𝓽             hx_pos]; field_simp
          calc (x : ℝ) ^ a * 𝒜        Y / Y
              ≤ (x : ℝ) ^ a * 𝒜        (x : ℝ) / (x : ℝ) ^ L :=
                div_le_div₀ (by positivity)
                  (mul_le_mul_of_nonneg_left hlogY_le_logx (by positivity))
                  (by positivity) hY_lo
            _ = 𝒜        (x : ℝ) * ((x : ℝ) ^ a / (x : ℝ) ^ L) := by ring
            _ = 𝒜        (x : ℝ) / (x : ℝ) ^ (L - a) := by rw [hsub_rpow]; ring
        have hlt_eta : (x : ℝ) ^ a * 𝒜        Y / Y ≤ η / 2 := hxa_div.trans hxa_small.2.le
        have hlogY_pos : 0 < 𝒜        Y := 𝒴            (by linarith)
        have hxa_le : (x : ℝ) ^ a ≤ (η / 2) * (Y / 𝒜        Y) := by
          have := (div_le_iff₀ (by linarith : 0 < Y)).mp hlt_eta
          have := (le_div_iff₀ hlogY_pos).mpr (show (x : ℝ) ^ a * 𝒜        Y ≤ (η / 2) * Y by linarith)
          linarith [show (η / 2) * Y / 𝒜        Y = (η / 2) * (Y / 𝒜        Y) by ring]
        exact h1.trans hxa_le
      have hdiff_ge : (1 - η) * (Y / 𝒜        Y) ≤ (piNat ⌊Y⌋₊ : ℝ) - (piNat ⌊(x : ℝ) ^ a⌋₊ : ℝ) := by
        linarith [hpY.1, hpi_xa_le]
      have hY_div_ge : (x : ℝ) / (U * 𝒜        (x : ℝ) * ∏ i : Fin r, (q i : ℝ)) ≤ Y / 𝒜        Y := by
        have heq_lhs : (x : ℝ) / (U * 𝒜        (x : ℝ) * ∏ i : Fin r, (q i : ℝ)) =
            Y / (U * 𝒜        (x : ℝ)) := by dsimp [Y]; field_simp
        rw [heq_lhs]
        exact div_le_div_of_nonneg_left (by linarith) (𝒴            (by linarith)) hlogY_hi
      exact (mul_le_mul_of_nonneg_left hY_div_ge (by linarith)).trans hdiff_ge
    · have hpi_nn : 0 ≤ (piNat ⌊(x : ℝ) ^ a⌋₊ : ℝ) := by positivity
      have hY_div_le : Y / 𝒜        Y ≤
          (x : ℝ) / (L * 𝒜        (x : ℝ) * ∏ i : Fin r, (q i : ℝ)) := by
        have heq_rhs : (x : ℝ) / (L * 𝒜        (x : ℝ) * ∏ i : Fin r, (q i : ℝ)) =
            Y / (L * 𝒜        (x : ℝ)) := by dsimp [Y]; field_simp
        rw [heq_rhs]
        exact div_le_div_of_nonneg_left (by linarith) (mul_pos hL_pos hlogx_pos) hlogY_lo
      calc (piNat ⌊Y⌋₊ : ℝ) - (piNat ⌊(x : ℝ) ^ a⌋₊ : ℝ)
          ≤ (piNat ⌊Y⌋₊ : ℝ) := sub_le_self _ hpi_nn
        _ ≤ (1 + η) * (Y / 𝒜        Y) := hpY.2
        _ ≤ (1 + η) * ((x : ℝ) / (L * 𝒜        (x : ℝ) * ∏ i : Fin r, (q i : ℝ))) :=
            mul_le_mul_of_nonneg_left hY_div_le (by linarith)
  -- Sum `hinner_bounds` over `q ∈ boxProd a b N κ x`
  have harith_lo : (1 - η) ^ 2 * (m_val * δ ^ r) ≤ boxArith a b N κ x := by
    have hsum_lo : (∑ q ∈ boxProd a b N κ x,
        (1 - η) * ((x : ℝ) / (U * 𝒜        (x : ℝ) * ∏ i : Fin r, (q i : ℝ)))) *
          𝒜        (x : ℝ) / (x : ℝ) = ((1 - η) / U) * boxHarmonic a b N κ x := by
      unfold boxHarmonic
      rw [𝓦             , 𝓖             , 𝓰             ]
      refine 𝒾                rfl fun q _ => ?_
      field_simp
    have h1 : ((1 - η) / U) * boxHarmonic a b N κ x ≤ boxArith a b N κ x := by
      rw [← hsum_lo]
      unfold boxArith
      exact div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_right (𝒲                 fun q hq => (hinner_bounds q hq).1) hlogx_pos.le)
        hx_pos.le
    calc (1 - η) ^ 2 * (m_val * δ ^ r)
        = ((1 - η) / U) * ((1 - η) * (δ ^ r / ∏ i : Fin r, u i)) := by
          dsimp [m_val]; field_simp
      _ ≤ ((1 - η) / U) * ((1 - η) * H_lim) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_left hH_sandwich.1 (by linarith))
            (div_nonneg (by linarith) hU_pos.le)
      _ ≤ ((1 - η) / U) * boxHarmonic a b N κ x :=
          mul_le_mul_of_nonneg_left hharm.1 (div_nonneg (by linarith) hU_pos.le)
      _ ≤ boxArith a b N κ x := h1
  have harith_hi : boxArith a b N κ x ≤ (1 + η) ^ 2 * (M_val * δ ^ r) := by
    have hsum_hi : (∑ q ∈ boxProd a b N κ x,
        (1 + η) * ((x : ℝ) / (L * 𝒜        (x : ℝ) * ∏ i : Fin r, (q i : ℝ)))) *
          𝒜        (x : ℝ) / (x : ℝ) = ((1 + η) / L) * boxHarmonic a b N κ x := by
      unfold boxHarmonic
      rw [𝓦             , 𝓖             , 𝓰             ]
      refine 𝒾                rfl fun q _ => ?_
      field_simp
    have h1 : boxArith a b N κ x ≤ ((1 + η) / L) * boxHarmonic a b N κ x := by
      rw [← hsum_hi]
      unfold boxArith
      exact div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_right (𝒲                 fun q hq => (hinner_bounds q hq).2) hlogx_pos.le)
        hx_pos.le
    calc boxArith a b N κ x
        ≤ ((1 + η) / L) * boxHarmonic a b N κ x := h1
      _ ≤ ((1 + η) / L) * ((1 + η) * H_lim) :=
          mul_le_mul_of_nonneg_left hharm.2 (div_nonneg (by linarith) hL_pos.le)
      _ ≤ ((1 + η) / L) * ((1 + η) * (δ ^ r / ∏ i : Fin r, ℓ i)) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_left hH_sandwich.2 (by linarith))
            (div_nonneg (by linarith) hL_pos.le)
      _ = (1 + η) ^ 2 * (M_val * δ ^ r) := by
          dsimp [M_val]; field_simp
  -- Combine `hint_sandwich` and `harith_lo / harith_hi`!
  have hm_le_M : m_val ≤ M_val := by
    have : m_val * δ ^ r ≤ M_val * δ ^ r := hint_sandwich.1.trans hint_sandwich.2
    exact le_of_mul_le_mul_right this (pow_pos hδ_pos r)
  have h_err_hi : (1 + η) ^ 2 * M_val - m_val ≤ (M_val - m_val) + 5 * η * (a ^ (r + 1))⁻¹ := by
    have hsq : (2 * η + η ^ 2) * M_val ≤ 5 * η * (a ^ (r + 1))⁻¹ := by
      have h2e : 2 * η + η ^ 2 ≤ 5 * η := by nlinarith
      calc (2 * η + η ^ 2) * M_val ≤ (5 * η) * M_val :=
            mul_le_mul_of_nonneg_right h2e (hm_nn.trans hm_le_M)
        _ ≤ 5 * η * (a ^ (r + 1))⁻¹ :=
            mul_le_mul_of_nonneg_left hM_le_amax (by positivity)
    linarith [show (1 + η) ^ 2 * M_val - m_val = (M_val - m_val) + (2 * η + η ^ 2) * M_val by ring]
  have h_err_lo : M_val - (1 - η) ^ 2 * m_val ≤ (M_val - m_val) + 5 * η * (a ^ (r + 1))⁻¹ := by
    have hsq : (2 * η - η ^ 2) * m_val ≤ 5 * η * (a ^ (r + 1))⁻¹ := by
      have h2e : 2 * η - η ^ 2 ≤ 5 * η := by nlinarith
      have hm_amax : m_val ≤ (a ^ (r + 1))⁻¹ := hm_le_M.trans hM_le_amax
      calc (2 * η - η ^ 2) * m_val ≤ (5 * η) * m_val :=
            mul_le_mul_of_nonneg_right h2e hm_nn
        _ ≤ 5 * η * (a ^ (r + 1))⁻¹ :=
            mul_le_mul_of_nonneg_left hm_amax (by positivity)
    linarith [show M_val - (1 - η) ^ 2 * m_val = (M_val - m_val) + (2 * η - η ^ 2) * m_val by ring]
  have habs_le : |boxArith a b N κ x - ∫ v, (boxSet a b N κ).indicator (integrandFn a b r) v| ≤
      ((M_val - m_val) + 5 * η * (a ^ (r + 1))⁻¹) * δ ^ r := by
    rw [abs_le]
    constructor
    · have := mul_le_mul_of_nonneg_right h_err_lo (pow_nonneg hδ_pos.le r)
      linarith [harith_lo, hint_sandwich.2]
    · have := mul_le_mul_of_nonneg_right h_err_hi (pow_nonneg hδ_pos.le r)
      linarith [harith_hi, hint_sandwich.1]
  calc |boxArith a b N κ x - ∫ v, (boxSet a b N κ).indicator (integrandFn a b r) v|
      ≤ (M_val - m_val) * δ ^ r + 5 * η * (a ^ (r + 1))⁻¹ * δ ^ r := by linarith
    _ ≤ ((((r + 1 : ℕ) : ℝ) * (r : ℝ) / a ^ (2 * r + 2)) * δ) * δ ^ r +
          5 * η * (a ^ (r + 1))⁻¹ * δ ^ r := by
        have := mul_le_mul_of_nonneg_right hMm_diff (pow_nonneg hδ_pos.le r)
        linarith
    _ = (((r + 1 : ℕ) : ℝ) * (r : ℝ) / a ^ (2 * r + 2)) * δ ^ (r + 1) +
          5 * η * (a ^ (r + 1))⁻¹ * δ ^ r := by ring

lemma tendsto_tupleSet_pos_case {hPNT : PNT_Hyp} (deps : Part12Deps hPNT)
    {a b : ℝ} (ha : 0 < a) (hab : a < b) (hb1 : b < 1) (m : ℕ) :
    let r := m + 1
    Tendsto (fun x : ℕ =>
      ((tupleSet a b r x).card : ℝ) / ((r + 1).factorial : ℝ) * 𝒜        (x : ℝ) / (x : ℝ))
      atTop (𝓝 (bandCoefficient a b r)) := by
  intro r
  suffices hraw : Tendsto (fun x : ℕ => ((tupleSet a b r x).card : ℝ) * 𝒜        (x : ℝ) / (x : ℝ))
      atTop (𝓝 (rawIntegral a b r)) by
    rw [bandCoefficient_eq_raw]
    have hdiv := hraw.div_const ((r + 1).factorial : ℝ)
    refine hdiv.congr fun x => ?_
    ring
  rw [Metric.tendsto_atTop]
  intro ε hε
  let C_osc : ℝ := ((r + 1 : ℕ) : ℝ) * (r : ℝ) * (b - a) ^ (r + 1) / a ^ (2 * r + 2)
  let C_bnd : ℝ := 6 * ((r + 1 : ℕ) : ℝ) * (b - a) ^ r / a ^ (r + 1)
  have hC_osc_pos : 0 < C_osc := by dsimp [C_osc, r]; positivity
  have hC_bnd_pos : 0 < C_bnd := by dsimp [C_bnd, r]; positivity
  let N : ℕ := max 2 (⌊max (4 * C_osc / ε) (4 * C_bnd / ε)⌋₊ + 1)
  have hN2 : 2 ≤ N := le_max_left _ _
  have hN1 : 1 ≤ N := by omega
  have hN_pos : (0 : ℝ) < N := by positivity
  have hN_gt : max (4 * C_osc / ε) (4 * C_bnd / ε) < (N : ℝ) := by
    have hlt := 𝓇                    (max (4 * C_osc / ε) (4 * C_bnd / ε))
    have hle : (⌊max (4 * C_osc / ε) (4 * C_bnd / ε)⌋₊ + 1 : ℕ) ≤ N := le_max_right _ _
    exact hlt.trans_le (by exact_mod_cast hle)
  have hosc_lt : C_osc / (N : ℝ) < ε / 4 := by
    have h1 : 4 * C_osc / ε < (N : ℝ) := (le_max_left _ _).trans_lt hN_gt
    have h2 : 4 * C_osc < (N : ℝ) * ε := (div_lt_iff₀ hε).mp h1
    rw [div_lt_div_iff₀ hN_pos (by norm_num)]
    linarith
  have hbnd_lt : C_bnd / (N : ℝ) < ε / 4 := by
    have h1 : 4 * C_bnd / ε < (N : ℝ) := (le_max_right _ _).trans_lt hN_gt
    have h2 : 4 * C_bnd < (N : ℝ) * ε := (div_lt_iff₀ hε).mp h1
    rw [div_lt_div_iff₀ hN_pos (by norm_num)]
    linarith
  let δ := mesh a b N
  have hδ_pos : 0 < δ := mesh_pos hab hN1
  let S_eta : ℝ := 1 + 5 * (a ^ (r + 1))⁻¹ * (b - a) ^ r
  have hS_eta_pos : 0 < S_eta := by dsimp [S_eta]; positivity
  let η : ℝ := min (1 / 4) (ε / (4 * S_eta))
  have hη_pos : 0 < η := by positivity
  have hη_le : η ≤ 1 / 4 := min_le_left _ _
  have hη_lt : η * S_eta ≤ ε / 4 := by
    calc η * S_eta ≤ (ε / (4 * S_eta)) * S_eta :=
          mul_le_mul_of_nonneg_right (min_le_right _ _) hS_eta_pos.le
      _ = ε / 4 := by field_simp
  -- Boundary indicator predicate on `κ : Fin r → Fin N`
  let isBnd : (Fin r → Fin N) → Prop := fun κ =>
    (boxLo a b N κ ≤ a ∧ a ≤ boxHi a b N κ) ∨ (boxLo a b N κ ≤ b ∧ b ≤ boxHi a b N κ)
  -- Per-box eventual error bound
  have hbox_ev : ∀ κ : Fin r → Fin N, ∀ᶠ x : ℕ in atTop,
      |boxArith a b N κ x - ∫ u, (boxSet a b N κ).indicator (integrandFn a b r) u| ≤
        (((r + 1 : ℕ) : ℝ) * (r : ℝ) / a ^ (2 * r + 2)) * δ ^ (r + 1) +
        5 * η * (a ^ (r + 1))⁻¹ * δ ^ r +
        η / (N : ℝ) ^ r +
        (if isBnd κ then (3 / a ^ (r + 1)) * δ ^ r else 0) := by
    intro κ
    have hextra_nn : 0 ≤ (((r + 1 : ℕ) : ℝ) * (r : ℝ) / a ^ (2 * r + 2)) * δ ^ (r + 1) +
        5 * η * (a ^ (r + 1))⁻¹ * δ ^ r + η / (N : ℝ) ^ r +
        (if isBnd κ then (3 / a ^ (r + 1)) * δ ^ r else 0) := by
      split_ifs <;> positivity
    by_cases hU_le_a : boxHi a b N κ ≤ a
    · have hb0 := box_below_zero ha hab hN1 (Nat.succ_pos m) hU_le_a
      filter_upwards [eventually_ge_atTop 2] with x hx
      rw [hb0.1, hb0.2 x hx, sub_zero, abs_zero]
      exact hextra_nn
    · have ha_lt_U : a < boxHi a b N κ := lt_of_not_ge hU_le_a
      by_cases hL_le_a : boxLo a b N κ ≤ a
      · have hisBnd : isBnd κ := Or.inl ⟨hL_le_a, ha_lt_U.le⟩
        have hbnd := box_bnd_eventually deps ha hab hb1 hN1 κ
        filter_upwards [hbnd.2.2] with x hx
        rw [if_pos hisBnd]
        have h1 : (a ^ (r + 1))⁻¹ * δ ^ r ≤ (3 / a ^ (r + 1)) * δ ^ r := by
          have : (a ^ (r + 1))⁻¹ = 1 / a ^ (r + 1) := one_div _ |>.symm
          rw [this]
          exact mul_le_mul_of_nonneg_right
            (div_le_div_of_nonneg_right (by norm_num) (by positivity)) (by positivity)
        have habs : |boxArith a b N κ x - ∫ u, (boxSet a b N κ).indicator (integrandFn a b r) u| ≤
            (3 / a ^ (r + 1)) * δ ^ r := by
          rw [abs_le]
          exact ⟨by linarith [hx.1, hbnd.1, hbnd.2.1, h1], by linarith [hx.2, hbnd.1]⟩
        have hrest_nn : 0 ≤ (((r + 1 : ℕ) : ℝ) * (r : ℝ) / a ^ (2 * r + 2)) * δ ^ (r + 1) +
            5 * η * (a ^ (r + 1))⁻¹ * δ ^ r + η / (N : ℝ) ^ r := by positivity
        linarith
      · have ha_lt_L : a < boxLo a b N κ := lt_of_not_ge hL_le_a
        by_cases hU_lt_b : boxHi a b N κ < b
        · have hgood := box_good_eventually deps ha hab hb1 hN1 κ ha_lt_L hU_lt_b hη_pos hη_le
          filter_upwards [hgood] with x hx
          have hrest_nn : 0 ≤ η / (N : ℝ) ^ r +
              (if isBnd κ then (3 / a ^ (r + 1)) * δ ^ r else 0) := by
            split_ifs <;> positivity
          linarith
        · have hb_le_U : b ≤ boxHi a b N κ := le_of_not_gt hU_lt_b
          by_cases hL_le_b : boxLo a b N κ ≤ b
          · have hisBnd : isBnd κ := Or.inr ⟨hL_le_b, hb_le_U⟩
            have hbnd := box_bnd_eventually deps ha hab hb1 hN1 κ
            filter_upwards [hbnd.2.2] with x hx
            rw [if_pos hisBnd]
            have h1 : (a ^ (r + 1))⁻¹ * δ ^ r ≤ (3 / a ^ (r + 1)) * δ ^ r := by
              have : (a ^ (r + 1))⁻¹ = 1 / a ^ (r + 1) := one_div _ |>.symm
              rw [this]
              exact mul_le_mul_of_nonneg_right
                (div_le_div_of_nonneg_right (by norm_num) (by positivity)) (by positivity)
            have habs : |boxArith a b N κ x - ∫ u, (boxSet a b N κ).indicator (integrandFn a b r) u| ≤
                (3 / a ^ (r + 1)) * δ ^ r := by
              rw [abs_le]
              exact ⟨by linarith [hx.1, hbnd.1, hbnd.2.1, h1], by linarith [hx.2, hbnd.1]⟩
            have hrest_nn : 0 ≤ (((r + 1 : ℕ) : ℝ) * (r : ℝ) / a ^ (2 * r + 2)) * δ ^ (r + 1) +
                5 * η * (a ^ (r + 1))⁻¹ * δ ^ r + η / (N : ℝ) ^ r := by positivity
            linarith
          · have hb_lt_L : b < boxLo a b N κ := lt_of_not_ge hL_le_b
            have habv := box_above_eventually deps ha hab hN1 hb_lt_L
            have hpos_e : 0 < η / (N : ℝ) ^ r := by positivity
            filter_upwards [(Metric.tendsto_nhds.mp habv.2) _ hpos_e] with x hx
            rw [𝓃           , sub_zero] at hx
            rw [habv.1, sub_zero]
            have hrest_nn : 0 ≤ (((r + 1 : ℕ) : ℝ) * (r : ℝ) / a ^ (2 * r + 2)) * δ ^ (r + 1) +
                5 * η * (a ^ (r + 1))⁻¹ * δ ^ r +
                (if isBnd κ then (3 / a ^ (r + 1)) * δ ^ r else 0) := by
              split_ifs <;> positivity
            linarith
  -- Bound the number of boundary boxes `isBnd κ` by `2 * (r + 1) * N ^ m`
  have hbnd_card_le : ((𝒩           : Finset (Fin r → Fin N)).filter isBnd).card ≤
      2 * (r + 1) * N ^ m := by
    have hslice : ∀ target : ℝ,
        ((𝒩           : Finset (Fin r → Fin N)).filter
          (fun κ => boxLo a b N κ ≤ target ∧ target ≤ boxHi a b N κ)).card ≤ (r + 1) * N ^ m := by
      intro target
      let α := (1 - (r : ℝ) * a - target) / δ - (r : ℝ)
      have hsub : (𝒩           : Finset (Fin r → Fin N)).filter
            (fun κ => boxLo a b N κ ≤ target ∧ target ≤ boxHi a b N κ) ⊆
          (𝒩           : Finset (Fin (m + 1) → Fin N)).filter (fun κ =>
            α ≤ (∑ i : Fin (m + 1), (κ i).val : ℝ) ∧
            (∑ i : Fin (m + 1), (κ i).val : ℝ) ≤ α + ((m + 1 : ℕ) : ℝ)) := by
        intro κ hκ
        rw [𝒞                ] at hκ ⊢
        refine ⟨𝒻               _, ?_⟩
        have hLo_eq : boxLo a b N κ =
            1 - (r : ℝ) * a - (r : ℝ) * δ - δ * (∑ i : Fin r, (κ i).val : ℝ) := by
          unfold boxLo gridPt
          simp only [𝓯           , 𝓎           , add_mul, one_mul, 𝔏                     ,
            𝓺               , 𝓪               , 𝓨               , nsmul_eq_mul, ← 𝓖             ]
          ring
        have hHi_eq : boxHi a b N κ =
            1 - (r : ℝ) * a - δ * (∑ i : Fin r, (κ i).val : ℝ) := by
          unfold boxHi gridPt
          simp only [𝔏                     , 𝓺               , 𝓪               , 𝓨               ,
            nsmul_eq_mul, ← 𝓖             ]
          ring
        have h1 : 1 - (r : ℝ) * a - target - (r : ℝ) * δ ≤ δ * (∑ i : Fin r, (κ i).val : ℝ) := by
          linarith [hκ.2.1, hLo_eq]
        have h2 : δ * (∑ i : Fin r, (κ i).val : ℝ) ≤ 1 - (r : ℝ) * a - target := by
          linarith [hκ.2.2, hHi_eq]
        have h1' : α ≤ (∑ i : Fin r, (κ i).val : ℝ) := by
          dsimp [α]
          have : (1 - (r : ℝ) * a - target - (r : ℝ) * δ) / δ ≤ (∑ i : Fin r, (κ i).val : ℝ) :=
            (div_le_iff₀ hδ_pos).mpr (by linarith)
          linarith [show (1 - (r : ℝ) * a - target - (r : ℝ) * δ) / δ =
            (1 - (r : ℝ) * a - target) / δ - (r : ℝ) by field_simp]
        have h2' : (∑ i : Fin r, (κ i).val : ℝ) ≤ α + (r : ℝ) := by
          dsimp [α]
          have : (∑ i : Fin r, (κ i).val : ℝ) ≤ (1 - (r : ℝ) * a - target) / δ :=
            (le_div_iff₀ hδ_pos).mpr (by linarith)
          linarith
        exact ⟨h1', h2'⟩
      exact (𝒯                   hsub).trans (card_boundary_slice_le m N α)
    have hunion_sub : (𝒩           : Finset (Fin r → Fin N)).filter isBnd ⊆
        (𝒩.filter           (fun κ => boxLo a b N κ ≤ a ∧ a ≤ boxHi a b N κ)) ∪
        (𝒩.filter           (fun κ => boxLo a b N κ ≤ b ∧ b ≤ boxHi a b N κ)) := by
      intro κ hκ
      rw [𝒞                ] at hκ
      rw [𝔨               , 𝒞                , 𝒞                ]
      exact hκ.2.elim (fun h1 => Or.inl ⟨𝒻               _, h1⟩)
        (fun h2 => Or.inr ⟨𝒻               _, h2⟩)
    calc ((𝒩           : Finset (Fin r → Fin N)).filter isBnd).card
        ≤ ((𝒩.filter           (fun κ => boxLo a b N κ ≤ a ∧ a ≤ boxHi a b N κ)) ∪
            (𝒩.filter           (fun κ => boxLo a b N κ ≤ b ∧ b ≤ boxHi a b N κ))).card :=
          𝒯                   hunion_sub
      _ ≤ (𝒩.filter           (fun κ => boxLo a b N κ ≤ a ∧ a ≤ boxHi a b N κ)).card +
          (𝒩.filter           (fun κ => boxLo a b N κ ≤ b ∧ b ≤ boxHi a b N κ)).card :=
          𝔛                    _ _
      _ ≤ (r + 1) * N ^ m + (r + 1) * N ^ m := Nat.add_le_add (hslice a) (hslice b)
      _ = 2 * (r + 1) * N ^ m := by ring
  -- Combine all `N^r` boxes via `Filter.eventually_all`
  have hall : ∀ᶠ x : ℕ in atTop,
      2 ≤ x ∧ ∀ κ : Fin r → Fin N,
        |boxArith a b N κ x - ∫ u, (boxSet a b N κ).indicator (integrandFn a b r) u| ≤
          (((r + 1 : ℕ) : ℝ) * (r : ℝ) / a ^ (2 * r + 2)) * δ ^ (r + 1) +
          5 * η * (a ^ (r + 1))⁻¹ * δ ^ r +
          η / (N : ℝ) ^ r +
          (if isBnd κ then (3 / a ^ (r + 1)) * δ ^ r else 0) :=
    (eventually_ge_atTop 2).and (ī.mpr                     hbox_ev)
  rw [𝓏                      ] at hall
  obtain ⟨X₀, hX₀⟩ := hall
  refine ⟨X₀, fun x hx => ?_⟩
  rcases hX₀ x hx with ⟨hx2, hboxes⟩
  rw [𝓃           , tupleSet_card_eq_sum_boxArith hab hN1 r hx2,
    rawIntegral_eq_sum_boxes ha hab hN1 r, ← 𝓙                     ]
  have hcard_univ : ((𝒩           : Finset (Fin r → Fin N)).card : ℝ) = (N : ℝ) ^ r := by
    simp
  have hNr_δr : (N : ℝ) ^ r * δ ^ r = (b - a) ^ r := by
    dsimp [δ, mesh]
    rw [div_pow, mul_div_cancel₀ _ (pow_ne_zero r hN_pos.ne')]
  have hNr_δr1 : (N : ℝ) ^ r * δ ^ (r + 1) = (b - a) ^ (r + 1) / (N : ℝ) := by
    calc (N : ℝ) ^ r * δ ^ (r + 1) = ((N : ℝ) ^ r * δ ^ r) * δ := by ring
      _ = (b - a) ^ r * ((b - a) / (N : ℝ)) := by rw [hNr_δr]; rfl
      _ = (b - a) ^ (r + 1) / (N : ℝ) := by ring
  have hNm_δr : (N : ℝ) ^ m * δ ^ r = (b - a) ^ r / (N : ℝ) := by
    have hr_pow : (N : ℝ) ^ r = (N : ℝ) ^ m * (N : ℝ) := by
      dsimp [r]; ring
    calc (N : ℝ) ^ m * δ ^ r = (((N : ℝ) ^ m * (N : ℝ)) * δ ^ r) / (N : ℝ) := by field_simp
      _ = ((N : ℝ) ^ r * δ ^ r) / (N : ℝ) := by rw [hr_pow]
      _ = (b - a) ^ r / (N : ℝ) := by rw [hNr_δr]
  have hsum_bnd : (∑ κ : Fin r → Fin N,
      (if isBnd κ then (3 / a ^ (r + 1)) * δ ^ r else 0)) ≤ C_bnd / (N : ℝ) := by
    rw [← 𝕙                ]
    have hcard_cast : (((𝒩           : Finset (Fin r → Fin N)).filter isBnd).card : ℝ) ≤
        2 * ((r + 1 : ℕ) : ℝ) * (N : ℝ) ^ m := by exact_mod_cast hbnd_card_le
    calc (∑ _κ ∈ 𝒩.filter           isBnd, (3 / a ^ (r + 1)) * δ ^ r)
        = (((𝒩           : Finset (Fin r → Fin N)).filter isBnd).card : ℝ) *
            ((3 / a ^ (r + 1)) * δ ^ r) := by simp
      _ ≤ (2 * ((r + 1 : ℕ) : ℝ) * (N : ℝ) ^ m) * ((3 / a ^ (r + 1)) * δ ^ r) :=
          mul_le_mul_of_nonneg_right hcard_cast (by positivity)
      _ = (6 * ((r + 1 : ℕ) : ℝ) / a ^ (r + 1)) * ((N : ℝ) ^ m * δ ^ r) := by ring
      _ = C_bnd / (N : ℝ) := by rw [hNm_δr]; dsimp [C_bnd]; ring
  have hsum_total : (∑ κ : Fin r → Fin N,
      |boxArith a b N κ x - ∫ u, (boxSet a b N κ).indicator (integrandFn a b r) u|) ≤
      C_osc / (N : ℝ) + η * S_eta + C_bnd / (N : ℝ) := by
    calc (∑ κ : Fin r → Fin N,
          |boxArith a b N κ x - ∫ u, (boxSet a b N κ).indicator (integrandFn a b r) u|)
        ≤ ∑ κ : Fin r → Fin N,
            ((((r + 1 : ℕ) : ℝ) * (r : ℝ) / a ^ (2 * r + 2)) * δ ^ (r + 1) +
            5 * η * (a ^ (r + 1))⁻¹ * δ ^ r +
            η / (N : ℝ) ^ r +
            (if isBnd κ then (3 / a ^ (r + 1)) * δ ^ r else 0)) :=
          𝒲                 fun κ _ => hboxes κ
      _ = (N : ℝ) ^ r * ((((r + 1 : ℕ) : ℝ) * (r : ℝ) / a ^ (2 * r + 2)) * δ ^ (r + 1) +
            5 * η * (a ^ (r + 1))⁻¹ * δ ^ r + η / (N : ℝ) ^ r) +
          ∑ κ : Fin r → Fin N, (if isBnd κ then (3 / a ^ (r + 1)) * δ ^ r else 0) := by
          rw [𝔏                     , 𝓺               , nsmul_eq_mul, hcard_univ]
      _ = (((r + 1 : ℕ) : ℝ) * (r : ℝ) / a ^ (2 * r + 2)) * ((N : ℝ) ^ r * δ ^ (r + 1)) +
            5 * η * (a ^ (r + 1))⁻¹ * ((N : ℝ) ^ r * δ ^ r) +
            (N : ℝ) ^ r * (η / (N : ℝ) ^ r) +
          ∑ κ : Fin r → Fin N, (if isBnd κ then (3 / a ^ (r + 1)) * δ ^ r else 0) := by ring
      _ = C_osc / (N : ℝ) + η * S_eta +
          ∑ κ : Fin r → Fin N, (if isBnd κ then (3 / a ^ (r + 1)) * δ ^ r else 0) := by
          rw [hNr_δr1, hNr_δr, mul_div_cancel₀ _ (pow_ne_zero r hN_pos.ne')]
          dsimp [C_osc, S_eta]; ring
      _ ≤ C_osc / (N : ℝ) + η * S_eta + C_bnd / (N : ℝ) := by linarith [hsum_bnd]
  have habs_sum := ħ                        
    (fun κ : Fin r → Fin N =>
      boxArith a b N κ x - ∫ u, (boxSet a b N κ).indicator (integrandFn a b r) u) 𝒩          
  linarith

lemma tendsto_tupleSet_all {hPNT : PNT_Hyp} (deps : Part12Deps hPNT)
    {a b : ℝ} (ha : 0 < a) (hab : a < b) (hb1 : b < 1) (r : ℕ) :
    Tendsto (fun x : ℕ =>
      ((tupleSet a b r x).card : ℝ) / ((r + 1).factorial : ℝ) * 𝒜        (x : ℝ) / (x : ℝ))
      atTop (𝓝 (bandCoefficient a b r)) := by
  cases r with
  | zero => exact tendsto_tupleSet_zero_case deps hb1
  | succ m => exact tendsto_tupleSet_pos_case deps ha hab hb1 m

end Gem2Mo351757Part3

namespace Gem2Mo351757Final

open Filter Topology Finset BigOperators

private lemma wienerIkehara_impl : Gem2Mo351757PNT.WienerIkeharaHyp := by
  intro f A G hpos hf hcheby hG hG'
  obtain ⟨C, hC⟩ := hcheby
  exact h7_WI.WienerIkeharaTheorem' hpos
    (fun σ' hσ => (hf σ' hσ).congr fun n => h7_WI.nterm_eq_norm_term.symm)
    ⟨C, fun N => by simpa [h7_WI.cumsum, abs_of_nonneg (hpos _)] using hC N⟩ hG hG'

private lemma pnt_impl : Gem2Mo351757Core.PNT_Hyp := by
  have hu1 : IsUnit (0 : ZMod 1) := ⟨1, Subsingleton.elim _ _⟩
  have h_den0 := Gem2Mo351757PNT.pi_from_theta (fun p : ℕ => (p : ZMod 1) = 0) (by positivity)
    (Gem2Mo351757PNT.theta_ap wienerIkehara_impl (q := 1) (r := 0) hu1)
  simpa [Gem2Mo351757Core.PNT_Hyp, Subsingleton.elim _ (0 : ZMod 1)] using h_den0

private lemma deps_impl : Gem2Mo351757Part3.Part12Deps pnt_impl where
  pnt_upper := Gem2Mo351757Core.pnt_upper_eventually pnt_impl
  pi_floor_div := Gem2Mo351757Core.tendsto_pi_floor_div pnt_impl
  harm_Ioc hℓ hℓu := Gem2Mo351757Core.tendsto_prime_harmonic_Ioc pnt_impl hℓ hℓu
  harm_strict hℓ hℓu := Gem2Mo351757Core.tendsto_prime_harmonic_strict_upper pnt_impl hℓ hℓu
  log_div_rpow ha := Gem2Mo351757Part2.tendsto_log_div_rpow_zero ha
  log_div_bounds hx hxy := Gem2Mo351757Core.sub_div_le_log_div_le hx hxy

end Gem2Mo351757Final

theorem OMA.solution : type_of% @OMA.S_mo_351757.main := by
  refine ⟨Gem2Mo351757Core.conjunct1_proof, ?_⟩
  intro a b ha hab hb1 d
  exact Gem2Mo351757Part2.tendsto_bandCount_from_tuples ha hab hb1 d
    (fun r _ => Gem2Mo351757Part3.tendsto_tupleSet_all Gem2Mo351757Final.deps_impl ha hab hb1 r)
