import OMAStatements.S_oeis_a337066
open Complex renaming cpow_def_of_ne_zero → 𝓱,norm_exp → 𝔔,ofReal_log → 𝕷,re → Ę,ofReal_mul → ę,norm_ofNat → Ě,norm_natCast_cpow_of_pos → ě,norm_mul → Ĝ,norm_div → ĝ,ext_iff → Ğ,exp_sub → ğ,exp_add → Ġ,cpow_add → ġ
open Filter renaming eventually_atTop → 𝕝,Tendsto → 𝖑,atTop → ō
open Finset renaming mem_filter → 𝒞,range → 𝒥,disjoint_left → 𝒲,sum_le_sum → 𝒳,Ioc → 𝒵,card_le_card → 𝒶,sum_congr → 𝒷,Icc → 𝒹,mem_Ioc → 𝒻,mem_insert_of_mem → 𝒽,mem_Icc → 𝒾,sum_const → 𝓀,mem_range → 𝓂,prod_pos → 𝓅,mem_union → 𝓆,mul_sum → 𝓈,card_union_le → 𝓉,sum_le_sum_of_subset_of_nonneg → 𝓋,card_le_card_of_injOn → 𝓌,mem_singleton → 𝓐,sum_insert → 𝓓,sum_sub_distrib → 𝓔,mem_insert_self → 𝓖,mem_image → 𝓘,mem_insert → 𝓙,induction_on → 𝓛,mem_union_right → 𝓜,mem_sdiff → 𝓠,mem_union_left → 𝓣,sum_filter → 𝓦,mem_powerset → 𝓪,mem_erase → 𝓫,Ico → 𝓮,prod_insert → 𝓯,mem_sigma → 𝓵,prod_inv_distrib → 𝓽,sum_add_distrib → 𝓿,prod_dvd_prod_of_subset → 𝔃,sum_singleton → 𝔄,card_insert_of_notMem → 𝔈,sum_sigma → 𝔙,sum_image → 𝔚,sum_empty → 𝔛,sum_comm → 𝔢,card_pos → 𝔣,prod_le_prod_of_subset_of_le_one → 𝔦,univ → 𝔧,mem_Ico → 𝔨,filter_subset → 𝔩,card_filter_add_card_filter_not → 𝔪,prod_subtype → 𝔬,sum_nonneg' → 𝔰,sum_nonneg → 𝔷,prod_const → 𝔸,prod_congr → 𝔹,not_subset → 𝔾,mem_inter → 𝕌,mem_univ → 𝕓,sum_range_by_parts → 𝕗,abs_sum_le_sum_abs → 𝕘,prod_mul_distrib → 𝕚,mem_image_of_mem → 𝕛,sum_neg_distrib → 𝕣,singleton_union → 𝕤,dvd_prod_of_mem → 𝕥,card_biUnion_le → 𝕦,sum_range_succ → 𝕪,sum_range_add → 𝕰,range_add_one → 𝕱,card_powerset → 𝕲,prod_le_prod → 𝕵,prod_eq_zero → 𝕶,prod_nonneg → 𝕺,prod_eq_one → 𝕻,mem_biUnion → 𝕼,range_zero → 𝖀,sum_union → 𝖅,sum_sdiff → 𝖆,range_one → 𝖇,sum_pow' → 𝖌,prod_add → 𝖍,sum_mul → 𝖐,sum_range_sub' → Ĥ,sum_range_sub → ĥ,sum_range_one → Ħ,sum_fiberwise_of_maps_to → ħ,sum_erase_add → Ĩ,sum_Ico_eq_sum_range → ĩ,subset_empty → Ī,singleton_injective → ī,single_le_sum → Ĭ,range_eq_Ico → ĭ,prod_univ_sum → Į,prod_subset → į,prod_sdiff → İ,prod_one_add → ı,prod_le_prod' → Ĳ,prod_le_one → ĳ,prod_filter_mul_prod_filter_not → Ĵ,pred_card_le_card_erase → ĵ,powerset_insert → Ķ,one_lt_card → ķ,not_nonempty_iff_eq_empty → ĸ,notMem_of_mem_powerset_of_notMem → Ĺ,notMem_erase → ĺ,mem_singleton_self → Ļ,mem_map → ļ,le_sup → Ľ,insert_sdiff_of_notMem → ľ,insert_sdiff_insert → Ŀ,insert_erase → ŀ,inf_insert → Ł,inclusion_exclusion_card_inf_compl → ł,erase_subset → Ń,erase_insert → ń,eq_empty_iff_forall_notMem → Ņ,card_singleton → ņ,card_range → Ň,card_map → ň,card_insert_le → ŉ,card_image_le → Ŋ,abs_prod → ŋ,Ico_disjoint_Ico_consecutive → Ō
open Fintype renaming piFinset → 𝕃,mem_piFinset → 𝕩
open Function renaming support → 𝒿,uncurry → 𝔶,comp_apply → 𝕨,support_subset_iff → č,support_mul → Ď,support_comp_eq → ď,mem_support → Đ,iterate_succ → đ,iterate_one → Ē,HasFiniteSupport → ē
open List renaming le_sum_of_mem → 𝓏,getD_append_right → 𝔁,getD_append → 𝔞,length_singleton → 𝕴,length_append → 𝖄
open MeasureTheory renaming integral_integral_swap → Ă,integral_indicator → ă,integral_eq_zero_of_ae → Ą,integral_deriv_smul_comp_Ioi → ą,integral_Ici_eq_integral_Ioi → Ć
open Nat renaming dvd_of_mem_primeFactors → 𝒢,primesLE → 𝒦,prime_of_mem_primeFactors → 𝒩,mem_primeFactors → 𝒪,le_of_dvd → 𝒯,mul_le_mul_left → 𝒴,prime_of_mem_primesLE → 𝒸,mul_le_mul_right → 𝓁,mul_pos → 𝓃,primeFactors_mul → 𝓊,exists_prime_and_dvd → 𝓍,dvd_gcd → 𝓑,mem_primesLE → 𝓒,Prime → 𝓚,mul_lt_mul_of_pos_right → 𝓡,exists_infinite_primes → 𝓥,prod_primeFactors_dvd → 𝓧,disjoint_primeFactors → 𝓨,pow_le_pow_left → 𝓬,lt_of_not_ge → 𝓭,mul_comm → 𝓰,find_spec → 𝓲,zero_lt_of_lt → 𝓴,Coprime → 𝓶,lt_floor_add_one → 𝓷,cast_one → 𝓹,cast_prod → 𝓼,card_multiples → 𝓾,find_min → 𝔂,le_max_right → 𝔇,exists_eq_succ_of_ne_zero → 𝔉,le_max_left → 𝔊,cast_nonneg → 𝔍,pos_iff_ne_zero → 𝔏,lt_or_ge → 𝔐,sub_add_cancel → 𝔑,coprime_primes → 𝔒,primeFactors_prime_pow → 𝔓,succ_le_of_lt → 𝔘,find → 𝔟,le_induction → 𝔡,gcd_pos_of_pos_left → 𝔤,prod_primeFactors_pow_factorization → 𝔭,le_succ → 𝔮,ceil_lt_add_one → 𝔴,pos_of_ne_zero → 𝕀,eq_or_lt_of_le → 𝕁,add_sub_cancel → 𝕂,sub_self → 𝕍,sInf_mem → 𝕎,cast_add → 𝕏,lt_succ_of_le → 𝕐,gcd_dvd_right → 𝕒,gcd_dvd_left → 𝕕,div_add_mod → 𝕖,mul_le_mul → 𝕙,nonempty_primeFactors → 𝕠,lt_of_mul_lt_mul_left → 𝕡,eq_of_mul_eq_mul_left → 𝕢,le_of_mem_primesLE → 𝕳,sInf_le → 𝕽,mul_one → 𝕾,add_le_add_right → 𝕿,div_mul_le_self → 𝖂,add_le_add_left → 𝖃,mod_lt → 𝖈,floor_le_floor → 𝖊,div_mul_cancel → 𝖋,primesLE_succ → 𝖏,le_floor_iff → 𝖓,mul_ne_zero → 𝖕,lt_pow_self → 𝖖,div_le_self → 𝖗,cast_ofNat → 𝖚,add_le_add → 𝖛,prime_two → 𝖜,find_min' → 𝖝,le_floor → 𝖟,floor_le → Ā,cast_pow → ā,one_mul → ĉ,le_ceil → Ċ,ceil_le → ċ
open Nat.Coprime renaming coprime_dvd_right → 𝔱,coprime_dvd_left → 𝔵
open Real renaming log → 𝒜,log_le_log → 𝒬,log_le_sub_one_of_pos → 𝒰,tendsto_log_atTop → 𝒱,sqrt → 𝓇,log_pos → 𝓎,log_nonneg → 𝓗,rpow_le_rpow_of_exponent_le → 𝓩,rpow_natCast → 𝓳,norm_eq_abs → 𝓸,rpow_mul → 𝓺,log_pow → 𝔀,rpow_one → 𝔅,log_mul → 𝔎,exp_log → 𝔥,sqrt_pos_of_pos → 𝔫,hasDerivAt_log → 𝔯,rpow_neg → 𝔲,log_sqrt → 𝔳,rpow_lt_one_of_one_lt_of_neg → 𝕄,sq_sqrt → 𝕆,rpow_le_rpow → 𝕊,rpow_add → 𝕞,log_prod → 𝕟,log_natCast_nonneg → 𝕧,log_inv → 𝕫,log_div → 𝕬,dist_eq → 𝕭,tendsto_exp_atTop → 𝕯,rpow_pos_of_pos → 𝕸,finsetProd_rpow → 𝕹,fourier_deriv → 𝖁,exp_monotone → 𝖉,rpow_nonneg → 𝖎,exp → 𝖔,sqrt_pos → 𝖘,log_rpow → 𝖙,zero_lt_one → Ŏ,zero_at_infty_fourier → ŏ,tsum_le_of_sum_range_le → Ő,tendsto_exp_atBot → ő,summable_nat_pow_inv → Œ,sqrt_sq → œ,sqrt_mul → Ŕ,sqrt_le_sqrt → ŕ,rpow_le_rpow_of_nonpos → Ŗ,rpow_def_of_pos → ŗ,one_le_rpow → ř,norm_natCast → Ś,mul_rpow → ś,log_zero → Ŝ,isLittleO_log_id_atTop → ŝ,hasDerivAt_exp → Ş,fourier_real_eq_integral_exp_smul → ş,fourier_real_eq → Š,fourier_eq' → š
open Set renaming EqOn → 𝓻,mem_Ici → 𝔖,mem_ofPred_eq → 𝔗,indicator → 𝔜,InjOn → 𝕔,Ioc_subset_Icc_self → 𝕮,mem_Iic → ć,mem_Icc → Ĉ


/-!
The analytic and exchange core is taken from proofs/oeis-a338059.lean
on the Left to Solve main branch (pull request 171318, by ariseintelligence).

The analytic input is adapted from PrimeNumberTheoremAnd v4.33.1, commit
55270df807213fc3584523d09e0311d7dc073ff5, under the Apache 2.0 license.
https://github.com/AlexKontorovich/PrimeNumberTheoremAnd/tree/55270df807213fc3584523d09e0311d7dc073ff5
Copyright The PrimeNumberTheoremAnd contributors.

The exchange argument follows Nathan Myles Nichols, Surjectivity of the Enots–Wolley Sequence.
https://arxiv.org/abs/2609.18054v5

The new bridge identifies Extendable, terms and A336957 with the greedy table
and characterizes occurrence. Its continuation construction is adapted from
the same owner's oeis-a337645 Bridge.lean (Nichols Lemma 2.1).
-/

namespace OMA.S_oeis_a337066



-- PrimeNumberTheoremAnd/Mathlib/Analysis/SpecialFunctions/Log/Basic.lean
section

open Filter Real

/-- log^b x / x^a goes to zero at infinity if a is positive. -/
theorem tendsto_pow_log_div_pow_atTop (a : ℝ) (b : ℝ) (ha : 0 < a) :
    𝖑              (fun x ↦ log x ^ b / x^a) ō            (nhds 0) := by
  apply Asymptotics.isLittleO_iff_tendsto' _|>.mp <| isLittleO_log_rpow_rpow_atTop _ ha
  filter_upwards [eventually_gt_atTop 0] with x hx
  intro h
  rw [rpow_eq_zero hx.le ha.ne.symm] at h
  exfalso
  linarith

end

-- PrimeNumberTheoremAnd/Sobolev.lean
section

open Real Complex MeasureTheory Filter Topology BoundedContinuousFunction SchwartzMap  BigOperators
open scoped ContDiff

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {n : ℕ}

structure CS (n : ℕ) (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] where
  toFun : ℝ → E
  h1 : ContDiff ℝ n toFun
  h2 : HasCompactSupport toFun

structure trunc extends (CS 2 ℝ) where
  h3 : (Set.Icc (-1) (1)).indicator 1 ≤ toFun
  h4 : toFun ≤ 𝔜             (Set.Ioo (-2) (2)) 1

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

private theorem equal_of_pointwise {f g : CS n E} (h : ∀ x, f x = g x) : f = g := by
  cases f with
  | mk f _ _ =>
    cases g with
    | mk g _ _ =>
      have same : f = g := funext h
      subst g
      rfl

lemma deriv_smul {f : CS (n + 1) E} : (R • f).deriv = R • f.deriv := by
  apply equal_of_pointwise
  intro x
  exact (f.hasDerivAt x |>.const_smul R).deriv

noncomputable def scale (g : CS n E) (R : ℝ) : CS n E := by
  by_cases h : R = 0
  · exact ⟨0, contDiff_const, by simp [HasCompactSupport, tsupport]⟩
  · refine ⟨fun x => funscale g R x, ?_, ?_⟩
    · exact g.h1.comp (contDiff_const_smul R⁻¹)
    · exact g.h2.comp_smul (inv_ne_zero h)

lemma deriv_scale {f : CS (n + 1) E} : (f.scale R).deriv = R⁻¹ • f.deriv.scale R := by
  apply equal_of_pointwise
  intro v
  by_cases hR : R = 0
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

  -- Definitions
  let f' := f.deriv
  let f'' := f'.deriv
  let g' := (g : CS 2 ℝ).deriv
  let g'' := g'.deriv
  let h R v := 1 - g.scale R v
  let h' R := - (g.scale R).deriv
  let h'' R := - (g.scale R).deriv.deriv

  -- Properties of h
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

  -- Proof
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
      · refine (norm_add_le _ _).trans ?_ ; apply add_le_add <;> simp only [Ĝ               ,
        Ě                 , norm_real, norm_eq_abs] <;> gcongr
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

end

-- PrimeNumberTheoremAnd/Fourier.lean
section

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

noncomputable def e (u : ℝ) : ℝ →ᵇ ℂ where
  toFun v := 𝐞 (-v * u)
  map_bounded' :=
    ⟨2, fun x y => (dist_le_norm_add_norm _ _).trans (by simp [Circle.norm_coe, one_add_one_eq_two])⟩

@[simp] lemma e_apply (u : ℝ) (v : ℝ) : e u v = 𝐞 (-v * u) := rfl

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
  simp [f.hf, l1, add_mul, 𝖁                  f.hf' l5 f.hf'', 𝖁                  f.hf l4 f.hf']
  field_simp [pi_ne_zero] ; ring_nf ; simp

@[simp] lemma deriv_ofReal : deriv ofReal = fun _ => 1 := by
  ext x ; exact ((hasDerivAt_id x).ofReal_comp).deriv

end

-- PrimeNumberTheoremAnd/Defs.lean
section

open ArithmeticFunction hiding log
open Nat hiding log
open Finset Topology
open BigOperators Filter Real Classical Asymptotics
open MeasureTheory intervalIntegral
open scoped ArithmeticFunction.Moebius
open scoped ArithmeticFunction.Omega Chebyshev

noncomputable def M (x : ℝ) : ℝ :=
  ∑ n ∈ Iic ⌊x⌋₊, (μ n : ℝ)

open Classical in
noncomputable def pi (x : ℝ) : ℝ :=
  Nat.primeCounting ⌊x⌋₊

noncomputable def pi_star (x : ℝ) : ℝ :=
  ∑' (k : ℕ), pi (x ^ (1 / (k + 1 : ℝ))) / (k + 1 : ℝ)

noncomputable def Li (x : ℝ) : ℝ := ∫ t in 2..x, 1 / log t

noncomputable def Eψ (x : ℝ) : ℝ := |ψ x - x| / x

noncomputable def admissible_bound (A B C R : ℝ) (x : ℝ) :=
  A * (log x / R) ^ B * exp (-C * (log x / R) ^ ((1 : ℝ) / (2 : ℝ)))

def Eψ.bound (ε x₀ : ℝ) : Prop := ∀ x ≥ x₀, Eψ x ≤ ε

noncomputable def Eπ (x : ℝ) : ℝ :=
  |pi x - Li x| / (x / log x)

noncomputable def Eπ_star (x : ℝ) : ℝ :=
  |pi_star x - Li x| / (x / log x)

def Eπ.bound (ε x₀ : ℝ) : Prop := ∀ x ≥ x₀, Eπ x ≤ ε

def Eπ_star.bound (ε x₀ : ℝ) : Prop :=
  ∀ x ≥ x₀, Eπ_star x ≤ ε

lemma admissible_bound.mono
    (A B C R : ℝ) (hA : 0 < A) (hB : 0 < B)
    (hC : 0 < C) (hR : 0 < R) :
    AntitoneOn (admissible_bound A B C R)
      (Set.Ici (exp (R * (2 * B / C) ^ 2))) := by
  intro a ha b _ hab
  simp only [admissible_bound, mul_assoc]
  have hua : (2 * B / C) ^ 2 ≤ log a / R := by
    rw [le_div_iff₀ hR, mul_comm ((2 * B / C) ^ 2), ← log_exp (R * (2 * B / C) ^ 2)]
    exact log_le_log (exp_pos _) (𝔖.mp           ha)
  have huab : log a / R ≤ log b / R :=
    div_le_div_of_nonneg_right
      (log_le_log ((exp_pos _).trans_le (𝔖.mp           ha)) hab) hR.le
  have hua₀ : 0 < log a / R :=
    lt_of_lt_of_le (by positivity) hua
  apply mul_le_mul_of_nonneg_left _ hA.le
  rw [rpow_def_of_pos (hua₀.trans_le huab), rpow_def_of_pos hua₀,
    ← exp_add, ← exp_add, exp_le_exp]
  let sa := (log a / R) ^ ((1 : ℝ) / 2)
  let sb := (log b / R) ^ ((1 : ℝ) / 2)
  rw [show log (log b / R) = 2 * log sb from by
      grind [log_rpow (hua₀.trans_le huab) ((1 : ℝ) / 2)],
    show log (log a / R) = 2 * log sa from by
      grind [log_rpow hua₀ ((1 : ℝ) / 2)]]
  have hsab : sa ≤ sb :=
    rpow_le_rpow (le_trans (by positivity) hua) huab (by positivity)
  have : 2 * B / C ≤ sa := by
    rw [show (2 * B / C : ℝ) = ((2 * B / C) ^ 2) ^ ((1 : ℝ) / 2) from by
      rw [← rpow_natCast _ 2, ← rpow_mul (by positivity)]
      norm_num [rpow_one]]
    exact rpow_le_rpow (by positivity) hua (by positivity)
  suffices h : AntitoneOn (fun t ↦ 2 * B * log t - C * t) (Set.Ici (2 * B / C)) by
    grind [h (𝔖.mpr           this) (𝔖.mpr           (this.trans hsab)) hsab]
  apply antitoneOn_of_deriv_nonpos (convex_Ici _)
  · exact ((continuousOn_const.mul (continuousOn_log.mono fun t ht ↦
        ne_of_gt ((div_pos (by positivity) hC).trans_le ht))).sub
      (continuousOn_const.mul continuousOn_id))
  · intro t ht
    rw [interior_Ici] at ht
    exact (((hasDerivAt_log ((div_pos (by positivity) hC).trans ht).ne').const_mul _).sub
      ((hasDerivAt_id t).const_mul C)).differentiableAt.differentiableWithinAt
  · intro t ht
    rw [interior_Ici] at ht
    have hdt : HasDerivAt (fun t ↦ 2 * B * log t - C * t) (2 * B * t⁻¹ - C * 1) t :=
      ((hasDerivAt_log ((div_pos (by positivity) hC).trans ht).ne').const_mul _).sub
        ((hasDerivAt_id t).const_mul C)
    rw [hdt.deriv, mul_one, sub_nonpos, ← div_eq_mul_inv,
      div_le_iff₀ ((div_pos (by positivity) hC).trans ht)]
    linarith [(div_lt_iff₀ hC).mp ht, mul_comm C t]

end

section

open Filter Asymptotics

theorem isBigO_natCast {E : Type*} [Norm E] {f g : ℝ → E} (h : f =O[atTop] g) :
    (fun n : ℕ => f n) =O[atTop] fun n : ℕ => g n :=
  h.comp_tendsto tendsto_natCast_atTop_atTop

end

-- PrimeNumberTheoremAnd/SmoothExistence.lean
section

open MeasureTheory Set Real
open scoped ContDiff

lemma smooth_urysohn_support_Ioo {a b c d : ℝ} (h1 : a < b) (h3 : c < d) :
    ∃ Ψ : ℝ → ℝ, (ContDiff ℝ ∞ Ψ) ∧ (HasCompactSupport Ψ) ∧
    𝔜             (Set.Icc b c) 1 ≤ Ψ ∧ Ψ ≤ 𝔜             (Set.Ioo a d) 1 ∧
    (𝒿                Ψ = Set.Ioo a d) := by
  have := exists_contMDiff_zero_iff_one_iff_of_isClosed (n := ⊤)
    (modelWithCornersSelf ℝ ℝ) (s := Set.Iic a ∪ Set.Ici d) (t := Set.Icc b c)
    (IsClosed.union isClosed_Iic isClosed_Ici) isClosed_Icc
    (by
      simp_rw [Set.disjoint_union_left, Set.disjoint_iff, Set.subset_def,
        Set.mem_inter_iff, ć          , Ĉ          , Set.mem_empty_iff_false,
        and_imp, imp_false, not_le, 𝔖          ]
      constructor <;> intros <;> linarith)
  obtain ⟨Ψ, hΨSmooth, hΨrange, hΨ0, hΨ1⟩ := this
  simp only [Set.mem_union, ć          , 𝔖          , Ĉ          ] at *
  use Ψ
  simp only [range_subset_iff, mem_Icc] at hΨrange
  refine ⟨ContMDiff.contDiff hΨSmooth, ?_, ?_, ?_, ?_⟩
  · apply HasCompactSupport.of_support_subset_isCompact (K := Set.Icc a d) isCompact_Icc
    simp only [č                          , ne_eq, mem_Icc, ← hΨ0, not_or]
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
    simp only [Đ                   , ne_eq, mem_Ioo, ← hΨ0, not_or, not_le]


end

-- PrimeNumberTheoremAnd/Wiener.lean
section

-- note: the opening of ArithmeticFunction introduces a notation σ that seems
-- impossible to hide, and hence parameters that are traditionally called σ will
-- have to be called σ' instead in this file.

open Real BigOperators ArithmeticFunction MeasureTheory Filter Set FourierTransform LSeries
  Asymptotics SchwartzMap
open Complex hiding log
open scoped Topology
open scoped ContDiff
open scoped ComplexConjugate

variable {n : ℕ} {A a b c d u x y t σ' : ℝ} {ψ Ψ : ℝ → ℂ} {F G : ℂ → ℂ} {f : ℕ → ℂ} {𝕜 : Type}
  [RCLike 𝕜]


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
  simp_rw [ENNReal.tsum_coe_ne_top_iff_summable_coe, ← norm_toNNReal]
  norm_cast
  apply Summable.toNNReal
  convert hf σ' hσ with i
  simp [nterm_eq_norm_term]

instance instMeasurableSpace : MeasurableSpace Circle :=
  inferInstanceAs <| MeasurableSpace <| Subtype _
instance instBorelSpace : BorelSpace Circle :=
  inferInstanceAs <| BorelSpace <| Subtype (· ∈ Metric.sphere (0 : ℂ) 1)

-- TODO - add to mathlib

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
      have l1 : 0 < (n : ℝ) := by simpa using 𝔏.mpr                   hn
      have l2 : (x : ℂ) ≠ 0 := by simp [hx.ne.symm]
      have l3 : (n : ℂ) ≠ 0 := by simp [hn]
      rw [ŗ                    l1, 𝓱                           l2, 𝓱                           l3]
      push_cast
      simp_rw [← ğ              ]
      congr 1
      rw [first_fourier_aux2a, 𝕬            l1.ne.symm hx.ne.symm]
      push_cast
      rw [𝕷                  hx.le]
      ring
    _ = _ := by simp ; group

lemma first_fourier (hf : ∀ (σ' : ℝ), 1 < σ' → Summable (nterm f σ'))
    (hsupp : Integrable ψ) (hx : 0 < x) (hσ : 1 < σ') :
    ∑' n : ℕ, term f σ' n * (𝓕 (ψ : ℝ → ℂ) (1 / (2 * π) * log (n / x))) =
    ∫ t : ℝ, LSeries f (σ' + t * I) * ψ t * x ^ (t * I) := by

  calc
    _ = ∑' n, term f σ' n * ∫ (v : ℝ), 𝐞 (-(v * ((1 : ℝ) /
        ((2 : ℝ) * π) * 𝒜        (n / x)))) • ψ v := by
      simp only [Real.fourier_eq]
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
            simp [ENNReal.tsum_mul_right, enorm_eq_nnnorm]
          _ ≠ ⊤ := ENNReal.mul_ne_top (hf_coe1 hf hσ)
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
    Integrable (𝔶                fun (u : ℝ) (a : ℝ) ↦ ((rexp (-u * (σ' - 1))) : ℂ) •
    (𝐞 (Multiplicative.ofAdd (-(a * (u / (2 * π))))) : ℂ) • ψ a) ν := by
  intro ν
  constructor
  · apply Measurable.aestronglyMeasurable
    -- `Multiplicative.ofAdd x` is definitionally `x`; unfold it by `change` since `fun_prop`
    -- does not see through it.
    change Measurable (𝔶                fun (u : ℝ) (a : ℝ) ↦ ((rexp (-u * (σ' - 1))) : ℂ) •
      (𝐞 (-(a * (u / (2 * π)))) : ℂ) • ψ a)
    simp only [neg_mul, ofReal_exp, ofReal_neg, ofReal_mul, ofReal_sub, ofReal_one, smul_eq_mul]
    fun_prop
  · let f1 : ℝ → ENNReal := fun a1 ↦ ‖cexp (-(↑a1 * (↑σ' - 1)))‖ₑ
    let f2 : ℝ → ENNReal := fun a2 ↦ ‖ψ a2‖ₑ
    suffices ∫⁻ (a : ℝ × ℝ), f1 a.1 * f2 a.2 ∂ν < ⊤ by
      simpa [hasFiniteIntegral_iff_enorm, enorm_eq_nnnorm, 𝔶               ]
    refine (lintegral_prod_mul ?_ ?_).trans_lt ?_ <;> try fun_prop
    exact ENNReal.mul_lt_top (second_fourier_integrable_aux1a hσ).2 hsupp.2

lemma second_fourier_integrable_aux2 (hσ : 1 < σ') :
    IntegrableOn (fun (u : ℝ) ↦ cexp ((1 - ↑σ' - ↑t * I) * ↑u)) (Ioi (-𝒜        x)) := by
  refine (integrable_norm_iff (Measurable.aestronglyMeasurable <| by fun_prop)).mp ?_
  suffices IntegrableOn (fun a ↦ rexp (-(σ' - 1) * a)) (Ioi (-x.log)) _ by simpa [𝔔               ]
  apply exp_neg_integrableOn_Ioi
  linarith

lemma second_fourier_aux (hx : 0 < x) :
    -(cexp (-((1 - ↑σ' - ↑t * I) * ↑(𝒜        x))) / (1 - ↑σ' - ↑t * I)) =
    ↑(x ^ (σ' - 1)) * (↑σ' + ↑t * I - 1)⁻¹ * ↑x ^ (↑t * I) := by
  calc
    _ = cexp (↑(𝒜        x) * ((↑σ' - 1) + ↑t * I)) * (↑σ' + ↑t * I - 1)⁻¹ := by
      rw [← div_neg]; ring_nf
    _ = (x ^ ((↑σ' - 1) + ↑t * I)) * (↑σ' + ↑t * I - 1)⁻¹ := by
      rw [𝓱                           (ofReal_ne_zero.mpr (ne_of_gt hx)), 𝕷                  hx.le]
    _ = (x ^ ((σ' : ℂ) - 1)) * (x ^ (↑t * I)) * (↑σ' + ↑t * I - 1)⁻¹ := by
      rw [ġ                _ _ (ofReal_ne_zero.mpr (ne_of_gt hx))]
    _ = _ := by rw [ofReal_cpow hx.le]; push_cast; ring

lemma second_fourier (hcont : Measurable ψ) (hsupp : Integrable ψ)
    {x σ' : ℝ} (hx : 0 < x) (hσ : 1 < σ') :
    ∫ u in Ici (-log x), 𝖔        (-u * (σ' - 1)) * 𝓕 (ψ : ℝ → ℂ) (u / (2 * π)) =
    (x^(σ' - 1) : ℝ) * ∫ t, (1 / (σ' + t * I - 1)) * ψ t * x^(t * I) ∂ volume := by

  conv in ↑(rexp _) * _ => { rw [Š                   , ← smul_eq_mul, ← integral_smul] }
  rw [Ă                                   ]
  swap
  · exact second_fourier_integrable_aux1 hcont hsupp hσ
  rw [← integral_const_mul]
  congr 1
  ext t
  conv_lhs =>
    simp only [Circle.smul_def, Real.fourierChar_apply, smul_eq_mul, ← mul_assoc, integral_mul_const]
  rw [fun (a b d : ℂ) ↦ show a * (b * (ψ t) * d) = (a * b * d) * ψ t by ring]
  congr 1
  push_cast
  simp_rw [← Ġ              ]
  have (u : ℝ) :
      -↑u * (↑σ' - 1) + 2 * ↑π * -(↑t * (↑u / (2 * ↑π))) * I = (1 - σ' - t * I) * u := calc
    _ = -↑u * (↑σ' - 1) + (2 * ↑π) / (2 * ↑π) * -(↑t * ↑u) * I := by ring
    _ = -↑u * (↑σ' - 1) + 1 * -(↑t * ↑u) * I := by rw [div_self (by norm_num)]
    _ = _ := by ring
  simp_rw [this]
  let c : ℂ := (1 - ↑σ' - ↑t * I)
  have : c ≠ 0 := by simp [Ğ              , c, sub_ne_zero.mpr hσ.ne]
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
    apply 𝖑.div_const             
    suffices Tendsto (· * (1 - σ')) atTop atBot by simpa [𝔔               , mul_comm (1 - σ'), c]
    exact Tendsto.atTop_mul_const_of_neg (by linarith) fun ⦃s⦄ h ↦ h
  rw [integral_Ici_eq_integral_Ioi,
    integral_Ioi_of_hasDerivAt_of_tendsto' hderiv (second_fourier_integrable_aux2 hσ) hf]
  simpa [f, f'] using second_fourier_aux hx


lemma one_add_sq_pos (u : ℝ) : 0 < 1 + u ^ 2 := zero_lt_one.trans_le (by simpa using sq_nonneg u)

lemma decay_bounds_key (f : W21) (u : ℝ) : ‖𝓕 (f : ℝ → ℂ) u‖ ≤ ‖f‖ * (1 + u ^ 2)⁻¹ := by
  have l1 : 0 < 1 + u ^ 2 := one_add_sq_pos _
  have l2 : 1 + u ^ 2 = ‖(1 : ℂ) + u ^ 2‖ := by
    norm_cast ; simp only [𝓸               , abs_eq_self.2 l1.le]
  have l3 : ‖1 / ((4 : ℂ) * ↑π ^ 2)‖ ≤ (4 * π ^ 2)⁻¹ := by simp
  have key := fourierIntegral_self_add_deriv_deriv f u
  simp only [đ                     _ 1, Ē                   , 𝕨                  ] at key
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
  have l2 : AEStronglyMeasurable (fun u ↦ 𝓕 (ψ : ℝ → ℂ) (u / c)) volume :=
    ((continuous_FourierIntegral ψ).comp (continuous_id.div_const c)).aestronglyMeasurable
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
        ě                                (𝕀                  h)]
  exact continuous_tsum l1 hf (fun n x => le_of_eq (l2 n x))

-- Here compact support is used but perhaps it is not necessary
lemma limiting_fourier_aux (hG' : 𝓻        G (fun s ↦ LSeries f s - A / (s - 1)) {s | 1 < s.re})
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
    intro h ; have := congr_arg Ę          h ; simp at this ; linarith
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

/- `nnabla` is the backward difference `u n - u (n+1)`; kept alongside `nabla`
   for summation-by-parts identities that prefer that orientation. -/
def nnabla [Sub E] (u : α → E) (n : α) : E := u n - u (n + 1)

def shift (u : α → E) (n : α) : E := u (n + 1)

@[simp] lemma cumsum_zero [AddCommMonoid E] {u : ℕ → E} : cumsum u 0 = 0 := by simp [cumsum]

lemma cumsum_succ [AddCommMonoid E] {u : ℕ → E} (n : ℕ) :
    cumsum u (n + 1) = cumsum u n + u n := by
  simp [cumsum, 𝕪                    ]

@[simp] lemma nabla_cumsum [AddCommGroup E] {u : ℕ → E} : nabla (cumsum u) = u := by
  ext n ; simp [nabla, cumsum, 𝕱                   ]

lemma neg_cumsum [AddCommGroup E] {u : ℕ → E} : -(cumsum u) = cumsum (-u) :=
  funext (fun n => by simp [cumsum])

lemma cumsum_nonneg {u : ℕ → ℝ} (hu : 0 ≤ u) : 0 ≤ cumsum u :=
  fun _ => 𝔷                 (fun i _ => hu i)

omit [Sub α] in
lemma neg_nabla [Ring E] {u : α → E} : -(nabla u) = nnabla u := by ext n ; simp [nabla, nnabla]

omit [Sub α] in
@[simp] lemma nabla_mul [Ring E] {u : α → E} {c : E} : nabla (fun n => c * u n) = c • nabla u := by
  ext n ; simp [nabla, mul_sub]

omit [Sub α] in
@[simp] lemma nnabla_mul [Ring E] {u : α → E} {c : E} :
    nnabla (fun n => c * u n) = c • nnabla u := by
  ext n ; simp [nnabla, mul_sub]

end nabla

lemma sum_shift_front {E : Type*} [Ring E] {u : ℕ → E} {n : ℕ} :
    cumsum u (n + 1) = u 0 + cumsum (shift u) n := by
  simp_rw [add_comm n, cumsum, 𝕰                   , Ħ                   , add_comm 1] ; rfl

lemma sum_shift_back {E : Type*} [Ring E] {u : ℕ → E} {n : ℕ} :
    cumsum u (n + 1) = cumsum u n + u n := by
  simp [cumsum, 𝕱                   , add_comm]

lemma summation_by_parts {E : Type*} [Ring E] {a A b : ℕ → E} (ha : a = nabla A) {n : ℕ} :
    cumsum (a * b) (n + 1) = A (n + 1) * b n - A 0 * b 0 -
    cumsum (shift A * fun i => (b (i + 1) - b i)) n := by
  have l1 : ∑ x ∈ 𝒥            (n + 1), A (x + 1) * b x = ∑ x ∈ 𝒥            n,
      A (x + 1) * b x + A (n + 1) * b n :=
    sum_shift_back
  have l2 : ∑ x ∈ 𝒥            (n + 1), A x * b x = A 0 * b 0 + ∑ x ∈ 𝒥            n,
      A (x + 1) * b (x + 1) :=
    sum_shift_front
  simp only [cumsum, ha, Pi.mul_apply, nabla, sub_mul, 𝓔                     , l1, l2, shift,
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

lemma eventuallyEq_summable {u v : ℕ → ℝ} (h : u =ᶠ[atTop] v) (hu : Summable v) :
    Summable u :=
  summable_of_isBigO_nat hu h.isBigO

lemma summable_congr_ae {u v : ℕ → ℝ} (huv : u =ᶠ[atTop] v) : Summable u ↔ Summable v := by
  constructor <;> intro h <;> first | exact eventuallyEq_summable huv.symm h | exact eventuallyEq_summable huv h

lemma boundedAtFilter_add_const {u : ℕ → ℝ} {c : ℝ} :
    BoundedAtFilter atTop (fun n => u n + c) ↔ BoundedAtFilter atTop u := by
  have : u = fun n => (u n + c) + (-c) := by ext n ; ring
  simp only [BoundedAtFilter]
  constructor <;> intro h
  on_goal 1 => rw [this]
  all_goals { exact h.add (const_boundedAtFilter _ _) }

lemma boundedAtFilter_comp_add {u : ℕ → ℝ} {N : ℕ} :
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
    ext n ; simp_rw [cumsum, add_comm _ N, 𝕰                   ] ; ring
  rw [← summable_nat_add_iff N, summable_iff_bounded (fun n => hu _ <| Nat.le_add_left N n), e2]
  simp_rw [sub_eq_add_neg, boundedAtFilter_add_const, boundedAtFilter_comp_add]

lemma bounded_of_shift {u : ℕ → ℝ} (h : BoundedAtFilter atTop (shift u)) :
    BoundedAtFilter atTop u := by
  simp only [BoundedAtFilter, isBigO_iff, eventually_atTop] at h ⊢
  obtain ⟨C, N, hC⟩ := h
  refine ⟨C, N + 1, fun n hn => ?_⟩
  simp only [shift] at hC
  have r1 : n - 1 ≥ N := Nat.le_sub_one_of_lt hn
  have r2 : n - 1 + 1 = n := 𝔑                  (by omega)
  simpa [r2] using hC (n - 1) r1

lemma dirichlet_test' {a b : ℕ → ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hAb : BoundedAtFilter atTop (shift (cumsum a) * b)) (hbb : ∀ᶠ n in atTop, b (n + 1) ≤ b n)
    (h : Summable (shift (cumsum a) * nnabla b)) : Summable (a * b) := by
  have l1 : ∀ᶠ n in atTop, 0 ≤ (shift (cumsum a) * nnabla b) n := by
    filter_upwards [hbb] with n hb
    exact mul_nonneg (by simpa [shift] using! 𝔰                  ha) (sub_nonneg.mpr hb)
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
    exact (summable_congr_ae this).mpr <| (Œ.mpr                         one_lt_two).mul_right _
  have l5 : ∀ᶠ k in atTop, v (2 ^ k) = u (2 ^ k) :=
    l3.comp_tendsto <| tendsto_pow_atTop_atTop_of_one_lt Nat.le.refl
  filter_upwards [l5, l8] with k l5 l8
  simp only [l5, mul_inv_rev, ā           , 𝖚             , log_pow, u]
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
  simpa [abs_eq_self.mpr l2, abs_eq_self.mpr l3, 𝔀           ] using
    𝒬               (by linarith) l1

lemma isBigO_log_mul_add {a : ℝ} (ha : 0 < a) (b : ℝ) :
    𝒜        =O[atTop] (fun x => 𝒜        (a * x + b)) := by
  convert! (log_mul_add_isBigO_log (b := -b / a) (inv_pos.mpr ha)).comp_tendsto
    (tendsto_mul_add_atTop (b := b) ha) using 1
  ext x
  simp only [𝕨                  ]
  congr
  field_simp
  simp

lemma log_isbigo_log_div {d : ℝ} (hb : 0 < d) :
    (fun n ↦ 𝒜        n) =O[atTop] (fun n ↦ 𝒜        (n / d)) := by
  convert isBigO_log_mul_add (inv_pos.mpr hb) 0 using 1; simp only [add_zero]; field_simp

lemma isBigO_add_isLittleO_right {f g : ℝ → ℝ} (h : g =o[atTop] f) :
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

lemma isBigO_sq {α : Type*} [Preorder α] {f g : α → ℝ} (h : f =O[atTop] g) :
    (fun n ↦ f n ^ 2) =O[atTop] (fun n => g n ^ 2) := by
  simpa [pow_two] using h.mul h

lemma log_sq_isbigo_mul {a b : ℝ} (hb : 0 < b) :
    (fun x ↦ 𝒜        x ^ 2) =O[atTop] (fun x ↦ a + 𝒜        (x / b) ^ 2) := by
  apply (isBigO_sq (log_isbigo_log_div hb)).trans ; simp_rw [add_comm a]
  refine isBigO_add_isLittleO_right <| isLittleO_const_of_tendsto_atTop _ ?_
  exact (tendsto_pow_atTop two_ne_zero).comp <|
    tendsto_log_atTop.comp <| tendsto_id.atTop_div_const hb

theorem log_add_div_isBigO_log (a : ℝ) {b : ℝ} (hb : 0 < b) :
    (fun x ↦ 𝒜        ((x + a) / b)) =O[atTop] fun x ↦ 𝒜        x := by
  convert log_mul_add_isBigO_log (inv_pos.mpr hb) (a / b) using 3 ; ring

lemma log_add_one_sub_log_le {x : ℝ} (hx : 0 < x) : nabla 𝒜        x ≤ x⁻¹ := by
  have l1 : ContinuousOn 𝒜        (Icc x (x + 1)) := by
    apply continuousOn_log.mono ; intro t ⟨h1, _⟩ ; simp ; linarith
  have l2 t (ht : t ∈ Ioo x (x + 1)) : HasDerivAt 𝒜        t⁻¹ t :=
    𝔯                   (by linarith [ht.1])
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
  have l3 := isBigO_sq (log_add_div_isBigO_log 1 hb)
  have l4 : (fun x => 𝒜        ((x + 1) / b) + 𝒜        (x / b)) =O[atTop] 𝒜        := by
    simpa using (log_add_div_isBigO_log _ hb).add (log_add_div_isBigO_log 0 hb)
  have e2 : (fun x : ℝ => x * (𝒜        x * (1 / x))) =ᶠ[atTop] 𝒜        := by
    filter_upwards [eventually_ge_atTop 1] with x hx using by field_simp
  have l5 : (fun n ↦ n * (𝒜        n * (1 / n))) =O[atTop] (fun n ↦ (𝒜        n) ^ 2) :=
    e2.trans_isBigO
      (by simpa using! (isLittleO_mul_add_sq 1 0).isBigO.comp_tendsto 𝒱                     )

  simp_rw [l1, _root_.sq_sub_sq]
  exact ((l2.add l3).add (isBigO_refl (·) atTop |>.mul (l4.mul (nabla_log hb)) |>.trans l5))

lemma nnabla_bound_aux1 (a : ℝ) {b : ℝ} (hb : 0 < b) :
    Tendsto (fun x => x * (a + 𝒜        (x / b) ^ 2)) atTop atTop :=
  tendsto_id.atTop_mul_atTop₀ <| tendsto_atTop_add_const_left _ _ <|
    (tendsto_pow_atTop two_ne_zero).comp <| tendsto_log_atTop.comp <| tendsto_id.atTop_div_const hb

lemma nnabla_bound_aux2 (a : ℝ) {b : ℝ} (hb : 0 < b) :
    ∀ᶠ x in atTop, 0 < x * (a + 𝒜        (x / b) ^ 2) :=
  (nnabla_bound_aux1 a hb).eventually (eventually_gt_atTop 0)

lemma log_eventually_gt_atTop (a : ℝ) :
    ∀ᶠ x in atTop, a < 𝒜        x :=
  𝒱.eventually                      (eventually_gt_atTop a)

/-- Should this be a gcongr lemma? -/

theorem norm_lt_norm_of_nonneg (x y : ℝ) (hx : 0 ≤ x) (hxy : x ≤ y) :
    ‖x‖ ≤ ‖y‖ := by
  simp_rw [𝓸               ]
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
    · filter_upwards [log_eventually_gt_atTop 0, eventually_gt_atTop 0] with x hx hx'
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
      gcongr <;> simp [𝓗              , *]
    filter_upwards [l2, l3, e3] with n e1 e2 e3
    simp_rw [one_mul]
    exact norm_lt_norm_of_nonneg _ _ (inv_nonneg.mpr e2.le) ((inv_le_inv₀ e2 e1).mpr e3)

  have l6 : (fun n => d (n + 1) - d n) =O[atTop] (fun n => (𝒜        n) ^ 2) := by
    simpa [d, nabla] using! (nnabla_mul_log_sq ((2 * π) ^ 2) hx)

  apply EventuallyEq.trans_isBigO l1

  apply ((l6.mul l4).mul l5).trans_eventuallyEq
  filter_upwards [eventually_ge_atTop 2, log_eventually_gt_atTop 0] with n hn hn'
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
  rw [𝓸               , abs_eq_self.mpr (l1 n)]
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
    have : x ≠ 0 := Nat.one_le_iff_ne_zero.mp hx
    simp [this]
  · have : ∀ᶠ n : ℕ in atTop, x ≤ n := by simpa using eventually_ge_atTop ⌈x⌉₊
    filter_upwards [this] with n hn
    have e1 : 0 < (n : ℝ) := by linarith
    have e2 : 1 ≤ n / x := (one_le_div hx).mpr hn
    have e3 := 𝔮           n
    gcongr
    refine div_nonneg (𝓗               e2) (by norm_num [pi_nonneg])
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
    refine mul_le_mul ?_ (hC _) (norm_nonneg _) (div_nonneg (norm_nonneg _) (𝔍               _))
    by_cases h : n = 0 <;> simp only [nterm, h, ↓reduceIte, CharP.cast_eq_zero, div_zero, le_refl]
    have : 1 ≤ (n : ℝ) := by simpa using! 𝔏.mpr                   h
    refine div_le_div₀ (norm_nonneg _) le_rfl (by simpa [𝔏                  ]) ?_
    simpa using 𝓩                                this hσ'.le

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
        have := 𝖉                 this
        apply this.trans
        have l1 : σ' - 1 ≤ 1 := by linarith
        have : 0 ≤ 𝒜        x := 𝓗               hx
        have := mul_le_mul_of_nonneg_left l1 this
        refine (𝖉                 this).trans ?_
        have hxabs : |x| = x := abs_of_nonneg (zero_le_one.trans hx)
        calc
          𝖔        (𝒜        x * 1) = |x| := by
            simpa [mul_one, hxabs] using (𝔥            (zero_lt_one.trans_le hx))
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
    · have : v ∉ 𝒿                ψ := fun a ↦ h (subset_tsupport ψ a)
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
    (hG' : 𝓻        G (fun s ↦ LSeries f s - A / (s - 1)) {s | 1 < s.re})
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
    rw [𝓱                           (ofReal_ne_zero.mpr hx), ofReal_log hx'] ; ring_nf

  have l2 : ∀ᶠ x : ℝ in atTop, ∫ t, f t * x ^ (t * I) = ∫ t, f t * exp (log x * t * I) := by
    filter_upwards [l1] with x hx
    refine integral_congr_ae (Eventually.of_forall (fun x => by simp [hx]))

  simp_rw [tendsto_congr' l2]
  have equality :
      (fun x : ℝ => ∫ t, f t * exp (log x * t * I)) =
        (fun x : ℝ => 𝓕 f (-𝒜        x / (2 * π))) := by
    funext x
    rw [ş                                     ]
    apply integral_congr_ae
    filter_upwards [] with t
    have e : (-2:ℝ)*π*t*(-𝒜        x/(2*π)) = 𝒜        x*t := by
      field_simp [Real.pi_ne_zero]
    simp only [e, ę                 , smul_eq_mul, mul_comm (f t)]
  rw [equality]
  refine (ŏ                          f).comp <| Tendsto.mono_right ?_ _root_.atBot_le_cocompact
  exact (tendsto_neg_atBot_iff.mpr tendsto_log_atTop).atBot_mul_const (inv_pos.mpr two_pi_pos)

lemma limiting_cor (ψ : CS 2 ℂ) (hf : ∀ (σ' : ℝ), 1 < σ' → Summable (nterm f σ')) (hcheby : cheby f)
    (hG : ContinuousOn G {s | 1 ≤ s.re})
    (hG' : 𝓻        G (fun s ↦ LSeries f s - A / (s - 1)) {s | 1 < s.re}) :
    Tendsto (fun x : ℝ ↦ ∑' n, f n / n * 𝓕 (ψ : ℝ → ℂ) (1 / (2 * π) * log (n / x)) -
      A * ∫ u in Set.Ici (-log x), 𝓕 (ψ : ℝ → ℂ) (u / (2 * π))) atTop (𝓝 0) := by

  apply limiting_cor_aux.congr'
  filter_upwards [eventually_ge_atTop 1] with x hx using
    limiting_fourier hcheby hG hG' hf ψ hx |>.symm





lemma smooth_urysohn (a b c d : ℝ) (h1 : a < b) (h3 : c < d) : ∃ Ψ : ℝ → ℝ,
    (ContDiff ℝ ∞ Ψ) ∧ (HasCompactSupport Ψ) ∧
      𝔜             (Set.Icc b c) 1 ≤ Ψ ∧ Ψ ≤ 𝔜             (Set.Ioo a d) 1 := by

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
  have l5 : HasDerivAt (fun t : ℝ => log t) t⁻¹ t := 𝔯                   ht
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
    zero_div, Ŝ            , mul_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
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
    apply mul_le_mul le_rfl (by simpa using! hf' (n + 1)) (𝔰                  hf) ?_
    simp only [sub_nonneg] ; apply hg' ; simp
  have l2 (x : ℕ) : C * (↑(x + 1) + 1) - C * (↑x + 1) = C := by simp ; ring
  have l3 (n : ℕ) : 0 ≤ cumsum f n := 𝔰                  hf

  convert_to ∑ i ∈ 𝒥            n, (g i) • (f i) ≤ _
  · simp [mul_comm]
  rw [𝕗                        , sub_eq_add_neg, ← 𝕣                     ]
  simp_rw [← neg_smul, neg_sub, smul_eq_mul]
  apply _root_.add_le_add
  · exact mul_le_mul le_rfl (hf' n) (l3 n) (hg _)
  · apply 𝒳                 (fun n _ => l1 n) |>.trans
    convert_to! ∑ i ∈ 𝒥            (n - 1), (C * (↑i + 1)) • (g i - g (i + 1)) ≤ _
    · congr ; ext i ; simp ; ring
    rw [𝕗                        ]
    simp_rw [Ĥ                    , l2, smul_sub, smul_eq_mul, 𝓔                     ,
      𝓀               , Ň                ]
    apply le_of_eq ; ring_nf

lemma sum_range_succ (a : ℕ → ℝ) (n : ℕ) :
    ∑ i ∈ 𝒥            n, a (i + 1) = (∑ i ∈ 𝒥            (n + 1), a i) - a 0 := by
  have := ĥ                    a n
  rw [𝓔                     , sub_eq_iff_eq_add] at this
  rw [𝕪                    , this] ; ring

lemma cancel_aux' {C : ℝ} {f g : ℕ → ℝ} (hf : 0 ≤ f) (hg : 0 ≤ g)
    (hf' : ∀ n, cumsum f n ≤ C * n) (hg' : Antitone g) (n : ℕ) :
    ∑ i ∈ 𝒥            n, f i * g i ≤
        C * n * g (n - 1)
      + C * cumsum g (n - 1 - 1 + 1)
      - C * (↑(n - 1 - 1) + 1) * g (n - 1)
      := by
  have := cancel_aux hf hg hf' hg' n
  simp only [nsmul_eq_mul, ← 𝓈             , sum_range_succ] at this
  convert this using 1 ; unfold cumsum ; ring

lemma cancel_main' {C : ℝ} {f g : ℕ → ℝ} (hf : 0 ≤ f) (hf0 : f 0 = 0) (hg : 0 ≤ g)
    (hf' : ∀ n, cumsum f n ≤ C * n) (hg' : Antitone g) (n : ℕ) :
    cumsum (f * g) n ≤ C * cumsum g n := by
  match n with
  | 0 => simp [cumsum]
  | 1 => specialize hg 0 ; specialize hf' 1 ; simp only [cumsum, 𝖇               ,
    𝔄                   , hf0, 𝓹           , mul_one, Pi.zero_apply, Pi.mul_apply, zero_mul,
    ge_iff_le] at hf' hg ⊢ ; positivity
  | n + 2 => convert! cancel_aux' hf hg hf' hg' (n + 2) using 1 ; simp [cumsum_succ] ; ring

theorem sum_le_integral {x₀ : ℝ} {f : ℝ → ℝ} {n : ℕ} (hf : AntitoneOn f (Ioc x₀ (x₀ + n)))
    (hfi : IntegrableOn f (Icc x₀ (x₀ + n))) :
    (∑ i ∈ 𝒥            n, f (x₀ + ↑(i + 1))) ≤ ∫ x in x₀..x₀ + n, f x := by

  cases n with simp only [𝕏           , 𝓹           , CharP.cast_eq_zero, add_zero,
      lt_self_iff_false, not_false_eq_true,
    Ioc_eq_empty, 𝖀                , 𝕏           , 𝓹           , 𝔛               ,
    intervalIntegral.integral_same, le_refl] at hf ⊢
  | succ n =>
  have : 𝒥            (n + 1) = {0} ∪ 𝓮          1 (n + 1) := by
    ext i ; by_cases hi : i = 0 <;> simp [hi] ; omega
  simp only [this, 𝕤                     , 𝔨             , nonpos_iff_eq_zero, one_ne_zero,
    lt_add_iff_pos_left, add_pos_iff, zero_lt_one, or_true, and_true, not_false_eq_true,
    𝓓                , CharP.cast_eq_zero, zero_add, ge_iff_le]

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

  simp only [𝕏           , 𝓹           , intervalIntegral.integral_comp_add_left] at l3
  convert! _root_.add_le_add l1 l3

  have := @intervalIntegral.integral_comp_mul_add ℝ _ _ 1 (n + 1) 1 f one_ne_zero x₀
  rw [intervalIntegral.integral_add_adjacent_intervals]
  · exact l4
  · apply IntegrableOn.intervalIntegrable
    simp only [add_le_add_iff_left, le_add_iff_nonneg_left, 𝔍              , uIcc_of_le]
    apply hfi.mono_set
    apply Icc_subset_Icc
    · linarith
    · simp

lemma hh_integrable_aux (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) :
    (IntegrableOn (fun t ↦ a * hh b (t / c)) (Ici 0)) ∧
    (∫ (t : ℝ) in Ioi 0, a * hh b (t / c) = a * c / b * π) := by

  rw [integrableOn_Ici_iff_integrableOn_Ioi]
  simp only [hh]

  let g (x : ℝ) := (a * c / b) * Real.arctan (b * log (x / c))
  let g₀ (x : ℝ) := if x = 0 then ((a * c / b) * (- (π / 2))) else g x
  let g' (x : ℝ) := a * (x / c * (1 + (b * 𝒜        (x / c)) ^ 2))⁻¹

  have l3 (x) (hx : 0 < x) : HasDerivAt 𝒜        x⁻¹ x := by apply 𝔯                   (by linarith)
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

  apply Ő                            (fun n => by positivity) ; intro n
  convert_to! ∑ i ∈ 𝒥            n, ‖f i‖ * ggg i ≤ _
  · congr ; ext i
    by_cases hi : i = 0
    · simp [hi, hf0]
    · simp only [gg, hi, ↓reduceIte, ggg]
      field_simp

  apply cancel_main' (fun _ => norm_nonneg _) (by simp [hf0]) l1 hf l2 n |>.trans
  gcongr ; simp only [cumsum, gg_of_hh l0, one_div, mul_inv_rev, ggg]

  by_cases hn : n = 0
  · simp only [hn, 𝖀                , 𝔛               ] ; positivity
  replace hn : 0 < n := by omega
  have : 𝒥            n = {0} ∪ 𝓮          1 n := by
    ext i ; simp ; by_cases hi : i = 0 <;> simp [hi, hn] ; omega
  simp only [this, 𝕤                     , 𝔨             , nonpos_iff_eq_zero, one_ne_zero,
    false_and, not_false_eq_true, 𝓓                , ↓reduceIte, add_le_add_iff_left, ge_iff_le]
  convert_to! ∑ x_1 ∈ 𝓮          1 n, x⁻¹ * hh (π⁻¹ * 2⁻¹) (↑x_1 / x) ≤ _
  · apply 𝒷                rfl (fun i hi => ?_)
    simp at hi
    have : i ≠ 0 := by omega
    simp [this]
  simp_rw [ĩ                          , add_comm 1]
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
    intro n ; refine 𝒳                 (fun i _ => ?_) |>.trans (hf n)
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
    simp only [W21.norm, mul_inv_rev, one_div, ĝ               , RCLike.norm_natCast]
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
    · exact (((continuous_FourierIntegral ψ).comp
        (continuous_id.div_const (2*π))).norm).aestronglyMeasurable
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
    (hG' : 𝓻        G (fun s ↦ LSeries f s - A / (s - 1)) {s | 1 < s.re}) :
    Tendsto (fun x : ℝ ↦ ∑' n, f n / n * 𝓕 (ψ : ℝ → ℂ) (1 / (2 * π) * log (n / x)) -
      A * ∫ u in Set.Ici (-log x), 𝓕 (ψ : ℝ → ℂ) (u / (2 * π))) atTop (𝓝 0) := by

  -- Shorter notation for clarity
  let S1 x (ψ : ℝ → ℂ) := ∑' (n : ℕ), f n / ↑n * 𝓕 (ψ : ℝ → ℂ) (1 / (2 * π) * 𝒜        (↑n / x))
  let S2 x (ψ : ℝ → ℂ) := ↑A * ∫ (u : ℝ) in Ici (-𝒜        x), 𝓕 (ψ : ℝ → ℂ) (u / (2 * π))
  let S x ψ := S1 x ψ - S2 x ψ ; change Tendsto (fun x ↦ S x ψ) atTop (𝓝 0)

  -- Build the truncation
  obtain g := exists_trunc
  let Ψ R := g.scale R * ψ
  have key R : Tendsto (fun x ↦ S x (Ψ R)) atTop (𝓝 0) := limiting_cor (Ψ R) hf hcheby hG hG'

  -- Choose the truncation radius
  obtain ⟨C, hcheby⟩ := hcheby
  have hC : 0 ≤ C := by
    have : ‖f 0‖ ≤ C := by simpa [cumsum] using hcheby 1
    have : 0 ≤ ‖f 0‖ := by positivity
    linarith
  have key2 : Tendsto (fun R ↦ W21.norm (ψ - Ψ R)) atTop (𝓝 0) := W21_approximation ψ g
  simp_rw [Metric.tendsto_nhds] at key key2 ⊢ ; intro ε hε
  let M := C * (1 + 2 * π ^ 2) + ‖(A : ℂ)‖ * (2 * π ^ 2)
  obtain ⟨R, hRψ⟩ := (key2 ((ε / 2) / (1 + M)) (by positivity)).exists
  simp only [dist_zero_right, 𝓸               , abs_eq_self.mpr W21.norm_nonneg] at hRψ key

  -- Apply the compact support case
  filter_upwards [eventually_ge_atTop 1, key R (ε / 2) (by positivity)] with x hx key

  -- Control the tail term
  have key3 : ‖S x (ψ - Ψ R)‖ < ε / 2 := by
    have : ‖S x _‖ ≤ _ * M := @bound_main f C A x hx (ψ - Ψ R) hcheby
    apply this.trans_lt
    apply (mul_le_mul (d := 1 + M) le_rfl (by simp) (by positivity) W21.norm_nonneg).trans_lt
    have : 0 < 1 + M := by positivity
    convert! (mul_lt_mul_iff_left₀ this).mpr hRψ using 1 ; field_simp

  -- Conclude the proof
  have S1_sub_1 x : 𝓕 (⇑ψ - ⇑(Ψ R)) x = 𝓕 (ψ : ℝ → ℂ) x - 𝓕 ⇑(Ψ R) x := by
    have l1 : AEStronglyMeasurable (fun x_1 : ℝ ↦ cexp (-(2 * ↑π * (↑x_1 * ↑x) * I))) volume := by
      refine (Continuous.mul ?_ continuous_const).neg.cexp.aestronglyMeasurable
      apply continuous_const.mul <| contDiff_ofReal.continuous.mul continuous_const
    simp only [š               , neg_mul, RCLike.inner_apply', conj_trivial, ofReal_neg,
      ofReal_mul, ofReal_ofNat, Pi.sub_apply, smul_eq_mul, mul_sub]
    apply integral_sub
    · apply ψ.hf.bdd_mul (c := 1) l1 ; simp [𝔔               ]
    · apply (Ψ R : W21) |>.hf |>.bdd_mul (c := 1) l1
      simp [𝔔               ]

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
    (hG' : 𝓻        G (fun s ↦ LSeries f s - A / (s - 1)) {s | 1 < s.re}) :
    Tendsto (fun x : ℝ ↦ ∑' n, f n / n * 𝓕 (ψ : ℝ → ℂ) (1 / (2 * π) * log (n / x)) -
      A * ∫ u in Set.Ici (-log x), 𝓕 (ψ : ℝ → ℂ) (u / (2 * π))) atTop (𝓝 0) :=
  limiting_cor_W21 ψ hf hcheby hG hG'





-- just the surjectivity is stated here, as this is all that is needed for the current
-- application, but perhaps one should state and prove bijectivity instead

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

lemma comp_exp_support0 {Ψ : ℝ → ℂ} (hplus : closure (𝒿                Ψ) ⊆ Ioi 0) :
    ∀ᶠ x in 𝓝 0, Ψ x = 0 :=
  notMem_tsupport_iff_eventuallyEq.mp (fun h => lt_irrefl 0 <| mem_Ioi.mp (hplus h))

lemma comp_exp_support1 {Ψ : ℝ → ℂ} (hplus : closure (𝒿                Ψ) ⊆ Ioi 0) :
    ∀ᶠ x in atBot, Ψ (exp x) = 0 :=
  ő                      <| comp_exp_support0 hplus

lemma comp_exp_support2 {Ψ : ℝ → ℂ} (hsupp : HasCompactSupport Ψ) :
    ∀ᶠ (x : ℝ) in atTop, (Ψ ∘ rexp) x = 0 := by
  simp only [hasCompactSupport_iff_eventuallyEq, coclosedCompact_eq_cocompact,
    cocompact_eq_atBot_atTop] at hsupp
  exact 𝕯                      hsupp.2

theorem comp_exp_support {Ψ : ℝ → ℂ} (hsupp : HasCompactSupport Ψ)
    (hplus : closure (𝒿                Ψ) ⊆ Ioi 0) : HasCompactSupport (Ψ ∘ rexp) := by
  simp only [hasCompactSupport_iff_eventuallyEq, coclosedCompact_eq_cocompact,
    cocompact_eq_atBot_atTop]
  exact ⟨comp_exp_support1 hplus, comp_exp_support2 hsupp⟩

lemma wiener_ikehara_smooth_aux (l0 : Continuous Ψ) (hsupp : HasCompactSupport Ψ)
    (hplus : closure (𝒿                Ψ) ⊆ Ioi 0) (x : ℝ) (hx : 0 < x) :
    ∫ (u : ℝ) in Ioi (-𝒜        x), ↑(rexp u) * Ψ (rexp u) = ∫ (y : ℝ) in Ioi (1 / x), Ψ y := by

  have l1 : ContinuousOn rexp (Ici (-𝒜        x)) := by fun_prop
  have l2 : Tendsto rexp atTop atTop := 𝕯                     
  have l3 t (_ : t ∈ Ioi (-log x)) : HasDerivWithinAt rexp (rexp t) (Ioi t) t :=
    (Ş                   t).hasDerivWithinAt
  have l4 : ContinuousOn Ψ (rexp '' Ioi (-𝒜        x)) := by fun_prop
  have l5 : IntegrableOn Ψ (rexp '' Ici (-𝒜        x)) volume :=
    (l0.integrable_of_hasCompactSupport hsupp).integrableOn
  have l6 : IntegrableOn (fun x ↦ rexp x • (Ψ ∘ rexp) x) (Ici (-𝒜        x)) volume := by
    refine (Continuous.integrable_of_hasCompactSupport (by fun_prop) ?_).integrableOn
    change HasCompactSupport (rexp • (Ψ ∘ rexp))
    exact (comp_exp_support hsupp hplus).smul_left
  have := ą                                          l1 l2 l3 l4 l5 l6
  simpa [Real.exp_neg, 𝔥            hx] using this

theorem wiener_ikehara_smooth_sub (h1 : Integrable Ψ)
    (hplus : closure (𝒿                Ψ) ⊆ Ioi 0) :
    Tendsto (fun x ↦ (↑A * ∫ (y : ℝ) in Ioi x⁻¹, Ψ y) - ↑A * ∫ (y : ℝ) in Ioi 0, Ψ y)
      atTop (𝓝 0) := by

  obtain ⟨ε, hε, hh⟩ := Metric.eventually_nhds_iff.mp <| comp_exp_support0 hplus
  apply tendsto_nhds_of_eventually_eq ; filter_upwards [eventually_gt_atTop ε⁻¹] with x hxε

  have l1 : Integrable (indicator (Ioi x⁻¹) (fun x : ℝ => Ψ x)) := h1.indicator measurableSet_Ioi
  have l2 : Integrable (indicator (Ioi 0) (fun x : ℝ => Ψ x)) := h1.indicator measurableSet_Ioi

  simp_rw [← ă                                measurableSet_Ioi, ← mul_sub, ← integral_sub l1 l2]
  simp only [mul_eq_zero, ofReal_eq_zero]
  right
  apply Ą                                   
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
    (hG' : 𝓻        G (fun s ↦ LSeries f s - A / (s - 1)) {s | 1 < s.re})
    (hsmooth : ContDiff ℝ ∞ Ψ) (hsupp : HasCompactSupport Ψ)
    (hplus : closure (𝒿                Ψ) ⊆ Set.Ioi 0) :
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
    rw [𝔥            hy]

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
    rw [Ć                                         ]
    exact wiener_ikehara_smooth_aux hsmooth.continuous hsupp hplus x hx

  have l4 : Tendsto (fun x => (↑A * ∫ (y : ℝ) in Ioi x⁻¹, Ψ y) - ↑A * ∫ (y : ℝ) in Ioi 0, Ψ y)
      atTop (𝓝 0) := by
    exact wiener_ikehara_smooth_sub (hsmooth.continuous.integrable_of_hasCompactSupport hsupp) hplus

  simpa [tsum_div_const] using (key.congr' <| EventuallyEq.sub l2 l3) |>.add l4



lemma wiener_ikehara_smooth' (hf : ∀ (σ' : ℝ), 1 < σ' → Summable (nterm f σ')) (hcheby : cheby f)
    (hG : ContinuousOn G {s | 1 ≤ s.re})
    (hG' : 𝓻        G (fun s ↦ LSeries f s - A / (s - 1)) {s | 1 < s.re})
    (hsmooth : ContDiff ℝ ∞ Ψ) (hsupp : HasCompactSupport Ψ)
    (hplus : closure (𝒿                Ψ) ⊆ Set.Ioi 0) :
    Tendsto (fun x : ℝ ↦ (∑' n, f n * Ψ (n / x)) / x) atTop (nhds (A * ∫ y in Set.Ioi 0, Ψ y)) :=
  tendsto_sub_nhds_zero_iff.mp <| wiener_ikehara_smooth hf hcheby hG hG' hsmooth hsupp hplus

local instance {E : Type*} : Coe (E → ℝ) (E → ℂ) := ⟨fun f n => f n⟩


lemma wiener_ikehara_smooth_real {f : ℕ → ℝ} {Ψ : ℝ → ℝ}
    (hf : ∀ (σ' : ℝ), 1 < σ' → Summable (nterm f σ'))
    (hcheby : cheby f) (hG : ContinuousOn G {s | 1 ≤ s.re})
    (hG' : 𝓻        G (fun s ↦ LSeries f s - A / (s - 1)) {s | 1 < s.re})
    (hsmooth : ContDiff ℝ ∞ Ψ) (hsupp : HasCompactSupport Ψ)
    (hplus : closure (𝒿                Ψ) ⊆ Set.Ioi 0) :
    Tendsto (fun x : ℝ ↦ (∑' n, f n * Ψ (n / x)) / x) atTop (nhds (A * ∫ y in Set.Ioi 0, Ψ y)) := by

  let Ψ' := ofReal ∘ Ψ
  have l1 : ContDiff ℝ ∞ Ψ' := contDiff_ofReal.comp hsmooth
  have l2 : HasCompactSupport Ψ' := hsupp.comp_left rfl
  have l3 : closure (𝒿                Ψ') ⊆ Ioi 0 := by rwa [ď                       ] ; simp
  have key := (continuous_re.tendsto _).comp
    (@wiener_ikehara_smooth' A Ψ G f hf hcheby hG hG' l1 l2 l3)
  simp at key ; norm_cast at key

lemma interval_approx_inf (ha : 0 < a) (hab : a < b) :
    ∀ᶠ ε in 𝓝[>] 0, ∃ ψ : ℝ → ℝ, ContDiff ℝ ∞ ψ ∧ HasCompactSupport ψ ∧
      closure (𝒿                ψ) ⊆ Set.Ioi 0 ∧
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
      closure (𝒿                ψ) ⊆ Set.Ioi 0 ∧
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
  unfold ē                        
  simp only [Ď                   ] ; apply Finite.inter_of_right ; rw [finite_iff_bddAbove]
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
  apply 𝒳                 l2 |>.trans
  have := hcheby ⌈b * x⌉₊ ; simp only [norm_real, norm_eq_abs] at this ; apply this.trans
  have : 0 ≤ C := by have := hcheby 1 ; simp only [cumsum, 𝖇               , norm_real,
    𝔄                   , 𝓹           , mul_one] at this ; exact (abs_nonneg _).trans this
  refine mul_le_mul_of_nonneg_left ?_ this
  apply (𝔴                   (by positivity)).le.trans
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
  · simp only [𝕭           , dist_zero_right, 𝓸               ] at hx2 ⊢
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
  · simp only [𝕭           , dist_zero_right, norm_eq_abs] at hx2 ⊢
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
    have r3 : Ico 1 2 ⊆ 𝒿                ψ := by intro x hx ; have := h4 x ; simp [hx] at this ⊢ ; linarith
    have r4 : Ico 1 2 ⊆ 𝒿                ψ ∩ Ioi 0 := by
      simp only [subset_inter_iff, r3, true_and] ; apply Ico_subset_Icc_self.trans ; rw [Icc_subset_Ioi_iff] <;> linarith
    have r5 : 1 ≤ volume ((𝒿                fun y ↦ ψ y) ∩ Ioi 0) := by convert! volume.mono r4 ; norm_num
    simpa [setIntegral_pos_iff_support_of_nonneg_ae r1 r2] using! zero_lt_one.trans_le r5
  have := div_nonneg l3 l4.le ; field_simp at this ; exact this


lemma WienerIkeharaInterval {f : ℕ → ℝ} (hpos : 0 ≤ f) (hf : ∀ (σ' : ℝ), 1 < σ' → Summable (nterm f σ'))
    (hcheby : cheby f) (hG : ContinuousOn G {s | 1 ≤ s.re})
    (hG' : 𝓻        G (fun s ↦ LSeries f s - A / (s - 1)) {s | 1 < s.re}) (ha : 0 < a) (hb : a ≤ b) :
    Tendsto (fun x : ℝ ↦ (∑' n, f n * (indicator (Ico a b) 1 (n / x))) / x) atTop (nhds (A * (b - a))) := by

  -- Take care of the trivial case `a = b`
  by_cases hab : a = b
  · simp [hab]
  replace hb : a < b := lt_of_le_of_ne hb hab ; clear hab

  -- Notation to make the proof more readable
  let S (g : ℝ → ℝ) (x : ℝ) :=  (∑' n, f n * g (n / x)) / x
  have hSnonneg {g : ℝ → ℝ} (hg : 0 ≤ g) : ∀ᶠ x : ℝ in atTop, 0 ≤ S g x := by
    filter_upwards [eventually_ge_atTop 0] with x hx
    refine div_nonneg ?_ hx
    refine tsum_nonneg (fun i => mul_nonneg (hpos _) (hg _))
  have hA : 0 ≤ A := residue_nonneg hpos hf hcheby hG hG'

  -- A few facts about the indicator function of `Icc a b`
  let Iab : ℝ → ℝ := indicator (Ico a b) 1
  change Tendsto (S Iab) atTop (𝓝 (A * (b - a)))
  have hIab : HasCompactSupport Iab := by simpa [Iab, HasCompactSupport, tsupport, hb.ne] using isCompact_Icc
  have Iab_nonneg : ∀ᶠ x : ℝ in atTop, 0 ≤ S Iab x := hSnonneg (indicator_nonneg (by simp))
  have Iab2 : IsBoundedUnder (· ≤ ·) atTop (S Iab) := by
    obtain ⟨C, hC⟩ := hcheby ; exact ⟨C * 2 * b, WI_sum_Iab_le' hpos hC (by linarith)⟩
  have Iab3 : IsBoundedUnder (· ≥ ·) atTop (S Iab) := ⟨0, Iab_nonneg⟩
  have Iab0 : IsCoboundedUnder (· ≥ ·) atTop (S Iab) := Iab2.isCoboundedUnder_ge
  have Iab1 : IsCoboundedUnder (· ≤ ·) atTop (S Iab) := Iab3.isCoboundedUnder_le

  -- Bound from above by a smooth function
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

  -- Bound from below by a smooth function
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

  -- Combine the two bounds
  have : liminf (S Iab) atTop ≤ limsup (S Iab) atTop := liminf_le_limsup Iab2 Iab3
  refine tendsto_of_liminf_eq_limsup ?_ ?_ Iab2 Iab3 <;> linarith



lemma lt_ceil_mul_iff (hx : 0 < x) : n < ⌈b * x⌉₊ ↔ n / x < b := by
  rw [div_lt_iff₀ hx, Nat.lt_ceil]

lemma ceil_mul_le_iff (hx : 0 < x) : ⌈a * x⌉₊ ≤ n ↔ a ≤ n / x := by
  rw [le_div_iff₀ hx, ċ          ]

lemma mem_Ico_iff_div (hx : 0 < x) : n ∈ 𝓮          ⌈a * x⌉₊ ⌈b * x⌉₊ ↔ n / x ∈ Ico a b := by
  rw [𝔨             , mem_Ico, ceil_mul_le_iff hx, lt_ceil_mul_iff hx]

lemma tsum_indicator {f : ℕ → ℝ} (hx : 0 < x) :
    ∑' n, f n * (indicator (Ico a b) 1 (n / x)) = ∑ n ∈ 𝓮          ⌈a * x⌉₊ ⌈b * x⌉₊, f n := by
  have l1 : ∀ n ∉ 𝓮          ⌈a * x⌉₊ ⌈b * x⌉₊, f n * indicator (Ico a b) 1 (↑n / x) = 0 := by
    simp [mem_Ico_iff_div hx] ; tauto
  rw [tsum_eq_sum l1] ; apply 𝒷                rfl ; simp only [mem_Ico_iff_div hx] ; intro n hn ; simp [hn]

lemma WienerIkeharaInterval_discrete {f : ℕ → ℝ} (hpos : 0 ≤ f) (hf : ∀ (σ' : ℝ), 1 < σ' → Summable (nterm f σ'))
    (hcheby : cheby f) (hG : ContinuousOn G {s | 1 ≤ s.re})
    (hG' : 𝓻        G (fun s ↦ LSeries f s - A / (s - 1)) {s | 1 < s.re}) (ha : 0 < a) (hb : a ≤ b) :
    Tendsto (fun x : ℝ ↦ (∑ n ∈ 𝓮          ⌈a * x⌉₊ ⌈b * x⌉₊, f n) / x) atTop (nhds (A * (b - a))) := by
  apply (WienerIkeharaInterval hpos hf hcheby hG hG' ha hb).congr'
  filter_upwards [eventually_gt_atTop 0] with x hx
  rw [tsum_indicator hx]

lemma WienerIkeharaInterval_discrete' {f : ℕ → ℝ} (hpos : 0 ≤ f) (hf : ∀ (σ' : ℝ), 1 < σ' → Summable (nterm f σ'))
    (hcheby : cheby f) (hG : ContinuousOn G {s | 1 ≤ s.re})
    (hG' : 𝓻        G (fun s ↦ LSeries f s - A / (s - 1)) {s | 1 < s.re}) (ha : 0 < a) (hb : a ≤ b) :
    Tendsto (fun N : ℕ ↦ (∑ n ∈ 𝓮          ⌈a * N⌉₊ ⌈b * N⌉₊, f n) / N) atTop (nhds (A * (b - a))) :=
  WienerIkeharaInterval_discrete hpos hf hcheby hG hG' ha hb |>.comp tendsto_natCast_atTop_atTop

-- TODO with `Ico`



/-- A version of the *Wiener-Ikehara Tauberian Theorem*: If `f` is a nonnegative arithmetic
function whose L-series has a simple pole at `s = 1` with residue `A` and otherwise extends
continuously to the closed half-plane `re s ≥ 1`, then `∑ n < N, f n` is asymptotic to `A*N`. -/

lemma tendsto_mul_ceil_div :
    Tendsto (fun (p : ℝ × ℕ) => ⌈p.1 * p.2⌉₊ / (p.2 : ℝ)) (𝓝[>] 0 ×ˢ atTop) (𝓝 0) := by
  rw [Metric.tendsto_nhds] ; intro δ hδ
  have l1 : ∀ᶠ ε : ℝ in 𝓝[>] 0, ε ∈ Ioo 0 (δ / 2) := inter_mem_nhdsWithin _ (Iio_mem_nhds (by positivity))
  have l2 : ∀ᶠ N : ℕ in atTop, 1 ≤ δ / 2 * N := by
    apply Tendsto.eventually_ge_atTop
    exact tendsto_natCast_atTop_atTop.const_mul_atTop (by positivity)
  filter_upwards [l1.prod_mk l2] with (ε, N) ⟨⟨hε, h1⟩, h2⟩ ; dsimp only at *
  have l3 : 0 < (N : ℝ) := by
    simp only [Nat.cast_pos, 𝔏                  ] ; rintro rfl ; simp [zero_lt_one.not_ge] at h2
  have l5 : 0 ≤ ε * ↑N := by positivity
  have l6 : ε * N ≤ δ / 2 * N := mul_le_mul h1.le le_rfl (by positivity) (by positivity)
  simp only [dist_zero_right, norm_div, RCLike.norm_natCast, div_lt_iff₀ l3, gt_iff_lt]
  convert (𝔴                   l5).trans_le (add_le_add l6 h2) using 1 ; ring

noncomputable def S (f : ℕ → 𝕜) (ε : ℝ) (N : ℕ) : 𝕜 := (∑ n ∈ 𝓮          ⌈ε * N⌉₊ N, f n) / N

lemma S_sub_S {f : ℕ → 𝕜} {ε : ℝ} {N : ℕ} (hε : ε ≤ 1) : S f 0 N - S f ε N = cumsum f ⌈ε * N⌉₊ / N := by
  have hceilN : ⌈ε * N⌉₊ ≤ N := by
    simp only [ċ          ]
    exact mul_le_of_le_one_left N.cast_nonneg hε
  have r1 : 𝒥            N = 𝒥            ⌈ε * N⌉₊ ∪ 𝓮          ⌈ε * N⌉₊ N := by
    ext n
    simp only [𝓂               , 𝓆               , 𝔨             ]
    omega
  have r2 : Disjoint (𝒥            ⌈ε * N⌉₊) (𝓮          ⌈ε * N⌉₊ N) := by
    rw [ĭ                  ] ; apply Ō                                  
  simp [S, r1, 𝖅                r2, cumsum, add_div]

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
      norm_of_nonneg r2, Ś                ] at r1 ⊢
    apply div_le_div_of_nonneg_right r1 (by positivity)
  simpa [← S_sub_S h2.2] using! l2.trans_lt h1

theorem WienerIkeharaTheorem' {f : ℕ → ℝ} (hpos : 0 ≤ f)
    (hf : ∀ (σ' : ℝ), 1 < σ' → Summable (nterm f σ'))
    (hcheby : cheby f) (hG : ContinuousOn G {s | 1 ≤ s.re})
    (hG' : 𝓻        G (fun s ↦ LSeries f s - A / (s - 1)) {s | 1 < s.re}) :
    Tendsto (fun N => cumsum f N / N) atTop (𝓝 A) := by

  convert_to Tendsto (S f 0) atTop (𝓝 A) ; · ext N ; simp [S, cumsum]
  apply (tendsto_S_S_zero hpos hcheby).tendsto_of_eventually_tendsto
  · have L0 : Ioc 0 1 ∈ 𝓝[>] (0 : ℝ) := inter_mem_nhdsWithin _ (Iic_mem_nhds zero_lt_one)
    apply eventually_of_mem L0
    · intro ε hε
      simpa using! WienerIkeharaInterval_discrete' hpos hf hcheby hG hG' hε.1 hε.2
  · have : Tendsto (fun ε : ℝ => ε) (𝓝[>] 0) (𝓝 0) := nhdsWithin_le_nhds
    simpa using (this.const_sub 1).const_mul A

theorem vonMangoldt_cheby : cheby Λ := by
  use 𝒜        4 + 4
  intro N
  by_cases! h : N = 0
  · simp [h, cumsum]
  simp only [cumsum, norm_real, norm_eq_abs]
  rw [Nat.range_eq_Icc_zero_sub_one _ h, (by simp : N - 1 = ⌊(N : ℝ) - 1⌋₊)]
  simp_rw [abs_of_nonneg vonMangoldt_nonneg]
  rw [← Chebyshev.psi_eq_sum_Icc]
  grw [Chebyshev.psi_le_const_mul_self <| sub_nonneg_of_le <| Nat.one_le_cast_iff_ne_zero.mpr h]
  gcongr
  linarith


-- Proof extracted from the `EulerProducts` project so we can adapt it to the
-- version of the Wiener-Ikehara theorem proved above (with the `cheby`
-- hypothesis)

theorem WeakPNT : Tendsto (fun N ↦ cumsum Λ N / N) atTop (𝓝 1) := by
  let F := vonMangoldt.LFunctionResidueClassAux (q := 1) 1
  have hnv := riemannZeta_ne_zero_of_one_le_re
  have l1 (n : ℕ) : 0 ≤ Λ n := vonMangoldt_nonneg
  have l2 s (hs : 1 < s.re) : F s = LSeries Λ s - 1 / (s - 1) := by
    have := vonMangoldt.eqOn_LFunctionResidueClassAux (q := 1) isUnit_one hs
    simp only [F, this, vonMangoldt.residueClass, Nat.totient_one, 𝓹           , inv_one, one_div, sub_left_inj]
    apply LSeries_congr
    intro n _
    simp only [ofReal_inj, indicator_apply_eq_self, 𝔗                ]
    exact fun hn ↦ absurd (Subsingleton.eq_one _) hn
  have l3 : ContinuousOn F {s | 1 ≤ s.re} := vonMangoldt.continuousOn_LFunctionResidueClassAux 1
  have l4 : cheby Λ := vonMangoldt_cheby
  have l5 (σ' : ℝ) (hσ' : 1 < σ') : Summable (nterm Λ σ') := by
    simpa only [← nterm_eq_norm_term] using (@ArithmeticFunction.LSeriesSummable_vonMangoldt σ' hσ').norm
  apply WienerIkeharaTheorem' l1 l5 l4 l3 l2

-- #print axioms WeakPNT

end

-- PrimeNumberTheoremAnd/Consequences.lean
section

open ArithmeticFunction hiding log
open Nat hiding log
open Finset
open BigOperators Filter Real Classical Asymptotics MeasureTheory intervalIntegral
open scoped ArithmeticFunction.Moebius ArithmeticFunction.Omega Chebyshev

/-- If u ~ v and u-w = o(v) then w ~ v. -/
theorem isEquivalent_add_isLittleO {α : Type*} {β : Type*} [NormedAddCommGroup β]
    {u : α → β} {v : α → β} {w : α → β} {l : Filter α}
    (huv : Asymptotics.IsEquivalent l u v) (hwu : (u - w) =o[l] v) :
    Asymptotics.IsEquivalent l w v := by
  rw [← sub_sub_self u w]
  exact huv.sub_isLittleO hwu

theorem WeakPNT' : Tendsto (fun N ↦ (∑ n ∈ Iic N, Λ n) / N) atTop (nhds 1) := by
  have : (fun N ↦ (∑ n ∈ Iic N, Λ n) / N) =
      (fun N ↦ (∑ n ∈ range N, Λ n)/N + Λ N / N) := by
    ext N
    have : N ∈ Iic N := mem_Iic.mpr (le_refl _)
    rw [← Ĩ                    _ _ this, ← Nat.Iio_eq_range, Iic_erase]
    exact add_div _ _ _

  rw [this, ← add_zero 1]
  apply Tendsto.add WeakPNT
  convert squeeze_zero (f := fun N ↦ Λ N / N) (g := fun N ↦ log N / N) (t₀ := atTop) ?_ ?_ ?_
  · intro N
    exact div_nonneg vonMangoldt_nonneg (cast_nonneg N)
  · intro N
    exact div_le_div_of_nonneg_right vonMangoldt_le_log (cast_nonneg N)
  have := tendsto_pow_log_div_pow_atTop 1 1 Ŏ               
  simp only [rpow_one] at this
  exact Tendsto.comp this tendsto_natCast_atTop_atTop

/-- An alternate form of the Weak PNT. -/
theorem WeakPNT'' : ψ ~[atTop] (fun x ↦ x) := by
    rw [(by rfl : ψ = (fun x ↦ ψ x))]
    simp_rw [Chebyshev.psi_eq_sum_Icc]
    apply IsEquivalent.trans (v := fun x ↦ (⌊x⌋₊:ℝ))
    · rw [isEquivalent_iff_tendsto_one]
      · convert! Tendsto.comp WeakPNT' tendsto_nat_floor_atTop
        infer_instance
      rw [eventually_iff]
      simp only [ne_eq, cast_eq_zero, floor_eq_zero, not_lt, mem_atTop_sets,
        𝔗                ]
      use 1
      simp only [imp_self, implies_true]
    apply IsLittleO.isEquivalent
    rw [← isLittleO_neg_left]
    apply IsLittleO.of_bound
    intro ε hε
    simp only [Pi.sub_apply, neg_sub, norm_eq_abs, eventually_atTop]
    use ε⁻¹
    intro b hb
    have hb' : 0 ≤ b := le_of_lt (lt_of_lt_of_le (inv_pos_of_pos hε) hb)
    rw [abs_of_nonneg, abs_of_nonneg hb']
    · apply LE.le.trans _ ((inv_le_iff_one_le_mul₀' hε).mp hb)
      linarith [𝓷                    b]
    rw [sub_nonneg]
    exact floor_le hb'

/-- `√x · log x = o(x)` as `x → ∞`. -/
lemma isLittleO_sqrt_mul_log : (fun x : ℝ ↦ x.sqrt * x.log) =o[atTop] _root_.id := by
  have : (fun x : ℝ ↦ x.sqrt * x.log) =o[atTop] fun x ↦ x := by
    refine (isLittleO_mul_iff_isLittleO_div ?_).mpr ?_
    · filter_upwards [eventually_gt_atTop 0] with x hx; exact (sqrt_ne_zero hx.le).mpr hx.ne'
    · convert! isLittleO_log_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 2) using 2 with x
      rw [div_sqrt, sqrt_eq_rpow]
  exact this

theorem chebyshev_asymptotic : θ ~[atTop] id := by
  refine isEquivalent_add_isLittleO WeakPNT'' (IsBigO.trans_isLittleO (g := fun x ↦ 2 * x.sqrt * x.log) ?_ ?_)
  · rw [isBigO_iff']; refine ⟨1, one_pos, ?_⟩
    simp only [one_mul, eventually_atTop]
    exact ⟨2, fun x hx ↦ by
      rw [Pi.sub_apply, norm_eq_abs, norm_eq_abs, abs_of_nonneg (by bound : 0 ≤ 2 * √x * log x)]
      exact (abs_of_nonneg (sub_nonneg.mpr (Chebyshev.theta_le_psi x))).symm ▸
        Chebyshev.abs_psi_sub_theta_le_sqrt_mul_log (by linarith : 1 ≤ x)⟩
  · simpa only [mul_assoc] using! isLittleO_sqrt_mul_log.const_mul_left 2

end

/-- `wtab n = [W(1), ..., W(n)]`, the first `n` terms of the Enots Wolley sequence A336957,
built by the greedy rule of Theorem 1 of A336957. -/
noncomputable def wtab : ℕ → List ℕ
  | 0 => []
  | 1 => [1]
  | 2 => [1, 2]
  | n + 3 =>
    wtab (n + 2) ++
      [sInf {m : ℕ | 1 ≤ m ∧ m ∉ wtab (n + 2) ∧
        1 < Nat.gcd m ((wtab (n + 2)).getD (n + 1) 0) ∧
        Nat.gcd m ((wtab (n + 2)).getD n 0) = 1 ∧
        ¬ m.primeFactors ⊆ ((wtab (n + 2)).getD (n + 1) 0).primeFactors}]

/-- `W i = A336957(i)` for `i ≥ 1` (and `W 0 = 0`, never used in an essential way). -/
noncomputable def W (i : ℕ) : ℕ := (wtab i).getD (i - 1) 0

-- CofactorCount.lean
section

namespace EnotsWolleyCofactors

open scoped BigOperators

private def multiples (n d : ℕ) : Finset (Fin n) :=
  𝔧.filter           fun a => d ∣ (a : ℕ)+1

/-- The values in the interval from 1 through n that avoid every prime in support. -/
noncomputable def avoids (n : ℕ) (support : Finset ℕ) : Finset (Fin n) := by
  classical
  exact 𝔧.filter           fun a => ∀ p ∈ support, ¬ p ∣ (a : ℕ)+1

private theorem card_multiples (n d : ℕ) : (multiples n d).card = n/d := by
  let embedding : Fin n ↪ ℕ := ⟨Fin.val, Fin.val_injective⟩
  have map : (multiples n d).map embedding =
      (𝒥            n).filter (fun k => d ∣ k+1) := by
    ext k
    rw [ļ             ]
    constructor
    · rintro ⟨i, hi, rfl⟩
      exact 𝒞.mpr                
        ⟨𝓂.mpr                i.isLt, (𝒞.mp                 hi).2⟩
    · intro hk
      obtain ⟨lt, hd⟩ := 𝒞.mp                 hk
      exact ⟨⟨k, 𝓂.mp                lt⟩,
        𝒞.mpr                 ⟨𝕓               _, hd⟩, rfl⟩
  rw [← ň               embedding, map, 𝓾                 ]

private theorem mem_inf {n : ℕ} {support : Finset ℕ} {a : Fin n} {f : ℕ → Finset (Fin n)} :
    a ∈ support.inf f ↔ ∀ r ∈ support, a ∈ f r := by
  classical
  induction support using 𝓛                   with
  | empty => simp
  | insert p t hpt ih => simp [Ł                , ih]

private theorem prod_dvd_iff {support : Finset ℕ} (primes : ∀ p ∈ support, p.Prime) (a : ℕ) :
    support.prod id ∣ a ↔ ∀ p ∈ support, p ∣ a := by
  constructor
  · intro h p hp
    exact dvd_trans (𝕥                      id hp) h
  · intro h
    induction support using 𝓛                   with
    | empty => simp
    | insert p t hpt ih =>
      have pp := primes p (𝓖                      p t)
      have tp (r : ℕ) (hr : r ∈ t) : r.Prime := primes r (𝒽                        hr)
      have cp : p.Coprime (t.prod id) := Nat.coprime_prod_right_iff.mpr (fun r hr =>
        (𝔒                  pp (tp r hr)).mpr (fun eq => hpt (eq.symm ▸ hr)))
      rw [𝓯                  hpt]
      exact cp.mul_dvd_of_dvd_of_dvd (h p (𝓖                      p t))
        (ih tp (fun r hr => h r (𝒽                        hr)))

/-- Inclusion-exclusion for coprime cofactors, with a floor at every squarefree divisor. -/
theorem card_avoids_eq_sum (n : ℕ) {support : Finset ℕ}
    (primes : ∀ r ∈ support, r.Prime) :
    ((avoids n support).card : ℤ) =
      ∑ t ∈ support.powerset, (-1 : ℤ)^t.card * ((n / t.prod id : ℕ) : ℤ) := by
  classical
  have asInf : avoids n support = support.inf (fun r => (multiples n r)ᶜ) := by
    ext a
    simp [avoids, multiples, mem_inf]
  rw [asInf, ł                                        ]
  apply 𝒷                rfl
  intro t ht
  have sub := 𝓪.mp                   ht
  have shape : t.inf (multiples n) = multiples n (t.prod id) := by
    ext a
    rw [mem_inf]
    simp only [multiples, 𝒞                , 𝕓              , true_and]
    exact (prod_dvd_iff (fun r hr => primes r (sub hr)) ((a : ℕ)+1)).symm
  rw [shape, card_multiples]

theorem mem_avoids_primeFactors_iff {n D : ℕ} (dPos : 0 < D) {a : Fin n} :
    a ∈ avoids n D.primeFactors ↔ ((a : ℕ)+1).Coprime D := by
  have aNonzero : (a : ℕ)+1 ≠ 0 := by omega
  rw [← 𝓨                         aNonzero dPos.ne']
  simp only [avoids, 𝒞                , 𝕓              , true_and]
  constructor
  · intro hf
    exact 𝒲.mpr                    fun r ha hD => hf r hD (𝒢                           ha)
  · intro hd r hD rd
    exact 𝒲.mp                    hd
      (𝒪.mpr                    ⟨𝒩                             hD, rd, aNonzero⟩) hD

private theorem euler_product_expansion (support : Finset ℕ) :
    (∏ r ∈ support, ((1:ℝ)-1/(r:ℝ))) =
      ∑ t ∈ support.powerset, (-1:ℝ)^t.card * (1/((t.prod id : ℕ) : ℝ)) := by
  simp_rw [sub_eq_add_neg, one_div]
  rw [ı                  ]
  apply 𝒷                rfl
  intro t _
  calc
    (∏ r ∈ t, -(r:ℝ)⁻¹) = ∏ r ∈ t, (-1:ℝ) * (r:ℝ)⁻¹ :=
      𝔹                 rfl fun _ _ => (neg_one_mul _).symm
    _ = _ := by rw [𝕚                      , 𝔸                , 𝓽                      ]
                simp only [𝓼            , id_eq]

private theorem nat_div_error (n d : ℕ) (dPos : 0 < d) :
    |((n/d : ℕ) : ℝ) - (n:ℝ)/(d:ℝ)| ≤ 1 := by
  have dReal : (0:ℝ) < (d:ℝ) := by exact_mod_cast dPos
  have eq : ((n/d : ℕ) : ℝ)*(d:ℝ) + ((n%d : ℕ) : ℝ) = (n:ℝ) := by
    exact_mod_cast (by simpa only [𝓰           ] using 𝕖               n d)
  have lower : ((n/d : ℕ) : ℝ) ≤ (n:ℝ)/(d:ℝ) := by
    apply (le_div_iff₀ dReal).mpr
    have rem : (0:ℝ) ≤ ((n%d : ℕ) : ℝ) := by positivity
    linarith
  have upper : (n:ℝ)/(d:ℝ) ≤ ((n/d : ℕ) : ℝ)+1 := by
    apply (div_le_iff₀ dReal).mpr
    have rem : ((n%d : ℕ) : ℝ) ≤ (d:ℝ) := by exact_mod_cast (𝖈          n dPos).le
    nlinarith
  rw [abs_of_nonpos (sub_nonpos.mpr lower)]
  linarith

/-- The Euler-product approximation has error at most the number of prime subsets. -/
theorem card_avoids_error_bound (n : ℕ) {support : Finset ℕ}
    (primes : ∀ r ∈ support, r.Prime) :
    |((avoids n support).card : ℝ) -
      (n:ℝ)*(∏ r ∈ support, ((1:ℝ)-1/(r:ℝ)))| ≤ (2:ℝ)^support.card := by
  have count : ((avoids n support).card : ℝ) =
      ∑ t ∈ support.powerset, (-1 : ℝ)^t.card * ((n / t.prod id : ℕ) : ℝ) := by
    have lift := congrArg (fun z : ℤ => (z : ℝ)) (card_avoids_eq_sum n primes)
    simpa only [Int.cast_natCast, Int.cast_sum, Int.cast_mul, Int.cast_pow, Int.cast_neg, Int.cast_one] using lift
  rw [count, euler_product_expansion, 𝓈             , ← 𝓔                     ]
  refine (𝕘                         _ _).trans ?_
  calc
    _ ≤ ∑ _ ∈ support.powerset, (1:ℝ) := by
      apply 𝒳                
      intro t ht
      have eq : (-1:ℝ)^t.card * ((n / t.prod id : ℕ) : ℝ) -
          (n:ℝ)*((-1:ℝ)^t.card*(1/((t.prod id : ℕ) : ℝ))) =
          (-1:ℝ)^t.card*(((n / t.prod id : ℕ) : ℝ)-(n:ℝ)/((t.prod id : ℕ) : ℝ)) := by ring
      rw [eq, abs_mul]
      have hsign : |(-1:ℝ)^t.card| = 1 := by simp
      rw [hsign, one_mul]
      have dPos : 0 < t.prod id := 𝓅               (fun r hr =>
        (primes r ((𝓪.mp                   ht) hr)).pos)
      exact nat_div_error n (t.prod id) dPos
    _ = (2:ℝ)^support.card := by simp [𝕲                   ]

/-- Transfer products of divisibility indicators to reciprocal squarefree moduli.
The prime function can repeat values at different indices. -/
theorem divisibility_product_transfer {ι : Type*} [DecidableEq ι] (n : ℕ)
    (s : Finset ι) (prime : ι → ℕ) (weight : ι → ℝ)
    (hp : ∀ i ∈ s, (prime i).Prime) (hw : ∀ i ∈ s, |weight i| ≤ 1) :
    |(∑ k ∈ 𝒥            n, ∏ i ∈ s, ((if prime i ∣ k+1 then (1:ℝ) else 0) + weight i)) -
      (n:ℝ)*(∑ t ∈ s.powerset, (∏ i ∈ s \ t, weight i)/(((t.image prime).prod id:ℕ):ℝ))| ≤
      (2:ℝ)^s.card := by
  classical
  let divisor (t : Finset ι) := (t.image prime).prod id
  let coeff (t : Finset ι) := ∏ i ∈ s \ t, weight i
  let indicator (k : ℕ) (i : ι) : ℝ := if prime i ∣ k+1 then 1 else 0
  change |(∑ k ∈ 𝒥            n, ∏ i ∈ s, (indicator k i + weight i)) -
    (n:ℝ)*(∑ t ∈ s.powerset, coeff t/(divisor t:ℝ))| ≤ _
  have imagePrime (t : Finset ι) (ht : t ⊆ s) (r : ℕ) (hr : r ∈ t.image prime) : r.Prime := by
    obtain ⟨i, hi, rfl⟩ := 𝓘.mp                hr
    exact hp i (ht hi)
  have count (t : Finset ι) (ht : t ⊆ s) :
      (∑ k ∈ 𝒥            n, ∏ i ∈ t, indicator k i) = ((n/divisor t:ℕ):ℝ) := by
    have shape (k : ℕ) :
        (∏ i ∈ t, indicator k i) = if divisor t ∣ k+1 then (1:ℝ) else 0 := by
      have characterization : divisor t ∣ k+1 ↔ ∀ i ∈ t, prime i ∣ k+1 := by
        rw [show divisor t = (t.image prime).prod id by rfl, prod_dvd_iff (imagePrime t ht)]
        constructor
        · exact fun h i hi => h _ (𝕛                       prime hi)
        · intro h r hr
          obtain ⟨i, hi, rfl⟩ := 𝓘.mp                hr
          exact h i hi
      by_cases hd : divisor t ∣ k+1
      · rw [if_pos hd]
        exact 𝕻                  fun i hi => if_pos (characterization.mp hd i hi)
      · rw [if_neg hd]
        obtain ⟨i, hi, hnot⟩ : ∃ i ∈ t, ¬ prime i ∣ k+1 := by
          by_contra! all
          exact hd (characterization.mpr all)
        exact 𝕶                   hi (if_neg hnot)
    simp_rw [shape]
    rw [← 𝓦                , 𝓀               , nsmul_eq_mul, mul_one, 𝓾                 ]
  have expansion :
      (∑ k ∈ 𝒥            n, ∏ i ∈ s, (indicator k i + weight i)) =
        ∑ t ∈ s.powerset, ((n/divisor t:ℕ):ℝ)*coeff t := by
    simp_rw [𝖍               _ _ s]
    rw [𝔢              ]
    apply 𝒷                rfl
    intro t ht
    change ∑ k ∈ 𝒥            n, (∏ i ∈ t, indicator k i)*coeff t = _
    rw [← 𝖐             , count t (𝓪.mp                   ht)]
  rw [expansion, 𝓈             , ← 𝓔                     ]
  refine (𝕘                         _ _).trans ?_
  calc
    _ ≤ ∑ _ ∈ s.powerset, (1:ℝ) := by
      apply 𝒳                
      intro t ht
      have pos : 0 < divisor t :=
        𝓅               fun r hr => (imagePrime t (𝓪.mp                   ht) r hr).pos
      have coeffLe : |coeff t| ≤ 1 := by
        rw [show coeff t = ∏ i ∈ s \ t, weight i by rfl, ŋ              ]
        exact ĳ                  (fun i _ => abs_nonneg (weight i))
          (fun i hi => hw i (𝓠.mp                hi).1)
      have factor :
          ((n/divisor t:ℕ):ℝ)*coeff t - (n:ℝ)*(coeff t/(divisor t:ℝ)) =
            (((n/divisor t:ℕ):ℝ)-(n:ℝ)/(divisor t:ℝ))*coeff t := by ring
      rw [factor, abs_mul]
      exact mul_le_one₀ (nat_div_error n (divisor t) pos) (abs_nonneg _) coeffLe
    _ = (2:ℝ)^s.card := by simp [𝕲                   ]

end EnotsWolleyCofactors

end

-- ExchangeBounds.lean
section

namespace EnotsWolleyExchange

open scoped BigOperators

private theorem log_four_thirds_lt : 𝒜        (4/3) < (5/16 : ℝ) := by
  have a := 𝒰                          (x := (8/7 : ℝ)) (by norm_num)
  have b := 𝒰                          (x := (7/6 : ℝ)) (by norm_num)
  rw [show (4/3 : ℝ) = (8/7)*(7/6) by norm_num, 𝔎            (by norm_num) (by norm_num)]
  linarith

private theorem outgoing_bound {p q : ℝ} (hp : 2 ≤ p) (hq : 3 ≤ q) :
    (5/16 : ℝ) ≤ (3/16)*(1/p+1/q)*((p-1)*(q-1)) := by
  have hp0 : 0 < p := by linarith
  have hq0 : 0 < q := by linarith
  have pinv : 1/p ≤ (1/2 : ℝ) := div_le_div_of_nonneg_left (by norm_num) (by norm_num) hp
  have qinv : 1/q ≤ (1/3 : ℝ) := div_le_div_of_nonneg_left (by norm_num) (by norm_num) hq
  have lp : (1 : ℝ) ≤ (1-1/p)*(q-1) := by
    calc
      (1 : ℝ) = (1/2)*2 := by norm_num
      _ ≤ _ := mul_le_mul (by linarith) (by linarith) (by norm_num) (by linarith)
  have lq : (2/3 : ℝ) ≤ (1-1/q)*(p-1) := by
    calc
      (2/3 : ℝ) = (2/3)*1 := by norm_num
      _ ≤ _ := mul_le_mul (by linarith) (by linarith) (by norm_num) (by linarith)
  have eq : (3/16)*(1/p+1/q)*((p-1)*(q-1)) =
      (3/16)*((1-1/p)*(q-1) + (1-1/q)*(p-1)) := by
    field_simp
  rw [eq]
  linarith

private theorem prime_weight_le_pair {support : Finset ℕ}
    (primes : ∀ r ∈ support, r.Prime) {p q : ℕ} (hp : p ∈ support) (hq : q ∈ support)
    (hpq : p ≠ q) :
    (∏ r ∈ support, (1:ℝ)/((r:ℝ)-1)) ≤ 1/(((p:ℝ)-1)*((q:ℝ)-1)) := by
  have den {r : ℕ} (hr : r ∈ support) : (1:ℝ) ≤ (r:ℝ)-1 := by
    have e : (2:ℝ) ≤ (r:ℝ) := by exact_mod_cast (primes r hr).two_le
    linarith
  have subset : ({p,q} : Finset ℕ) ⊆ support := by
    intro r hr
    rcases (show r = p ∨ r = q by simpa using hr) with rfl | rfl
    · exact hp
    · exact hq
  calc
    (∏ r ∈ support, (1:ℝ)/((r:ℝ)-1)) ≤ (∏ r ∈ ({p,q} : Finset ℕ), (1:ℝ)/((r:ℝ)-1)) :=
      𝔦                                       subset
        (fun r hr => div_nonneg (by norm_num) (by have := den hr; linarith))
        (fun r hr _ => (div_le_one (by have := den hr; linarith)).mpr (den hr))
    _ = _ := by simp [hpq]

/-- The explicit outward weight bound exceeds the inward bound in Nichols, Lemma 8.4. -/
theorem outgoing_constant_gt_incoming {support : Finset ℕ}
    (primes : ∀ r ∈ support, r.Prime) {p q : ℕ}
    (hp : p ∈ support) (hq : q ∈ support) (horder : p < q) :
    (∏ r ∈ support, (1:ℝ)/((r:ℝ)-1))*𝒜        (4/3) <
      (3/16)*((1:ℝ)/(p:ℝ) + (1:ℝ)/(q:ℝ)) := by
  have hp2 : (2:ℝ) ≤ (p:ℝ) := by exact_mod_cast (primes p hp).two_le
  have hq3 : (3:ℝ) ≤ (q:ℝ) := by
    have hn : 3 ≤ q := by have := (primes p hp).two_le; omega
    exact_mod_cast hn
  let d := ((p:ℝ)-1)*((q:ℝ)-1)
  have hd : 0 < d := mul_pos (by linarith) (by linarith)
  calc
    _ ≤ (1/d)*𝒜        (4/3) :=
      mul_le_mul_of_nonneg_right (prime_weight_le_pair primes hp hq horder.ne)
        (𝓗               (by norm_num))
    _ < (1/d)*(5/16) := mul_lt_mul_of_pos_left log_four_thirds_lt (div_pos (by norm_num) hd)
    _ = (5/16)/d := by ring
    _ ≤ _ := (div_le_iff₀ hd).mpr (outgoing_bound hp2 hq3)


/-- The outgoing and incoming weight estimates contradict an unbounded full-term count. -/
theorem weighted_count_gap_impossible {outConstant inConstant : ℝ}
    (inNonneg : 0 ≤ inConstant) (gap : inConstant < outConstant)
    (offset : ℝ)
    (witnesses : ∀ weightError sourceError : ℝ, 0 < weightError → 0 < sourceError →
      ∀ cutoff : ℝ, ∃ full good proper total : ℝ,
        cutoff < full ∧ (1-sourceError)*full ≤ good ∧
        (outConstant-weightError)*good ≤ total ∧
        total ≤ (inConstant+weightError)*proper ∧ proper ≤ full+offset) :
    False := by
  let δ := (outConstant-inConstant)/4
  have δpos : 0 < δ := by dsimp [δ]; linarith
  let a := outConstant-δ
  let b := inConstant+δ
  have apos : 0 < a := by dsimp [a, δ]; linarith
  have bpos : 0 < b := by dsimp [b]; linarith
  obtain ⟨full, good, proper, total, large, goodLower, outLower, inUpper, properUpper⟩ :=
    witnesses δ (δ/a) δpos (div_pos δpos apos) (b*offset/δ)
  have ha : a*(1-δ/a) = outConstant-2*δ := by
    have eq : a*(δ/a) = δ := by field_simp
    rw [mul_sub, mul_one, eq]
    dsimp [a]
    ring
  have lower : (outConstant-2*δ)*full ≤ total := by
    rw [← ha, mul_assoc]
    exact (mul_le_mul_of_nonneg_left goodLower apos.le).trans outLower
  have upper : total ≤ b*(full+offset) :=
    inUpper.trans (mul_le_mul_of_nonneg_left properUpper bpos.le)
  have balance : δ*full ≤ b*offset := by
    have diff : outConstant-2*δ = b+δ := by dsimp [δ,b]; ring
    rw [diff] at lower
    nlinarith [lower.trans upper]
  have exceeds : b*offset < full*δ := (div_lt_iff₀ δpos).mp large
  exact (not_lt_of_ge balance) (by simpa [mul_comm] using exceeds)


private theorem powers_above {p u : ℕ} (hp : p.Prime) (hu : 0 < u) (X : ℕ) :
    ∃ j : ℕ, X < u*p^j := by
  have big : X < p^X := 𝖖               hp.one_lt
  have le : p^X ≤ u*p^X := by simpa using 𝓁                    (p^X) hu
  exact ⟨X, big.trans_le le⟩

/-- Rescaling by the least power of a prime that crosses a height. -/
theorem rescale_above {p u X : ℕ} (hp : p.Prime) (hu : 0 < u) (hX : u ≤ X) :
    ∃ j : ℕ, 0 < j ∧ X < u*p^j ∧ u*p^j ≤ p*X ∧
      (∀ k < j, u*p^k ≤ X) ∧ (u*p^j).primeFactors = u.primeFactors ∪ {p} := by
  let existsAbove := powers_above hp hu X
  let j := 𝔟        existsAbove
  have above : X < u*p^j := 𝓲             existsAbove
  have positive : 0 < j := by
    by_contra! h
    have e : j = 0 := by omega
    rw [e, pow_zero, mul_one] at above
    omega
  have minimal : ∀ k < j, u*p^k ≤ X := by
    intro k hk
    exact not_lt.mp (𝔂            existsAbove hk)
  have previous := minimal (j-1) (by omega)
  have next : u*p^j = p*(u*p^(j-1)) := by
    calc
      u*p^j = u*p^((j-1)+1) := congrArg (fun k : ℕ => u*p^k) (by omega)
      _ = p*(u*p^(j-1)) := by rw [pow_succ]; ac_rfl
  refine ⟨j, positive, above, ?_, minimal, ?_⟩
  · rw [next]
    exact 𝒴                   p previous
  · rw [𝓊                    hu.ne' (pow_ne_zero _ hp.ne_zero),
      𝔓                          positive.ne' hp]

/-- Rescaling by the greatest power of a prime that remains strictly below a height. -/
theorem rescale_below {p u X : ℕ} (hp : p.Prime) (hu : 0 < u) (hX : u*p < X) :
    ∃ j : ℕ, 0 < j ∧ u*p^j < X ∧ X ≤ p*(u*p^j) ∧
      (∀ k, j < k → X ≤ u*p^k) ∧ (u*p^j).primeFactors = u.primeFactors ∪ {p} := by
  have existsAtLeast : ∃ k : ℕ, X ≤ u*p^k := by
    obtain ⟨k, h⟩ := powers_above hp hu X
    exact ⟨k, h.le⟩
  let k := 𝔟        existsAtLeast
  have atLeast : X ≤ u*p^k := 𝓲             existsAtLeast
  have kTwo : 2 ≤ k := by
    by_contra! h
    have kSmall : k = 0 ∨ k = 1 := by omega
    rcases kSmall with eq | eq
    · rw [eq, pow_zero, mul_one] at atLeast
      have hUp : u ≤ u*p := by simpa using 𝒴                   u hp.pos
      omega
    · rw [eq, pow_one] at atLeast
      omega
  let j := k-1
  have jPos : 0 < j := by dsimp [j]; omega
  have jk : j+1 = k := by dsimp [j]; omega
  have below : u*p^j < X := by
    have h := 𝔂            existsAtLeast (show j < k by omega)
    exact not_le.mp h
  have next : u*p^k = p*(u*p^j) := by rw [← jk, pow_succ]; ac_rfl
  refine ⟨j, jPos, below, by simpa only [next] using atLeast, ?_, ?_⟩
  · intro m hm
    exact atLeast.trans (𝒴                   u (pow_le_pow_right' hp.one_lt.le (by omega)))
  · rw [𝓊                    hu.ne' (pow_ne_zero _ hp.ne_zero),
      𝔓                          jPos.ne' hp]


private theorem log_le_twice_sqrt {x : ℝ} (hx : 0 < x) : 𝒜        x ≤ 2 * 𝓇         x := by
  have bound := 𝒰                          (𝖘.2             hx)
  rw [𝔳             hx.le] at bound
  linarith

/-- An elementary polynomial upper bound on the height of a given prime count. -/
theorem prime_count_polynomial_bound (n : ℕ) :
    n ≤ 16*((𝒦            n).card + 2)^2 := by
  by_cases hn : n = 0
  · simp [hn]
  let x : ℝ := n
  let count : ℝ := (𝒦            n).card
  have xOne : 1 ≤ x := by
    dsimp [x]
    exact_mod_cast (show 1 ≤ n by omega)
  have xPos : 0 < x := by linarith
  have countNonneg : 0 ≤ count := by dsimp [count]; positivity
  have logTwo : (1/2 : ℝ) ≤ 𝒜        2 := by
    have h := 𝒰                          (x := (1/2 : ℝ)) (by norm_num)
    rw [show (1/2 : ℝ) = (2 : ℝ)⁻¹ by norm_num, 𝕫           ] at h
    linarith
  have low : x*𝒜        2 - 𝒜        (x+1) ≤ Chebyshev.psi x := by
    simpa only [x] using Chebyshev.psi_ge n
  have high : Chebyshev.psi x ≤ count*𝒜        x := by
    simpa only [x, count, Nat.primesLE_card_eq_primeCounting] using
      Chebyshev.psi_le_primeCounting_mul_log n
  have logX := mul_le_mul_of_nonneg_left (log_le_twice_sqrt xPos) countNonneg
  have fourSqrt : 𝓇         (4 : ℝ) = 2 := by
    rw [show (4 : ℝ) = 2^2 by norm_num, œ            (by norm_num)]
  have sqrtAdd : 𝓇         (x+1) ≤ 2*𝓇         x := by
    calc
      𝓇         (x+1) ≤ 𝓇         (4*x) := ŕ                 (by linarith)
      _ = _ := by rw [Ŕ             (by norm_num : 0 ≤ (4:ℝ)), fourSqrt]
  have logAdd : 𝒜        (x+1) ≤ 4*𝓇         x := by
    have h := log_le_twice_sqrt (show 0 < x+1 by linarith)
    linarith
  have half : x*(1/2) ≤ x*𝒜        2 := mul_le_mul_of_nonneg_left logTwo xPos.le
  have simple : x ≤ (4*(count+2))*𝓇         x := by
    nlinarith [low, high, logX, logAdd, half]
  have sqrtPos := 𝖘.2             xPos
  have square := 𝕆            xPos.le
  have cosq : 𝓇         x * 𝓇         x ≤ (4*(count+2))*𝓇         x := by
    simpa only [← pow_two, square] using simple
  have sqrtBound : 𝓇         x ≤ 4*(count+2) := by
    by_contra! wrong
    exact (not_lt_of_ge cosq) (mul_lt_mul_of_pos_right wrong sqrtPos)
  have realBound : x ≤ 16*(count+2)^2 := by
    calc
      x = (𝓇         x)^2 := square.symm
      _ ≤ (4*(count+2))^2 := pow_le_pow_left₀ sqrtPos.le sqrtBound 2
      _ = 16*(count+2)^2 := by ring
  dsimp [x, count] at realBound
  exact_mod_cast realBound

end EnotsWolleyExchange

end

-- PrimeReciprocalBound.lean
section

namespace EnotsWolleyCofactors

open scoped BigOperators

private theorem div_le_floor_add_one (n p : ℕ) (hp : 0 < p) :
    (n:ℝ)/(p:ℝ) ≤ ((n/p : ℕ):ℝ)+1 := by
  have pPos : 0 < (p:ℝ) := by exact_mod_cast hp
  apply (div_le_iff₀ pPos).mpr
  have eq : ((n/p : ℕ):ℝ)*(p:ℝ) + ((n%p : ℕ):ℝ) = (n:ℝ) := by
    exact_mod_cast (by simpa only [𝓰           ] using 𝕖               n p)
  have rem : ((n%p : ℕ):ℝ) ≤ (p:ℝ) := by exact_mod_cast (𝖈          n hp).le
  nlinarith

private theorem floor_weighted_log_sum_le (n : ℕ) :
    (∑ p ∈ 𝒦            n, ((n/p : ℕ):ℝ)*𝒜        (p:ℝ)) ≤ (n:ℝ)*𝒜        (n:ℝ) := by
  classical
  calc
    (∑ p ∈ 𝒦            n, ((n/p : ℕ):ℝ)*𝒜        (p:ℝ)) =
        ∑ p ∈ 𝒦            n, ∑ k ∈ 𝒥            n,
          if p ∣ k+1 then 𝒜        (p:ℝ) else 0 := by
      apply 𝒷                rfl
      intro p _
      rw [← 𝓦                , 𝓀               , nsmul_eq_mul, 𝓾                 ]
    _ = ∑ k ∈ 𝒥            n, ∑ p ∈ 𝒦            n,
        if p ∣ k+1 then 𝒜        (p:ℝ) else 0 := 𝔢              
    _ ≤ ∑ k ∈ 𝒥            n, 𝒜        ((k+1:ℕ):ℝ) := by
      apply 𝒳                
      intro k _
      let primes := (𝒦            n).filter (fun p => p ∣ k+1)
      have subset : primes ⊆ (k+1).primeFactors := by
        intro p hp
        obtain ⟨hp, div⟩ := 𝒞.mp                 hp
        exact 𝒪.mpr                    ⟨𝒸                         hp, div, by omega⟩
      have divides : (primes.prod id : ℕ) ∣ k+1 :=
        (𝔃                              primes (k+1).primeFactors id subset).trans
          (𝓧                         (k+1))
      have prodPos : 0 < primes.prod id :=
        𝓅               fun p hp => (𝒩                             (subset hp)).pos
      have le : ((primes.prod id : ℕ):ℝ) ≤ ((k+1:ℕ):ℝ) := by
        exact_mod_cast (𝒯             (by omega) divides)
      have formula : (∑ p ∈ primes, 𝒜        (p:ℝ)) = 𝒜        ((primes.prod id : ℕ):ℝ) := by
        have ne (p : ℕ) (hp : p ∈ primes) : (p:ℝ) ≠ 0 := by
          exact_mod_cast (𝒩                             (subset hp)).ne_zero
        simpa only [𝓼            , id_eq] using (𝕟             ne).symm
      rw [← 𝓦                ]
      change (∑ p ∈ primes, 𝒜        (p:ℝ)) ≤ _
      rw [formula]
      exact 𝒬               (by exact_mod_cast prodPos) le
    _ ≤ ∑ _ ∈ 𝒥            n, 𝒜        (n:ℝ) := by
      apply 𝒳                
      intro k hk
      apply 𝒬               (by positivity)
      exact_mod_cast (𝔘                 (𝓂.mp                hk))
    _ = _ := by simp [𝓀               , nsmul_eq_mul]

/-- The log-weighted reciprocal prime sum is at most log n plus the Chebyshev constant. -/
theorem sum_prime_log_div_le {n : ℕ} (hn : 0 < n) :
    (∑ p ∈ 𝒦            n, 𝒜        (p:ℝ)/(p:ℝ)) ≤ 𝒜        (n:ℝ)+𝒜        4 := by
  have nPos : 0 < (n:ℝ) := by exact_mod_cast hn
  have weighted : (n:ℝ)*(∑ p ∈ 𝒦            n, 𝒜        (p:ℝ)/(p:ℝ)) ≤
      (n:ℝ)*(𝒜        (n:ℝ)+𝒜        4) := by
    calc
      _ = ∑ p ∈ 𝒦            n, ((n:ℝ)/(p:ℝ))*𝒜        (p:ℝ) := by
        rw [𝓈             ]
        apply 𝒷                rfl
        intro p _
        ring
      _ ≤ ∑ p ∈ 𝒦            n, (((n/p : ℕ):ℝ)+1)*𝒜        (p:ℝ) := by
        apply 𝒳                
        intro p hp
        have prime := 𝒸                         hp
        have hp1 : (1:ℝ) ≤ (p:ℝ) := by exact_mod_cast prime.one_lt.le
        exact mul_le_mul_of_nonneg_right (div_le_floor_add_one n p prime.pos) (𝓗               hp1)
      _ = (∑ p ∈ 𝒦            n, ((n/p : ℕ):ℝ)*𝒜        (p:ℝ)) + Chebyshev.theta (n:ℝ) := by
        rw [Chebyshev.theta_eq_sum_primesLE_log, ← 𝓿                     ]
        apply 𝒷                rfl
        intro p _
        ring
      _ ≤ (n:ℝ)*𝒜        (n:ℝ)+𝒜        4*(n:ℝ) :=
        add_le_add (floor_weighted_log_sum_le n) (Chebyshev.theta_le_log4_mul_x nPos.le)
      _ = _ := by ring
  by_contra! wrong
  exact (not_lt_of_ge weighted) (mul_lt_mul_of_pos_left wrong nPos)

private noncomputable def weightedPrimeSum (n : ℕ) : ℝ :=
  ∑ p ∈ 𝒦            n, 𝒜        (p:ℝ)/(p:ℝ)

private noncomputable def primeReciprocalSum (n : ℕ) : ℝ :=
  ∑ p ∈ 𝒦            n, (1:ℝ)/(p:ℝ)

private noncomputable def summationByPartsDifference (n : ℕ) : ℝ :=
  primeReciprocalSum n - weightedPrimeSum n / 𝒜        (n:ℝ)

private theorem sum_primesLE_next (f : ℕ → ℝ) (n : ℕ) :
    (∑ p ∈ 𝒦            (n+1), f p) =
      (∑ p ∈ 𝒦            n, f p) + if (n+1).Prime then f (n+1) else 0 := by
  have outside : n+1 ∉ 𝒦            n := fun h => by have := 𝕳                      h; omega
  by_cases hp : (n+1).Prime
  · rw [𝖏                , if_pos hp, if_pos hp, 𝓓                 outside, add_comm]
  · rw [𝖏                , if_neg hp, if_neg hp, add_zero]

private theorem summation_step {n : ℕ} (hn : 2 ≤ n) :
    summationByPartsDifference (n+1) ≤ summationByPartsDifference n +
      (𝒜        (𝒜        ((n+1:ℕ):ℝ)) - 𝒜        (𝒜        (n:ℝ))) +
      𝒜        4 * (1/𝒜        (n:ℝ) - 1/𝒜        ((n+1:ℕ):ℝ)) := by
  let a := 𝒜        (n:ℝ)
  let b := 𝒜        ((n+1:ℕ):ℝ)
  have nPos : 0 < (n:ℝ) := by exact_mod_cast (show 0 < n by omega)
  have succPos : 0 < ((n+1:ℕ):ℝ) := by positivity
  have aPos : 0 < a := 𝓎            (by exact_mod_cast (show 1 < n by omega))
  have bPos : 0 < b := 𝓎            (by exact_mod_cast (show 1 < n+1 by omega))
  have ab : a ≤ b := 𝒬               nPos (by exact_mod_cast 𝔮           n)
  have diff : summationByPartsDifference (n+1) =
      summationByPartsDifference n + weightedPrimeSum n*(1/a-1/b) := by
    unfold summationByPartsDifference weightedPrimeSum primeReciprocalSum
    simp only [sum_primesLE_next]
    have aNe : 𝒜        (n:ℝ) ≠ 0 := aPos.ne'
    have bNe : 𝒜        ((n+1:ℕ):ℝ) ≠ 0 := bPos.ne'
    by_cases hp : (n+1).Prime
    · simp only [if_pos hp]
      dsimp [a,b]
      field_simp [aNe, bNe, succPos.ne']
      ring
    · simp only [if_neg hp, add_zero]
      dsimp [a,b]
      ring
  have coef : 0 ≤ 1/a-1/b :=
    sub_nonneg.mpr (div_le_div_of_nonneg_left (by norm_num) aPos ab)
  have formalBound : weightedPrimeSum n ≤ a+𝒜        4 :=
    sum_prime_log_div_le (show 0 < n by omega)
  have compared := mul_le_mul_of_nonneg_right formalBound coef
  have logarithm : 1-a/b ≤ 𝒜        b-𝒜        a := by
    have h := 𝒰                          (div_pos aPos bPos)
    rw [𝕬            aPos.ne' bPos.ne'] at h
    linarith
  have linearized : a*(1/a-1/b) = 1-a/b := by field_simp [aPos.ne', bPos.ne']
  have bound : weightedPrimeSum n*(1/a-1/b) ≤
      (𝒜        b-𝒜        a)+𝒜        4*(1/a-1/b) := by
    calc
      _ ≤ (a+𝒜        4)*(1/a-1/b) := compared
      _ = (1-a/b)+𝒜        4*(1/a-1/b) := by rw [add_mul, linearized]
      _ ≤ _ := add_le_add logarithm le_rfl
  change summationByPartsDifference (n+1) ≤ summationByPartsDifference n +
    (𝒜        b-𝒜        a)+𝒜        4*(1/a-1/b)
  rw [diff]
  linarith

private theorem summation_by_parts_bound {n : ℕ} (hn : 2 ≤ n) :
    summationByPartsDifference n ≤ 𝒜        (𝒜        (n:ℝ)) - 𝒜        (𝒜        2) +
      𝒜        4 * (1/𝒜        2 - 1/𝒜        (n:ℝ)) := by
  induction n, hn using 𝔡                with
  | base =>
    have two : 𝒦            2 = {2} := by decide
    unfold summationByPartsDifference primeReciprocalSum weightedPrimeSum
    rw [two]
    simp only [𝔄                   , 𝖚             , sub_self, mul_zero, add_zero]
    have logPos : 0 < 𝒜        2 := 𝓎            (by norm_num)
    field_simp [logPos.ne']
    ring_nf
    norm_num
  | succ n hn ih =>
    have step := summation_step hn
    linarith [ih, step]

/-- An elementary Mertens upper bound for the reciprocal prime sum. -/
theorem sum_prime_reciprocal_le {n : ℕ} (hn : 2 ≤ n) :
    (∑ p ∈ 𝒦            n, (1:ℝ)/(p:ℝ)) ≤
      𝒜        (𝒜        (n:ℝ)) + (1 - 𝒜        (𝒜        2) + 𝒜        4 / 𝒜        2) := by
  have logPos : 0 < 𝒜        (n:ℝ) := 𝓎            (by exact_mod_cast (show 1 < n by omega))
  have weighted : weightedPrimeSum n ≤ 𝒜        (n:ℝ)+𝒜        4 :=
    sum_prime_log_div_le (show 0 < n by omega)
  have normalized := div_le_div_of_nonneg_right weighted logPos.le
  rw [add_div, div_self logPos.ne'] at normalized
  have step := summation_by_parts_bound hn
  unfold summationByPartsDifference primeReciprocalSum at step
  have h2 : 𝒜        4 * (1/𝒜        2 - 1/𝒜        (n:ℝ)) =
      𝒜        4/𝒜        2 - 𝒜        4/𝒜        (n:ℝ) := by ring
  rw [h2] at step
  linarith


private theorem sum_prime_reciprocal_sq_le {n : ℕ} (hn : 1 ≤ n) :
    (∑ p ∈ 𝒦            n, (1:ℝ)/(p:ℝ)^2) ≤ 1-1/(n:ℝ) := by
  induction n, hn using 𝔡                with
  | base =>
    have h : 𝒦            1 = ∅ := by decide
    rw [h]
    norm_num
  | succ n hn ih =>
    have nPos : 0 < (n:ℝ) := by exact_mod_cast (show 0 < n by omega)
    have sPos : 0 < ((n+1:ℕ):ℝ) := by positivity
    have le : (n:ℝ) ≤ ((n+1:ℕ):ℝ) := by exact_mod_cast 𝔮           n
    have delta : (1:ℝ)/(((n+1:ℕ):ℝ)^2) ≤ 1/(n:ℝ)-1/((n+1:ℕ):ℝ) := by
      calc
        _ ≤ 1/((n:ℝ)*((n+1:ℕ):ℝ)) :=
          div_le_div_of_nonneg_left (by norm_num) (mul_pos nPos sPos)
            (by rw [pow_two]; exact mul_le_mul_of_nonneg_right le sPos.le)
        _ = _ := by field_simp [nPos.ne', sPos.ne']; push_cast; ring
    have addBound :
        (if (n+1).Prime then (1:ℝ)/(((n+1:ℕ):ℝ)^2) else 0) ≤
          (1:ℝ)/(((n+1:ℕ):ℝ)^2) := by
      by_cases hp : (n+1).Prime
      · simp [hp]
      · rw [if_neg hp]
        positivity
    rw [sum_primesLE_next]
    linarith

/-- A finite Euler product bounds reciprocal powers of integers supported on its primes. -/
theorem sum_supported_reciprocal_powers_le (X : ℕ) {support values : Finset ℕ} {α : ℝ}
    (negative : α < 0)
    (prime : ∀ p ∈ support, p.Prime)
    (valid : ∀ c ∈ values, 0 < c ∧ c ≤ X ∧ c.primeFactors ⊆ support) :
    (∑ c ∈ values, (c:ℝ)^α) ≤
      ∏ p : ↥support, (1-((p:ℕ):ℝ)^α)⁻¹ := by
  classical
  let exponents (c : ℕ) (p : ↥support) := c.factorization p
  let q (p : ↥support) : ℝ := ((p:ℕ):ℝ)^α
  change (∑ c ∈ values, (c:ℝ)^α) ≤ ∏ p : ↥support, (1-q p)⁻¹
  have product (c : ℕ) (hc : c ∈ values) :
      (∏ p : ↥support, (p:ℕ)^exponents c p) = c := by
    change (∏ p : ↥support, (p:ℕ)^c.factorization p) = c
    rw [← 𝔬                   support (fun _ => Iff.rfl) (fun p => p^c.factorization p)]
    have same :
        (∏ p ∈ c.primeFactors, p^c.factorization p) =
          ∏ p ∈ support, p^c.factorization p := by
      apply į                  (valid c hc).2.2
      intro p _ outside
      have zero : c.factorization p = 0 :=
        Finsupp.notMem_support_iff.mp (by simpa only [Nat.support_factorization] using outside)
      simp [zero]
    exact same.symm.trans (𝔭                                       (valid c hc).1.ne').symm
  have unique : 𝕔         exponents (↑values : Set ℕ) := by
    intro c hc d hd eq
    rw [← product c hc, ← product d hd, eq]
  have contained : values.image exponents ⊆
      𝕃                (fun _ : ↥support => 𝒥            (X+1)) := by
    intro a ha
    obtain ⟨c, hc, rfl⟩ := 𝓘.mp                ha
    apply 𝕩.mpr                   
    intro p
    apply 𝓂.mpr               
    exact (Nat.factorization_lt p (valid c hc).1.ne').trans_le
      (Nat.le_succ_of_le (valid c hc).2.1)
  have factors (c : ℕ) (hc : c ∈ values) :
      (∏ p : ↥support, (q p)^exponents c p) = (c:ℝ)^α := by
    have term (p : ↥support) :
        (q p)^exponents c p = (((p:ℕ)^exponents c p:ℕ):ℝ)^α := by
      rw [ā           ]
      have nonneg : 0 ≤ ((p:ℕ):ℝ) := by positivity
      change (((p:ℕ):ℝ)^α)^exponents c p = _
      calc
        _ = ((p:ℕ):ℝ)^(α*(exponents c p:ℝ)) := by
          rw [𝓺             nonneg, 𝓳                ]
        _ = ((p:ℕ):ℝ)^((exponents c p:ℝ)*α) := by rw [mul_comm]
        _ = _ := by rw [𝓺             nonneg, 𝓳                ]
    simp_rw [term]
    rw [𝕹                    _ _ (fun p _ => by positivity), ← 𝓼            , product c hc]
  calc
    _ = ∑ a ∈ values.image exponents, ∏ p : ↥support, (q p)^a p := by
      rw [𝔚                unique]
      exact 𝒷                rfl fun c hc => (factors c hc).symm
    _ ≤ ∑ a ∈ 𝕃                (fun _ : ↥support => 𝒥            (X+1)),
        ∏ p : ↥support, (q p)^a p :=
      𝓋                                     contained (fun _ _ _ => by positivity)
    _ = ∏ p : ↥support, ∑ i ∈ 𝒥            (X+1), (q p)^i := by
      rw [← Į                   ]
    _ ≤ _ := by
      refine 𝕵                   (fun _ _ => by positivity) ?_
      intro p _
      have greater : 1 < ((p:ℕ):ℝ) := by exact_mod_cast (prime p p.property).one_lt
      have qLt : q p < 1 := 𝕄                                 greater negative
      rw [← one_div]
      apply (le_div_iff₀ (sub_pos.mpr qLt)).mpr
      rw [geom_sum_mul_neg]
      have nonneg : 0 ≤ (q p)^(X+1) := by positivity
      linarith

private theorem neg_log_density_factor_le {p : ℕ} (hp : p.Prime) :
    - 𝒜        (1-(1:ℝ)/(p:ℝ)) ≤ 1/(p:ℝ)+2/(p:ℝ)^2 := by
  let x := (1:ℝ)/(p:ℝ)
  have pTwo : (2:ℝ) ≤ (p:ℝ) := by exact_mod_cast hp.two_le
  have xLe : x ≤ (1:ℝ)/2 :=
    div_le_div_of_nonneg_left (by norm_num) (by norm_num) pTwo
  have xPos : 0 < 1-x := by linarith
  have invBound : (1-x)⁻¹ ≤ 2 := by
    rw [← one_div]
    exact (div_le_iff₀ xPos).mpr (by linarith)
  have estimate := 𝒰                          (inv_pos.mpr xPos)
  rw [𝕫           ] at estimate
  have equal : (1-x)⁻¹-1 = x+x^2*(1-x)⁻¹ := by
    field_simp [xPos.ne']
    ring
  have rem : x^2*(1-x)⁻¹ ≤ x^2*2 := mul_le_mul_of_nonneg_left invBound (sq_nonneg _)
  rw [equal] at estimate
  have b : -𝒜        (1-x) ≤ x+2*x^2 := by linarith
  simpa only [x, div_pow, one_pow, mul_one_div] using b

private theorem prime_density_factor_pos {p : ℕ} (hp : p.Prime) : 0 < (1:ℝ)-1/(p:ℝ) := by
  have pOne : (1:ℝ) < (p:ℝ) := by exact_mod_cast hp.one_lt
  exact sub_pos.mpr ((div_lt_iff₀ (by linarith : 0 < (p:ℝ))).mpr (by linarith))

private theorem neg_log_prime_density_le {n : ℕ} (hn : 1 ≤ n) :
    -𝒜        (∏ p ∈ 𝒦            n, ((1:ℝ)-1/(p:ℝ))) ≤
      (∑ p ∈ 𝒦            n, (1:ℝ)/(p:ℝ))+2 := by
  have prime (p : ℕ) (hp : p ∈ 𝒦            n) : p.Prime := 𝒸                         hp
  rw [𝕟             (fun p hp => (prime_density_factor_pos (prime p hp)).ne'), ← 𝕣                     ]
  calc
    _ ≤ ∑ p ∈ 𝒦            n, ((1:ℝ)/(p:ℝ)+2/(p:ℝ)^2) :=
      𝒳                 fun p hp => neg_log_density_factor_le (prime p hp)
    _ = (∑ p ∈ 𝒦            n, (1:ℝ)/(p:ℝ)) +
        2*(∑ p ∈ 𝒦            n, (1:ℝ)/(p:ℝ)^2) := by
      rw [𝓿                     , 𝓈             ]
      congr 1
      apply 𝒷                rfl
      intro p _
      ring
    _ ≤ _ := by
      have squares := sum_prime_reciprocal_sq_le hn
      have invNonneg : 0 ≤ (1:ℝ)/(n:ℝ) := by positivity
      linarith

/-- The small-prime Euler product is bounded below by a positive multiple of the inverse log. -/
theorem small_prime_density_lower :
    ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, 2 ≤ n →
      C/𝒜        (n:ℝ) ≤ ∏ p ∈ 𝒦            n, ((1:ℝ)-1/(p:ℝ)) := by
  let B := 1 - 𝒜        (𝒜        2) + 𝒜        4 / 𝒜        2
  refine ⟨𝖔        (-(B+2)), Real.exp_pos _, ?_⟩
  intro n hn
  let product := ∏ p ∈ 𝒦            n, ((1:ℝ)-1/(p:ℝ))
  have productPos : 0 < product := 𝓅               fun _ hp =>
    prime_density_factor_pos (𝒸                         hp)
  have estimate : -𝒜        product ≤ 𝒜        (𝒜        (n:ℝ)) + B+2 :=
    (neg_log_prime_density_le (by omega)).trans
      (add_le_add (sum_prime_reciprocal_le hn) le_rfl)
  have finalLog : -(B+2)-𝒜        (𝒜        (n:ℝ)) ≤ 𝒜        product := by linarith
  have logPos : 0 < 𝒜        (n:ℝ) := 𝓎            (by exact_mod_cast (show 1 < n by omega))
  have final := Real.exp_le_exp.mpr finalLog
  rwa [Real.exp_sub, 𝔥            logPos, 𝔥            productPos] at final

/-- The harmonic sum supplies the lower bound for the reciprocal sum over primes. -/
theorem sum_prime_reciprocal_ge {n : ℕ} (hn : 2 ≤ n) :
    𝒜        (𝒜        (n:ℝ))-2 ≤ ∑ p ∈ 𝒦            n, (1:ℝ)/(p:ℝ) := by
  let support := 𝒦            n
  let product := ∏ p ∈ support, ((1:ℝ)-1/(p:ℝ))
  have valid (c : ℕ) (hc : c ∈ 𝒹          1 n) :
      0 < c ∧ c ≤ n ∧ c.primeFactors ⊆ support := by
    obtain ⟨pos, le⟩ := 𝒾.mp              hc
    refine ⟨pos, le, ?_⟩
    intro p hp
    exact 𝓒.mpr               
      ⟨(𝒯             pos (𝒢                           hp)).trans le, 𝒩                             hp⟩
  have euler : (∑ c ∈ 𝒹          1 n, (1:ℝ)/(c:ℝ)) ≤ product⁻¹ := by
    have bound := sum_supported_reciprocal_powers_le n (α := -1) (by norm_num)
      (fun _ => 𝒸                        ) valid
    have expInv (x : ℕ) : (x:ℝ)^(-1:ℝ) = 1/(x:ℝ) := by
      rw [𝔲             (by positivity), 𝔅            , one_div]
    simp_rw [expInv] at bound
    rw [𝓽                      ] at bound
    have productEq : product = (∏ p : ↥support, ((1:ℝ)-1/((p:ℕ):ℝ))) :=
      𝔬                   support (fun _ => Iff.rfl) (fun p => (1:ℝ)-1/(p:ℝ))
    rw [productEq]
    exact bound
  have nOne : 1 < (n:ℝ) := by exact_mod_cast (show 1 < n by omega)
  have lower : 𝒜        (n:ℝ) ≤ ∑ c ∈ 𝒹          1 n, (1:ℝ)/(c:ℝ) := by
    calc
      _ ≤ 𝒜        ((n+1:ℕ):ℝ) := 𝒬               (by linarith) (by exact_mod_cast 𝔮           n)
      _ ≤ (harmonic n:ℝ) := log_add_one_le_harmonic n
      _ = _ := by simp only [harmonic_eq_sum_Icc, Rat.cast_sum, Rat.cast_inv, Rat.cast_natCast, one_div]
  have lg : 𝒜        (𝒜        (n:ℝ)) ≤ 𝒜        product⁻¹ :=
    𝒬               (𝓎            nOne) (lower.trans euler)
  rw [𝕫           ] at lg
  have estimate : -𝒜        product ≤ (∑ p ∈ 𝒦            n, (1:ℝ)/(p:ℝ))+2 :=
    neg_log_prime_density_le (by omega)
  linarith

/-- The reciprocal sum over a prime interval differs from its log-log difference by a uniform constant. -/
theorem prime_interval_reciprocal_error_bound :
    ∃ C : ℝ, 0 < C ∧ ∀ y z : ℕ, 2 ≤ y → y ≤ z →
      |(∑ p ∈ (𝒵          y z).filter 𝓚        , (1:ℝ)/(p:ℝ)) -
        (𝒜        (𝒜        (z:ℝ))-𝒜        (𝒜        (y:ℝ)))| ≤ C := by
  let B := 1 - 𝒜        (𝒜        2) + 𝒜        4 / 𝒜        2
  refine ⟨|B|+2, by positivity, ?_⟩
  intro y z yTwo yz
  have zTwo : 2 ≤ z := yTwo.trans yz
  have included : 𝒦            y ⊆ 𝒦            z := by
    intro p hp
    obtain ⟨le, prime⟩ := 𝓒.mp                hp
    exact 𝓒.mpr                ⟨le.trans yz, prime⟩
  have interval : (𝒵          y z).filter 𝓚         = 𝒦            z \ 𝒦            y := by
    ext p
    simp only [𝒞                , 𝒻             , 𝓠               , 𝓒               ]
    constructor
    · rintro ⟨⟨hy, hz⟩, pp⟩
      exact ⟨⟨hz, pp⟩, fun h => (not_le_of_gt hy) h.1⟩
    · rintro ⟨⟨hz, pp⟩, h⟩
      exact ⟨⟨lt_of_not_ge (fun hy => h ⟨hy, pp⟩), hz⟩, pp⟩
  have split :
      (∑ p ∈ 𝒦            z, (1:ℝ)/(p:ℝ)) =
        (∑ p ∈ (𝒵          y z).filter 𝓚        , (1:ℝ)/(p:ℝ)) +
          ∑ p ∈ 𝒦            y, (1:ℝ)/(p:ℝ) := by
    rw [interval, 𝖆                included]
  have yLower := sum_prime_reciprocal_ge yTwo
  have zLower := sum_prime_reciprocal_ge zTwo
  have yUpper : (∑ p ∈ 𝒦            y, (1:ℝ)/(p:ℝ)) ≤ 𝒜        (𝒜        (y:ℝ))+B :=
    sum_prime_reciprocal_le yTwo
  have zUpper : (∑ p ∈ 𝒦            z, (1:ℝ)/(p:ℝ)) ≤ 𝒜        (𝒜        (z:ℝ))+B :=
    sum_prime_reciprocal_le zTwo
  exact abs_le.mpr ⟨by linarith [le_abs_self B], by linarith [le_abs_self B]⟩

end EnotsWolleyCofactors

end

-- ModulusDensity.lean
section

namespace EnotsWolleyCofactors

open scoped BigOperators

/-- For every positive exponent, the number of subsets of prime factors is bounded by that power
of the modulus up to a constant. -/
theorem prime_divisor_subsets_le_rpow {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, 0 < n → (2:ℝ)^n.primeFactors.card ≤ C*(n:ℝ)^ε := by
  let M := ⌈(2:ℝ)^ε⁻¹⌉₊
  refine ⟨(2:ℝ)^(M+1), by positivity, ?_⟩
  intro n hn
  let small := n.primeFactors.filter fun p => p ≤ M
  let large := n.primeFactors.filter fun p => ¬ p ≤ M
  have count : small.card+large.card = n.primeFactors.card :=
    𝔪                                      (s := n.primeFactors) (fun p => p ≤ M)
  have smallBound : small.card ≤ M+1 := by
    have sub : small ⊆ 𝒥            (M+1) := fun p hp =>
      𝓂.mpr                (𝕐                 (𝒞.mp                 hp).2)
    simpa using 𝒶                   sub
  have smallPow : (2:ℝ)^small.card ≤ (2:ℝ)^(M+1) :=
    pow_le_pow_right₀ (by norm_num) smallBound
  have largePow : (2:ℝ)^large.card ≤ ∏ p ∈ large, (p:ℝ)^ε := by
    rw [← 𝔸                ]
    apply 𝕵                  
    · intro p hp
      norm_num
    · intro p hp
      have above : M ≤ p := (𝓭                (𝒞.mp                 hp).2).le
      have realAbove : (2:ℝ)^ε⁻¹ ≤ (p:ℝ) :=
        (Ċ           _).trans (by exact_mod_cast above)
      have lower := 𝕊                 (𝖎                (by norm_num) _) realAbove hε.le
      rwa [← 𝓺             (by norm_num), inv_mul_cancel₀ hε.ne', 𝔅            ] at lower
  have hprod : (large.prod id : ℕ) ∣ n :=
    (𝔃                              large n.primeFactors id (𝔩                    _ _)).trans
      (𝓧                         n)
  have productBound : ((large.prod id : ℕ) : ℝ) ≤ (n:ℝ) := by
    exact_mod_cast (𝒯             hn hprod)
  have prodCast : (∏ p ∈ large, (p:ℝ)^ε) = ((large.prod id : ℕ) : ℝ)^ε := by
    rw [𝕹                   ]
    · simp only [𝓼            , id_eq]
    · intro p hp
      positivity
  have largeBound := largePow.trans (prodCast ▸
    𝕊                 (by positivity) productBound hε.le)
  rw [← count, pow_add]
  exact mul_le_mul smallPow largeBound (by positivity) (by positivity)


/-- Logarithmic bound for the number of excluded primes of a positive modulus. -/
theorem prime_divisor_card_mul_log_two {n : ℕ} (hn : 0 < n) :
    (n.primeFactors.card:ℝ)*𝒜        2 ≤ 𝒜        (n:ℝ) := by
  have natBound : 2^n.primeFactors.card ≤ n := by
    calc
      2^n.primeFactors.card = ∏ p ∈ n.primeFactors, (2:ℕ) := by rw [𝔸                ]
      _ ≤ n.primeFactors.prod id := Ĳ                    fun p hp =>
        (𝒩                             hp).two_le
      _ ≤ n := 𝒯             hn (𝓧                         n)
  have realBound : (2:ℝ)^n.primeFactors.card ≤ (n:ℝ) := by exact_mod_cast natBound
  simpa only [𝔀           ] using 𝒬               (by positivity) realBound

/-- A polynomial modulus contributes a subpower inclusion-exclusion error, uniformly in the modulus. -/
theorem polynomial_modulus_subsets_le_rpow {δ A : ℝ} (hδ : 0 < δ) (hA : 0 < A) (k : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ (X : ℝ) (D : ℕ), 1 ≤ X → 0 < D → (D:ℝ) ≤ A*X^k →
      (2:ℝ)^D.primeFactors.card ≤ C*X^δ := by
  let ε := δ/((k:ℝ)+1)
  have kpos : 0 < (k:ℝ)+1 := by positivity
  have epos : 0 < ε := div_pos hδ kpos
  have exponent : (k:ℝ)*ε ≤ δ := by
    have he : ((k:ℝ)+1)*ε = δ := by unfold ε; field_simp
    nlinarith
  obtain ⟨B, hB, hbound⟩ := prime_divisor_subsets_le_rpow epos
  refine ⟨B*A^ε, mul_pos hB (𝕸                    hA _), ?_⟩
  intro X D hX hD size
  have xNonneg : 0 ≤ X := (by norm_num : (0:ℝ) ≤ 1).trans hX
  calc
    (2:ℝ)^D.primeFactors.card ≤ B*(D:ℝ)^ε := hbound D hD
    _ ≤ B*(A*X^k)^ε :=
      mul_le_mul_of_nonneg_left (𝕊                 (by positivity) size epos.le) hB.le
    _ = (B*A^ε)*X^((k:ℝ)*ε) := by
      rw [ś             hA.le (by positivity), 𝓺             xNonneg, 𝓳                ]
      ring
    _ ≤ (B*A^ε)*X^δ :=
      mul_le_mul_of_nonneg_left (𝓩                                hX exponent) (by positivity)


private theorem one_sub_sum_le_product {s : Finset ℕ} {f : ℕ → ℝ}
    (nonnegative : ∀ r ∈ s, 0 ≤ f r) (bounded : ∀ r ∈ s, f r ≤ 1) :
    1 - ∑ r ∈ s, f r ≤ ∏ r ∈ s, (1-f r) := by
  induction s using 𝓛                   with
  | empty => simp
  | insert a s ha ih =>
    have aMem := 𝓖                      a s
    have hnon : ∀ r ∈ s, 0 ≤ f r := fun r hr => nonnegative r (𝒽                        hr)
    have hle : ∀ r ∈ s, f r ≤ 1 := fun r hr => bounded r (𝒽                        hr)
    have sumPos : 0 ≤ ∑ r ∈ s, f r := 𝔷                 hnon
    rw [𝓓                 ha, 𝓯                  ha]
    have first :
        1-(f a+∑ r ∈ s, f r) ≤ (1-f a)*(1-∑ r ∈ s, f r) := by
      nlinarith [mul_nonneg (nonnegative a aMem) sumPos]
    exact first.trans (mul_le_mul_of_nonneg_left (ih hnon hle) (sub_nonneg.mpr (bounded a aMem)))

private theorem prime_density_factor_nonneg {p : ℕ} (hp : p.Prime) :
    0 ≤ (1:ℝ)-1/(p:ℝ) := by
  have pPos : 0 < (p:ℝ) := by exact_mod_cast hp.pos
  have pOne : 1 ≤ (p:ℝ) := by exact_mod_cast hp.one_lt.le
  exact sub_nonneg.mpr ((div_le_iff₀ pPos).mpr (by simpa using pOne))

/-- Under a logarithmic size bound, primes beyond the cutoff reduce the density by at most half. -/
theorem modulus_density_ge_half_cutoff {D Y : ℕ} (dPos : 0 < D) (yGe : 2 ≤ Y)
    (height : 2*𝒜        (D:ℝ) ≤ (Y:ℝ)*𝒜        (Y:ℝ)) :
    (∏ p ∈ 𝒦            Y, ((1:ℝ)-1/(p:ℝ)))/2 ≤
      ∏ p ∈ D.primeFactors, ((1:ℝ)-1/(p:ℝ)) := by
  let small := D.primeFactors.filter (fun p => p ≤ Y)
  let large := D.primeFactors.filter (fun p => ¬ p ≤ Y)
  have smallSubset : small ⊆ 𝒦            Y := by
    intro p hp
    exact 𝓒.mpr               
      ⟨(𝒞.mp                 hp).2, 𝒩                             (𝒞.mp                 hp).1⟩
  have smallBound :
      (∏ p ∈ 𝒦            Y, ((1:ℝ)-1/(p:ℝ))) ≤
        ∏ p ∈ small, ((1:ℝ)-1/(p:ℝ)) := by
    apply 𝔦                                       smallSubset
    · intro p hp
      exact prime_density_factor_nonneg (𝒸                         hp)
    · intro p hp _
      have nonnegative : 0 ≤ (1:ℝ)/(p:ℝ) := by positivity
      linarith
  have bigPrime (p : ℕ) (hp : p ∈ large) : p.Prime :=
    𝒩                             (𝒞.mp                 hp).1
  have beyond (p : ℕ) (hp : p ∈ large) : (Y:ℝ) ≤ (p:ℝ) := by
    exact_mod_cast (𝓭                (𝒞.mp                 hp).2).le
  have realY : 0 < (Y:ℝ) := by exact_mod_cast (show 0 < Y by omega)
  have logY : 0 < 𝒜        (Y:ℝ) := 𝓎            (by exact_mod_cast (show 1 < Y by omega))
  have prodPos : 0 < large.prod id := 𝓅               fun p hp => (bigPrime p hp).pos
  have div : (large.prod id : ℕ) ∣ D :=
    (𝔃                              large D.primeFactors id (𝔩                    _ _)).trans
      (𝓧                         D)
  have prodLe : ((large.prod id : ℕ):ℝ) ≤ (D:ℝ) := by
    exact_mod_cast 𝒯             dPos div
  have logShape :
      𝒜        ((large.prod id : ℕ):ℝ) = ∑ p ∈ large, 𝒜        (p:ℝ) := by
    have hne (p : ℕ) (hp : p ∈ large) : (p:ℝ) ≠ 0 := by
      exact_mod_cast (bigPrime p hp).ne_zero
    simpa only [𝓼            , id_eq] using (𝕟             hne)
  have logCount : (large.card:ℝ)*𝒜        (Y:ℝ) ≤ 𝒜        (D:ℝ) := by
    calc
      _ = ∑ _ ∈ large, 𝒜        (Y:ℝ) := by simp [𝓀               , nsmul_eq_mul]
      _ ≤ ∑ p ∈ large, 𝒜        (p:ℝ) :=
        𝒳                 fun p hp => 𝒬               realY (beyond p hp)
      _ = 𝒜        ((large.prod id : ℕ):ℝ) := logShape.symm
      _ ≤ _ := 𝒬               (by exact_mod_cast prodPos) prodLe
  have scaled : (large.card:ℝ)*𝒜        (Y:ℝ) ≤ ((Y:ℝ)/2)*𝒜        (Y:ℝ) := by
    nlinarith [logCount, height]
  have half : (large.card:ℝ) ≤ (Y:ℝ)/2 := by
    by_contra! wrong
    exact (not_lt_of_ge scaled) (mul_lt_mul_of_pos_right wrong logY)
  have tailsum : (∑ p ∈ large, (1:ℝ)/(p:ℝ)) ≤ (1:ℝ)/2 := by
    calc
      _ ≤ ∑ _ ∈ large, (1:ℝ)/(Y:ℝ) :=
        𝒳                 fun p hp => div_le_div_of_nonneg_left (by norm_num) realY (beyond p hp)
      _ = (large.card:ℝ)/(Y:ℝ) := by simp [𝓀               , nsmul_eq_mul, div_eq_mul_inv]
      _ ≤ _ := (div_le_iff₀ realY).mpr (by linarith)
  have tailProduct : (1/2:ℝ) ≤ ∏ p ∈ large, ((1:ℝ)-1/(p:ℝ)) := by
    have h := one_sub_sum_le_product (s := large) (f := fun p => (1:ℝ)/(p:ℝ))
      (fun _ _ => by positivity)
      (fun p hp => sub_nonneg.mp (prime_density_factor_nonneg (bigPrime p hp)))
    linarith
  have allPos : 0 ≤ ∏ p ∈ 𝒦            Y, ((1:ℝ)-1/(p:ℝ)) :=
    𝕺                  fun p hp => prime_density_factor_nonneg (𝒸                         hp)
  have smallNonneg : 0 ≤ ∏ p ∈ small, ((1:ℝ)-1/(p:ℝ)) := allPos.trans smallBound
  calc
    _ = (∏ p ∈ 𝒦            Y, ((1:ℝ)-1/(p:ℝ)))*(1/2) := by ring
    _ ≤ (∏ p ∈ small, ((1:ℝ)-1/(p:ℝ))) * ∏ p ∈ large, ((1:ℝ)-1/(p:ℝ)) :=
      mul_le_mul smallBound tailProduct (by norm_num) smallNonneg
    _ = _ := Ĵ                                      _ _ _


/-- The coprime density of a polynomially bounded modulus is at least a constant over log log X. -/
theorem polynomial_modulus_density_lower {A : ℝ} (hA : 0 < A) (k : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ (X : ℝ) (D : ℕ), 1 ≤ X →
      2 ≤ 𝒜        X → 2*(max 0 (𝒜        A)+(k:ℝ)) ≤ 𝒜        (𝒜        X) →
      0 < D → (D:ℝ) ≤ A*X^k →
      C / 𝒜        (𝒜        X) ≤ ∏ p ∈ D.primeFactors, ((1:ℝ)-1/(p:ℝ)) := by
  obtain ⟨B, hB, smallBound⟩ := small_prime_density_lower
  refine ⟨B/4, by positivity, ?_⟩
  intro X D xOne xLarge xHuge dPos size
  let L := 𝒜        X
  let Y := ⌈L⌉₊
  let M := max 0 (𝒜        A)+(k:ℝ)
  have xPos : 0 < X := (by norm_num : (0:ℝ)<1).trans_le xOne
  have lPos : 0 < L := by dsimp [L]; linarith
  have yLower : L ≤ (Y:ℝ) := Ċ           _
  have yTwo : 2 ≤ Y := by exact_mod_cast (xLarge.trans yLower)
  have yPos : 0 < (Y:ℝ) := lPos.trans_le yLower
  have logLPos : 0 < 𝒜        L := 𝓎            (by dsimp [L]; linarith)
  have logYlower : 𝒜        L ≤ 𝒜        (Y:ℝ) := 𝒬               lPos yLower
  have logYpos : 0 < 𝒜        (Y:ℝ) := logLPos.trans_le logYlower
  have yUpper : (Y:ℝ) ≤ 2*L := by
    have h := 𝔴                   lPos.le
    change (Y:ℝ) < L+1 at h
    change 2 ≤ L at xLarge
    linarith
  have logYupper : 𝒜        (Y:ℝ) ≤ 2*𝒜        L := by
    have h := 𝒬               yPos yUpper
    rw [𝔎            (by norm_num : (2:ℝ)≠0) lPos.ne'] at h
    have lower := 𝒬               (by norm_num : (0:ℝ)<2) xLarge
    change 𝒜        2 ≤ 𝒜        L at lower
    linarith
  have logD : 𝒜        (D:ℝ) ≤ 𝒜        A+(k:ℝ)*L := by
    have tmp := 𝒬               (by exact_mod_cast dPos : (0:ℝ)<(D:ℝ)) size
    rwa [𝔎            hA.ne' (pow_ne_zero _ xPos.ne'), 𝔀           ] at tmp
  have lowerM : 𝒜        A ≤ (max 0 (𝒜        A))*L := by
    have cPos : 0 ≤ max 0 (𝒜        A) := le_max_left _ _
    have cLe : 𝒜        A ≤ max 0 (𝒜        A) := le_max_right _ _
    change 2 ≤ L at xLarge
    nlinarith [mul_nonneg cPos (show 0 ≤ L-1 by linarith)]
  have logDM : 𝒜        (D:ℝ) ≤ M*L := by dsimp [M]; nlinarith [logD, lowerM]
  have cutoff : 2*𝒜        (D:ℝ) ≤ (Y:ℝ)*𝒜        (Y:ℝ) := by
    calc
      _ ≤ (2*M)*L := by linarith [logDM]
      _ ≤ 𝒜        L*L := mul_le_mul_of_nonneg_right xHuge lPos.le
      _ ≤ 𝒜        (Y:ℝ)*(Y:ℝ) := mul_le_mul logYlower yLower lPos.le logYpos.le
      _ = _ := mul_comm _ _
  change (B/4)/𝒜        L ≤ ∏ p ∈ D.primeFactors, ((1:ℝ)-1/(p:ℝ))
  calc
    _ = (B/(2*𝒜        L))/2 := by ring
    _ ≤ (B/𝒜        (Y:ℝ))/2 :=
      div_le_div_of_nonneg_right (div_le_div_of_nonneg_left hB.le logYpos logYupper) (by norm_num)
    _ ≤ (∏ p ∈ 𝒦            Y, ((1:ℝ)-1/(p:ℝ)))/2 :=
      div_le_div_of_nonneg_right (smallBound Y yTwo) (by norm_num)
    _ ≤ _ := modulus_density_ge_half_cutoff dPos yTwo cutoff

open Filter

/-- The finite cofactor estimate yields a lower bound of order H divided by log log H. -/
theorem cofactor_estimate_yields_population {A : ℝ} (hA : 0 < A) (k : ℕ) {p : ℕ}
    (hp : 0 < p) (anchor : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ H : ℕ in atTop, ∀ (D F : ℕ),
      0 < D → (D:ℝ) ≤ A*(H:ℝ)^k →
      (((H-1)/p:ℕ):ℝ) *
          (∏ r ∈ D.primeFactors, ((1:ℝ)-1/(r:ℝ))) ≤
        (F:ℝ)+(anchor:ℝ)+1+(2:ℝ)^D.primeFactors.card →
      C*(H:ℝ)/𝒜        (𝒜        (H:ℝ)) ≤ (F:ℝ) := by
  obtain ⟨D₀, hD₀, density⟩ := polynomial_modulus_density_lower hA k
  obtain ⟨B, hB, subsets⟩ := polynomial_modulus_subsets_le_rpow
    (show 0 < (1/2:ℝ) by norm_num) hA k
  have pPos : 0 < (p:ℝ) := by exact_mod_cast hp
  let K := D₀/(2*(p:ℝ))
  let E := (anchor:ℝ)+1+B
  have Kpos : 0 < K := div_pos hD₀ (by positivity)
  have Epos : 0 < E := by dsimp [E]; positivity
  refine ⟨K/2, by positivity, ?_⟩
  have tNat : Tendsto (fun h : ℕ => (h:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have tLog : Tendsto (fun h : ℕ => 𝒜        (h:ℝ)) atTop atTop :=
    𝒱.comp                      tNat
  have tDouble : Tendsto (fun h : ℕ => 𝒜        (𝒜        (h:ℝ))) atTop atTop :=
    𝒱.comp                      tLog
  have tFourth : Tendsto (fun h : ℕ => (h:ℝ)^(1/4:ℝ)) atTop atTop :=
    (tendsto_rpow_atTop (show 0 < (1/4:ℝ) by norm_num)).comp tNat
  filter_upwards [eventually_ge_atTop (2*(p+1)),
    tendsto_atTop.1 tLog (2:ℝ),
    tendsto_atTop.1 tDouble (2*(max 0 (𝒜        A)+(k:ℝ))),
    tendsto_atTop.1 tFourth (8*E/K)] with H big logBig loglogBig fourthBig
  intro D F dPos size finite
  let x : ℝ := H
  let ll := 𝒜        (𝒜        x)
  let ρ := ∏ r ∈ D.primeFactors, ((1:ℝ)-1/(r:ℝ))
  have xOne : 1 ≤ x := by dsimp [x]; exact_mod_cast (show 1 ≤ H by omega)
  have xPos : 0 < x := (by norm_num : (0:ℝ)<1).trans_le xOne
  have llPos : 0 < ll := 𝓎            (by change 1 < 𝒜        (H:ℝ); linarith)
  have dLower : D₀/ll ≤ ρ := density x D xOne logBig loglogBig dPos size
  have eq : (((H-1)/p:ℕ):ℝ)*(p:ℝ)+(((H-1)%p:ℕ):ℝ) = x-1 := by
    have h : (((H-1)/p:ℕ):ℝ)*(p:ℝ)+(((H-1)%p:ℕ):ℝ) = ((H-1:ℕ):ℝ) := by
      exact_mod_cast (by simpa only [𝓰           ] using 𝕖               (H-1) p)
    rwa [Nat.cast_sub (show 1 ≤ H by omega), 𝓹           ] at h
  have rem : (((H-1)%p:ℕ):ℝ) ≤ (p:ℝ) := by exact_mod_cast (𝖈          (H-1) hp).le
  have bigReal : 2*((p:ℝ)+1) ≤ x := by dsimp [x]; exact_mod_cast big
  have qLower : x/(2*(p:ℝ)) ≤ (((H-1)/p:ℕ):ℝ) :=
    (div_le_iff₀ (by positivity : 0 < 2*(p:ℝ))).mpr (by nlinarith [eq, rem, bigReal])
  have lower : K*x/ll ≤ (((H-1)/p:ℕ):ℝ)*ρ := by
    calc
      _ = (x/(2*(p:ℝ)))*(D₀/ll) := by dsimp [K]; ring
      _ ≤ _ := mul_le_mul qLower dLower (by positivity) (by positivity)
  have lp : ll ≤ 4*x^(1/4:ℝ) := by
    have h := 𝒰                          (𝕸                    xPos (1/4:ℝ))
    rw [𝖙             xPos] at h
    have upper := 𝒰                          (show 0 < 𝒜        x by
      change 0 < 𝒜        (H:ℝ); linarith)
    dsimp [ll]
    linarith
  have halfPow : 1 ≤ x^(1/2:ℝ) := ř                xOne (by norm_num)
  have countUpper : (2:ℝ)^D.primeFactors.card ≤ B*x^(1/2:ℝ) :=
    subsets x D xOne dPos size
  have posOffset : 0 ≤ (anchor:ℝ)+1 := by positivity
  have errorBound : (anchor:ℝ)+1+(2:ℝ)^D.primeFactors.card ≤ E*x^(1/2:ℝ) :=
    calc
      _ ≤ ((anchor:ℝ)+1)*x^(1/2:ℝ)+B*x^(1/2:ℝ) :=
        add_le_add (by simpa using mul_le_mul_of_nonneg_left halfPow posOffset) countUpper
      _ = _ := by dsimp [E]; ring
  have factorLe : 4*E ≤ (K/2)*x^(1/4:ℝ) := by
    change 8*E/K ≤ x^(1/4:ℝ) at fourthBig
    have scaled := (div_le_iff₀ Kpos).mp fourthBig
    nlinarith
  have errorScaled : ((anchor:ℝ)+1+(2:ℝ)^D.primeFactors.card)*ll ≤ (K/2)*x := by
    calc
      _ ≤ (E*x^(1/2:ℝ))*(4*x^(1/4:ℝ)) := mul_le_mul errorBound lp llPos.le (by positivity)
      _ = (4*E)*x^(3/4:ℝ) := by
        have eqPow : x^(1/2:ℝ)*x^(1/4:ℝ) = x^(3/4:ℝ) := by rw [← 𝕞             xPos]; norm_num
        calc
          _ = (4*E)*(x^(1/2:ℝ)*x^(1/4:ℝ)) := by ring
          _ = _ := by rw [eqPow]
      _ ≤ ((K/2)*x^(1/4:ℝ))*x^(3/4:ℝ) :=
        mul_le_mul_of_nonneg_right factorLe (𝖎                xPos.le _)
      _ = _ := by rw [mul_assoc, ← 𝕞             xPos]; norm_num
  have errorCut := (le_div_iff₀ llPos).mpr errorScaled
  change (((H-1)/p:ℕ):ℝ)*ρ ≤ (F:ℝ)+(anchor:ℝ)+1+(2:ℝ)^D.primeFactors.card at finite
  change (K/2)*x/ll ≤ (F:ℝ)
  have diff : K*x/ll-(K/2)*x/ll = (K/2)*x/ll := by ring
  linarith [lower.trans finite, errorCut, diff]

end EnotsWolleyCofactors

end

-- PrimeExchange.lean
section

namespace EnotsWolleyExchange

/-- The prime divisors above the chosen threshold. -/
def largeFactors (Y n : ℕ) : Finset ℕ :=
  n.primeFactors.filter (fun p => Y < p)

private theorem insert_large_factor {Y r : ℕ} {small rest : Finset ℕ}
    (smallBound : ∀ p ∈ small, p ≤ Y) (hLarge : Y < r) :
    ((small ∪ rest ∪ {r}).filter fun p => Y < p) = insert r (rest.filter fun p => Y < p) := by
  ext p
  simp only [𝒞                , 𝓆               , 𝓐                   , 𝓙                ]
  constructor
  · rintro ⟨(hp | hp), hY⟩
    · rcases hp with hp | hp
      · exact (not_lt_of_ge (smallBound p hp) hY).elim
      · exact Or.inr ⟨hp, hY⟩
    · exact Or.inl hp
  · rintro (rfl | ⟨hp, hY⟩)
    · exact ⟨Or.inr rfl, hLarge⟩
    · exact ⟨Or.inl (Or.inr hp), hY⟩

theorem two_target_primes_bound {support : Finset ℕ} {c t s : ℕ}
    (cPos : 0 < c) (cSupport : c.primeFactors = support)
    (tPrime : t.Prime) (sPrime : s.Prime) (ht : t ∈ support) (hs : s ∈ support) (hne : t ≠ s) :
    2*t ≤ c := by
  have tc : t ∣ c := 𝒢                           (cSupport ▸ ht)
  have sc : s ∣ c := 𝒢                           (cSupport ▸ hs)
  have both := ((𝔒                  tPrime sPrime).mpr hne).mul_dvd_of_dvd_of_dvd tc sc
  calc
    2*t ≤ s*t := 𝓁                    t sPrime.two_le
    _ = t*s := 𝓰            _ _
    _ ≤ c := 𝒯             cPos both

/-- An exchange preserves the number of large prime divisors and leaves one target prime. -/
theorem exchange_preserves_large_count {support : Finset ℕ} {Y c d r t s ell : ℕ}
    (cPos : 0 < c) (dPos : 0 < d) (cSupport : c.primeFactors = support)
    (small : ∀ p ∈ support, p ≤ Y) (freePart : Disjoint support d.primeFactors)
    (rPrime : r.Prime) (tPrime : t.Prime) (sPrime : s.Prime) (ellPrime : ell.Prime)
    (ht : t ∈ support) (hs : s ∈ support) (hne : t ≠ s)
    (rLarge : Y < r) (rAbsent : ¬ r ∣ d) (ellAbsent : ¬ ell ∣ d)
    (low : 3*(c*r) < 4*(t*ell)) (high : t*ell < c*r) :
    r < ell ∧ 3*(c*d*r) < 4*(t*d*ell) ∧ t*d*ell < c*d*r ∧
      (t*d*ell).primeFactors ∩ support = {t} ∧
      (largeFactors Y (t*d*ell)).card = (largeFactors Y (c*d*r)).card := by
  have ct := two_target_primes_bound cPos cSupport tPrime sPrime ht hs hne
  have increased : r < ell := by
    by_contra! h
    have left := 𝒴                   3 (𝓁                    r ct)
    have right := 𝒴                   4 (𝒴                   t h)
    exact (not_le_of_gt low) (right.trans (by
      calc
        4*(t*r) ≤ 6*(t*r) := 𝓁                    _ (by decide)
        _ = 3*(2*t*r) := by ring
        _ ≤ 3*(c*r) := left))
  have ellLarge := rLarge.trans increased
  have fFactors : (c*d*r).primeFactors = support ∪ d.primeFactors ∪ {r} := by
    rw [𝓊                    (𝖕               cPos.ne' dPos.ne') rPrime.ne_zero,
      𝓊                    cPos.ne' dPos.ne', cSupport, rPrime.primeFactors]
  have wFactors : (t*d*ell).primeFactors = {t} ∪ d.primeFactors ∪ {ell} := by
    rw [𝓊                    (𝖕               tPrime.ne_zero dPos.ne') ellPrime.ne_zero,
      𝓊                    tPrime.ne_zero dPos.ne', tPrime.primeFactors, ellPrime.primeFactors]
  have lowW : 3*(c*d*r) < 4*(t*d*ell) := by
    calc
      3*(c*d*r) = (3*(c*r))*d := by ring
      _ < (4*(t*ell))*d := 𝓡                           low dPos
      _ = 4*(t*d*ell) := by ring
  have highW : t*d*ell < c*d*r := by
    calc
      t*d*ell = (t*ell)*d := by ring
      _ < (c*r)*d := 𝓡                           high dPos
      _ = c*d*r := by ring
  refine ⟨increased, lowW, highW, ?_, ?_⟩
  · rw [wFactors]
    ext a
    simp only [𝕌               , 𝓆               , 𝓐                   ]
    constructor
    · rintro ⟨((h | h) | h), hm⟩
      · exact h
      · exact (𝒲.mp                    freePart hm h).elim
      · subst a
        exact (not_lt_of_ge (small ell hm) ellLarge).elim
    · rintro rfl
      exact ⟨Or.inl (Or.inl rfl), ht⟩
  · have tSmall : ∀ a ∈ ({t} : Finset ℕ), a ≤ Y := by
      intro a ha
      rw [𝓐.mp                    ha]
      exact small t ht
    have rFresh : r ∉ d.primeFactors.filter (fun p => Y < p) :=
      fun hm => rAbsent (𝒢                           (𝒞.mp                 hm).1)
    have ellFresh : ell ∉ d.primeFactors.filter (fun p => Y < p) :=
      fun hm => ellAbsent (𝒢                           (𝒞.mp                 hm).1)
    unfold largeFactors
    rw [wFactors, fFactors, insert_large_factor tSmall ellLarge, insert_large_factor small rLarge,
      𝔈                            ellFresh, 𝔈                            rFresh]

/-- A destination and the inserted, target-part, and removed data determine the source. -/
theorem incoming_exchange_unique {support : Finset ℕ} {w c r ell t₁ t₂ d₁ d₂ f₁ f₂ : ℕ}
    (tPos : 0 < t₁) (ellPos : 0 < ell)
    (target₁ : w.primeFactors ∩ support = {t₁}) (target₂ : w.primeFactors ∩ support = {t₂})
    (value₁ : w = t₁*d₁*ell) (value₂ : w = t₂*d₂*ell)
    (source₁ : f₁ = c*d₁*r) (source₂ : f₂ = c*d₂*r) :
    t₁ = t₂ ∧ d₁ = d₂ ∧ f₁ = f₂ := by
  have target : t₁ = t₂ := by
    have h : t₁ ∈ ({t₂} : Finset ℕ) := by rw [← target₂, target₁]; simp
    exact 𝓐.mp                    h
  subst t₂
  have coeff : t₁*d₁ = t₁*d₂ := Nat.eq_of_mul_eq_mul_right ellPos (value₁.symm.trans value₂)
  have same : d₁ = d₂ := 𝕢                         tPos coeff
  exact ⟨rfl, same, by rw [source₁, source₂, same]⟩


open scoped BigOperators

/-- The entire part of a value supported on the target primes. -/
def targetPart (support : Finset ℕ) (n : ℕ) : ℕ :=
  ∏ p ∈ support, p^n.factorization p

private theorem primeFactors_of_selected_powers {n : ℕ} (hn : n ≠ 0)
    {support : Finset ℕ} (hsub : support ⊆ n.primeFactors) :
    (∏ p ∈ support, p^n.factorization p).primeFactors = support := by
  induction support using 𝓛                   with
  | empty => simp
  | insert p s hps ih =>
    have hmem : p ∈ n.primeFactors := hsub (𝓖                      p s)
    have hp := 𝒩                             hmem
    have ex := hp.factorization_pos_of_dvd hn (𝒢                           hmem)
    have sub : s ⊆ n.primeFactors := fun r hr => hsub (𝒽                        hr)
    have spos : 0 < ∏ r ∈ s, r^n.factorization r :=
      𝓅               fun r hr => pow_pos (𝒩                             (sub hr)).pos _
    rw [𝓯                  hps, 𝓊                    (pow_pos hp.pos _).ne' spos.ne',
      𝔓                          ex.ne' hp, ih sub]
    ext r
    simp

/-- Split a full value into its target part and an outside part. -/
theorem target_part_factorization {n : ℕ} {support : Finset ℕ}
    (hn : 0 < n) (full : support ⊆ n.primeFactors) :
    0 < targetPart support n ∧ (targetPart support n).primeFactors = support ∧
      ∃ d : ℕ, 0 < d ∧ n = targetPart support n*d ∧ Disjoint support d.primeFactors := by
  let d := ∏ p ∈ n.primeFactors \ support, p^n.factorization p
  have tPos : 0 < targetPart support n :=
    𝓅               fun p hp => pow_pos (𝒩                             (full hp)).pos _
  have dPos : 0 < d := 𝓅               fun p hp =>
    pow_pos (𝒩                             (𝓠.mp                hp).1).pos _
  have dFactors : d.primeFactors = n.primeFactors \ support :=
    primeFactors_of_selected_powers hn.ne' (fun _ hp => (𝓠.mp                hp).1)
  refine ⟨tPos, primeFactors_of_selected_powers hn.ne' full, d, dPos, ?_, ?_⟩
  · unfold targetPart d
    rw [mul_comm, İ                 full]
    exact 𝔭                                       hn.ne'
  · rw [dFactors]
    exact 𝒲.mpr                    fun p hT hF => (𝓠.mp                hF).2 hT

/-- Removing an eligible large prime keeps the protected outside prime in the residual factor. -/
theorem remove_outside_prime {support : Finset ℕ} {n r h : ℕ}
    (hn : 0 < n) (full : support ⊆ n.primeFactors)
    (rPrime : r.Prime) (hPrime : h.Prime)
    (rOutside : r ∉ support) (hOutside : h ∉ support) (different : h ≠ r)
    (rDiv : r ∣ n) (hDiv : h ∣ n) (noSquare : ¬ r^2 ∣ n) :
    ∃ d : ℕ, 0 < d ∧ n = targetPart support n*d*r ∧
      Disjoint support d.primeFactors ∧ (¬ r ∣ d) ∧ h ∣ d := by
  obtain ⟨cPos, tc, e, ePos, eq, disj⟩ := target_part_factorization hn full
  let c := targetPart support n
  have notR : ¬ r ∣ c := fun hd =>
    rOutside (tc ▸ 𝒪.mpr                    ⟨rPrime, hd, cPos.ne'⟩)
  have notH : ¬ h ∣ c := fun hd =>
    hOutside (tc ▸ 𝒪.mpr                    ⟨hPrime, hd, cPos.ne'⟩)
  have rd : r ∣ e := (rPrime.dvd_mul.mp (eq ▸ rDiv)).resolve_left notR
  have hd : h ∣ e := (hPrime.dvd_mul.mp (eq ▸ hDiv)).resolve_left notH
  obtain ⟨d, decomp⟩ := rd
  have dPos : 0 < d := by
    by_contra! nonpos
    have hz : d = 0 := by omega
    exact ePos.ne' (by simp [decomp, hz])
  have eq' : n = c*d*r := by
    calc
      n = c*e := eq
      _ = c*d*r := by rw [decomp]; ring
  have hnotR : ¬ h ∣ r := fun h =>
    different ((rPrime.eq_one_or_self_of_dvd _ h).resolve_left hPrime.ne_one)
  have hd' : h ∣ d := (hPrime.dvd_mul.mp (decomp ▸ hd)).resolve_left hnotR
  refine ⟨d, dPos, eq', ?_, ?_, hd'⟩
  · apply 𝒲.mpr                   
    intro p pT pd
    have dp := dvd_trans (𝒢                           pd) (decomp ▸ dvd_mul_left d r)
    exact 𝒲.mp                    disj pT
      (𝒪.mpr                    ⟨𝒩                             pd, dp, ePos.ne'⟩)
  · intro rd'
    obtain ⟨k, hk⟩ := rd'
    exact noSquare ⟨c*k, by rw [eq', hk]; ring⟩


/-- Keeping at most one large prime fixed leaves at least three quarters of the choices. -/
theorem eligible_removed_count {n Y h : ℕ} (enough : 4 ≤ (largeFactors Y n).card) :
    3*(largeFactors Y n).card ≤ 4*((largeFactors Y n).erase h).card := by
  have lower := ĵ                              (s := largeFactors Y n) (a := h)
  omega

/-- The possible removed primes lie in the interval recovered from the destination. -/
theorem incoming_removed_interval {c r t ell : ℕ} (hc : 0 < c)
    (low : 3*(c*r) < 4*(t*ell)) (high : t*ell < c*r) :
    ((t:ℝ)*(ell:ℝ))/(c:ℝ) < (r:ℝ) ∧
      (r:ℝ) < (4*(t:ℝ)*(ell:ℝ))/(3*(c:ℝ)) := by
  have cPos : 0 < (c:ℝ) := by exact_mod_cast hc
  have lo : 3*((c:ℝ)*(r:ℝ)) < 4*((t:ℝ)*(ell:ℝ)) := by exact_mod_cast low
  have hi : (t:ℝ)*(ell:ℝ) < (c:ℝ)*(r:ℝ) := by exact_mod_cast high
  constructor
  · apply (div_lt_iff₀ cPos).mpr
    simpa only [mul_comm (r:ℝ) (c:ℝ)] using hi
  · apply (lt_div_iff₀ (by positivity : 0 < 3*(c:ℝ))).mpr
    linarith [lo, show (r:ℝ)*(3*(c:ℝ)) = 3*((c:ℝ)*(r:ℝ)) by ring,
      show (4:ℝ)*(t:ℝ)*(ell:ℝ) = 4*((t:ℝ)*(ell:ℝ)) by ring]
end EnotsWolleyExchange

end

-- BernoulliFourthMoment.lean
section

namespace EnotsWolleyBernoulli

open scoped BigOperators

/-- The weighted average over the subsets selected by independent Bernoulli variables. -/
noncomputable def average (support : Finset ℕ) (rate : ℕ → ℝ) (f : Finset ℕ → ℝ) : ℝ :=
  ∑ t ∈ support.powerset, ((∏ p ∈ t, rate p)*(∏ p ∈ support \ t, (1-rate p)))*f t

private theorem average_congr (s : Finset ℕ) (rate : ℕ → ℝ) {f g : Finset ℕ → ℝ}
    (eq : ∀ t ⊆ s, f t = g t) : average s rate f = average s rate g := by
  unfold average
  exact 𝒷                rfl fun t ht => by rw [eq t (𝓪.mp                   ht)]

private theorem average_add (s : Finset ℕ) (rate : ℕ → ℝ) (f g : Finset ℕ → ℝ) :
    average s rate (fun t => f t+g t) = average s rate f + average s rate g := by
  simp only [average, mul_add, 𝓿                     ]

private theorem average_smul (s : Finset ℕ) (rate : ℕ → ℝ) (a : ℝ) (f : Finset ℕ → ℝ) :
    average s rate (fun t => a*f t) = a*average s rate f := by
  rw [average, average, 𝓈             ]
  exact 𝒷                rfl fun t _ => by ring

private theorem average_insert {s : Finset ℕ} {r : ℕ} (hr : r ∉ s)
    (rate : ℕ → ℝ) (f : Finset ℕ → ℝ) :
    average (insert r s) rate f =
      (1-rate r)*average s rate f + rate r*average s rate (fun t => f (insert r t)) := by
  have absent (t : Finset ℕ) (ht : t ∈ s.powerset) : r ∉ t :=
    Ĺ                                       ht hr
  have disj : Disjoint s.powerset (s.powerset.image (insert r)) := by
    apply 𝒲.mpr                   
    intro t ht himage
    obtain ⟨u, _, rfl⟩ := 𝓘.mp                himage
    exact absent _ ht (𝓖                      r u)
  have unique : 𝕔         (insert r) (↑s.powerset : Set (Finset ℕ)) := by
    intro t ht u hu same
    have erased := congrArg (fun v : Finset ℕ => v.erase r) same
    simpa [ń                  , absent t ht, absent u hu] using erased
  rw [average, Ķ                     , 𝖅                disj, 𝔚                unique]
  simp only [average, 𝓈             ]
  congr 1
  · apply 𝒷                rfl
    intro t ht
    have outside : r ∉ s \ t := fun h => hr (𝓠.mp                h).1
    rw [ľ                             s (absent t ht), 𝓯                  outside]
    ring
  · apply 𝒷                rfl
    intro t ht
    have comp : insert r s \ insert r t = s \ t := by
      rw [Ŀ                         ]
      ext x
      by_cases eq : x = r
      · subst x
        simp [hr]
      · simp [𝓠               , eq]
    rw [comp, 𝓯                  (absent t ht)]
    ring

private theorem average_empty (rate : ℕ → ℝ) (f : Finset ℕ → ℝ) :
    average ∅ rate f = f ∅ := by simp [average]

private theorem average_one (s : Finset ℕ) (rate : ℕ → ℝ) :
    average s rate (fun _ => 1) = 1 := by
  classical
  induction s using 𝓛                   with
  | empty => exact average_empty _ _
  | insert r s hr ih =>
    rw [average_insert hr, ih]
    ring

private theorem average_const (s : Finset ℕ) (rate : ℕ → ℝ) (a : ℝ) :
    average s rate (fun _ => a) = a := by
  have scale := average_smul s rate a (fun _ => 1)
  simpa [average_one] using scale

/-- The number of selected elements minus its mean. -/
noncomputable def centered (s : Finset ℕ) (rate : ℕ → ℝ) (t : Finset ℕ) : ℝ :=
  (t.card:ℝ) - ∑ p ∈ s, rate p

private theorem average_centered_insert {s : Finset ℕ} {r : ℕ} (hr : r ∉ s)
    (rate : ℕ → ℝ) (g : ℝ → ℝ) :
    average (insert r s) rate (fun t => g (centered (insert r s) rate t)) =
      average s rate (fun t =>
        (1-rate r)*g (centered s rate t-rate r) +
        rate r*g (centered s rate t+(1-rate r))) := by
  rw [average_insert hr, average_add, average_smul, average_smul]
  congr 1
  · congr 1
    apply average_congr
    intro t _
    congr 1
    unfold centered
    rw [𝓓                 hr]
    ring
  · congr 1
    apply average_congr
    intro t ht
    congr 1
    have hrt : r ∉ t := fun hm => hr (ht hm)
    unfold centered
    rw [𝓓                 hr, 𝔈                            hrt, 𝕏           , 𝓹           ]
    ring

/-- Centering removes the linear and cubic terms in the fourth-moment recurrence. -/
theorem centered_moment_bounds (s : Finset ℕ) (rate : ℕ → ℝ)
    (bounds : ∀ r ∈ s, 0 ≤ rate r ∧ rate r ≤ 1) :
    average s rate (centered s rate) = 0 ∧
    average s rate (fun t => (centered s rate t)^2) ≤ ∑ r ∈ s, rate r ∧
    average s rate (fun t => (centered s rate t)^4) ≤
      (∑ r ∈ s, rate r) + 3*(∑ r ∈ s, rate r)^2 := by
  classical
  induction s using 𝓛                   with
  | empty => simp [average_empty, centered]
  | insert r s hr ih =>
    obtain ⟨meanZero, secondBound, fourthBound⟩ :=
      ih (fun p hp => bounds p (𝒽                        hp))
    let μ := ∑ p ∈ s, rate p
    let m := rate r
    let σ := m*(1-m)
    let z := centered s rate
    have μNonneg : 0 ≤ μ := 𝔷                 fun p hp =>
      (bounds p (𝒽                        hp)).1
    have ⟨mNonneg, mLe⟩ := bounds r (𝓖                      r s)
    have σNonneg : 0 ≤ σ := mul_nonneg mNonneg (sub_nonneg.mpr mLe)
    have σLe : σ ≤ m := by
      unfold σ
      nlinarith [sq_nonneg m]
    have mean : ∑ p ∈ insert r s, rate p = μ+m := by
      rw [𝓓                 hr]
      exact add_comm _ _
    have first : average (insert r s) rate (centered (insert r s) rate) = 0 := by
      change average (insert r s) rate (fun t => id (centered (insert r s) rate t)) = _
      rw [average_centered_insert hr rate id]
      refine (average_congr s rate (g := z) ?_).trans meanZero
      intro t _
      dsimp [z, id]
      ring
    have second : average (insert r s) rate (fun t => (centered (insert r s) rate t)^2) =
        average s rate (fun t => (z t)^2) + σ := by
      rw [average_centered_insert hr rate (fun x => x^2)]
      calc
        _ = average s rate (fun t => (z t)^2+σ) := by
          apply average_congr
          intro t _
          dsimp [z, σ, m]
          ring
        _ = _ := by rw [average_add, average_const]
    have fourth : average (insert r s) rate (fun t => (centered (insert r s) rate t)^4) =
        average s rate (fun t => (z t)^4) + 6*σ*average s rate (fun t => (z t)^2) +
          σ*((1-m)^3+m^3) := by
      rw [average_centered_insert hr rate (fun x => x^4)]
      calc
        _ = average s rate (fun t => ((z t)^4 + (6*σ)*(z t)^2) +
              (4*σ*(1-2*m))*z t + σ*((1-m)^3+m^3)) := by
          apply average_congr
          intro t _
          dsimp [z, σ, m]
          ring
        _ = _ := by
          simp only [average_add, average_smul, average_const, z, meanZero, mul_zero, add_zero]
    have fourthSingle : σ*((1-m)^3+m^3) ≤ m := by
      have cube : (1-m)^3+m^3 ≤ 1 := by
        have eq : (1-m)^3+m^3 = 1-3*σ := by unfold σ; ring
        linarith
      exact (mul_le_mul_of_nonneg_left cube σNonneg).trans (by rw [mul_one]; exact σLe)
    have pair : 6*σ*average s rate (fun t => (z t)^2) ≤ 6*m*μ := by
      calc
        _ ≤ (6*σ)*μ := mul_le_mul_of_nonneg_left secondBound (by positivity)
        _ ≤ _ := mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left σLe (by norm_num)) μNonneg
    refine ⟨first, ?_, ?_⟩
    · rw [second, mean]
      exact add_le_add secondBound σLe
    · rw [fourth, mean]
      calc
        _ ≤ (μ+3*μ^2)+6*m*μ+m := add_le_add (add_le_add fourthBound pair) fourthSingle
        _ ≤ μ+m+3*(μ+m)^2 := by nlinarith [sq_nonneg m]

private theorem average_subset {s required : Finset ℕ} (sub : required ⊆ s) (rate : ℕ → ℝ) :
    average s rate (fun t => if required ⊆ t then 1 else 0) = ∏ p ∈ required, rate p := by
  classical
  induction s using 𝓛                   generalizing required with
  | empty =>
    have eq := Ī.mp                   sub
    simp [eq, average_empty]
  | insert r s hr ih =>
    rw [average_insert hr]
    by_cases rm : r ∈ required
    · let remaining := required.erase r
      have smaller : remaining ⊆ s := by
        intro p hp
        obtain ⟨different, member⟩ := 𝓫.mp                hp
        exact (𝓙.mp                 (sub member)).resolve_left different
      have zero : average s rate (fun t => if required ⊆ t then 1 else 0) = 0 := by
        refine (average_congr s rate (g := fun _ => 0) ?_).trans (average_const s rate 0)
        exact fun t ht => if_neg (fun h => hr (ht (h rm)))
      have step : average s rate (fun t => if required ⊆ insert r t then 1 else 0) =
          ∏ p ∈ remaining, rate p := by
        refine (average_congr s rate (g := fun t => if remaining ⊆ t then 1 else 0) ?_).trans
          (ih smaller)
        intro t _
        have equivalence : required ⊆ insert r t ↔ remaining ⊆ t := by
          constructor
          · intro h p hp
            obtain ⟨different, member⟩ := 𝓫.mp                hp
            exact (𝓙.mp                 (h member)).resolve_left different
          · intro h p hp
            by_cases eq : p = r
            · exact 𝓙.mpr                 (Or.inl eq)
            · exact 𝒽                        (h (𝓫.mpr                ⟨eq, hp⟩))
        simp only [equivalence]
      rw [zero, step, mul_zero, zero_add, ← 𝓯                  (ĺ                   r required)]
      exact 𝔹                 (ŀ                   rm) (fun _ _ => rfl)
    · have smaller : required ⊆ s := by
        intro p hp
        exact (𝓙.mp                 (sub hp)).resolve_left (fun eq => rm (eq ▸ hp))
      have unchanged : average s rate (fun t => if required ⊆ insert r t then 1 else 0) =
          average s rate (fun t => if required ⊆ t then 1 else 0) := by
        apply average_congr
        intro t _
        have equivalence : required ⊆ insert r t ↔ required ⊆ t := by
          constructor
          · intro h p hp
            exact (𝓙.mp                 (h hp)).resolve_left (fun eq => rm (eq ▸ hp))
          · exact fun h p hp => 𝒽                        (h hp)
        simp only [equivalence]
      rw [unchanged, ih smaller]
      ring

private theorem average_prime_indicator_product {ι : Type*} {s : Finset ℕ} (t : Finset ι)
    (prime : ι → ℕ) (sub : t.image prime ⊆ s) :
    average s (fun r => 1/(r:ℝ))
      (fun selected => ∏ i ∈ t, (if prime i ∈ selected then (1:ℝ) else 0)) =
    1/(((t.image prime).prod id:ℕ):ℝ) := by
  calc
    _ = average s (fun r => 1/(r:ℝ))
          (fun selected => if t.image prime ⊆ selected then 1 else 0) := by
      apply average_congr
      intro selected _
      by_cases covered : t.image prime ⊆ selected
      · rw [if_pos covered]
        exact 𝕻                  fun i hi => if_pos (covered (𝕛                       prime hi))
      · rw [if_neg covered]
        obtain ⟨i, hi, outside⟩ : ∃ i ∈ t, prime i ∉ selected := by
          by_contra! all
          exact covered (by
            intro p hp
            obtain ⟨i, hi, rfl⟩ := 𝓘.mp                hp
            exact all i hi)
        exact 𝕶                   hi (if_neg outside)
    _ = ∏ r ∈ t.image prime, 1/(r:ℝ) := average_subset sub _
    _ = _ := by simp only [one_div, 𝓽                      , 𝓼            , id_eq]

private theorem average_sum {ι : Type*} (s : Finset ℕ) (rate : ℕ → ℝ) (v : Finset ι)
    (g : ι → Finset ℕ → ℝ) :
    average s rate (fun t => ∑ i ∈ v, g i t) = ∑ i ∈ v, average s rate (g i) := by
  simp only [average, 𝓈             ]
  rw [𝔢              ]

private theorem average_shifted_prime_product {ι : Type*} [DecidableEq ι]
    {s : Finset ℕ} (v : Finset ι) (prime : ι → ℕ) (weight : ι → ℝ)
    (sub : ∀ i ∈ v, prime i ∈ s) :
    average s (fun r => 1/(r:ℝ))
      (fun selected => ∏ i ∈ v, ((if prime i ∈ selected then (1:ℝ) else 0) + weight i)) =
        ∑ t ∈ v.powerset, (∏ i ∈ v \ t, weight i)/(((t.image prime).prod id:ℕ):ℝ) := by
  simp_rw [𝖍               _ _ v]
  rw [average_sum]
  apply 𝒷                rfl
  intro t ht
  have img : t.image prime ⊆ s := by
    intro p hp
    obtain ⟨i, hi, rfl⟩ := 𝓘.mp                hp
    exact sub i (𝓪.mp                   ht hi)
  let coeff : ℝ := ∏ i ∈ v \ t, weight i
  change average s (fun r => 1/(r:ℝ))
    (fun selected => (∏ i ∈ t, (if prime i ∈ selected then (1:ℝ) else 0))*coeff) = _
  conv_lhs => arg 3; intro selected; rw [mul_comm]
  rw [average_smul, average_prime_indicator_product t prime img]
  ring

/-- Finite fourth-moment bound for the number of prime divisors in a specified set. -/
theorem divisibility_fourth_moment_bound (X : ℕ) (s : Finset ℕ)
    (primes : ∀ p ∈ s, p.Prime) :
    (∑ k ∈ 𝒥            X,
      ((∑ p ∈ s, (if p ∣ k+1 then (1:ℝ) else 0))-(∑ p ∈ s, 1/(p:ℝ)))^4) ≤
      (X:ℝ)*((∑ p ∈ s, 1/(p:ℝ)) + 3*(∑ p ∈ s, 1/(p:ℝ))^2) + 16*(s.card:ℝ)^4 := by
  classical
  let rate (p : ℕ) : ℝ := 1/(p:ℝ)
  let μ := ∑ p ∈ s, rate p
  let tuples := 𝕃                (fun _ : Fin 4 => s)
  let actual (a : Fin 4 → ℕ) (k : ℕ) : ℝ :=
    ∏ i : Fin 4, ((if a i ∣ k+1 then (1:ℝ) else 0)-rate (a i))
  let model (a : Fin 4 → ℕ) (t : Finset ℕ) : ℝ :=
    ∏ i : Fin 4, ((if a i ∈ t then (1:ℝ) else 0)-rate (a i))
  change (∑ k ∈ 𝒥            X, ((∑ p ∈ s, (if p ∣ k+1 then (1:ℝ) else 0))-μ)^4) ≤
    (X:ℝ)*(μ+3*μ^2)+16*(s.card:ℝ)^4
  have rates (p : ℕ) (hp : p ∈ s) : 0 ≤ rate p ∧ rate p ≤ 1 := by
    have large : 1 < (p:ℝ) := by exact_mod_cast (primes p hp).one_lt
    unfold rate
    exact ⟨by positivity, (div_le_one (by linarith)).mpr large.le⟩
  have transfer (a : Fin 4 → ℕ) (ha : a ∈ tuples) :
      (∑ k ∈ 𝒥            X, actual a k) ≤ (X:ℝ)*average s rate (model a)+16 := by
    have member (i : Fin 4) : a i ∈ s := 𝕩.mp                    ha i
    have magnitude (i : Fin 4) : |-rate (a i)| ≤ 1 := by
      rw [abs_neg, abs_of_nonneg (rates _ (member i)).1]
      exact (rates _ (member i)).2
    have raw := EnotsWolleyCofactors.divisibility_product_transfer X
      (𝔧           : Finset (Fin 4)) a (fun i => -rate (a i))
      (fun i _ => primes _ (member i)) (fun i _ => magnitude i)
    have expectation := average_shifted_prime_product (𝔧           : Finset (Fin 4)) a
      (fun i => -rate (a i)) (fun i _ => member i)
    have sixteen : (2:ℝ)^(𝔧           : Finset (Fin 4)).card = 16 := by norm_num
    rw [← expectation, sixteen] at raw
    have error : (∑ k ∈ 𝒥            X, actual a k) - (X:ℝ)*average s rate (model a) ≤ 16 := by
      simpa only [actual, model, rate, sub_eq_add_neg] using (abs_le.mp raw).2
    linarith
  have expansion (k : ℕ) :
      ((∑ p ∈ s, (if p ∣ k+1 then (1:ℝ) else 0))-μ)^4 = ∑ a ∈ tuples, actual a k := by
    unfold μ
    rw [← 𝓔                     ]
    exact 𝖌               s (fun p => (if p ∣ k+1 then (1:ℝ) else 0)-rate p) 4
  have expectationExpansion :
      average s rate (fun t => (centered s rate t)^4) = ∑ a ∈ tuples, average s rate (model a) := by
    calc
      _ = average s rate (fun t => ∑ a ∈ tuples, model a t) := by
        apply average_congr
        intro t ht
        have filter : s.filter (fun p => p ∈ t) = t := by
          ext p
          exact ⟨fun hp => (𝒞.mp                 hp).2, fun hp => 𝒞.mpr                 ⟨ht hp, hp⟩⟩
        have count : (∑ p ∈ s, (if p ∈ t then (1:ℝ) else 0)) = (t.card:ℝ) := by
          rw [← 𝓦                , filter, 𝓀               , nsmul_eq_mul, mul_one]
        rw [centered, ← count, ← 𝓔                     ]
        exact 𝖌               s (fun p => (if p ∈ t then (1:ℝ) else 0)-rate p) 4
      _ = _ := average_sum s rate tuples model
  have card : (tuples.card:ℝ) = (s.card:ℝ)^4 := by
    simp [tuples]
  calc
    _ = ∑ a ∈ tuples, ∑ k ∈ 𝒥            X, actual a k := by
      simp only [expansion]
      rw [𝔢              ]
    _ ≤ ∑ a ∈ tuples, ((X:ℝ)*average s rate (model a)+16) := 𝒳                 transfer
    _ = (X:ℝ)*average s rate (fun t => (centered s rate t)^4)+16*(s.card:ℝ)^4 := by
      rw [𝓿                     , ← 𝓈             , ← expectationExpansion,
        𝓀               , nsmul_eq_mul, card]
      ring
    _ ≤ _ := add_le_add
      (mul_le_mul_of_nonneg_left (centered_moment_bounds s rate rates).2.2 (𝔍               X)) le_rfl

end EnotsWolleyBernoulli

end

-- PrimeExceptions.lean
section

namespace EnotsWolleyExceptions

open scoped BigOperators

private theorem inverse_square_tail_le {Y X : ℕ} (Ypos : 0 < Y) :
    (∑ r ∈ 𝒵          Y X, (1:ℝ)/(r:ℝ)^2) ≤ 1/(Y:ℝ) := by
  by_cases bound : Y ≤ X
  · have telescopes : (∑ r ∈ 𝒵          Y X, (1:ℝ)/(r:ℝ)^2) ≤ 1/(Y:ℝ)-1/(X:ℝ) := by
      induction X, bound using 𝔡                with
      | base => simp
      | succ X hx ih =>
        have split : 𝒵          Y (X+1) = insert (X+1) (𝒵          Y X) := by
          ext r
          simp only [𝒻             , 𝓙                ]
          omega
        have notMem : X+1 ∉ 𝒵          Y X := fun h => by have := (𝒻.mp              h).2; omega
        have xPos : 0 < (X:ℝ) := by exact_mod_cast (show 0 < X by omega)
        have sPos : 0 < ((X+1:ℕ):ℝ) := by positivity
        have order : (X:ℝ) ≤ ((X+1:ℕ):ℝ) := by exact_mod_cast 𝔮           X
        have gap : (1:ℝ)/(((X+1:ℕ):ℝ)^2) ≤ 1/(X:ℝ)-1/((X+1:ℕ):ℝ) := by
          calc
            _ ≤ 1/((X:ℝ)*((X+1:ℕ):ℝ)) :=
              div_le_div_of_nonneg_left (by norm_num) (mul_pos xPos sPos)
                (by rw [pow_two]; exact mul_le_mul_of_nonneg_right order sPos.le)
            _ = _ := by field_simp [xPos.ne', sPos.ne']; push_cast; ring
        rw [split, 𝓓                 notMem]
        linarith
    have nonneg : 0 ≤ (1:ℝ)/(X:ℝ) := by positivity
    linarith
  · have empty : 𝒵          Y X = ∅ := by
      apply Ņ.mpr                                
      intro r hr
      obtain ⟨lo, hi⟩ := 𝒻.mp              hr
      omega
    rw [empty, 𝔛               ]
    positivity

open Classical in
/-- Among the first X positive integers, a square divisor with base above Y occurs at most X/Y times. -/
theorem repeated_large_square_count_le (X : ℕ) {Y : ℕ} (Ypos : 0 < Y) :
    (((𝒥            X).filter fun k => ∃ r : ℕ, Y < r ∧ r^2 ∣ k+1).card:ℝ) ≤
      (X:ℝ)/(Y:ℝ) := by
  let bad := (𝒥            X).filter fun k => ∃ r : ℕ, Y < r ∧ r^2 ∣ k+1
  let hit (r : ℕ) := (𝒥            X).filter fun k => r^2 ∣ k+1
  have included : bad ⊆ (𝒵          Y X).biUnion hit := by
    intro k hk
    obtain ⟨kMem, r, rLarge, rDiv⟩ := 𝒞.mp                 hk
    have rPos : 0 < r := by omega
    have rSq : r ≤ r^2 := by simpa only [pow_two, 𝕾          ] using 𝒴                   r rPos
    have upper := rSq.trans (𝒯             (show 0 < k+1 by omega) rDiv)
    have kLe := 𝔘                 (𝓂.mp                kMem)
    exact 𝕼.mpr                  ⟨r, 𝒻.mpr              ⟨rLarge, upper.trans kLe⟩,
      𝒞.mpr                 ⟨kMem, rDiv⟩⟩
  have natCount : bad.card ≤ ∑ r ∈ 𝒵          Y X, (hit r).card :=
    (𝒶                   included).trans 𝕦                     
  change (bad.card:ℝ) ≤ _
  calc
    _ ≤ ∑ r ∈ 𝒵          Y X, ((hit r).card:ℝ) := by exact_mod_cast natCount
    _ ≤ ∑ r ∈ 𝒵          Y X, (X:ℝ)/(r:ℝ)^2 := by
      apply 𝒳                
      intro r hr
      have rPos : 0 < (r:ℝ) := by exact_mod_cast ((𝒻.mp              hr).1.pos)
      unfold hit
      rw [𝓾                 ]
      apply (le_div_iff₀ (by positivity : 0 < (r:ℝ)^2)).mpr
      exact_mod_cast 𝖂                   X (r^2)
    _ = (X:ℝ)*(∑ r ∈ 𝒵          Y X, (1:ℝ)/(r:ℝ)^2) := by
      rw [𝓈             ]
      apply 𝒷                rfl
      intro r _
      ring
    _ ≤ (X:ℝ)*(1/(Y:ℝ)) := mul_le_mul_of_nonneg_left (inverse_square_tail_le Ypos) (by positivity)
    _ = _ := by ring

open Classical in
/-- A fourth-moment sum bounds the number of values below a specified cutoff. -/
theorem fourth_moment_controls_low_count {items : Finset ℕ} {f : ℕ → ℝ} {cut mean : ℝ}
    (h : cut ≤ mean) :
    (((items.filter fun k => f k ≤ cut).card:ℝ))*(mean-cut)^4 ≤
      ∑ k ∈ items, (f k-mean)^4 := by
  let low := items.filter fun k => f k ≤ cut
  have subset : low ⊆ items := 𝔩                    _ _
  change (low.card:ℝ)*(mean-cut)^4 ≤ _
  calc
    _ = ∑ _ ∈ low, (mean-cut)^4 := by rw [𝓀               , nsmul_eq_mul]
    _ ≤ ∑ k ∈ low, (f k-mean)^4 := by
      apply 𝒳                
      intro k hk
      have bound : f k ≤ cut := (𝒞.mp                 hk).2
      have le : mean-cut ≤ mean-f k := by linarith
      calc
        _ ≤ (mean-f k)^4 := pow_le_pow_left₀ (sub_nonneg.mpr h) le _
        _ = _ := by ring
    _ ≤ _ := 𝓋                                     subset (fun _ _ _ => by positivity)

open Classical in
/-- A fixed prime support has a uniform bound on the integers with a large target part. -/
theorem large_target_part_count_le (X : ℕ) {support : Finset ℕ} {K : ℝ} (Kpos : 0 < K)
    (prime : ∀ p ∈ support, p.Prime) :
    ((((𝒥            X).filter fun k => support ⊆ (k+1).primeFactors ∧
      K < (EnotsWolleyExchange.targetPart support (k+1):ℝ)).card):ℝ) ≤
      (X:ℝ)*K^(-(3/4):ℝ)*(∏ p : ↥support, (1-((p:ℕ):ℝ)^(-(1/4):ℝ))⁻¹) := by
  let bad := (𝒥            X).filter fun k => support ⊆ (k+1).primeFactors ∧
    K < (EnotsWolleyExchange.targetPart support (k+1):ℝ)
  let values : Finset ℕ := (𝒥            (X+1)).filter fun c => 0 < c ∧ c.primeFactors = support ∧ K < (c:ℝ)
  let hit (c : ℕ) := (𝒥            X).filter fun k => c ∣ k+1
  have included : bad ⊆ values.biUnion hit := by
    intro k hk
    obtain ⟨kMem, full, large⟩ := 𝒞.mp                 hk
    have kPos : 0 < k+1 := by omega
    let c := EnotsWolleyExchange.targetPart support (k+1)
    obtain ⟨pos, supportEq, d, _, fact, _⟩ := EnotsWolleyExchange.target_part_factorization kPos full
    have dvd : c ∣ k+1 := ⟨d, fact⟩
    have cLe : c ≤ X := (𝒯             kPos dvd).trans (𝔘                 (𝓂.mp                kMem))
    exact 𝕼.mpr                  ⟨c, 𝒞.mpr                
      ⟨𝓂.mpr                (𝕐                 cLe), pos, supportEq, large⟩,
      𝒞.mpr                 ⟨kMem, dvd⟩⟩
  have valid (c : ℕ) (hc : c ∈ values) : 0 < c ∧ c ≤ X ∧ c.primeFactors = support := by
    obtain ⟨cMem, pos, supportEq, _⟩ := 𝒞.mp                 hc
    exact ⟨pos, Nat.le_of_lt_succ (𝓂.mp                cMem), supportEq⟩
  have count : bad.card ≤ ∑ c ∈ values, (hit c).card :=
    (𝒶                   included).trans 𝕦                     
  change (bad.card:ℝ) ≤ _
  calc
    _ ≤ ∑ c ∈ values, ((hit c).card:ℝ) := by exact_mod_cast count
    _ ≤ ∑ c ∈ values, ((X:ℝ)*K^(-(3/4):ℝ))*(c:ℝ)^(-(1/4):ℝ) := by
      apply 𝒳                
      intro c hc
      have cPos : 0 < (c:ℝ) := by exact_mod_cast (valid c hc).1
      have order : (c:ℝ)^(-(3/4):ℝ) ≤ K^(-(3/4):ℝ) :=
        Ŗ                           Kpos (𝒞.mp                 hc).2.2.2.le (by norm_num)
      unfold hit
      rw [𝓾                 ]
      calc
        _ ≤ (X:ℝ)/(c:ℝ) := (le_div_iff₀ cPos).mpr (by exact_mod_cast 𝖂                   X c)
        _ = ((X:ℝ)*(c:ℝ)^(-(3/4):ℝ))*(c:ℝ)^(-(1/4):ℝ) := by
          rw [mul_assoc, ← 𝕞             cPos, show (-(3/4):ℝ)+(-(1/4):ℝ) = -1 by norm_num,
            𝔲             cPos.le, 𝔅            , div_eq_mul_inv]
        _ ≤ _ := mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left order (by positivity)) (by positivity)
    _ = ((X:ℝ)*K^(-(3/4):ℝ))*(∑ c ∈ values, (c:ℝ)^(-(1/4):ℝ)) := by
      rw [𝓈             ]
    _ ≤ _ := mul_le_mul_of_nonneg_left (EnotsWolleyCofactors.sum_supported_reciprocal_powers_le X (by norm_num) prime
      (fun c hc => ⟨(valid c hc).1, (valid c hc).2.1, (valid c hc).2.2.le⟩)) (by positivity)

open Classical in
/-- A finite exceptional-count bound in terms of the reciprocal sum of the test primes. -/
theorem few_large_factors_count_le (X : ℕ) {Y cut : ℕ} (test : Finset ℕ)
    (largePrimes : ∀ p ∈ test, p.Prime ∧ Y < p)
    (meanLe : (cut:ℝ) ≤ ∑ p ∈ test, 1/(p:ℝ)) :
    let μ := ∑ p ∈ test, 1/(p:ℝ)
    ((((𝒥            X).filter fun k =>
      (EnotsWolleyExchange.largeFactors Y (k+1)).card ≤ cut).card):ℝ)*(μ-(cut:ℝ))^4 ≤
      (X:ℝ)*(μ+3*μ^2)+16*(test.card:ℝ)^4 := by
  let μ := ∑ p ∈ test, 1/(p:ℝ)
  let ν (k : ℕ) : ℝ := ∑ p ∈ test, (if p ∣ k+1 then (1:ℝ) else 0)
  let few := (𝒥            X).filter fun k => (EnotsWolleyExchange.largeFactors Y (k+1)).card ≤ cut
  let testFew := (𝒥            X).filter fun k => ν k ≤ (cut:ℝ)
  have included : few ⊆ testFew := by
    intro k hk
    obtain ⟨kMem, count⟩ := 𝒞.mp                 hk
    have contribution : test.filter (fun p => p ∣ k+1) ⊆ EnotsWolleyExchange.largeFactors Y (k+1) := by
      intro p hp
      obtain ⟨mem, dvd⟩ := 𝒞.mp                 hp
      obtain ⟨prime, big⟩ := largePrimes p mem
      have pos : k+1 ≠ 0 := by omega
      exact 𝒞.mpr                 ⟨𝒪.mpr                    ⟨prime, dvd, pos⟩, big⟩
    have countLe := (𝒶                   contribution).trans count
    apply 𝒞.mpr                 ⟨kMem, ?_⟩
    dsimp only [ν]
    rw [← 𝓦                , 𝓀               , nsmul_eq_mul, mul_one]
    exact_mod_cast countLe
  have size : (few.card:ℝ) ≤ (testFew.card:ℝ) := by exact_mod_cast 𝒶                   included
  dsimp only
  change (few.card:ℝ)*(μ-(cut:ℝ))^4 ≤ _
  calc
    _ ≤ (testFew.card:ℝ)*(μ-(cut:ℝ))^4 := mul_le_mul_of_nonneg_right size (by positivity)
    _ ≤ ∑ k ∈ 𝒥            X, (ν k-μ)^4 :=
      fourth_moment_controls_low_count (f := ν) meanLe
    _ ≤ _ := EnotsWolleyBernoulli.divisibility_fourth_moment_bound X test
      (fun p hp => (largePrimes p hp).1)

end EnotsWolleyExceptions

end

-- ExceptionAsymptotics.lean
section

namespace EnotsWolleyExceptions

open Filter
open scoped BigOperators

/-- The cutoff used for large prime factors in the exceptional-count estimate. -/
noncomputable def largePrimeThreshold (X : ℕ) : ℕ := ⌊(𝒜        (X:ℝ))^3⌋₊

open Classical in
/-- The fourth-moment estimate makes values with at most three large prime factors negligible. -/
theorem few_large_prime_factors_eventually_le :
    ∀ᶠ X : ℕ in atTop,
      (((𝒥            X).filter fun k =>
        (EnotsWolleyExchange.largeFactors (largePrimeThreshold X) (k+1)).card ≤ 3).card:ℝ) ≤
      7680*(X:ℝ)/(𝒜        (𝒜        (X:ℝ)))^2 := by
  obtain ⟨C, hC, interval⟩ := EnotsWolleyCofactors.prime_interval_reciprocal_error_bound
  let A := C+|𝒜        16|+|𝒜        12|+|𝒜        (𝒜        2)|+1
  have tNat : Tendsto (fun X : ℕ => (X:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have tLog : Tendsto (fun X : ℕ => 𝒜        (X:ℝ)) atTop atTop :=
    𝒱.comp                      tNat
  have tDouble : Tendsto (fun X : ℕ => 𝒜        (𝒜        (X:ℝ))) atTop atTop :=
    𝒱.comp                      tLog
  have tRoot : Tendsto (fun X : ℕ => (X:ℝ)^(1/16:ℝ)) atTop atTop :=
    (tendsto_rpow_atTop (show 0 < (1/16:ℝ) by norm_num)).comp tNat
  filter_upwards [eventually_ge_atTop (2:ℕ), tendsto_atTop.1 tLog (2:ℝ),
    tendsto_atTop.1 tDouble (max 12 (4*A)), tendsto_atTop.1 tRoot (2:ℝ)]
    with X big logBig doubleBig rootBig
  let x : ℝ := X
  let L := 𝒜        (𝒜        x)
  let q := x^(1/16:ℝ)
  let y := largePrimeThreshold X
  let z := ⌊x^(1/8:ℝ)⌋₊
  let test := (𝒵          y z).filter 𝓚        
  let μ := ∑ p ∈ test, 1/(p:ℝ)
  have xOne : 1 ≤ x := by dsimp [x]; exact_mod_cast (show 1 ≤ X by omega)
  have xPos : 0 < x := by linarith
  have logPos : 0 < 𝒜        x := by change 0 < 𝒜        (X:ℝ); linarith
  have LBig : 12 ≤ L := (le_max_left _ _).trans doubleBig
  have LPos : 0 < L := by linarith
  have largeA : 4*A ≤ L := (le_max_right _ _).trans doubleBig
  have constLower : C+𝒜        16+𝒜        12 ≤ L/4 := by
    dsimp [A] at largeA
    linarith [le_abs_self (𝒜        16), le_abs_self (𝒜        12),
      abs_nonneg (𝒜        (𝒜        2))]
  have constUpper : C-𝒜        (𝒜        2) ≤ L := by
    dsimp [A] at largeA
    linarith [neg_abs_le (𝒜        (𝒜        2)), abs_nonneg (𝒜        16),
      abs_nonneg (𝒜        12)]
  have yTwo : 2 ≤ y := by
    apply 𝖟           
    exact (by norm_num : (2:ℝ) ≤ 2^3).trans
      (pow_le_pow_left₀ (by norm_num : 0 ≤ (2:ℝ)) logBig 3)
  have yTwoReal : 2 ≤ (y:ℝ) := by exact_mod_cast yTwo
  have yOne : 1 < (y:ℝ) := by linarith
  have yPos : 0 < (y:ℝ) := by linarith
  have yUpper : 𝒜        (𝒜        (y:ℝ)) ≤ L/4+𝒜        12 := by
    have logY : 𝒜        (y:ℝ) ≤ 3*L := by
      calc
        _ ≤ 𝒜        ((𝒜        x)^3) :=
          𝒬               yPos (Ā            (by positivity))
        _ = _ := by rw [𝔀           ]; norm_num [L]
    have scaledPos : 0 < L/4 := by positivity
    calc
      _ ≤ 𝒜        (3*L) := 𝒬               (𝓎            yOne) logY
      _ = 𝒜        12+𝒜        (L/4) := by
        rw [show 3*L = 12*(L/4) by ring, 𝔎            (by norm_num) scaledPos.ne']
      _ ≤ _ := by linarith [𝒰                          scaledPos]
  have qBig : 2 ≤ q := rootBig
  have qSq : q^2 = x^(1/8:ℝ) := by
    change (x^(1/16:ℝ))^2 = _
    rw [← 𝓳                , ← 𝓺             xPos.le]
    norm_num
  have qLe : q ≤ (z:ℝ) := by
    have floorGap := 𝓷                    (x^(1/8:ℝ))
    change x^(1/8:ℝ) < (z:ℝ)+1 at floorGap
    rw [← qSq] at floorGap
    nlinarith [sq_nonneg (q-2)]
  have zOne : 1 < (z:ℝ) := by linarith
  have zPos : 0 < (z:ℝ) := by linarith
  have zLower : L-𝒜        16 ≤ 𝒜        (𝒜        (z:ℝ)) := by
    have logZ : (𝒜        x)/16 ≤ 𝒜        (z:ℝ) := by
      calc
        _ = 𝒜        q := by dsimp [q]; rw [𝖙             xPos]; ring
        _ ≤ _ := 𝒬               (by linarith) qLe
    calc
      _ = 𝒜        (𝒜        x/16) := (𝕬            logPos.ne' (by norm_num)).symm
      _ ≤ _ := 𝒬               (by positivity) logZ
  have yz : y ≤ z := by
    by_contra! reverse
    have ry : (z:ℝ) ≤ (y:ℝ) := by exact_mod_cast reverse.le
    have logs := 𝒬               (𝓎            zOne) (𝒬               zPos ry)
    linarith
  have zLe : (z:ℝ) ≤ x^(1/8:ℝ) := Ā            (by positivity)
  have zNoBigger : (z:ℝ) ≤ x := zLe.trans (by
    simpa only [𝔅            ] using 𝓩                                xOne
      (show (1/8:ℝ) ≤ 1 by norm_num))
  have zUpper : 𝒜        (𝒜        (z:ℝ)) ≤ L :=
    𝒬               (𝓎            zOne) (𝒬               zPos zNoBigger)
  have yLower : 𝒜        (𝒜        2) ≤ 𝒜        (𝒜        (y:ℝ)) :=
    𝒬               (𝓎            (by norm_num)) (𝒬               (by norm_num) yTwoReal)
  have ⟨lo, hi⟩ := abs_le.mp (interval y z yTwo yz)
  change -C ≤ μ-(𝒜        (𝒜        (z:ℝ))-𝒜        (𝒜        (y:ℝ))) at lo
  change μ-(𝒜        (𝒜        (z:ℝ))-𝒜        (𝒜        (y:ℝ))) ≤ C at hi
  have μLower : L/2 ≤ μ := by linarith
  have μUpper : μ ≤ 2*L := by linarith
  have μNonneg : 0 ≤ μ := by linarith
  have μThree : (3:ℝ) ≤ μ := by linarith
  have testPrimes (p : ℕ) (hp : p ∈ test) : p.Prime ∧ y < p :=
    ⟨(𝒞.mp                 hp).2, (𝒻.mp              (𝒞.mp                 hp).1).1⟩
  have cardLe : test.card ≤ z := by
    have sub : test ⊆ 𝒹          1 z := by
      intro p hp
      obtain ⟨below, above⟩ := 𝒻.mp              (𝒞.mp                 hp).1
      exact 𝒾.mpr              ⟨by omega, above⟩
    exact (𝒶                   sub).trans (by simp)
  have cardPow : (test.card:ℝ)^4 ≤ x := by
    have cardLeReal : (test.card:ℝ) ≤ (z:ℝ) := by exact_mod_cast cardLe
    calc
      _ ≤ (x^(1/8:ℝ))^4 := pow_le_pow_left₀ (by positivity) (cardLeReal.trans zLe) 4
      _ = x^(1/2:ℝ) := by rw [← 𝓳                , ← 𝓺             xPos.le]; norm_num
      _ ≤ x := by
        simpa only [𝔅            ] using 𝓩                                xOne
          (show (1/2:ℝ) ≤ 1 by norm_num)
  let few := (𝒥            X).filter fun k => (EnotsWolleyExchange.largeFactors y (k+1)).card ≤ 3
  have bound : (few.card:ℝ)*(μ-3)^4 ≤ x*(μ+3*μ^2)+16*(test.card:ℝ)^4 :=
    few_large_factors_count_le X test testPrimes μThree
  have μMoment : μ+3*μ^2 ≤ 14*L^2 := by
    have squares := pow_le_pow_left₀ μNonneg μUpper 2
    have lSq : L ≤ L^2 := by
      nlinarith [mul_nonneg LPos.le (show 0 ≤ L-1 by linarith)]
    nlinarith only [μUpper, squares, lSq]
  have LsqOne : 1 ≤ L^2 := by
    nlinarith [mul_nonneg LPos.le (show 0 ≤ L-1 by linarith)]
  have scale : (few.card:ℝ)*(L/4)^4 ≤ 30*x*L^2 := by
    calc
      _ ≤ (few.card:ℝ)*(μ-3)^4 := mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (by positivity) (show L/4 ≤ μ-3 by linarith) 4) (by positivity)
      _ ≤ x*(μ+3*μ^2)+16*(test.card:ℝ)^4 := bound
      _ ≤ x*(14*L^2)+16*x := add_le_add (mul_le_mul_of_nonneg_left μMoment xPos.le)
        (mul_le_mul_of_nonneg_left cardPow (by norm_num))
      _ ≤ x*(14*L^2)+(16*x)*L^2 := add_le_add le_rfl (by
        simpa using mul_le_mul_of_nonneg_left LsqOne (show 0 ≤ 16*x by positivity))
      _ = _ := by ring
  change (few.card:ℝ) ≤ 7680*x/L^2
  have divisor : 0 < L^2 := by positivity
  apply (le_div_iff₀ divisor).mpr
  apply (mul_le_mul_iff_right₀ divisor).mp
  nlinarith only [scale]

/-- The three arithmetic conditions on a full value used in the prime exchange argument. -/
def GoodSource (support : Finset ℕ) (X n : ℕ) : Prop :=
  (EnotsWolleyExchange.targetPart support n:ℝ) ≤ (𝒜        (𝒜        (X:ℝ)))^4 ∧
    (∀ r : ℕ, r.Prime → largePrimeThreshold X < r → ¬ r^2 ∣ n) ∧
    4 ≤ (EnotsWolleyExchange.largeFactors (largePrimeThreshold X) n).card

open Classical in
/-- The integers with full target support that fail any source condition have density of order
at most the inverse square of log log X. -/
theorem exceptional_full_values_eventually_le (support : Finset ℕ)
    (primes : ∀ p ∈ support, p.Prime) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ X : ℕ in atTop,
      (((𝒥            X).filter fun k => support ⊆ (k+1).primeFactors ∧
        ¬ GoodSource support X (k+1)).card:ℝ) ≤
      C*(X:ℝ)/(𝒜        (𝒜        (X:ℝ)))^2 := by
  let B : ℝ := ∏ p : ↥support, (1-((p:ℕ):ℝ)^(-(1/4):ℝ))⁻¹
  have BPos : 0 < B := 𝓅               fun p _ => by
    have pOne : 1 < ((p:ℕ):ℝ) := by exact_mod_cast (primes p p.property).one_lt
    exact inv_pos.mpr (sub_pos.mpr (𝕄                                 pOne (by norm_num)))
  refine ⟨B+7681, by linarith, ?_⟩
  have tNat : Tendsto (fun X : ℕ => (X:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have tLog : Tendsto (fun X : ℕ => 𝒜        (X:ℝ)) atTop atTop :=
    𝒱.comp                      tNat
  have tDouble : Tendsto (fun X : ℕ => 𝒜        (𝒜        (X:ℝ))) atTop atTop :=
    𝒱.comp                      tLog
  filter_upwards [tendsto_atTop.1 tLog (2:ℝ), tendsto_atTop.1 tDouble (1:ℝ),
    few_large_prime_factors_eventually_le] with X logBig doubleBig fewBound
  let x : ℝ := X
  let L := 𝒜        (𝒜        x)
  let y := largePrimeThreshold X
  let huge := (𝒥            X).filter fun k => support ⊆ (k+1).primeFactors ∧
    L^4 < (EnotsWolleyExchange.targetPart support (k+1):ℝ)
  let square := (𝒥            X).filter fun k => ∃ r : ℕ, y < r ∧ r^2 ∣ k+1
  let few := (𝒥            X).filter fun k => (EnotsWolleyExchange.largeFactors y (k+1)).card ≤ 3
  let bad := (𝒥            X).filter fun k => support ⊆ (k+1).primeFactors ∧
    ¬ GoodSource support X (k+1)
  have LOne : 1 ≤ L := doubleBig
  have LPos : 0 < L := by linarith
  have included : bad ⊆ (huge ∪ square) ∪ few := by
    intro k hk
    obtain ⟨kMem, covered, notGood⟩ := 𝒞.mp                 hk
    by_cases partOk : (EnotsWolleyExchange.targetPart support (k+1):ℝ) ≤ L^4
    · by_cases repeated : ∃ r : ℕ, y < r ∧ r^2 ∣ k+1
      · exact 𝓣                     _ (𝓜                      _ (𝒞.mpr                 ⟨kMem, repeated⟩))
      · have tooFew : (EnotsWolleyExchange.largeFactors y (k+1)).card ≤ 3 := by
          by_contra! enough
          refine notGood ⟨partOk, fun r _ high div => repeated ⟨r, high, div⟩, ?_⟩
          change 4 ≤ (EnotsWolleyExchange.largeFactors y (k+1)).card
          omega
        exact 𝓜                      _ (𝒞.mpr                 ⟨kMem, tooFew⟩)
    · exact 𝓣                     _ (𝓣                     _ (𝒞.mpr                
        ⟨kMem, covered, lt_of_not_ge partOk⟩))
  have count : bad.card ≤ huge.card+square.card+few.card :=
    (𝒶                   included).trans
      ((𝓉                    _ _).trans (𝕿                    (𝓉                    _ _) _))
  have hugeBound : (huge.card:ℝ) ≤ B*x/L^2 := by
    have first : (huge.card:ℝ) ≤ x*(L^4)^(-(3/4):ℝ)*B :=
      large_target_part_count_le X (pow_pos LPos 4) primes
    have power : (L^4)^(-(3/4):ℝ) = 1/L^3 := by
      calc
        _ = L^((4:ℝ)*(-(3/4):ℝ)) := by rw [𝓺             LPos.le]; norm_num
        _ = L^(-((3:ℕ):ℝ)) := by norm_num
        _ = _ := by rw [𝔲             LPos.le, 𝓳                , one_div]
    have cube : L^2 ≤ L^3 := by
      calc
        _ = L^2*1 := by ring
        _ ≤ L^2*L := mul_le_mul_of_nonneg_left LOne (sq_nonneg L)
        _ = _ := by ring
    calc
      _ ≤ x*(L^4)^(-(3/4):ℝ)*B := first
      _ = B*x/L^3 := by rw [power]; ring
      _ ≤ _ := div_le_div_of_nonneg_left (by positivity) (by positivity) cube
  have sqBound : (square.card:ℝ) ≤ x/L^2 := by
    have logTwo : 2 ≤ 𝒜        x := logBig
    have logXPos : 0 < 𝒜        x := by linarith
    have floorGap := 𝓷                    ((𝒜        x)^3)
    change (𝒜        x)^3 < (y:ℝ)+1 at floorGap
    have sqFour : (4:ℝ) ≤ (𝒜        x)^2 := by
      have h := pow_le_pow_left₀ (by norm_num : 0 ≤ (2:ℝ)) logTwo 2
      norm_num at h
      exact h
    have cubeLarge := mul_le_mul_of_nonneg_left logTwo (sq_nonneg (𝒜        x))
    have sqFloor : (𝒜        x)^2 ≤ (y:ℝ) := by nlinarith only [floorGap, sqFour, cubeLarge]
    have LLeLog : L ≤ 𝒜        x := by
      have upper := 𝒰                          logXPos
      change L ≤ 𝒜        x - 1 at upper
      linarith
    have floorLarge : L^2 ≤ (y:ℝ) := (pow_le_pow_left₀ LPos.le LLeLog 2).trans sqFloor
    have yPos : 0 < y := by exact_mod_cast (lt_of_lt_of_le (by positivity : 0 < L^2) floorLarge)
    exact (repeated_large_square_count_le X yPos).trans
      (div_le_div_of_nonneg_left (by positivity) (by positivity) floorLarge)
  change (bad.card:ℝ) ≤ (B+7681)*x/L^2
  calc
    _ ≤ (huge.card:ℝ)+(square.card:ℝ)+(few.card:ℝ) := by exact_mod_cast count
    _ ≤ B*x/L^2+x/L^2+7680*x/L^2 := add_le_add (add_le_add hugeBound sqBound) fewBound
    _ = _ := by ring

end EnotsWolleyExceptions

end

-- CoverageBridge.lean
section

-- Step oeis-a338059.R1.H2.R1.H2
-- Prime recurrence follows the argument in Lemma 4.1 of https://arxiv.org/abs/2609.18054v5.
namespace EnotsWolleyPrimeRuns

private theorem freshCandidate (previous : List ℕ) {a b p : ℕ}
    (ha : 0 < a) (hb : 0 < b) (hp : p.Prime) (hpb : p ∣ b) (hpa : ¬ p ∣ a) :
    ∃ m : ℕ, 1 ≤ m ∧ m ∉ previous ∧ 1 < Nat.gcd m b ∧
      Nat.gcd m a = 1 ∧ ¬ m.primeFactors ⊆ b.primeFactors := by
  obtain ⟨q, hqbig, hq⟩ := 𝓥                          (a + b + previous.sum + 1)
  have hqa : ¬ q ∣ a := fun h => by have := 𝒯             ha h; omega
  have hqb : ¬ q ∣ b := fun h => by have := 𝒯             hb h; omega
  have hpos : 0 < p * q := 𝓃           hp.pos hq.pos
  have hqle : q ≤ p * q := by
    simpa using 𝓁                    q hp.pos
  have hqmul : q ∣ p * q := dvd_mul_left q p
  have hpmul : p ∣ p * q := dvd_mul_right p q
  refine ⟨p * q, hpos, ?_, ?_, ?_, ?_⟩
  · intro hm
    have hsum : p * q ≤ previous.sum := 𝓏                  hm
    omega
  · exact hp.one_lt.trans_le (𝒯            
      (𝔤                       _ hpos) (𝓑           hpmul hpb))
  · exact ((hp.coprime_iff_not_dvd.mpr hpa).mul_left
      (hq.coprime_iff_not_dvd.mpr hqa)).gcd_eq_one
  · intro hs
    have hin : q ∈ (p * q).primeFactors := 𝒪.mpr                    ⟨hq, hqmul, hpos.ne'⟩
    exact hqb (𝒪.mp                    (hs hin)).2.1

private theorem candidate_not_prime_power {m b : ℕ}
    (hg : 1 < Nat.gcd m b) (hnew : ¬ m.primeFactors ⊆ b.primeFactors) (hb : b ≠ 0) :
    ¬ IsPrimePow m := by
  intro h
  obtain ⟨p, hp, hpg⟩ := 𝓍                        (show Nat.gcd m b ≠ 1 by omega)
  have hpm := dvd_trans hpg (𝕕                m b)
  have hpb := dvd_trans hpg (𝕒                 m b)
  obtain ⟨q, hq, hu⟩ := isPrimePow_iff_unique_prime_dvd.mp h
  apply hnew
  intro r hr
  have hr' := 𝒪.mp                    hr
  have er : r = p := (hu r ⟨hr'.1, hr'.2.1⟩).trans (hu p ⟨hp, hpm⟩).symm
  subst r
  exact 𝒪.mpr                    ⟨hp, hpb, hb⟩

private theorem table_length : ∀ n, (wtab n).length = n
  | 0 => rfl
  | 1 => rfl
  | 2 => rfl
  | n+3 => by
      rw [wtab, 𝖄                 , 𝕴                    , table_length (n+2)]

private theorem table_succ (n : ℕ) : wtab (n+1) = wtab n ++ [W (n+1)] := by
  obtain ⟨x, hx⟩ : ∃ x, wtab (n+1) = wtab n ++ [x] := by
    rcases n with _ | _ | n
    · exact ⟨1,rfl⟩
    · exact ⟨2,rfl⟩
    · exact ⟨_,rfl⟩
  have hW : W (n+1) = x := by
    rw [W, hx, 𝕂                 , 𝔁                      _ _ _ _ (by rw [table_length]),
      table_length, 𝕍           ]
    rfl
  rwa [hW]

private theorem W_one : W 1 = 1 := rfl

private theorem W_two : W 2 = 2 := rfl

private def candidates (n : ℕ) : Set ℕ :=
  {m | 1 ≤ m ∧ m ∉ wtab (n+2) ∧
    1 < Nat.gcd m (W (n+2)) ∧ Nat.gcd m (W (n+1)) = 1 ∧
    ¬ m.primeFactors ⊆ (W (n+2)).primeFactors}

private theorem W_is_inf (n : ℕ) : W (n+3) = sInf (candidates n) := by
  have eq₁ : (wtab (n+2)).getD (n+1) 0 = W (n+2) := rfl
  have eq₂ : (wtab (n+2)).getD n 0 = W (n+1) := by
    change (wtab (n+1+1)).getD n 0 = W (n+1)
    rw [table_succ (n+1), 𝔞                _ _ _ _ (by rw [table_length]; omega)]
    rfl
  rw [W, show (n+3)-1 = n+2 by omega, wtab,
    𝔁                      _ _ _ _ (by rw [table_length]), table_length, 𝕍           ]
  simp only [List.getD_cons_zero, eq₁, eq₂, candidates]

private theorem W_properties (n : ℕ) :
    0 < W (n+1) ∧ 0 < W (n+2) ∧ W (n+3) ∈ candidates n := by
  have complete (k a b : ℕ) (ha : 0 < a) (hb : 0 < b)
      (hnew : ∃ p : ℕ, p.Prime ∧ p ∣ b ∧ ¬ p ∣ a) :
      ∃ m : ℕ, 1 ≤ m ∧ m ∉ wtab (k+2) ∧ 1 < Nat.gcd m b ∧ Nat.gcd m a = 1 ∧
        ¬ m.primeFactors ⊆ b.primeFactors := by
    obtain ⟨p, hp, hpb, hpa⟩ := hnew
    exact freshCandidate _ ha hb hp hpb hpa
  induction n with
  | zero =>
    have ha : 0 < W 1 := by simp [W_one]
    have hb : 0 < W 2 := by simp [W_two]
    refine ⟨ha, hb, ?_⟩
    rw [W_is_inf]
    exact 𝕎            (s := candidates 0)
      (complete 0 (W 1) (W 2) ha hb ⟨2, 𝖜            , by simp [W_two], by rw [W_one]; decide⟩)
  | succ n ih =>
    obtain ⟨ha, hb, hg⟩ := ih
    rw [candidates, 𝔗                ] at hg
    have hc : 0 < W (n+3) := hg.1
    refine ⟨hb, hc, ?_⟩
    rw [W_is_inf]
    have hn : ∃ p : ℕ, p.Prime ∧ p ∣ W (n+3) ∧ ¬ p ∣ W (n+2) := by
      obtain ⟨p, hp, hn⟩ := 𝔾.mp                 hg.2.2.2.2
      have hpm := 𝒪.mp                    hp
      exact ⟨p, hpm.1, hpm.2.1,
        fun hd => hn (𝒪.mpr                    ⟨hpm.1,hd,hb.ne'⟩)⟩
    exact 𝕎            (s := candidates (n+1)) (complete (n+1) (W (n+2)) (W (n+3)) hb hc hn)

private theorem W_not_mem_table (n : ℕ) : W (n+3) ∉ wtab (n+2) :=
  (W_properties n).2.2.2.1

private theorem W_not_prime_power (n : ℕ) : ¬ IsPrimePow (W (n+3)) := by
  have h := W_properties n
  exact candidate_not_prime_power h.2.2.2.2.1 h.2.2.2.2.2.2 h.2.1.ne'

private theorem table_mem_iff {x n : ℕ} :
    x ∈ wtab n ↔ ∃ i : ℕ, 0 < i ∧ i ≤ n ∧ W i = x := by
  induction n with
  | zero => simp [wtab]
  | succ n ih =>
    rw [table_succ, List.mem_append, List.mem_singleton, ih]
    constructor
    · rintro (⟨i, hi, hn, he⟩ | rfl)
      · exact ⟨i, hi, by omega, he⟩
      · exact ⟨n+1, by omega, le_rfl, rfl⟩
    · rintro ⟨i, hi, hin, he⟩
      by_cases en : i = n+1
      · subst i
        exact Or.inr he.symm
      · exact Or.inl ⟨i, hi, by omega, he⟩

private theorem W_fresh (n : ℕ) : W (n+1) ∉ wtab n := by
  rcases n with _ | _ | n
  · simp [wtab]
  · simp [W_two, wtab]
  · exact W_not_mem_table n

theorem W_injOn : 𝕔         W {i : ℕ | 0 < i} := by
  have unequal {i j : ℕ} (hi : 0 < i) (hij : i < j) : W i ≠ W j := by
    obtain ⟨k, rfl⟩ := 𝔉                             (show j ≠ 0 by omega)
    intro he
    exact W_fresh k (table_mem_iff.mpr ⟨i, hi, by omega, he⟩)
  intro i hi j hj eq
  rcases lt_trichotomy i j with h | h | h
  · exact (unequal hi h eq).elim
  · exact h
  · exact (unequal hj h eq.symm).elim

private theorem W_eventually_gt (bound : ℕ) :
    ∃ N : ℕ, ∀ i : ℕ, N < i → bound < W i := by
  let low : Set ℕ := { i | 0 < i ∧ W i ≤ bound }
  have fin : low.Finite := Set.Finite.of_injOn (t := { n | n ≤ bound })
    (fun _ hi => hi.2) (fun _ hi _ hj eq => W_injOn hi.1 hj.1 eq) (Set.finite_le_nat bound)
  obtain ⟨N, hN⟩ := fin.bddAbove
  refine ⟨N, fun i hi => ?_⟩
  by_contra! h
  exact (not_le_of_gt hi) (hN (show i ∈ low from ⟨by omega, h⟩))

private theorem W_overlap (n : ℕ) :
    ∃ b : ℕ, b.Prime ∧ b ∣ W (n+3) ∧ b ∣ W (n+2) := by
  have hg : 1 < Nat.gcd (W (n+3)) (W (n+2)) := (W_properties n).2.2.2.2.1
  have hne : Nat.gcd (W (n+3)) (W (n+2)) ≠ 1 := by omega
  obtain ⟨b, hb, hbd⟩ := 𝓍                        hne
  exact ⟨b, hb, dvd_trans hbd (𝕕                _ _), dvd_trans hbd (𝕒                 _ _)⟩

private theorem W_lagTwo (n : ℕ) : 𝓶           (W (n+3)) (W (n+1)) :=
  (W_properties n).2.2.2.2.2.1

private theorem W_prime_power_bound (n : ℕ) {b q e : ℕ} (hb : b.Prime) (hq : q.Prime)
    (he : 0 < e) (hprev : b ∣ W (n+2)) (hback : ¬ b ∣ W (n+1))
    (hqprev : ¬ q ∣ W (n+2)) (hqback : ¬ q ∣ W (n+1))
    (fresh : ∀ i : ℕ, 0 < i → i ≤ n+2 → W i ≠ b * q^e) :
    W (n+3) ≤ b * q^e := by
  have pos : 0 < b * q^e := 𝓃           hb.pos (pow_pos hq.pos _)
  have hd : q ∣ b * q^e := dvd_trans (dvd_pow_self q he.ne') (dvd_mul_left _ _)
  have hbp : b ∣ b * q^e := dvd_mul_right _ _
  have hc : (b * q^e) ∈ candidates n := by
    refine ⟨pos, ?_, ?_, ?_, ?_⟩
    · intro hm
      obtain ⟨i, hi, hin, eq⟩ := table_mem_iff.mp hm
      exact fresh i hi hin eq
    · exact hb.one_lt.trans_le (𝒯            
        (𝔤                       _ pos) (𝓑           hbp hprev))
    · exact ((hb.coprime_iff_not_dvd.mpr hback).mul_left
        ((hq.coprime_iff_not_dvd.mpr hqback).pow_left e)).gcd_eq_one
    · intro hsub
      have hqf : q ∈ (b * q^e).primeFactors := 𝒪.mpr                    ⟨hq, hd, pos.ne'⟩
      exact hqprev (𝒪.mp                    (hsub hqf)).2.1
  rw [W_is_inf]
  exact 𝕽           hc

private theorem W_prime_pair_bound (n : ℕ) {b q : ℕ} (hb : b.Prime) (hq : q.Prime)
    (hprev : b ∣ W (n+2)) (hback : ¬ b ∣ W (n+1))
    (hqprev : ¬ q ∣ W (n+2)) (hqback : ¬ q ∣ W (n+1))
    (fresh : ∀ i : ℕ, 0 < i → i ≤ n+2 → W i ≠ b * q) :
    W (n+3) ≤ b * q := by
  simpa using W_prime_power_bound n hb hq (e := 1) (by decide) hprev hback hqprev hqback
    (fun i hi hin => by simpa using fresh i hi hin)

private theorem large_prime_occurs (bound : ℕ) :
    ∃ q : ℕ, q.Prime ∧ bound < q ∧ ∃ i : ℕ, 0 < i ∧ q ∣ W i := by
  obtain ⟨q, hqge, hq⟩ := 𝓥                          (bound+1)
  by_cases seen : ∃ i : ℕ, 0 < i ∧ q ∣ W i
  · exact ⟨q, hq, by omega, seen⟩
  push Not at seen
  obtain ⟨N, hN⟩ := W_eventually_gt (bound*q)
  obtain ⟨b, hb, hbcur, hbprev⟩ := W_overlap N
  have hnob : ¬ b ∣ W (N+1) := by
    intro h
    exact hb.not_dvd_one ((W_lagTwo N).gcd_eq_one ▸ 𝓑           hbcur h)
  have le : W (N+3) ≤ b*q :=
    W_prime_pair_bound N hb hq hbprev hnob (seen _ (by omega)) (seen _ (by omega))
      (fun i hi _ eq => seen i hi (eq ▸ dvd_mul_left q b))
  refine ⟨b, hb, ?_, N+2, by omega, hbprev⟩
  by_contra! h
  exact (not_le_of_gt (hN (N+3) (by omega))) (le.trans (𝓁                    q h))

private theorem debut_shape (n : ℕ) {q : ℕ} (hq : q.Prime) (hqd : q ∣ W (n+3))
    (unseen : ∀ i : ℕ, 0 < i → i ≤ n+2 → ¬ q ∣ W i) :
    ∃ b : ℕ, b.Prime ∧ b ∣ W (n+2) ∧ W (n+3) = b*q := by
  obtain ⟨b, hb, hbcur, hbprev⟩ := W_overlap n
  have qNoPrev : ¬ q ∣ W (n+2) := unseen _ (by omega) le_rfl
  have hnob : ¬ b ∣ W (n+1) := by
    intro h
    exact hb.not_dvd_one ((W_lagTwo n).gcd_eq_one ▸ 𝓑           hbcur h)
  have hbne : b ≠ q := fun eq => qNoPrev (eq ▸ hbprev)
  have co : 𝓶           b q := (𝔒                  hb hq).2 hbne
  have d : b*q ∣ W (n+3) := co.mul_dvd_of_dvd_of_dvd hbcur hqd
  have le : W (n+3) ≤ b*q :=
    W_prime_pair_bound n hb hq hbprev hnob qNoPrev (unseen _ (by omega) (by omega))
      (fun i hi hn eq => unseen i hi hn (eq ▸ dvd_mul_left q b))
  exact ⟨b, hb, hbprev, le_antisymm le (𝒯             (W_properties n).2.2.1 d)⟩


theorem W_pos {i : ℕ} (hi : 0 < i) : 0 < W i := by
  obtain ⟨n, rfl⟩ := 𝔉                             hi.ne'
  exact (W_properties n).1

private theorem prime_eq_of_dvd {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hd : p ∣ q) :
    p = q :=
  (hq.eq_one_or_self_of_dvd p hd).resolve_left hp.ne_one

private theorem prime_recurs {p : ℕ} (hp : p.Prime) (cutoff : ℕ) :
    ∃ i : ℕ, cutoff ≤ i ∧ p ∣ W i := by
  classical
  by_contra absent
  push Not at absent
  -- Choose a power of p larger than every term in the possibly p-divisible prefix.
  let B := (wtab cutoff).sum
  let e := B+1
  have he : 0 < e := Nat.succ_pos _
  have hpow : B < p^e := (Nat.lt_succ_self B).trans (𝖖               hp.one_lt)
  obtain ⟨N, hN⟩ := W_eventually_gt (p * p^e)
  let K := max cutoff N
  obtain ⟨Q, hQ, hQbig, occurs⟩ := large_prime_occurs ((wtab (K+2)).sum + p)
  let j := 𝔟        occurs
  have hj : 0 < j ∧ Q ∣ W j := 𝓲             occurs
  have freshQ (i : ℕ) (hi : 0 < i) (hij : i < j) : ¬ Q ∣ W i :=
    fun hd => 𝔂            occurs hij ⟨hi, hd⟩
  have hjLate : K+2 < j := by
    by_contra! h
    have small : W j ≤ (wtab (K+2)).sum :=
      𝓏                  (table_mem_iff.mpr ⟨j, hj.1, h, rfl⟩)
    have large := 𝒯             (W_pos hj.1) hj.2
    omega
  let n := j-3
  have hindex : j = n+3 := by dsimp [n]; omega
  have hn : K ≤ n := by omega
  have hcut : cutoff ≤ n := (𝔊               _ _).trans hn
  have hlate : N ≤ n := (𝔇                _ _).trans hn
  have noP (i : ℕ) (hi : n ≤ i) : ¬ p ∣ W i := absent i (hcut.trans hi)
  obtain ⟨b, hb, hbprev, debut⟩ := debut_shape n hQ (hindex ▸ hj.2)
    (fun i hi hile => freshQ i hi (by omega))
  -- The fresh candidate Q*p bounds the term after the debut of Q.
  have hpQ : W (n+4) ≤ Q*p := W_prime_pair_bound (n+1) hQ hp
    (hindex ▸ hj.2) (freshQ _ (by omega) (by omega))
    (noP _ (by omega)) (noP _ (by omega)) (by
      intro i hi hin eq
      by_cases h : i < j
      · exact freshQ i hi h (eq ▸ dvd_mul_right Q p)
      · have hi' : i = n+3 := by omega
        subst i
        exact noP _ (by omega) (eq ▸ dvd_mul_left p Q))
  have hpQlt : W (n+4) < Q*p :=
    lt_of_le_of_ne hpQ (fun eq => noP _ (by omega) (eq ▸ dvd_mul_left p Q))
  have nob : ¬ b ∣ W (n+4) := by
    intro h
    exact hb.not_dvd_one ((W_lagTwo (n+1)).gcd_eq_one ▸ 𝓑           h hbprev)
  have Qnext : Q ∣ W (n+4) := by
    obtain ⟨r, hr, hrcur, hrprev⟩ := W_overlap (n+1)
    change r ∣ W (n+3) at hrprev
    rw [debut] at hrprev
    rcases hr.dvd_mul.mp hrprev with h | h
    · exact (nob (prime_eq_of_dvd hr hb h ▸ hrcur)).elim
    · exact prime_eq_of_dvd hr hQ h ▸ hrcur
  obtain ⟨v, hv⟩ := Qnext
  have hvl : v < p := 𝕡                         (hv ▸ hpQlt)
  have hvne : v ≠ 1 := by
    intro h
    have Eq : W (n+4) = Q := by simpa [h] using hv
    exact W_not_prime_power (n+1) (Eq.symm ▸ hQ.isPrimePow)
  have hvpos : 0 < v := by
    by_contra! h
    have z : v = 0 := by omega
    exact (W_pos (i := n+4) (by omega)).ne' (by simp [hv, z])
  obtain ⟨u, hu, hud⟩ := 𝓍                        hvne
  have huLe := 𝒯             hvpos hud
  have huNext : u ∣ W (n+4) := hv.symm ▸ dvd_trans hud (dvd_mul_left v Q)
  have huNoDebut : ¬ u ∣ W (n+3) := by
    intro h
    rw [debut] at h
    rcases hu.dvd_mul.mp h with h | h
    · exact nob (prime_eq_of_dvd hu hb h ▸ huNext)
    · have Eq := prime_eq_of_dvd hu hQ h
      omega
  -- Replacing Q by a fixed power of p makes the following term bounded.
  have candidateFresh (i : ℕ) (hi : 0 < i) (_ : i ≤ n+4) :
      W i ≠ u * p^e := by
    intro eq
    by_cases h : cutoff ≤ i
    · exact absent i h (eq ▸ dvd_trans (dvd_pow_self p he.ne') (dvd_mul_left (p^e) u))
    · have hs : W i ≤ B := 𝓏                  (table_mem_iff.mpr ⟨i, hi, by omega, rfl⟩)
      have hlarge : p^e ≤ u * p^e := by
        simpa using 𝓁                    (p^e) hu.pos
      omega
  have upper : W (n+5) ≤ u * p^e := W_prime_power_bound (n+2) hu hp he huNext
    huNoDebut (noP _ (by omega)) (noP _ (by omega)) candidateFresh
  exact (not_le_of_gt (hN (n+5) (by omega)))
    (upper.trans (𝓁                    _ (by omega)))

def CoversAt (support : Finset ℕ) (i : ℕ) : Prop :=
  ∃ p ∈ support, p ∣ W i

def CoversEventually (support : Finset ℕ) : Prop :=
  ∃ cutoff : ℕ, ∀ i : ℕ, cutoff < i → CoversAt support i

private theorem cover_of_no_late_entries {support : Finset ℕ} {p : ℕ}
    (hp : p.Prime) (hmem : p ∈ support)
    (entries : ∃ cutoff : ℕ, ∀ i : ℕ, cutoff < i →
      CoversAt support (i+1) → CoversAt support i) :
    CoversEventually support := by
  obtain ⟨cutoff, hcutoff⟩ := entries
  refine ⟨cutoff, fun i hi => ?_⟩
  by_contra hnot
  have hall (j : ℕ) (hij : i ≤ j) : ¬ CoversAt support j := by
    induction j, hij using 𝔡                with
    | base => exact hnot
    | succ j hij ih =>
      exact fun hc => ih (hcutoff j (hi.trans_le hij) hc)
  obtain ⟨j, hj, hd⟩ := prime_recurs hp i
  exact hall j hj ⟨p, hmem, hd⟩

private theorem late_debut (cutoff threshold : ℕ) :
    ∃ n q b : ℕ, cutoff ≤ n ∧ threshold < q ∧ q.Prime ∧ b.Prime ∧ W (n+3) = b*q := by
  classical
  obtain ⟨q, hq, hlarge, occurs⟩ := large_prime_occurs ((wtab (cutoff+2)).sum + threshold)
  let j := 𝔟        occurs
  have spec : 0 < j ∧ q ∣ W j := 𝓲             occurs
  have jlate : cutoff+2 < j := by
    by_contra! h
    have small := 𝓏                  (table_mem_iff.mpr ⟨j, spec.1, h, rfl⟩)
    have large := 𝒯             (W_pos spec.1) spec.2
    omega
  let n := j-3
  have eq : j = n+3 := by dsimp [n]; omega
  obtain ⟨b, hb, _, heq⟩ := debut_shape n hq (eq ▸ spec.2) (by
    intro i hi hile hd
    exact 𝔂            occurs (show i < j by omega) ⟨hi, hd⟩)
  exact ⟨n, q, b, by omega, by omega, hq, hb, heq⟩

private theorem mem_le_sum {p : ℕ} {support : Finset ℕ} (h : p ∈ support) :
    p ≤ support.sum id :=
  Ĭ                    (f := id) (fun _ _ => Nat.zero_le _) h

private theorem older_prime_in_cover {n q b : ℕ} {support : Finset ℕ}
    (hq : q.Prime) (hb : b.Prime) (eq : W (n+3) = b*q)
    (hbig : support.sum id < q) (hprime : ∀ p ∈ support, 𝓚         p)
    (hcover : CoversAt support (n+3)) : b ∈ support := by
  obtain ⟨p, hmem, hpd⟩ := hcover
  have hp := hprime p hmem
  rw [eq] at hpd
  rcases hp.dvd_mul.mp hpd with hd | hd
  · exact prime_eq_of_dvd hp hb hd ▸ hmem
  · have he := prime_eq_of_dvd hp hq hd
    have hle := mem_le_sum hmem
    omega

private theorem disjoint_covers_impossible {left right : Finset ℕ}
    (hleft : ∀ p ∈ left, 𝓚         p) (hright : ∀ p ∈ right, 𝓚         p)
    (hd : Disjoint left right) (cl : CoversEventually left) (cr : CoversEventually right) :
    False := by
  obtain ⟨L, hL⟩ := cl
  obtain ⟨R, hR⟩ := cr
  obtain ⟨n, q, b, hn, hbig, hq, hb, eq⟩ :=
    late_debut (max L R) (left.sum id + right.sum id)
  have bl := older_prime_in_cover hq hb eq (by omega) hleft
    (hL (n+3) (by have := 𝔊               L R; omega))
  have br := older_prime_in_cover hq hb eq (by omega) hright
    (hR (n+3) (by have := 𝔇                L R; omega))
  exact 𝒲.mp                    hd bl br

private theorem omitted_product_of_cover {support : Finset ℕ}
    (hprime : ∀ p ∈ support, 𝓚         p) (hcover : CoversEventually support) :
    ∃ m : ℕ, 2 ≤ m.primeFactors.card ∧ Disjoint support m.primeFactors ∧
      ¬ ∃ i : ℕ, 0 < i ∧ W i = m := by
  obtain ⟨N, hN⟩ := hcover
  let B := (wtab N).sum + support.sum id
  obtain ⟨r, hrbig, hr⟩ := 𝓥                          (B+1)
  obtain ⟨s, hsbig, hs⟩ := 𝓥                          (r+1)
  have hrs : r ≠ s := by omega
  have hset : (r*s).primeFactors = {r,s} := by
    rw [𝓊                    hr.ne_zero hs.ne_zero, hr.primeFactors, hs.primeFactors]
    ext p
    simp
  have hrout : r ∉ support := by
    intro h
    have := mem_le_sum h
    dsimp [B] at hrbig
    omega
  have hsout : s ∉ support := by
    intro h
    have := mem_le_sum h
    dsimp [B] at hrbig
    omega
  have disjoint : Disjoint support (r*s).primeFactors := by
    rw [hset]
    apply 𝒲.mpr                   
    intro p hp h
    rcases (show p = r ∨ p = s by simpa using h) with rfl | rfl
    · exact hrout hp
    · exact hsout hp
  refine ⟨r*s, ?_, disjoint, ?_⟩
  · rw [hset]
    simp [hrs]
  · rintro ⟨i, hi, eq⟩
    by_cases h : i ≤ N
    · have small := 𝓏                  (table_mem_iff.mpr ⟨i, hi, h, rfl⟩)
      have large := 𝒯             (𝓃           hr.pos hs.pos) (dvd_mul_right r s)
      dsimp [B] at hrbig
      omega
    · obtain ⟨p, hp, hpd⟩ := hN i (𝓭                h)
      have hd : p ∣ r*s := eq ▸ hpd
      have pp : p ∈ (r*s).primeFactors :=
        𝒪.mpr                    ⟨hprime p hp, hd, (𝓃           hr.pos hs.pos).ne'⟩
      exact 𝒲.mp                    disjoint hp pp

/-- Nichols's final argument. The episode bound of Theorem 8.5 is the sole input. -/
theorem base_coverage_of_finite_entries
    (hentries : ∀ v : ℕ, 2 ≤ v.primeFactors.card →
      (¬ ∃ i : ℕ, 0 < i ∧ W i = v) →
      ∃ cutoff : ℕ, ∀ i : ℕ, cutoff < i →
        CoversAt v.primeFactors (i+1) → CoversAt v.primeFactors i) :
    ∀ v : ℕ, 0 < v → ¬ IsPrimePow v → ∃ i : ℕ, 0 < i ∧ W i = v := by
  have cover {v : ℕ} (card : 2 ≤ v.primeFactors.card)
      (missing : ¬ ∃ i : ℕ, 0 < i ∧ W i = v) : CoversEventually v.primeFactors := by
    obtain ⟨p, hp⟩ := 𝔣.mp               (by omega : 0 < v.primeFactors.card)
    exact cover_of_no_late_entries (𝒩                             hp) hp
      (hentries v card missing)
  intro v hv hn
  by_cases h1 : v = 1
  · subst v
    exact ⟨1, Nat.one_pos, W_one⟩
  have hc := 𝔣.mpr               (𝕠.mpr                         (by omega : 1 < v))
  rw [isPrimePow_iff_card_primeFactors_eq_one] at hn
  have card : 2 ≤ v.primeFactors.card := by omega
  by_contra missing
  have cv := cover card missing
  obtain ⟨m, cm, hdis, hm⟩ := omitted_product_of_cover (fun _ => 𝒩                            ) cv
  exact disjoint_covers_impossible (fun _ => 𝒩                            )
    (fun _ => 𝒩                            ) hdis cv (cover cm hm)


def SupportAllowed (support : Finset ℕ) (i : ℕ) : Prop :=
  ¬ Disjoint support (W (i+2)).primeFactors ∧
    Disjoint support (W (i+1)).primeFactors ∧
    ¬ support ⊆ (W (i+2)).primeFactors

/-- An admissible positive value below the chosen value has already been used. -/
theorem smaller_admissible_is_historical {v i : ℕ} (hv : 0 < v)
    (smaller : v < W (i+3)) (h : SupportAllowed v.primeFactors i) :
    v ∈ wtab (i+2) := by
  by_contra unused
  rcases h with ⟨overlap, avoids, novelty⟩
  rw [𝓨                         hv.ne' (W_pos (i := i+2) (by omega)).ne'] at overlap
  rw [𝓨                         hv.ne' (W_pos (i := i+1) (by omega)).ne'] at avoids
  rw [Nat.coprime_iff_gcd_eq_one] at overlap
  have gcdPos := 𝔤                       (W (i+2)) hv
  have chosen : W (i+3) ≤ v := by
    rw [W_is_inf]
    exact 𝕽           (show v ∈ candidates i from
      ⟨hv, unused, by omega, avoids.gcd_eq_one, novelty⟩)
  exact (not_le_of_gt smaller) chosen

/-- Once a missing value is below all later selections, its support is never admissible. -/
theorem omitted_support_eventually_blocked {v : ℕ} (hv : 0 < v)
    (omitted : ¬ ∃ i : ℕ, 0 < i ∧ W i = v) :
    ∃ cutoff : ℕ, ∀ i : ℕ, cutoff < i → ¬ SupportAllowed v.primeFactors i := by
  obtain ⟨N, hN⟩ := W_eventually_gt v
  refine ⟨N, fun i hi h => ?_⟩
  have previous := smaller_admissible_is_historical hv (hN (i+3) (by omega)) h
  obtain ⟨j, hj, _, eq⟩ := table_mem_iff.mp previous
  exact omitted ⟨j, hj, eq⟩

/-- A late entry starts with all support primes, and the term two places later has none. -/
theorem episode_start_is_full {support : Finset ℕ} {i : ℕ}
    (hp : ∀ p ∈ support, p.Prime) (blocked : ¬ SupportAllowed support i)
    (hfree : ¬ CoversAt support (i+1)) (hentry : CoversAt support (i+2)) :
    support ⊆ (W (i+2)).primeFactors ∧ ¬ CoversAt support (i+4) := by
  have overlap : ¬ Disjoint support (W (i+2)).primeFactors := by
    rintro hd
    obtain ⟨p, hm, hdiv⟩ := hentry
    have fact : p ∈ (W (i+2)).primeFactors :=
      𝒪.mpr                    ⟨hp p hm, hdiv, (W_pos (i := i+2) (by omega)).ne'⟩
    exact 𝒲.mp                    hd hm fact
  have avoids : Disjoint support (W (i+1)).primeFactors :=
    𝒲.mpr                    fun p hm hf => hfree ⟨p, hm, 𝒢                           hf⟩
  have full : support ⊆ (W (i+2)).primeFactors := by
    by_contra hn
    exact blocked ⟨overlap, avoids, hn⟩
  refine ⟨full, ?_⟩
  rintro ⟨p, hm, hpdiv⟩
  have hprev := 𝒢                           (full hm)
  exact (hp p hm).not_dvd_one ((W_lagTwo (i+1)).gcd_eq_one ▸ 𝓑           hpdiv hprev)


private theorem full_excludes_two_later {support : Finset ℕ} {i : ℕ} (hi : 0 < i)
    (hp : ∀ p ∈ support, p.Prime) (full : support ⊆ (W i).primeFactors) :
    ¬ CoversAt support (i+2) := by
  obtain ⟨n, rfl⟩ := 𝔉                             hi.ne'
  rintro ⟨p, hm, hd⟩
  have hprev := 𝒢                           (full hm)
  exact (hp p hm).not_dvd_one ((W_lagTwo n).gcd_eq_one ▸ 𝓑           hd hprev)

/-- Each proper term after a late free term has a full predecessor. -/
theorem proper_follows_full {support : Finset ℕ} {cutoff anchor : ℕ}
    (hp : ∀ p ∈ support, p.Prime)
    (blocked : ∀ i : ℕ, cutoff < i → ¬ SupportAllowed support i)
    (hanchor : cutoff+1 < anchor) (free : ¬ CoversAt support anchor)
    (j : ℕ) (hlate : anchor < j) (covered : CoversAt support j)
    (proper : ¬ support ⊆ (W j).primeFactors) : support ⊆ (W (j-1)).primeFactors := by
  induction j using Nat.strong_induction_on with
  | h j earlier =>
    by_cases prev : CoversAt support (j-1)
    · by_contra prevProper
      have prevLate : anchor < j-1 := by
        by_contra! h
        have eq : j-1 = anchor := by omega
        exact free (eq ▸ prev)
      have prevPrev := earlier (j-1) (by omega) prevLate prev prevProper
      have hno := full_excludes_two_later (show 0 < j-1-1 by omega) hp prevPrev
      rw [show j-1-1+2 = j by omega] at hno
      exact hno covered
    · have hcox : CoversAt support (j-2+2) := by rwa [show j-2+2 = j by omega]
      have hf : ¬ CoversAt support (j-2+1) := by rwa [show j-2+1 = j-1 by omega]
      have hfull := (episode_start_is_full hp (blocked (j-2) (by omega)) hf hcox).1
      rw [show j-2+2 = j by omega] at hfull
      exact (proper hfull).elim

open Classical in
theorem count_proper_le_full_after_free {support : Finset ℕ} {cutoff anchor : ℕ}
    (hp : ∀ p ∈ support, p.Prime)
    (blocked : ∀ i : ℕ, cutoff < i → ¬ SupportAllowed support i)
    (hanchor : cutoff+1 < anchor) (free : ¬ CoversAt support anchor) (N : ℕ) :
    ((𝒵          anchor N).filter fun j =>
        CoversAt support j ∧ ¬ support ⊆ (W j).primeFactors).card ≤
      ((𝒹          anchor N).filter fun j => support ⊆ (W j).primeFactors).card := by
  apply 𝓌                            (fun j : ℕ => j-1)
  · intro j hj
    obtain ⟨hi, cover, proper⟩ := 𝒞.mp                 hj
    obtain ⟨hjlow, hjhi⟩ := 𝒻.mp              hi
    have inInterval : j-1 ∈ 𝒹          anchor N := 𝒾.mpr              ⟨by omega, by omega⟩
    exact 𝒞.mpr                
      ⟨inInterval, proper_follows_full hp blocked hanchor free j hjlow cover proper⟩
  · intro i hi j hj eq
    have ilow := (𝒻.mp              (𝒞.mp                 hi).1).1
    have jlow := (𝒻.mp              (𝒞.mp                 hj).1).1
    change i-1 = j-1 at eq
    omega

def ProperAt (support : Finset ℕ) (i : ℕ) : Prop :=
  CoversAt support i ∧ ¬ support ⊆ (W i).primeFactors

/-- The outside prime whose incidence preserves overlap or novelty at a source selection. -/
def ProtectedAt (support : Finset ℕ) (i h : ℕ) : Prop :=
  h.Prime ∧ h ∉ support ∧ h ∣ W (i+3) ∧
    ((¬ CoversAt support (i+2)) ∧ h ∣ W (i+2) ∨
      support ⊆ (W (i+2)).primeFactors ∧ ¬ h ∣ W (i+2))

theorem protected_prime_exists {support : Finset ℕ} {i : ℕ}
    (prev : (¬ CoversAt support (i+2)) ∨ support ⊆ (W (i+2)).primeFactors) :
    ∃ h : ℕ, ProtectedAt support i h := by
  rcases prev with free | fullPrev
  · obtain ⟨h, hh, hnext, hprev⟩ := W_overlap i
    exact ⟨h, hh, fun hmem => free ⟨h, hmem, hprev⟩, hnext, Or.inl ⟨free, hprev⟩⟩
  · have novelty : ¬ (W (i+3)).primeFactors ⊆ (W (i+2)).primeFactors :=
      (W_properties i).2.2.2.2.2.2
    obtain ⟨h, hin, hout⟩ := 𝔾.mp                 novelty
    have data := 𝒪.mp                    hin
    have hPrevPos := W_pos (i := i+2) (by omega)
    exact ⟨h, data.1, fun hmem => hout (fullPrev hmem), data.2.1, Or.inr ⟨fullPrev,
      fun hd => hout (𝒪.mpr                    ⟨data.1, hd, hPrevPos.ne'⟩)⟩⟩


/-- A full term after a free or full term has an earlier proper value within a factor of p. -/
theorem near_height_proper_replacement {support : Finset ℕ} {p q i : ℕ}
    (hp : p.Prime) (hq : q.Prime) (pMem : p ∈ support) (qMem : q ∈ support) (hqne : q ≠ p)
    (full : support ⊆ (W (i+3)).primeFactors)
    (prev : (¬ CoversAt support (i+2)) ∨ support ⊆ (W (i+2)).primeFactors) :
    ∃ j : ℕ, 0 < j ∧ j ≤ i+2 ∧ ProperAt support j ∧
      W (i+3) < p*W j ∧ W j < W (i+3) := by
  have pNext := 𝒢                           (full pMem)
  have qNext := 𝒢                           (full qMem)
  obtain ⟨h, hh, hOutside, hNext, choice⟩ := protected_prime_exists prev
  have aligned : (p ∣ W (i+2) ∧ ¬ h ∣ W (i+2)) ∨ (h ∣ W (i+2) ∧ ¬ p ∣ W (i+2)) := by
    rcases choice with ⟨free, hdiv⟩ | ⟨fullPrev, hAbsent⟩
    · exact Or.inr ⟨hdiv, fun hd => free ⟨p, pMem, hd⟩⟩
    · exact Or.inl ⟨𝒢                           (fullPrev pMem), hAbsent⟩

  have hneP : h ≠ p := fun he => hOutside (he.symm ▸ pMem)
  have qneH : q ≠ h := fun he => hOutside (he ▸ qMem)
  have noQuotient (e : ℕ) : ¬ q ∣ h*p^e := by
    intro hd
    rcases hq.dvd_mul.mp hd with hhdiv | hpdiv
    · exact qneH (prime_eq_of_dvd hq hh hhdiv)
    · exact hqne (prime_eq_of_dvd hq hp (hq.dvd_of_dvd_pow hpdiv))
  have havePair : h*p ∣ W (i+3) :=
    ((𝔒                  hh hp).mpr hneP).mul_dvd_of_dvd_of_dvd hNext pNext
  have below : h*p < W (i+3) := by
    refine lt_of_le_of_ne (𝒯             (W_pos (i := i+3) (by omega)) havePair) ?_
    intro eq
    exact noQuotient 1 (by simpa only [pow_one, eq] using qNext)
  obtain ⟨e, _, belowNext, near, _, factors⟩ :=
    EnotsWolleyExchange.rescale_below hp hh.pos below
  have shape : (h*p^e).primeFactors = {p,h} := by
    rw [factors, hh.primeFactors]
    ext r
    simp [or_comm]
  have above : W (i+3) < p*(h*p^e) := by
    refine lt_of_le_of_ne near ?_
    intro eq
    have prod : p*(h*p^e) = h*p^(e+1) := by rw [pow_succ]; ac_rfl
    exact noQuotient (e+1) (by rwa [← prod, ← eq])
  have noBack {r : ℕ} (hr : r.Prime) (hnext : r ∣ W (i+3)) : ¬ r ∣ W (i+1) :=
    fun hdiv => hr.not_dvd_one ((W_lagTwo i).gcd_eq_one ▸ 𝓑           hnext hdiv)
  have pAvoid := noBack hp pNext
  have hAvoid := noBack hh hNext
  have avoid : Disjoint ({p,h} : Finset ℕ) (W (i+1)).primeFactors := by
    refine 𝒲.mpr                    ?_
    intro r hr hb
    rcases (show r = p ∨ r = h by simpa using hr) with rfl | rfl
    · exact pAvoid (𝒢                           hb)
    · exact hAvoid (𝒢                           hb)
  have allowed : SupportAllowed (h*p^e).primeFactors i := by
    rw [shape]
    have hpos := W_pos (i := i+2) (by omega)
    constructor
    · intro hd
      rcases aligned with ⟨pa, _⟩ | ⟨ha, _⟩
      · exact 𝒲.mp                    hd (by simp : p ∈ ({p,h} : Finset ℕ))
          (𝒪.mpr                    ⟨hp, pa, hpos.ne'⟩)
      · exact 𝒲.mp                    hd (by simp : h ∈ ({p,h} : Finset ℕ))
          (𝒪.mpr                    ⟨hh, ha, hpos.ne'⟩)
    · refine ⟨avoid, fun hs => ?_⟩
      rcases aligned with ⟨_, hn⟩ | ⟨_, pn⟩
      · exact hn (𝒢                           (hs (by simp : h ∈ ({p,h} : Finset ℕ))))
      · exact pn (𝒢                           (hs (by simp : p ∈ ({p,h} : Finset ℕ))))
  have vol : 0 < h*p^e := 𝓃           hh.pos (pow_pos hp.pos _)
  obtain ⟨j, jpos, jle, eq⟩ :=
    table_mem_iff.mp (smaller_admissible_is_historical vol belowNext allowed)
  refine ⟨j, jpos, jle, ?_, ?_, ?_⟩
  · constructor
    · have mem : p ∈ (h*p^e).primeFactors := by rw [shape]; simp
      exact ⟨p, pMem, eq.symm ▸ 𝒢                           mem⟩
    · intro contained
      exact noQuotient e (eq ▸ 𝒢                           (contained qMem))
  · simpa only [eq] using above
  · simpa only [eq] using belowNext

/-- A late full term has either a free predecessor or a full predecessor. -/
theorem full_predecessor_free_or_full {support : Finset ℕ} {p cutoff anchor i : ℕ}
    (primes : ∀ r ∈ support, r.Prime) (pMem : p ∈ support)
    (blocked : ∀ n, cutoff < n → ¬ SupportAllowed support n)
    (anchorLate : cutoff+1 < anchor) (free : ¬ CoversAt support anchor)
    (prevLate : anchor ≤ i+2) (full : support ⊆ (W (i+3)).primeFactors) :
    (¬ CoversAt support (i+2)) ∨ support ⊆ (W (i+2)).primeFactors := by
  by_cases hc : CoversAt support (i+2)
  · right
    by_contra notFull
    have later : anchor < i+2 := by
      by_contra! h
      have eq : i+2 = anchor := by omega
      exact free (eq ▸ hc)
    have earlier := proper_follows_full primes blocked anchorLate free (i+2) later hc notFull
    rw [show i+2-1 = i+1 by omega] at earlier
    have notCovered := full_excludes_two_later (show 0 < i+1 by omega) primes earlier
    exact notCovered ⟨p, pMem, 𝒢                           (full pMem)⟩
  · exact Or.inl hc

/-- Every late full term has a prior proper term within the same multiplicative bound. -/
theorem full_value_bound_after_free {support : Finset ℕ} {p q cutoff anchor i : ℕ}
    (primes : ∀ r ∈ support, r.Prime)
    (pMem : p ∈ support) (qMem : q ∈ support) (hne : q ≠ p)
    (blocked : ∀ n, cutoff < n → ¬ SupportAllowed support n)
    (anchorLate : cutoff+1 < anchor) (free : ¬ CoversAt support anchor)
    (prevLate : anchor ≤ i+2) (full : support ⊆ (W (i+3)).primeFactors) :
    ∃ j : ℕ, 0 < j ∧ j ≤ i+2 ∧ ProperAt support j ∧ W (i+3) < p*W j := by
  have prev := full_predecessor_free_or_full primes pMem blocked anchorLate free prevLate full
  obtain ⟨j, jpos, jle, proper, bound, _⟩ :=
    near_height_proper_replacement (primes p pMem) (primes q qMem) pMem qMem hne full prev
  exact ⟨j, jpos, jle, proper, bound⟩

/-- Arbitrarily late entries yield arbitrarily large proper values. -/
theorem proper_values_unbounded_of_late_entries {support : Finset ℕ} {p q cutoff : ℕ}
    (primes : ∀ r ∈ support, r.Prime)
    (pMem : p ∈ support) (qMem : q ∈ support) (hne : q ≠ p)
    (blocked : ∀ n, cutoff < n → ¬ SupportAllowed support n)
    (starts : ∀ n : ℕ, ∃ i : ℕ, n < i ∧ ¬ CoversAt support (i+1) ∧ CoversAt support (i+2))
    (bound : ℕ) : ∃ j : ℕ, 0 < j ∧ ProperAt support j ∧ bound < W j := by
  obtain ⟨threshold, big⟩ := W_eventually_gt (p*bound)
  obtain ⟨i, hi, free, covered⟩ := starts (max threshold (cutoff+1))
  have iLate : cutoff < i := by have := 𝔇                threshold (cutoff+1); omega
  have iPast : threshold < i := (𝔊               threshold (cutoff+1)).trans_lt hi
  have full := (episode_start_is_full primes (blocked i iLate) free covered).1
  have e1 : i-1+2 = i+1 := by omega
  have e2 : i-1+3 = i+2 := by omega
  obtain ⟨j, jpos, _, proper, larger, _⟩ :=
    near_height_proper_replacement (i := i-1) (primes p pMem) (primes q qMem) pMem qMem hne
      (by rwa [e2]) (Or.inl (by rwa [e1]))
  rw [e2] at larger
  exact ⟨j, jpos, proper, 𝕡                         ((big (i+2) (by omega)).trans larger)⟩

/-- Unbounded proper values produce proper records above any index and any height. -/
theorem proper_records_arbitrarily_late {support : Finset ℕ}
    (unbounded : ∀ bound : ℕ, ∃ j : ℕ, 0 < j ∧ ProperAt support j ∧ bound < W j)
    (N height : ℕ) :
    ∃ j : ℕ, N < j ∧ height < W j ∧ ProperAt support j ∧
      ∀ i : ℕ, 0 < i → i < j → ProperAt support i → W i < W j := by
  classical
  let bound := (wtab N).sum + height
  have ex := unbounded bound
  let j := 𝔟        ex
  have spec : 0 < j ∧ ProperAt support j ∧ bound < W j := 𝓲             ex
  refine ⟨j, ?_, ?_, spec.2.1, ?_⟩
  · by_contra! h
    have hmem : W j ∈ wtab N := table_mem_iff.mpr ⟨j, spec.1, h, rfl⟩
    have small := 𝓏                  hmem
    have b := spec.2.2
    dsimp [bound] at b
    omega
  · have b := spec.2.2
    dsimp [bound] at b
    omega
  · intro i hi hij proper
    have limit : W i ≤ bound := by
      by_contra! h
      exact 𝔂            ex hij ⟨hi, proper, h⟩
    exact limit.trans_lt spec.2.2

/-- For a proper term after the cutoff, its full predecessor was preceded by a free term. -/
theorem proper_neighborhood {support : Finset ℕ} {cutoff anchor i p : ℕ}
    (primes : ∀ r ∈ support, r.Prime) (pMem : p ∈ support)
    (blocked : ∀ n, cutoff < n → ¬ SupportAllowed support n)
    (anchorLate : cutoff+1 < anchor) (free : ¬ CoversAt support anchor)
    (late : anchor < i+3) (proper : ProperAt support (i+3)) :
    (¬ CoversAt support (i+1)) ∧ support ⊆ (W (i+2)).primeFactors := by
  have prev := proper_follows_full primes blocked anchorLate free (i+3) late proper.1 proper.2
  rw [show i+3-1 = i+2 by omega] at prev
  have prevCovered : CoversAt support (i+2) :=
    ⟨p, pMem, 𝒢                           (prev pMem)⟩
  have prevLate : anchor < i+2 := by
    by_contra! h
    have eq : i+2 = anchor := by omega
    exact free (eq ▸ prevCovered)
  refine ⟨?_, prev⟩
  intro olderCovered
  have olderLate : anchor < i+1 := by
    by_contra! h
    have eq : i+1 = anchor := by omega
    exact free (eq ▸ olderCovered)
  by_cases olderFull : support ⊆ (W (i+1)).primeFactors
  · have hno := full_excludes_two_later (show 0 < i+1 by omega) primes olderFull
    exact hno proper.1
  · have oldFull := proper_follows_full primes blocked anchorLate free (i+1)
      olderLate olderCovered olderFull
    rw [show i+1-1 = i by omega] at oldFull
    have hno := full_excludes_two_later (show 0 < i by omega) primes oldFull
    exact hno prevCovered

/-- A smaller product with a coprime cofactor is an earlier proper value. -/
theorem smaller_proper_products_occur {support : Finset ℕ} {p q u i : ℕ}
    (hp : p.Prime) (hq : q.Prime) (pMem : p ∈ support) (qMem : q ∈ support) (hqp : q ≠ p)
    (free : ¬ CoversAt support (i+1)) (full : support ⊆ (W (i+2)).primeFactors)
    (hu : 1 < u) (hA : 𝓶           u (W (i+1))) (hB : 𝓶           u (W (i+2)))
    (avoidsSupport : ∀ r ∈ support, ¬ r ∣ u) (smaller : p*u < W (i+3)) :
    ∃ j : ℕ, 0 < j ∧ j ≤ i+2 ∧ ProperAt support j ∧ W j = p*u := by
  have pos : 0 < p*u := 𝓃           hp.pos (by omega)
  have pd : p ∣ p*u := dvd_mul_right _ _
  have pIn : p ∈ (p*u).primeFactors := 𝒪.mpr                    ⟨hp, pd, pos.ne'⟩
  obtain ⟨r, hr, hd⟩ := 𝓍                        (show u ≠ 1 by omega)
  have rNoPrev : ¬ r ∣ W (i+2) :=
    fun h => hr.not_dvd_one (hB.gcd_eq_one ▸ 𝓑           hd h)
  have rIn : r ∈ (p*u).primeFactors :=
    𝒪.mpr                    ⟨hr, dvd_trans hd (dvd_mul_left u p), pos.ne'⟩
  have pNoA : ¬ p ∣ W (i+1) := fun h => free ⟨p, pMem, h⟩
  have cp : 𝓶           (p*u) (W (i+1)) := (hp.coprime_iff_not_dvd.mpr pNoA).mul_left hA
  have admissible : SupportAllowed (p*u).primeFactors i := by
    refine ⟨fun hdj => 𝒲.mp                    hdj pIn (full pMem), ?_, ?_⟩
    · exact (𝓨                         pos.ne' (W_pos (i := i+1) (by omega)).ne').mpr cp
    · exact fun hs => rNoPrev (𝒢                           (hs rIn))
  obtain ⟨j, hj, hjle, eq⟩ :=
    table_mem_iff.mp (smaller_admissible_is_historical pos smaller admissible)
  refine ⟨j, hj, hjle, ⟨⟨p, pMem, eq.symm ▸ pd⟩, ?_⟩, eq⟩
  intro wrong
  have qd : q ∣ p*u := eq ▸ 𝒢                           (wrong qMem)
  rcases hq.dvd_mul.mp qd with qDP | qDU
  · exact hqp (prime_eq_of_dvd hq hp qDP)
  · exact avoidsSupport q qMem qDU

/-- A completed debut above the historical p-multiple bound forces a small term two places later. -/
theorem bounded_after_large_debut {p Q U N i : ℕ}
    (hp : p.Prime) (hQ : Q.Prime) (pLe : p ≤ U) (big : U < Q)
    (finish : i+5 ≤ N)
    (bound : ∀ j : ℕ, 0 < j → j ≤ N → p ∣ W j → W j ≤ U)
    (newQ : ∀ j : ℕ, 0 < j → j ≤ i+2 → ¬ Q ∣ W j)
    (hd : Q ∣ W (i+3)) : W (i+5) ≤ p*U := by
  obtain ⟨b, hb, hbprev, debut⟩ := debut_shape i hQ hd newQ
  have qAvoid := newQ (i+2) (by omega) le_rfl
  have hNoP : ¬ p ∣ W (i+3) := by
    intro h
    exact (not_le_of_gt big)
      ((𝒯             (W_pos (i := i+3) (by omega)) hd).trans (bound _ (by omega) (by omega) h))
  have noBnext : ¬ b ∣ W (i+4) := by
    intro h
    exact hb.not_dvd_one ((W_lagTwo (i+1)).gcd_eq_one ▸ 𝓑           h hbprev)
  have retained : Q ∣ W (i+4) := by
    obtain ⟨r, hr, hdNext, hdPrev⟩ := W_overlap (i+1)
    change r ∣ W (i+3) at hdPrev
    rw [debut] at hdPrev
    rcases hr.dvd_mul.mp hdPrev with h | h
    · exact (noBnext (prime_eq_of_dvd hr hb h ▸ hdNext)).elim
    · exact prime_eq_of_dvd hr hQ h ▸ hdNext
  have nextNoP : ¬ p ∣ W (i+4) := by
    intro h
    exact (not_le_of_gt big) ((𝒯             (W_pos (i := i+4) (by omega)) retained).trans
      (bound _ (by omega) (by omega) h))
  obtain ⟨v, hv⟩ := retained
  have vne : v ≠ 1 := by
    intro eq
    have eqPrime : W (i+4) = Q := by simpa [eq] using hv
    exact W_not_prime_power (i+1) (eqPrime.symm ▸ hQ.isPrimePow)
  have vpos : 0 < v := by
    by_contra! h
    have vz : v = 0 := by omega
    exact (W_pos (i := i+4) (by omega)).ne' (by simp [hv,vz])
  have aCandidate {r : ℕ} (hr : r.Prime) (noA : ¬ r ∣ W (i+2)) (noH : ¬ r ∣ W (i+3)) :
      v ≤ r := by
    have unused (j : ℕ) (hj : 0 < j) (hle : j ≤ i+3) : W j ≠ Q*r := by
      intro eq
      by_cases early : j ≤ i+2
      · exact newQ j hj early (eq ▸ dvd_mul_right Q r)
      · have ej : j = i+3 := by omega
        subst j
        exact noH (eq ▸ dvd_mul_left r Q)
    have le := W_prime_pair_bound (i+1) hQ hr hd qAvoid noH noA unused
    have mulLe : Q*v ≤ Q*r := hv ▸ le
    exact Nat.le_of_mul_le_mul_right (by simpa only [𝓰           ] using mulLe) hQ.pos
  have vLe : v ≤ U := by
    by_cases pA : p ∣ W (i+2)
    · have aLe := bound (i+2) (by omega) (by omega) pA
      have aPos := W_pos (i := i+2) (by omega)
      have aLarge : 2 < W (i+2) := by
        by_contra! a
        have bpLe := 𝒯             aPos hbprev
        have p_a := 𝒯             aPos pA
        have btwo := hb.two_le
        have ptwo := hp.two_le
        have eq : p = b := by omega
        exact hNoP (eq ▸ show b ∣ W (i+3) by rw [debut]; exact dvd_mul_right _ _)
      obtain ⟨r, hr, rA⟩ := 𝓍                       
        (show W (i+2)-1 ≠ 1 by omega)
      have rLe := 𝒯             (by omega : 0 < W (i+2)-1) rA
      have noA : ¬ r ∣ W (i+2) := by
        intro ra
        apply hr.not_dvd_one
        simpa only [show W (i+2)-(W (i+2)-1) = 1 by omega] using Nat.dvd_sub ra rA
      have noH : ¬ r ∣ W (i+3) := by
        rw [debut]
        intro rH
        rcases hr.dvd_mul.mp rH with rb | rq
        · exact noA (prime_eq_of_dvd hr hb rb ▸ hbprev)
        · have eq := prime_eq_of_dvd hr hQ rq
          omega
      exact (aCandidate hr noA noH).trans (by omega)
    · exact (aCandidate hp pA hNoP).trans pLe
  obtain ⟨u, hu, uDiv⟩ := 𝓍                        vne
  have uLe := (𝒯             vpos uDiv).trans vLe
  have uNext : u ∣ W (i+4) := hv.symm ▸ dvd_trans uDiv (dvd_mul_left v Q)
  have uNoH : ¬ u ∣ W (i+3) := by
    rw [debut]
    intro uH
    rcases hu.dvd_mul.mp uH with ub | uq
    · exact noBnext (prime_eq_of_dvd hu hb ub ▸ uNext)
    · have eq := prime_eq_of_dvd hu hQ uq
      omega
  obtain ⟨e, ePos, beyond, eBound, _, _⟩ := EnotsWolleyExchange.rescale_above hp hu.pos uLe
  have fresh (j : ℕ) (hj : 0 < j) (hle : j ≤ i+4) : W j ≠ u*p^e := by
    intro eq
    have pd : p ∣ u*p^e := dvd_trans (dvd_pow_self p ePos.ne') (dvd_mul_left _ _)
    have old := bound j hj (by omega) (eq ▸ pd)
    omega
  exact (W_prime_power_bound (i+2) hu hp ePos uNext uNoH nextNoP hNoP fresh).trans eBound

/-- At most one previously unseen prime divides a single noninitial term. -/
theorem prime_debut_unique {q r i : ℕ} (hq : q.Prime) (hr : r.Prime)
    (freshQ : ∀ j : ℕ, 0 < j → j ≤ i+2 → ¬ q ∣ W j)
    (freshR : ∀ j : ℕ, 0 < j → j ≤ i+2 → ¬ r ∣ W j)
    (dq : q ∣ W (i+3)) (dr : r ∣ W (i+3)) : r = q := by
  obtain ⟨b, hb, hbprev, debut⟩ := debut_shape i hq dq freshQ
  rw [debut] at dr
  rcases hr.dvd_mul.mp dr with rb | rq
  · exact (freshR (i+2) (by omega) le_rfl (prime_eq_of_dvd hr hb rb ▸ hbprev)).elim
  · exact prime_eq_of_dvd hr hq rq

/-- Every prime smaller than a debut prime already occurs in the prefix. -/
theorem smaller_prime_seen_before_debut {q r i : ℕ} (hq : q.Prime) (hr : r.Prime)
    (smaller : r < q) (freshQ : ∀ j : ℕ, 0 < j → j ≤ i+2 → ¬ q ∣ W j)
    (qd : q ∣ W (i+3)) :
    ∃ j : ℕ, 0 < j ∧ j ≤ i+2 ∧ r ∣ W j := by
  by_contra absent
  push Not at absent
  obtain ⟨b, hb, bPrev, debut⟩ := debut_shape i hq qd freshQ
  have bHere : b ∣ W (i+3) := by rw [debut]; exact dvd_mul_right _ _
  have bNoBack : ¬ b ∣ W (i+1) :=
    fun h => hb.not_dvd_one ((W_lagTwo i).gcd_eq_one ▸ 𝓑           bHere h)
  have fresh (j : ℕ) (hj : 0 < j) (hjle : j ≤ i+2) : W j ≠ b*r :=
    fun eq => absent j hj hjle (eq ▸ dvd_mul_left r b)
  have chosen := W_prime_pair_bound i hb hr bPrev bNoBack (absent _ (by omega) le_rfl)
    (absent _ (by omega) (by omega)) fresh
  rw [debut] at chosen
  exact (not_lt_of_ge chosen) (Nat.mul_lt_mul_of_pos_left smaller hb.pos)

private theorem appeared_prime_lt_unseen {q r N j : ℕ} (hq : q.Prime) (hr : r.Prime)
    (absent : ∀ k : ℕ, 0 < k → k ≤ N → ¬ q ∣ W k)
    (hj : 0 < j) (hjle : j ≤ N) (rDiv : r ∣ W j) : r < q := by
  classical
  by_contra! hqr
  have neq : q ≠ r := fun eq => absent j hj hjle (eq.symm ▸ rDiv)
  have lt : q < r := lt_of_le_of_ne hqr neq
  have existsR : ∃ k : ℕ, 0 < k ∧ r ∣ W k := ⟨j, hj, rDiv⟩
  let j₀ := 𝔟        existsR
  have spec : 0 < j₀ ∧ r ∣ W j₀ := 𝓲             existsR
  have held : j₀ ≤ N := (𝖝             existsR ⟨hj, rDiv⟩).trans hjle
  by_cases early : j₀ ≤ 2
  · have small : j₀ = 1 ∨ j₀ = 2 := by omega
    rcases small with e | e
    · exact hr.not_dvd_one (by simpa only [e, W_one] using spec.2)
    · have rtwo := prime_eq_of_dvd hr 𝖜             (by simpa only [e, W_two] using spec.2)
      have := hq.two_le
      omega
  let i := j₀-3
  have ei : j₀ = i+3 := by dsimp [i]; omega
  have fresh (k : ℕ) (hk : 0 < k) (hklt : k ≤ i+2) : ¬ r ∣ W k :=
    fun hd => 𝔂            existsR (show k < j₀ by omega) ⟨hk, hd⟩
  obtain ⟨k, hk, hkLe, qDiv⟩ := smaller_prime_seen_before_debut hr hq lt fresh (ei ▸ spec.2)
  exact absent k hk (by omega) qDiv

/-- A prime absent from the prefix bounds every selected value by its square. -/
theorem prefix_below_unseen_prime_square {q N j : ℕ} (hq : q.Prime)
    (absent : ∀ k : ℕ, 0 < k → k ≤ N → ¬ q ∣ W k)
    (hj : 0 < j) (hN : j ≤ N) : W j < q^2 := by
  by_cases early : j ≤ 2
  · have lower : 4 ≤ q*q := 𝕙              hq.two_le hq.two_le
    have small : j = 1 ∨ j = 2 := by omega
    rcases small with rfl | rfl
    · rw [W_one, pow_two]; omega
    · rw [W_two, pow_two]; omega
  let i := j-3
  have ei : j = i+3 := by dsimp [i]; omega
  obtain ⟨b, hb, bHere, bPrev⟩ := W_overlap i
  have bSmall := appeared_prime_lt_unseen hq hb absent (by omega : 0 < i+2)
    (by omega : i+2 ≤ N) bPrev
  have bNoBack : ¬ b ∣ W (i+1) :=
    fun h => hb.not_dvd_one ((W_lagTwo i).gcd_eq_one ▸ 𝓑           bHere h)
  have fresh (k : ℕ) (hk : 0 < k) (hkLe : k ≤ i+2) : W k ≠ b*q :=
    fun eq => absent k hk (by omega) (eq ▸ dvd_mul_left q b)
  have upper := W_prime_pair_bound i hb hq bPrev bNoBack (absent _ (by omega) (by omega))
    (absent _ (by omega) (by omega)) fresh
  rw [ei, pow_two]
  exact upper.trans_lt (𝓡                           bSmall hq.pos)

private noncomputable def firstOccurrence (prime : ℕ) : ℕ := by
  classical
  exact if h : ∃ i : ℕ, 0 < i ∧ prime ∣ W i then 𝔟        h else 0

private theorem firstOccurrence_spec {r : ℕ}
    (occurs : ∃ i : ℕ, 0 < i ∧ r ∣ W i) :
    (0 < firstOccurrence r ∧ r ∣ W (firstOccurrence r)) ∧
      ∀ i : ℕ, 0 < i → r ∣ W i → firstOccurrence r ≤ i := by
  classical
  simp only [firstOccurrence, dif_pos occurs]
  exact ⟨𝓲             occurs, fun _ hi hd => 𝖝             occurs ⟨hi, hd⟩⟩

private theorem firstOccurrence_bounds {r U N : ℕ} (hr : r.Prime) (hU : 2 ≤ U)
    (rLarge : U < r) (seen : ∃ j : ℕ, 0 < j ∧ j ≤ N ∧ r ∣ W j) :
    3 ≤ firstOccurrence r ∧ firstOccurrence r ≤ N ∧ r ∣ W (firstOccurrence r) ∧
      ∀ i : ℕ, 0 < i → i < firstOccurrence r → ¬ r ∣ W i := by
  obtain ⟨j, hj, jle, rd⟩ := seen
  obtain ⟨⟨positive, divides⟩, least⟩ := firstOccurrence_spec ⟨j, hj, rd⟩
  have noninit : 3 ≤ firstOccurrence r := by
    by_contra! early
    have small : firstOccurrence r = 1 ∨ firstOccurrence r = 2 := by omega
    rcases small with e | e
    · exact hr.not_dvd_one (by simpa only [e, W_one] using divides)
    · exact (not_le_of_gt rLarge)
        ((𝒯             (by decide : 0 < 2) (by simpa only [e, W_two] using divides)).trans hU)
  exact ⟨noninit, (least j hj rd).trans jle, divides,
    fun i hi earlier hd => (not_le_of_gt earlier) (least i hi hd)⟩

private theorem firstOccurrence_injective_large {r s U N : ℕ} (hr : r.Prime) (hs : s.Prime)
    (hU : 2 ≤ U) (rLarge : U < r) (sLarge : U < s)
    (rSeen : ∃ j : ℕ, 0 < j ∧ j ≤ N ∧ r ∣ W j)
    (sSeen : ∃ j : ℕ, 0 < j ∧ j ≤ N ∧ s ∣ W j)
    (eq : firstOccurrence r = firstOccurrence s) : r = s := by
  obtain ⟨rLate, _, rDiv, rBefore⟩ := firstOccurrence_bounds hr hU rLarge rSeen
  obtain ⟨_, _, sDiv, sBefore⟩ := firstOccurrence_bounds hs hU sLarge sSeen
  let i := firstOccurrence r-3
  have ei : firstOccurrence r = i+3 := by dsimp [i]; omega
  exact (prime_debut_unique hr hs
    (fun j hj hle => rBefore j hj (by omega))
    (fun j hj hle => sBefore j hj (by omega))
    (ei ▸ rDiv) ((eq.symm.trans ei) ▸ sDiv)).symm

/-- Completed large debuts contribute at most p*U, with at most two unfinished debuts. -/
theorem prime_frontier_count {p q U N : ℕ} (hp : p.Prime) (pLe : p ≤ U)
    (bound : ∀ j : ℕ, 0 < j → j ≤ N → p ∣ W j → W j ≤ U)
    (seenBelow : ∀ r : ℕ, r.Prime → r < q → ∃ j : ℕ, 0 < j ∧ j ≤ N ∧ r ∣ W j) :
    (𝒦            q).card ≤ (𝒦            U).card + p*U + 3 := by
  classical
  have Ularge := hp.two_le.trans pLe
  let completed := (𝒦            q).filter fun r =>
    U < r ∧ r < q ∧ firstOccurrence r+2 ≤ N
  let unfinished := (𝒦            q).filter fun r =>
    U < r ∧ r < q ∧ N < firstOccurrence r+2
  have completeCount : completed.card ≤ p*U := by
    have h : completed.card ≤ (𝒹          1 (p*U)).card := by
      apply 𝓌                            (fun r : ℕ => W (firstOccurrence r+2))
      · intro r hr
        obtain ⟨base, more, below, close⟩ := 𝒞.mp                 hr
        have rp := 𝒸                         base
        have rSeen := seenBelow r rp below
        obtain ⟨late, _, div, before⟩ := firstOccurrence_bounds rp Ularge more rSeen
        let i := firstOccurrence r - 3
        have eq : firstOccurrence r = i+3 := by dsimp [i]; omega
        have upper := bounded_after_large_debut hp rp pLe more (by omega) bound
          (fun j hj hjle => before j hj (by omega)) (eq ▸ div)
        apply 𝒾.mpr             
        constructor
        · exact W_pos (i := firstOccurrence r+2) (by omega)
        · simpa only [show i+5 = firstOccurrence r+2 by omega] using upper
      · intro r hr s hs hEqual
        obtain ⟨rb, ru, rq, _⟩ := 𝒞.mp                 hr
        obtain ⟨sb, su, sq, _⟩ := 𝒞.mp                 hs
        have rp := 𝒸                         rb
        have sp := 𝒸                         sb
        have same : firstOccurrence r+2 = firstOccurrence s+2 :=
          W_injOn (by dsimp; omega) (by dsimp; omega) hEqual
        exact firstOccurrence_injective_large rp sp Ularge ru su (seenBelow r rp rq)
          (seenBelow s sp sq) (by omega)
    simpa using h
  have unfinishedCount : unfinished.card ≤ 2 := by
    have h : unfinished.card ≤ (𝒥            2).card := by
      apply 𝓌                            (fun r : ℕ => N-firstOccurrence r)
      · intro r hr
        obtain ⟨rb, ru, rq, hl⟩ := 𝒞.mp                 hr
        change N-firstOccurrence r ∈ 𝒥            2
        apply 𝓂.mpr               
        omega
      · intro r hr s hs heq
        obtain ⟨rb, ru, rq, _⟩ := 𝒞.mp                 hr
        obtain ⟨sb, su, sq, _⟩ := 𝒞.mp                 hs
        have rp := 𝒸                         rb
        have sp := 𝒸                         sb
        have rSeen := seenBelow r rp rq
        have sSeen := seenBelow s sp sq
        have rIndex := (firstOccurrence_bounds rp Ularge ru rSeen).2.1
        have sIndex := (firstOccurrence_bounds sp Ularge su sSeen).2.1
        change N-firstOccurrence r = N-firstOccurrence s at heq
        exact firstOccurrence_injective_large rp sp Ularge ru su rSeen sSeen (by omega)
    simpa using h
  have all : 𝒦            q ⊆ 𝒦            U ∪ (completed ∪ (unfinished ∪ {q})) := by
    intro r hr
    obtain ⟨rq, rp⟩ := 𝓒.mp                hr
    by_cases small : r ≤ U
    · exact 𝓆.mpr                (Or.inl (𝓒.mpr                ⟨small, rp⟩))
    apply 𝓆.mpr               
    right
    by_cases eq : r = q
    · exact 𝓆.mpr                (Or.inr (𝓆.mpr               
        (Or.inr (𝓐.mpr                    eq))))
    have lt := lt_of_le_of_ne rq eq
    by_cases finished : firstOccurrence r+2 ≤ N
    · exact 𝓆.mpr                (Or.inl (𝒞.mpr                
        ⟨hr, 𝓭                small, lt, finished⟩))
    · exact 𝓆.mpr                (Or.inr (𝓆.mpr                (Or.inl
        (𝒞.mpr                 ⟨hr, 𝓭                small, lt, 𝓭                finished⟩))))
  have total := 𝒶                   all
  have c1 := 𝓉                    (𝒦            U) (completed ∪ (unfinished ∪ {q}))
  have c2 := 𝓉                    completed (unfinished ∪ {q})
  have c3 := 𝓉                    unfinished ({q} : Finset ℕ)
  rw [ņ                    ] at c3
  omega

/-- A bound on historical multiples of a fixed prime controls the whole prefix polynomially. -/
theorem prefix_polynomial_in_multiple_bound {p U N : ℕ} (hp : p.Prime) (pLe : p ≤ U)
    (bounded : ∀ j : ℕ, 0 < j → j ≤ N → p ∣ W j → W j ≤ U)
    {j : ℕ} (hj : 0 < j) (hjle : j ≤ N) :
    W j < (16*((p+1)*U+6)^2)^2 := by
  classical
  have unseenExists : ∃ q : ℕ, q.Prime ∧
      ∀ i : ℕ, 0 < i → i ≤ N → ¬ q ∣ W i := by
    obtain ⟨q, qLarge, qPrime⟩ := 𝓥                          ((wtab N).sum+1)
    refine ⟨q, qPrime, ?_⟩
    intro i hi hile hd
    have mem : W i ∈ wtab N := table_mem_iff.mpr ⟨i, hi, hile, rfl⟩
    have low := 𝒯             (W_pos hi) hd
    have up := 𝓏                  mem
    omega
  let q := 𝔟        unseenExists
  have spec : q.Prime ∧ ∀ i : ℕ, 0 < i → i ≤ N → ¬ q ∣ W i := 𝓲             unseenExists
  have seenBelow (r : ℕ) (rp : r.Prime) (rlt : r < q) :
      ∃ i : ℕ, 0 < i ∧ i ≤ N ∧ r ∣ W i := by
    by_contra missed
    push Not at missed
    exact 𝔂            unseenExists rlt ⟨rp, missed⟩
  have count := prime_frontier_count hp pLe bounded seenBelow
  have smallCount : (𝒦            U).card ≤ U+1 := by
    have subset : 𝒦            U ⊆ 𝒥            (U+1) := by
      intro r hr
      exact 𝓂.mpr                (𝕐                 (𝕳                      hr))
    simpa using 𝒶                   subset
  have simpleCount : (𝒦            q).card+2 ≤ (p+1)*U+6 := by
    rw [Nat.add_mul, one_mul]
    omega
  have qBound : q ≤ 16*((p+1)*U+6)^2 :=
    (EnotsWolleyExchange.prime_count_polynomial_bound q).trans
      (𝒴                   16 (𝓬                   simpleCount 2))
  exact (prefix_below_unseen_prime_square spec.1 spec.2 hj hjle).trans_le
    (𝓬                   qBound 2)

/-- At a proper record the full historical prefix is polynomially bounded by its height. -/
theorem prefix_polynomial_at_proper_record {support : Finset ℕ}
    {p q cutoff anchor N : ℕ}
    (primes : ∀ r ∈ support, r.Prime)
    (pMem : p ∈ support) (qMem : q ∈ support) (hne : q ≠ p)
    (blocked : ∀ n, cutoff < n → ¬ SupportAllowed support n)
    (anchorLate : cutoff+1 < anchor) (free : ¬ CoversAt support anchor)
    (recordHigh : (wtab anchor).sum ≤ W N)
    (record : ∀ i : ℕ, 0 < i → i < N → ProperAt support i → W i < W N)
    {j : ℕ} (hj : 0 < j) (hjle : j ≤ N) :
    W j < (16*((p+1)*(p*W N)+6)^2)^2 := by
  have hp := primes p pMem
  have Hpos := W_pos (i := N) (by omega)
  have pLe : p ≤ p*W N := by simpa using 𝒴                   p Hpos
  have Hle : W N ≤ p*W N := by simpa using 𝓁                    (W N) hp.pos
  have historical (i : ℕ) (hi : 0 < i) (hile : i ≤ N) (pd : p ∣ W i) :
      W i ≤ p*W N := by
    by_cases early : i ≤ anchor
    · have hm : W i ∈ wtab anchor := table_mem_iff.mpr ⟨i, hi, early, rfl⟩
      exact (𝓏                  hm).trans (recordHigh.trans Hle)
    · by_cases full : support ⊆ (W i).primeFactors
      · let k := i-3
        have ek : i = k+3 := by dsimp [k]; omega
        obtain ⟨w, wp, wle, wproper, wheight⟩ :=
          full_value_bound_after_free (i := k) primes pMem qMem hne blocked anchorLate free
            (by omega) (by rwa [← ek])
        have wsmall := record w wp (by omega) wproper
        rw [← ek] at wheight
        exact wheight.le.trans (𝒴                   p wsmall.le)
      · by_cases eq : i = N
        · simpa [eq] using Hle
        · exact (record i hi (by omega) ⟨⟨p, pMem, pd⟩, full⟩).le.trans Hle
  exact prefix_polynomial_in_multiple_bound hp pLe historical hj hjle


open Classical in
theorem proper_count_le_full_plus_anchor {support : Finset ℕ} {cutoff anchor : ℕ}
    (primes : ∀ r ∈ support, r.Prime)
    (blocked : ∀ i, cutoff < i → ¬ SupportAllowed support i)
    (anchorLate : cutoff+1 < anchor) (free : ¬ CoversAt support anchor) (N : ℕ) :
    ((𝒹          1 N).filter (ProperAt support)).card ≤
      ((𝒹          1 N).filter fun j => support ⊆ (W j).primeFactors).card + anchor := by
  let properTail := (𝒵          anchor N).filter fun j =>
    CoversAt support j ∧ ¬ support ⊆ (W j).primeFactors
  let fullTail := (𝒹          anchor N).filter fun j => support ⊆ (W j).primeFactors
  let full := (𝒹          1 N).filter fun j => support ⊆ (W j).primeFactors
  have all : (𝒹          1 N).filter (ProperAt support) ⊆ 𝒹          1 anchor ∪ properTail := by
    intro j hj
    obtain ⟨h, proper⟩ := 𝒞.mp                 hj
    obtain ⟨pos, upper⟩ := 𝒾.mp              h
    by_cases early : j ≤ anchor
    · exact 𝓆.mpr                (Or.inl (𝒾.mpr              ⟨pos, early⟩))
    · exact 𝓆.mpr                (Or.inr (𝒞.mpr                
        ⟨𝒻.mpr              ⟨𝓭                early, upper⟩, proper⟩))
  have subset : fullTail ⊆ full := by
    intro j hj
    obtain ⟨h, hf⟩ := 𝒞.mp                 hj
    obtain ⟨lo, hi⟩ := 𝒾.mp              h
    exact 𝒞.mpr                 ⟨𝒾.mpr              ⟨by omega, hi⟩, hf⟩
  have tailCount : properTail.card ≤ fullTail.card :=
    count_proper_le_full_after_free primes blocked anchorLate free N
  have fullCount := 𝒶                   subset
  have a := 𝒶                   all
  have b := 𝓉                    (𝒹          1 anchor) properTail
  rw [Nat.card_Icc, 𝕂                 ] at b
  change _ ≤ full.card + anchor
  omega

open Classical in
/-- Distinct admissible cofactors give distinct earlier proper indices. -/
theorem count_coprime_cofactors_le_proper {support : Finset ℕ} {p q i : ℕ}
    (primes : ∀ r ∈ support, r.Prime)
    (pMem : p ∈ support) (qMem : q ∈ support) (hqp : q ≠ p)
    (free : ¬ CoversAt support (i+1)) (full : support ⊆ (W (i+2)).primeFactors) :
    ((𝒥            (W (i+3))).filter fun u =>
      1 < u ∧ p*u < W (i+3) ∧
        u.Coprime (support.prod id * W (i+1) * W (i+2))).card ≤
      ((𝒹          1 (i+2)).filter (ProperAt support)).card := by
  let D := support.prod id * W (i+1) * W (i+2)
  let cofactors := (𝒥            (W (i+3))).filter fun u =>
    1 < u ∧ p*u < W (i+3) ∧ u.Coprime D
  let earlier := (𝒹          1 (i+2)).filter (ProperAt support)
  change cofactors.card ≤ earlier.card
  have occurs (u : ℕ) (hu : u ∈ cofactors) : ∃ j ∈ earlier, W j = p*u := by
    obtain ⟨_, uLarge, less, cop⟩ := 𝒞.mp                 hu
    have da : W (i+1) ∣ D :=
      dvd_trans (dvd_mul_left _ _) (dvd_mul_right _ _)
    have db : W (i+2) ∣ D := dvd_mul_left _ _
    have avoids (r : ℕ) (hr : r ∈ support) : ¬ r ∣ u := by
      intro du
      have rad : r ∣ support.prod id := 𝕥                      id hr
      have dd : r ∣ D := dvd_trans rad (dvd_trans (dvd_mul_right _ _) (dvd_mul_right _ _))
      exact (primes r hr).not_dvd_one (cop.gcd_eq_one ▸ 𝓑           du dd)
    obtain ⟨j, hj, jle, proper, eq⟩ :=
      smaller_proper_products_occur (primes p pMem) (primes q qMem) pMem qMem hqp
        free full uLarge (𝔱                             da cop)
        (𝔱                             db cop) avoids less
    exact ⟨j, 𝒞.mpr                 ⟨𝒾.mpr              ⟨hj, jle⟩, proper⟩, eq⟩
  let f (u : ℕ) := if hu : u ∈ cofactors then Classical.choose (occurs u hu) else 0
  have fGood (u : ℕ) (hu : u ∈ cofactors) : f u ∈ earlier ∧ W (f u) = p*u := by
    simpa only [f, dif_pos hu] using Classical.choose_spec (occurs u hu)
  apply 𝓌                            f
  · exact fun u hu => (fGood u hu).1
  · intro u hu v hv eq
    have equal : p*u = p*v := by
      rw [← (fGood u hu).2, ← (fGood v hv).2, eq]
    exact 𝕢                         (primes p pMem).pos equal

open Classical in
/-- The admissible-cofactor count at a proper term is a lower bound for the full population up to an offset. -/
theorem cofactor_count_le_full_plus_anchor_at_proper {support : Finset ℕ}
    {p q cutoff anchor i : ℕ}
    (primes : ∀ r ∈ support, r.Prime)
    (pMem : p ∈ support) (qMem : q ∈ support) (hqp : q ≠ p)
    (blocked : ∀ j, cutoff < j → ¬ SupportAllowed support j)
    (anchorLate : cutoff+1 < anchor) (free : ¬ CoversAt support anchor)
    (late : anchor < i+3) (proper : ProperAt support (i+3)) :
    ((𝒥            (W (i+3))).filter fun u =>
      1 < u ∧ p*u < W (i+3) ∧
        u.Coprime (support.prod id * W (i+1) * W (i+2))).card ≤
      ((𝒹          1 (i+2)).filter fun j => support ⊆ (W j).primeFactors).card + anchor := by
  obtain ⟨olderFree, previousFull⟩ :=
    proper_neighborhood primes pMem blocked anchorLate free late proper
  exact (count_coprime_cofactors_le_proper primes pMem qMem hqp olderFree previousFull).trans
    (proper_count_le_full_plus_anchor primes blocked anchorLate free (i+2))

open scoped BigOperators

open Classical in
/-- The Euler-product estimate gives a finite lower bound on the full population. -/
theorem density_lower_bound_for_full_count {support : Finset ℕ}
    {p q cutoff anchor i : ℕ}
    (primes : ∀ r ∈ support, r.Prime)
    (pMem : p ∈ support) (qMem : q ∈ support) (hqp : q ≠ p)
    (blocked : ∀ j, cutoff < j → ¬ SupportAllowed support j)
    (anchorLate : cutoff+1 < anchor) (free : ¬ CoversAt support anchor)
    (late : anchor < i+3) (proper : ProperAt support (i+3)) :
    let D := support.prod id * W (i+1) * W (i+2)
    let L := (W (i+3)-1)/p
    (L:ℝ)*(∏ r ∈ D.primeFactors, ((1:ℝ)-1/(r:ℝ))) ≤
      (((𝒹          1 (i+2)).filter fun j => support ⊆ (W j).primeFactors).card : ℝ)
        + (anchor:ℝ) + 1 + (2:ℝ)^D.primeFactors.card := by
  intro D L
  have pPos := (primes p pMem).pos
  have dPos : 0 < D := 𝓃          
    (𝓃           (𝓅               (fun r hr => (primes r hr).pos)) (W_pos (i := i+1) (by omega)))
    (W_pos (i := i+2) (by omega))
  let choices := (𝒥            (W (i+3))).filter fun u =>
    1 < u ∧ p*u < W (i+3) ∧ u.Coprime D
  let full := (𝒹          1 (i+2)).filter fun j => support ⊆ (W j).primeFactors
  let coprime := EnotsWolleyCofactors.avoids L D.primeFactors
  have inject : coprime.card ≤ (insert 1 choices).card := by
    apply 𝓌                            (fun a : Fin L => (a:ℕ)+1)
    · intro a ha
      change (a:ℕ)+1 ∈ insert 1 choices
      by_cases zero : (a:ℕ) = 0
      · simp [zero]
      have cop := (EnotsWolleyCofactors.mem_avoids_primeFactors_iff dPos).mp ha
      have prodLe : ((a:ℕ)+1)*p ≤ W (i+3)-1 :=
        (Nat.le_div_iff_mul_le pPos).mp (𝔘                 a.isLt)
      rw [𝓰           ] at prodLe
      have window : p*((a:ℕ)+1) < W (i+3) := by
        have := W_pos (i := i+3) (by omega)
        omega
      have uLe : (a:ℕ)+1 ≤ p*((a:ℕ)+1) := by
        simpa using 𝓁                    ((a:ℕ)+1) pPos
      exact 𝒽                        (𝒞.mpr                
        ⟨𝓂.mpr                (uLe.trans_lt window), by omega, window, cop⟩)
    · intro a _ b _ eq
      apply Fin.ext
      change (a:ℕ)+1 = (b:ℕ)+1 at eq
      omega
  have choicesBound : choices.card ≤ full.card + anchor :=
    cofactor_count_le_full_plus_anchor_at_proper primes pMem qMem hqp blocked
      anchorLate free late proper
  have population : coprime.card ≤ full.card + anchor + 1 :=
    inject.trans ((ŉ                     1 choices).trans (𝕿                    choicesBound 1))
  have populationReal : (coprime.card : ℝ) ≤ (full.card:ℝ)+(anchor:ℝ)+1 := by
    exact_mod_cast population
  have approximation := EnotsWolleyCofactors.card_avoids_error_bound L
    (support := D.primeFactors) (fun _ => 𝒩                            )
  have lower := (abs_le.mp approximation).1
  change -(2:ℝ)^D.primeFactors.card ≤
    (coprime.card:ℝ) - (L:ℝ)*(∏ r ∈ D.primeFactors, ((1:ℝ)-1/(r:ℝ))) at lower
  change _ ≤ (full.card:ℝ) + (anchor:ℝ) + 1 + (2:ℝ)^D.primeFactors.card
  linarith


/-- A valid exchange gives a smaller proper value that already appeared before the source. -/
theorem prime_exchange_is_historical {support : Finset ℕ} {i Y c d t s r ell h : ℕ}
    (cPos : 0 < c) (dPos : 0 < d) (cSupport : c.primeFactors = support)
    (source : W (i+3) = c*d*r)
    (small : ∀ p ∈ support, p ≤ Y) (freePart : Disjoint support d.primeFactors)
    (rPrime : r.Prime) (tPrime : t.Prime) (sPrime : s.Prime) (ellPrime : ell.Prime)
    (ht : t ∈ support) (hs : s ∈ support) (hne : t ≠ s)
    (rLarge : Y < r) (rAbsent : ¬ r ∣ d)
    (keep : ProtectedAt support i h) (hDiv : h ∣ d)
    (exclude : ¬ ell ∣ W (i+1)*d)
    (low : 3*(c*r) < 4*(t*ell)) (high : t*ell < c*r) :
    ∃ j : ℕ, 0 < j ∧ j ≤ i+2 ∧ W j = t*d*ell ∧ ProperAt support j ∧
      3*W (i+3) < 4*W j ∧ W j < W (i+3) ∧ (W j).primeFactors ∩ support = {t} ∧
      (EnotsWolleyExchange.largeFactors Y (W j)).card =
        (EnotsWolleyExchange.largeFactors Y (W (i+3))).card := by
  rcases keep with ⟨hPrime, _, _, choice⟩
  have ellAbsent : ¬ ell ∣ d := fun hd => exclude (dvd_trans hd (dvd_mul_left _ _))
  have ellNoBack : ¬ ell ∣ W (i+1) := fun hd => exclude (dvd_trans hd (dvd_mul_right _ _))
  have result := EnotsWolleyExchange.exchange_preserves_large_count
    cPos dPos cSupport small freePart rPrime tPrime sPrime ellPrime ht hs hne
    rLarge rAbsent ellAbsent low high
  obtain ⟨_, third, below, intersection, largeCount⟩ := result
  have valuePos : 0 < t*d*ell := 𝓃           (𝓃           tPrime.pos dPos) ellPrime.pos
  have tIn : t ∈ (t*d*ell).primeFactors := by
    have inBoth : t ∈ (t*d*ell).primeFactors ∩ support := by rw [intersection]; simp
    exact (𝕌.mp                inBoth).1
  have hDvd : h ∣ t*d*ell :=
    dvd_trans hDiv (dvd_trans (dvd_mul_left _ _) (dvd_mul_right _ _))
  have hIn : h ∈ (t*d*ell).primeFactors :=
    𝒪.mpr                    ⟨hPrime, hDvd, valuePos.ne'⟩
  have tDivC : t ∣ c := 𝒢                           (cSupport ▸ ht)
  have cDivW : c ∣ W (i+3) := ⟨d*r, by rw [source]; ring⟩
  have dDivW : d ∣ W (i+3) := ⟨c*r, by rw [source]; ring⟩
  have old := W_lagTwo i
  have tCop : t.Coprime (W (i+1)) :=
    𝔵                            (dvd_trans tDivC cDivW) old
  have dCop : d.Coprime (W (i+1)) := 𝔵                            dDivW old
  have ellCop : ell.Coprime (W (i+1)) := ellPrime.coprime_iff_not_dvd.mpr ellNoBack
  have safe : Disjoint (t*d*ell).primeFactors (W (i+1)).primeFactors :=
    (𝓨                         valuePos.ne' (W_pos (i := i+1) (by omega)).ne').mpr
      ((tCop.mul_left dCop).mul_left ellCop)
  have prevPos := W_pos (i := i+2) (by omega)
  have allowed : SupportAllowed (t*d*ell).primeFactors i := by
    rcases choice with ⟨free, hPrev⟩ | ⟨fullPrev, hFresh⟩
    · refine ⟨?_, safe, ?_⟩
      · intro disj
        exact 𝒲.mp                    disj hIn
          (𝒪.mpr                    ⟨hPrime, hPrev, prevPos.ne'⟩)
      · intro subFactors
        exact free ⟨t, ht, 𝒢                           (subFactors tIn)⟩
    · refine ⟨fun disj => 𝒲.mp                    disj tIn (fullPrev ht), safe, ?_⟩
      exact fun subFactors => hFresh (𝒢                           (subFactors hIn))
  rw [← source] at below third largeCount
  obtain ⟨j, hj, jle, eq⟩ :=
    table_mem_iff.mp (smaller_admissible_is_historical valuePos below allowed)
  have proper : ProperAt support j := by
    refine ⟨⟨t, ht, eq.symm ▸ 𝒢                           tIn⟩, fun hFull => ?_⟩
    have sHere : s ∈ (t*d*ell).primeFactors ∩ support :=
      𝕌.mpr                ⟨eq ▸ hFull hs, hs⟩
    rw [intersection] at sHere
    exact hne (𝓐.mp                    sHere).symm
  exact ⟨j, hj, jle, eq, proper, by rwa [eq], by rwa [eq], by rwa [eq], by rwa [eq]⟩


open Classical in
/-- At sufficiently high proper records the full population is bounded below by H over log log H. -/
theorem full_population_lower_at_proper_records {support : Finset ℕ}
    {p q cutoff anchor : ℕ}
    (primes : ∀ r ∈ support, r.Prime)
    (pMem : p ∈ support) (qMem : q ∈ support) (hne : q ≠ p)
    (blocked : ∀ j, cutoff < j → ¬ SupportAllowed support j)
    (anchorLate : cutoff+1 < anchor) (free : ¬ CoversAt support anchor) :
    ∃ C : ℝ, 0 < C ∧ ∃ bound : ℕ, ∀ i : ℕ, anchor < i+3 →
      ProperAt support (i+3) → bound ≤ W (i+3) →
      (∀ j : ℕ, 0 < j → j < i+3 → ProperAt support j → W j < W (i+3)) →
      C*(W (i+3):ℝ)/𝒜        (𝒜        (W (i+3):ℝ)) ≤
        (((𝒹          1 (i+2)).filter fun j => support ⊆ (W j).primeFactors).card:ℝ) := by
  let P : ℕ := (16*((p+1)*p+6)^2)^2
  let A : ℝ := ((support.prod id * P^2 : ℕ):ℝ)
  have radPos : 0 < support.prod id := 𝓅               (fun r hr => (primes r hr).pos)
  have aPos : 0 < A := by dsimp [A,P]; positivity
  obtain ⟨C, Cpos, eventually⟩ :=
    EnotsWolleyCofactors.cofactor_estimate_yields_population aPos 8 (primes p pMem).pos anchor
  obtain ⟨bound, eventualBound⟩ := 𝕝.1                       eventually
  refine ⟨C, Cpos, max bound (wtab anchor).sum, ?_⟩
  intro i late proper height record
  let H := W (i+3)
  let D := support.prod id * W (i+1) * W (i+2)
  let F := (𝒹          1 (i+2)).filter fun j => support ⊆ (W j).primeFactors
  have hPos : 0 < H := W_pos (i := i+3) (by omega)
  have hOne : 1 ≤ H := hPos
  have recordHigh : (wtab anchor).sum ≤ W (i+3) := (𝔇                _ _).trans height
  have threshold : bound ≤ H := (𝔊               _ _).trans height
  have inside : (p+1)*(p*H)+6 ≤ ((p+1)*p+6)*H := by
    calc
      _ ≤ (p+1)*(p*H)+6*H :=
        𝖃                   (by simpa only [𝕾          ] using 𝒴                   6 hOne) _
      _ = _ := by ring
  have poly : (16*((p+1)*(p*H)+6)^2)^2 ≤ P*H^4 := by
    calc
      _ ≤ (16*(((p+1)*p+6)*H)^2)^2 :=
        𝓬                   (𝒴                   16 (𝓬                   inside 2)) 2
      _ = _ := by dsimp [P]; ring
  have earlierBound (j : ℕ) (jpos : 0 < j) (jle : j ≤ i+3) : W j ≤ P*H^4 :=
    (prefix_polynomial_at_proper_record primes pMem qMem hne blocked anchorLate free
      recordHigh record jpos jle).le.trans poly
  have dPos : 0 < D := 𝓃           (𝓃           radPos (W_pos (i := i+1) (by omega)))
    (W_pos (i := i+2) (by omega))
  have dLe : D ≤ support.prod id * P^2 * H^8 := by
    calc
      _ ≤ support.prod id * (P*H^4) * (P*H^4) :=
        𝕙              (𝒴                   _ (earlierBound (i+1) (by omega) (by omega)))
          (earlierBound (i+2) (by omega) (by omega))
      _ = _ := by ring
  have dReal : (D:ℝ) ≤ A*(H:ℝ)^8 := by
    dsimp [A]
    exact_mod_cast dLe
  have finite := density_lower_bound_for_full_count primes pMem qMem hne blocked
    anchorLate free late proper
  exact eventualBound H threshold D F.card dPos dReal finite

open Classical in
/-- At a high proper record only a small number of late full terms fail the exchange conditions. -/
theorem exceptional_late_full_count_at_proper_records {support : Finset ℕ}
    {p q cutoff anchor : ℕ}
    (primes : ∀ r ∈ support, r.Prime)
    (pMem : p ∈ support) (qMem : q ∈ support) (hne : q ≠ p)
    (blocked : ∀ j, cutoff < j → ¬ SupportAllowed support j)
    (anchorLate : cutoff+1 < anchor) (free : ¬ CoversAt support anchor) :
    ∃ C : ℝ, 0 < C ∧ ∃ bound : ℕ, ∀ i : ℕ, bound ≤ W (i+3) →
      (∀ j : ℕ, 0 < j → j < i+3 → ProperAt support j → W j < W (i+3)) →
      let X := p*W (i+3)
      (((𝒵          anchor (i+2)).filter fun j => support ⊆ (W j).primeFactors ∧
        ¬ EnotsWolleyExceptions.GoodSource support X (W j)).card:ℝ) ≤
      C*(X:ℝ)/(𝒜        (𝒜        (X:ℝ)))^2 := by
  obtain ⟨C, Cpos, arithmetic⟩ :=
    EnotsWolleyExceptions.exceptional_full_values_eventually_le support primes
  obtain ⟨bound, large⟩ := 𝕝.1                       arithmetic
  refine ⟨C, Cpos, bound, ?_⟩
  intro i height record
  let H := W (i+3)
  let X := p*H
  let bad := (𝒵          anchor (i+2)).filter fun j => support ⊆ (W j).primeFactors ∧
    ¬ EnotsWolleyExceptions.GoodSource support X (W j)
  let integers := (𝒥            X).filter fun k => support ⊆ (k+1).primeFactors ∧
    ¬ EnotsWolleyExceptions.GoodSource support X (k+1)
  have enough : bound ≤ X := by
    apply height.trans
    change H ≤ p*H
    have pOne : 1 ≤ p := (primes p pMem).pos
    simpa only [ĉ          ] using 𝓁                    H pOne
  have positive (j : ℕ) (hj : j ∈ bad) : 0 < j :=
    𝓴                 (𝒻.mp              (𝒞.mp                 hj).1).1
  have count : bad.card ≤ integers.card := by
    apply 𝓌                            (fun j => W j-1)
    · intro j hj
      obtain ⟨jMem, full, notGood⟩ := 𝒞.mp                 hj
      obtain ⟨after, before⟩ := 𝒻.mp              jMem
      have shift : j-3+3 = j := by omega
      obtain ⟨m, mPos, mLe, mProper, valueBound⟩ :=
        full_value_bound_after_free (i := j-3) primes pMem qMem hne blocked anchorLate free
          (by omega) (by rwa [shift])
      rw [shift] at valueBound
      have recordBound := record m mPos (by omega) mProper
      have value : W j < X := valueBound.trans_le
        (𝒴                   p recordBound.le)
      have addBack : W j-1+1 = W j := 𝔑                  (W_pos (positive j hj))
      change W j-1 ∈ integers
      apply 𝒞.mpr                
      exact ⟨𝓂.mpr                (by omega), by rw [addBack]; exact ⟨full, notGood⟩⟩
    · intro j hj k hk eq
      change W j-1 = W k-1 at eq
      have left := W_pos (positive j hj)
      have right := W_pos (positive k hk)
      exact W_injOn (positive j hj) (positive k hk) (by omega)
  change (bad.card:ℝ) ≤ _
  exact (show (bad.card:ℝ) ≤ (integers.card:ℝ) by exact_mod_cast count).trans (large X enough)

open Filter in
open Classical in
/-- At high proper records the proportion of early full terms that are late good sources
can be made at least one minus any positive error. -/
theorem good_source_population_at_proper_records {support : Finset ℕ}
    {p q cutoff anchor : ℕ}
    (primes : ∀ r ∈ support, r.Prime)
    (pMem : p ∈ support) (qMem : q ∈ support) (hne : q ≠ p)
    (blocked : ∀ j, cutoff < j → ¬ SupportAllowed support j)
    (anchorLate : cutoff+1 < anchor) (free : ¬ CoversAt support anchor)
    {η : ℝ} (ηPos : 0 < η) :
    ∃ bound : ℕ, ∀ i : ℕ, anchor < i+3 → ProperAt support (i+3) → bound ≤ W (i+3) →
      (∀ j : ℕ, 0 < j → j < i+3 → ProperAt support j → W j < W (i+3)) →
      let X := p*W (i+3)
      (1-η)*(((𝒹          1 (i+2)).filter fun j => support ⊆ (W j).primeFactors).card:ℝ) ≤
        (((𝒵          anchor (i+2)).filter fun j => support ⊆ (W j).primeFactors ∧
          EnotsWolleyExceptions.GoodSource support X (W j)).card:ℝ) := by
  obtain ⟨c, cPos, lowerHeight, lower⟩ :=
    full_population_lower_at_proper_records primes pMem qMem hne blocked anchorLate free
  obtain ⟨d, dPos, upperHeight, upper⟩ :=
    exceptional_late_full_count_at_proper_records primes pMem qMem hne blocked anchorLate free
  let M := max 1 (max (2*d*(p:ℝ)/(η*c)) (8*(anchor:ℝ)/(η*c)))
  have tNat : Tendsto (fun H : ℕ => (H:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have tLog : Tendsto (fun H : ℕ => 𝒜        (H:ℝ)) atTop atTop :=
    𝒱.comp                      tNat
  have tDouble : Tendsto (fun H : ℕ => 𝒜        (𝒜        (H:ℝ))) atTop atTop :=
    𝒱.comp                      tLog
  have large : ∀ᶠ H : ℕ in atTop, 2 ≤ 𝒜        (H:ℝ) ∧ M ≤ 𝒜        (𝒜        (H:ℝ)) := by
    filter_upwards [tendsto_atTop.1 tLog (2:ℝ), tendsto_atTop.1 tDouble M] with H hg hl
    exact ⟨hg, hl⟩
  obtain ⟨growthHeight, growth⟩ := eventually_atTop.1 large
  refine ⟨max lowerHeight (max upperHeight growthHeight), ?_⟩
  intro i late proper height record
  let H := W (i+3)
  let X := p*H
  let x : ℝ := H
  let L := 𝒜        (𝒜        x)
  let LX := 𝒜        (𝒜        (X:ℝ))
  let F := (𝒹          1 (i+2)).filter fun j => support ⊆ (W j).primeFactors
  let G := (𝒵          anchor (i+2)).filter fun j => support ⊆ (W j).primeFactors ∧
    EnotsWolleyExceptions.GoodSource support X (W j)
  let B := (𝒵          anchor (i+2)).filter fun j => support ⊆ (W j).primeFactors ∧
    ¬ EnotsWolleyExceptions.GoodSource support X (W j)
  let early := 𝒹          1 anchor
  obtain ⟨logBig, doubleBig⟩ := growth H ((le_max_right _ _).trans
    ((le_max_right _ _).trans height))
  have LPos : 0 < L := by
    have h : 1 ≤ L := (le_max_left _ _).trans doubleBig
    linarith
  have logPos : 0 < 𝒜        x := by linarith
  have xPos : 0 < x := by
    change 0 < (H:ℝ)
    exact_mod_cast (show 0 < H from W_pos (by omega))
  have lowerCount : c*x/L ≤ (F.card:ℝ) :=
    lower i late proper ((le_max_left _ _).trans height) record
  have upperCount : (B.card:ℝ) ≤ d*(X:ℝ)/LX^2 :=
    upper i ((le_max_left _ _).trans ((le_max_right _ _).trans height)) record
  have included : F ⊆ (G ∪ B) ∪ early := by
    intro j hj
    obtain ⟨jMem, full⟩ := 𝒞.mp                 hj
    obtain ⟨first, last⟩ := 𝒾.mp              jMem
    by_cases h : j ≤ anchor
    · exact 𝓜                      _ (𝒾.mpr              ⟨first, h⟩)
    · have later := 𝒻.mpr              ⟨lt_of_not_ge h, last⟩
      apply 𝓣                    
      by_cases good : EnotsWolleyExceptions.GoodSource support X (W j)
      · exact 𝓣                     _ (𝒞.mpr                 ⟨later, full, good⟩)
      · exact 𝓜                      _ (𝒞.mpr                 ⟨later, full, good⟩)
  have count : F.card ≤ G.card+B.card+anchor :=
    (𝒶                   included).trans
      ((𝓉                    _ _).trans
        (𝖛              (𝓉                    _ _) (by simp [early])))
  have countReal : (F.card:ℝ) ≤ (G.card:ℝ)+(B.card:ℝ)+(anchor:ℝ) := by exact_mod_cast count
  have DEN : 0 < η*c := mul_pos ηPos cPos
  have thresholdEarly : 8*(anchor:ℝ) ≤ L*(η*c) := (div_le_iff₀ DEN).mp
    ((le_max_right _ _).trans ((le_max_right _ _).trans doubleBig))
  have thresholdLate : 2*d*(p:ℝ) ≤ L*(η*c) := (div_le_iff₀ DEN).mp
    ((le_max_left _ _).trans ((le_max_right _ _).trans doubleBig))
  have lSquare : L^2 ≤ 4*x := by
    have sqrtPos := 𝔫                    xPos
    have e := 𝒰                          sqrtPos
    rw [𝔳             xPos.le] at e
    have hL := 𝒰                          logPos
    change L ≤ 𝒜        x-1 at hL
    have raw : L ≤ 2*𝓇         x := by linarith
    calc
      _ ≤ (2*𝓇         x)^2 := pow_le_pow_left₀ LPos.le raw 2
      _ = _ := by rw [mul_pow, 𝕆            xPos.le]; norm_num
  have earlySmall : (anchor:ℝ) ≤ (η/2)*(c*x/L) := by
    calc
      _ ≤ η*c*L/8 := by linarith only [thresholdEarly]
      _ ≤ η*c*x/(2*L) := by
        apply (le_div_iff₀ (by positivity : 0 < 2*L)).mpr
        have scaled := mul_le_mul_of_nonneg_left lSquare DEN.le
        nlinarith only [scaled]
      _ = _ := by ring
  have Xcast : (X:ℝ) = (p:ℝ)*x := Nat.cast_mul p H
  have Xbig : x ≤ (X:ℝ) := by
    have one : 1 ≤ (p:ℝ) := by exact_mod_cast (primes p pMem).pos
    rw [Xcast]
    simpa only [one_mul] using mul_le_mul_of_nonneg_right one xPos.le
  have logRatio : L ≤ LX :=
    𝒬               logPos (𝒬               xPos Xbig)
  have lateSmall : (B.card:ℝ) ≤ (η/2)*(c*x/L) := by
    have cut : d*(p:ℝ) ≤ η*c*L/2 := by linarith only [thresholdLate]
    calc
      _ ≤ d*(X:ℝ)/LX^2 := upperCount
      _ ≤ d*(X:ℝ)/L^2 := div_le_div_of_nonneg_left
        (by positivity) (by positivity) (pow_le_pow_left₀ LPos.le logRatio 2)
      _ = (d*(p:ℝ))*x/L^2 := by rw [Xcast]; ring
      _ ≤ (η*c*L/2)*x/L^2 := div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_right cut xPos.le) (by positivity)
      _ = _ := by field_simp [LPos.ne']
  have budget : (B.card:ℝ)+(anchor:ℝ) ≤ η*(F.card:ℝ) := by
    calc
      _ ≤ (η/2)*(c*x/L)+(η/2)*(c*x/L) := add_le_add lateSmall earlySmall
      _ = η*(c*x/L) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left lowerCount ηPos.le
  change (1-η)*(F.card:ℝ) ≤ (G.card:ℝ)
  linarith only [countReal, budget]

end EnotsWolleyPrimeRuns

end

-- PrimeWindowEstimates.lean
section

namespace EnotsWolleyExchange

open Filter MeasureTheory
open scoped BigOperators Topology

/-- The primes strictly inside a real interval. -/
noncomputable def primesInOpenInterval (a b : ℝ) : Finset ℕ :=
  (𝒵          ⌊a⌋₊ ⌊b⌋₊).filter fun p => p.Prime ∧ (p:ℝ) < b

theorem mem_primesInOpenInterval {a b : ℝ} (aNonneg : 0 ≤ a) (bNonneg : 0 ≤ b) {p : ℕ} :
    p ∈ primesInOpenInterval a b ↔ p.Prime ∧ a < (p:ℝ) ∧ (p:ℝ) < b := by
  rw [primesInOpenInterval, 𝒞                , 𝒻             , Nat.floor_lt aNonneg,
    𝖓                bNonneg]
  constructor
  · rintro ⟨⟨lo, _⟩, prime, hi⟩
    exact ⟨prime, lo, hi⟩
  · rintro ⟨prime, lo, hi⟩
    exact ⟨⟨lo, hi.le⟩, prime, hi⟩

private theorem theta_sub_eq_sum_primes {a b : ℝ} (ab : a ≤ b) :
    Chebyshev.theta b-Chebyshev.theta a =
      ∑ p ∈ (𝒵          ⌊a⌋₊ ⌊b⌋₊).filter 𝓚        , 𝒜        (p:ℝ) := by
  have subset : 𝒦            ⌊a⌋₊ ⊆ 𝒦            ⌊b⌋₊ := by
    intro p hp
    obtain ⟨bound, prime⟩ := 𝓒.mp                hp
    exact 𝓒.mpr                ⟨bound.trans (𝖊                  ab), prime⟩
  have diff : (𝒵          ⌊a⌋₊ ⌊b⌋₊).filter 𝓚         =
      𝒦            ⌊b⌋₊ \ 𝒦            ⌊a⌋₊ := by
    ext p
    simp only [𝒞                , 𝒻             , 𝓠               , 𝓒               ]
    constructor
    · rintro ⟨⟨lo, hi⟩, prime⟩
      exact ⟨⟨hi, prime⟩, fun h => (not_le_of_gt lo) h.1⟩
    · rintro ⟨⟨hi, prime⟩, h⟩
      exact ⟨⟨lt_of_not_ge (fun lo => h ⟨lo, prime⟩), hi⟩, prime⟩
  rw [Chebyshev.theta_eq_sum_primesLE, Chebyshev.theta_eq_sum_primesLE, diff]
  linarith [𝖆                (f := fun p : ℕ => 𝒜        (p:ℝ)) subset]

private theorem theta_error_above
    (pnt : Tendsto (fun x : ℝ => Chebyshev.theta x/x) atTop (𝓝 1))
    {δ : ℝ} (δPos : 0 < δ) :
    ∃ A : ℝ, 0 < A ∧ ∀ x : ℝ, A ≤ x →
      (1-δ)*x ≤ Chebyshev.theta x ∧ Chebyshev.theta x ≤ (1+δ)*x := by
  obtain ⟨T, eventuallyClose⟩ := eventually_atTop.1 ((Metric.tendsto_nhds.1 pnt) δ δPos)
  refine ⟨max 1 T, lt_of_lt_of_le zero_lt_one (le_max_left _ _), ?_⟩
  intro x hx
  have pos : 0 < x := lt_of_lt_of_le zero_lt_one ((le_max_left _ _).trans hx)
  have error := eventuallyClose x ((le_max_right _ _).trans hx)
  rw [𝕭           ] at error
  obtain ⟨lo, hi⟩ := abs_le.mp error.le
  exact ⟨(le_div_iff₀ pos).mp (by linarith), (div_le_iff₀ pos).mp (by linarith)⟩

/-- At a sufficiently high endpoint, a strict exchange interval has its expected prime supply
up to a uniform arbitrarily small error. -/
theorem outgoing_prime_interval_supply
    (pnt : Tendsto (fun x : ℝ => Chebyshev.theta x/x) atTop (𝓝 1))
    {ε : ℝ} (εPos : 0 < ε) :
    ∃ M : ℝ, 0 < M ∧ ∀ b : ℝ, M ≤ b →
      (1/4-ε)*b ≤ ((primesInOpenInterval (3*b/4) b).card:ℝ)*𝒜        b := by
  let δ := min (1/8:ℝ) (ε/4)
  have δPos : 0 < δ := lt_min (by norm_num) (by positivity)
  have δSmall : δ ≤ 1/8 := min_le_left _ _
  have δErr : δ ≤ ε/4 := min_le_right _ _
  obtain ⟨A, APos, estimate⟩ := theta_error_above pnt δPos
  refine ⟨2*A, by positivity, ?_⟩
  intro b hb
  have bPos : 0 < b := by linarith
  let a := 3*b/4
  let u := (1-δ)*b
  have aLarge : A ≤ a := by dsimp [a]; linarith
  have au : a ≤ u := by
    dsimp [a, u]
    nlinarith [mul_le_mul_of_nonneg_right δSmall bPos.le]
  have ub : u < b := by
    dsimp [u]
    nlinarith [mul_pos δPos bPos]
  have uPos : 0 < u := APos.trans_le (aLarge.trans au)
  have subset : (𝒵          ⌊a⌋₊ ⌊u⌋₊).filter 𝓚         ⊆ primesInOpenInterval a b := by
    intro p hp
    obtain ⟨within, prime⟩ := 𝒞.mp                 hp
    obtain ⟨lo, hi⟩ := 𝒻.mp              within
    refine 𝒞.mpr                 ⟨𝒻.mpr              ⟨lo, hi.trans (𝖊                  ub.le)⟩,
      prime, ?_⟩
    exact ((𝖓                uPos.le).mp hi).trans_lt ub
  have coefficient : 1/4-ε ≤ (1-δ)*(1-δ)-(1+δ)*(3/4) := by nlinarith [sq_nonneg δ]
  have lower : (1/4-ε)*b ≤ Chebyshev.theta u-Chebyshev.theta a := by
    calc
      _ ≤ ((1-δ)*(1-δ)-(1+δ)*(3/4))*b :=
        mul_le_mul_of_nonneg_right coefficient bPos.le
      _ = (1-δ)*u-(1+δ)*a := by dsimp [u,a]; ring
      _ ≤ _ := sub_le_sub (estimate u (aLarge.trans au)).1 (estimate a aLarge).2
  calc
    _ ≤ Chebyshev.theta u-Chebyshev.theta a := lower
    _ = ∑ p ∈ (𝒵          ⌊a⌋₊ ⌊u⌋₊).filter 𝓚        , 𝒜        (p:ℝ) :=
      theta_sub_eq_sum_primes au
    _ ≤ ∑ p ∈ primesInOpenInterval a b, 𝒜        (p:ℝ) := by
      apply 𝓋                                     subset
      intro p hp _
      have prime := (𝒞.mp                 hp).2.1
      exact 𝓗               (by exact_mod_cast prime.one_lt.le)
    _ ≤ ∑ _ ∈ primesInOpenInterval a b, 𝒜        b := by
      apply 𝒳                
      intro p hp
      obtain ⟨_, prime, hi⟩ := 𝒞.mp                 hp
      exact 𝒬               (by exact_mod_cast prime.pos) hi.le
    _ = _ := by rw [𝓀               , nsmul_eq_mul]

private noncomputable def primeLog (p : ℕ) : ℝ :=
  if p.Prime then 𝒜        (p:ℝ) else 0

private theorem theta_as_partial_sum (x : ℝ) :
    Chebyshev.theta x = ∑ j ∈ 𝒹          0 ⌊x⌋₊, primeLog j := by
  rw [Chebyshev.theta_eq_sum_Icc, 𝓦                ]
  rfl

private theorem weighted_prime_interval_formula {a b : ℝ} (aPos : 0 < a) (ab : a ≤ b) :
    (∑ p ∈ (𝒵          ⌊a⌋₊ ⌊b⌋₊).filter 𝓚        , 𝒜        (p:ℝ)/(p:ℝ)) =
      Chebyshev.theta b/b-Chebyshev.theta a/a +
        ∫ t in Set.Ioc a b, (t^2)⁻¹*Chebyshev.theta t := by
  let f (t : ℝ) := t⁻¹
  have d (t : ℝ) (atLeast : a ≤ t) : HasDerivAt f (-(t^2)⁻¹) t :=
    hasDerivAt_inv (aPos.trans_le atLeast).ne'
  have fd (t : ℝ) (ht : t ∈ Set.Icc a b) : DifferentiableAt ℝ f t :=
    (d t ht.1).differentiableAt
  have derivInt : IntegrableOn (deriv f) (Set.Icc a b) := by
    have cont : ContinuousOn (fun t : ℝ => -(t^2)⁻¹) (Set.Icc a b) :=
      ((continuousOn_id.pow 2).inv₀ (fun t ht => (pow_pos (aPos.trans_le ht.1) _).ne')).neg
    exact (cont.congr (fun t ht => (d t ht.1).deriv)).integrableOn_compact isCompact_Icc
  have formula := sum_mul_eq_sub_sub_integral_mul (c := primeLog) (f := f) aPos.le ab fd derivInt
  simp_rw [← theta_as_partial_sum] at formula
  have sign :
      (∫ t in Set.Ioc a b, deriv f t*Chebyshev.theta t) =
        -(∫ t in Set.Ioc a b, (t^2)⁻¹*Chebyshev.theta t) := by
    rw [← integral_neg]
    apply setIntegral_congr_fun measurableSet_Ioc
    intro t ht
    change deriv f t*Chebyshev.theta t = -((t^2)⁻¹*Chebyshev.theta t)
    rw [(d t ht.1.le).deriv, neg_mul]
  calc
    _ = ∑ j ∈ 𝒵          ⌊a⌋₊ ⌊b⌋₊, f j*primeLog j := by
      rw [𝓦                ]
      apply 𝒷                rfl
      intro p _
      by_cases hp : p.Prime
      · simp [primeLog, f, hp, div_eq_mul_inv, mul_comm]
      · simp [primeLog, hp]
    _ = _ := by rw [formula, sign]; unfold f; ring

/-- The incoming weighted sum over the strict interval of ratio four thirds has a uniform
upper bound with arbitrarily small error once its lower endpoint is large. -/
theorem incoming_prime_interval_weight
    (pnt : Tendsto (fun x : ℝ => Chebyshev.theta x/x) atTop (𝓝 1))
    {ε : ℝ} (εPos : 0 < ε) :
    ∃ M : ℝ, 0 < M ∧ ∀ a : ℝ, M ≤ a →
      (∑ r ∈ primesInOpenInterval a (4*a/3), 𝒜        (r:ℝ)/(r:ℝ)) ≤ 𝒜        (4/3)+ε := by
  let L := 𝒜        (4/3)
  have LNonneg : 0 ≤ L := 𝓗               (by norm_num)
  let δ := ε/(2+L)
  have δPos : 0 < δ := div_pos εPos (by linarith)
  obtain ⟨A, APos, estimate⟩ := theta_error_above pnt δPos
  refine ⟨A, APos, ?_⟩
  intro a aa
  have aPos : 0 < a := APos.trans_le aa
  let b := 4*a/3
  have ab : a ≤ b := by dsimp [b]; linarith
  have bPos : 0 < b := aPos.trans_le ab
  have subset : primesInOpenInterval a b ⊆ (𝒵          ⌊a⌋₊ ⌊b⌋₊).filter 𝓚         := by
    intro r hr
    obtain ⟨whereIn, prime, _⟩ := 𝒞.mp                 hr
    exact 𝒞.mpr                 ⟨whereIn, prime⟩
  have endpoint : Chebyshev.theta b/b-Chebyshev.theta a/a ≤ 2*δ := by
    have one := (div_le_iff₀ bPos).mpr (estimate b (aa.trans ab)).2
    have other := (le_div_iff₀ aPos).mpr (estimate a aa).1
    linarith
  have contInv : ContinuousOn (fun t : ℝ => t⁻¹) (Set.Icc a b) :=
    continuousOn_id.inv₀ (fun t ht => (aPos.trans_le ht.1).ne')
  have squareInt : IntegrableOn (fun t : ℝ => (t^2)⁻¹) (Set.Icc a b) := by
    have cont : ContinuousOn (fun t : ℝ => (t^2)⁻¹) (Set.Icc a b) :=
      (continuousOn_id.pow 2).inv₀ (fun t ht => (pow_pos (aPos.trans_le ht.1) _).ne')
    exact cont.integrableOn_compact isCompact_Icc
  have leftCompact : IntegrableOn (fun t : ℝ => (t^2)⁻¹*Chebyshev.theta t) (Set.Icc a b) := by
    simpa only [← theta_as_partial_sum] using integrableOn_mul_sum_Icc (m := 0) primeLog aPos.le squareInt
  have rightCompact : IntegrableOn (fun t : ℝ => (1+δ)*t⁻¹) (Set.Icc a b) :=
    (continuousOn_const.mul contInv).integrableOn_compact isCompact_Icc
  have integralBound : (∫ t in Set.Ioc a b, (t^2)⁻¹*Chebyshev.theta t) ≤ (1+δ)*L := by
    calc
      _ ≤ ∫ t in Set.Ioc a b, (1+δ)*t⁻¹ := by
        apply setIntegral_mono_on (leftCompact.mono_set 𝕮                      )
          (rightCompact.mono_set 𝕮                      ) measurableSet_Ioc
        intro t ht
        have tPos := aPos.trans ht.1
        calc
          _ ≤ (t^2)⁻¹*((1+δ)*t) := mul_le_mul_of_nonneg_left
            (estimate t (aa.trans ht.1.le)).2 (by positivity)
          _ = _ := by field_simp [tPos.ne']
      _ = _ := by
        have ratio : b/a = (4/3:ℝ) := by dsimp [b]; field_simp [aPos.ne']
        rw [integral_const_mul, ← intervalIntegral.integral_of_le ab,
          integral_inv_of_pos aPos bPos, ratio]
  calc
    _ ≤ ∑ r ∈ (𝒵          ⌊a⌋₊ ⌊b⌋₊).filter 𝓚        , 𝒜        (r:ℝ)/(r:ℝ) := by
      apply 𝓋                                     subset
      intro r hr _
      have prime := (𝒞.mp                 hr).2
      exact div_nonneg (𝓗               (by exact_mod_cast prime.one_lt.le)) (by positivity)
    _ = _ := weighted_prime_interval_formula aPos ab
    _ ≤ 2*δ+(1+δ)*L := add_le_add endpoint integralBound
    _ = _ := by
      have h : δ*(2+L) = ε := (div_mul_cancel₀ ε (by linarith : 2+L ≠ 0))
      linarith only [h]

end EnotsWolleyExchange

end

-- ExchangeWeightArithmetic.lean
section

namespace EnotsWolleyExchange

open Filter Asymptotics
open scoped BigOperators Topology

/-- Reciprocal sum of values with exact target support. -/
theorem target_parts_reciprocal_sum_le (X : ℕ) {support values : Finset ℕ}
    (primes : ∀ t ∈ support, t.Prime)
    (valid : ∀ c ∈ values, 0 < c ∧ c ≤ X ∧ c.primeFactors = support) :
    (∑ c ∈ values, (1:ℝ)/(c:ℝ)) ≤ ∏ t ∈ support, (1:ℝ)/((t:ℝ)-1) := by
  classical
  let d := support.prod id
  let reduced := values.image (fun c => c/d)
  have dPos : 0 < d := 𝓅               fun t ht => (primes t ht).pos
  have dPosReal : 0 < (d:ℝ) := by exact_mod_cast dPos
  have factor (c : ℕ) (hc : c ∈ values) : d*(c/d) = c := by
    have dvd : d ∣ c := by
      unfold d
      rw [← (valid c hc).2.2]
      exact 𝓧                         c
    simpa only [𝓰           ] using 𝖋                  dvd
  have positive (c : ℕ) (hc : c ∈ values) : 0 < c/d :=
    𝕀                  (fun eq => (valid c hc).1.ne' (by simpa [eq] using (factor c hc).symm))
  have injective : 𝕔         (fun c : ℕ => c/d) (↑values : Set ℕ) := by
    intro c hc e he eq
    exact (factor c hc).symm.trans ((congrArg (d*·) eq).trans (factor e he))
  have inside (v : ℕ) (hv : v ∈ reduced) : 0 < v ∧ v ≤ X ∧ v.primeFactors ⊆ support := by
    obtain ⟨c, hc, rfl⟩ := 𝓘.mp                hv
    have eq := 𝓊                    dPos.ne' (positive c hc).ne'
    rw [factor c hc, (valid c hc).2.2] at eq
    refine ⟨positive c hc, (𝖗               _ _).trans (valid c hc).2.1, ?_⟩
    intro t ht
    rw [eq]
    exact 𝓜                      _ ht
  have euler : (∑ v ∈ reduced, (1:ℝ)/(v:ℝ)) ≤
      ∏ t : ↥support, (1-1/((t:ℕ):ℝ))⁻¹ := by
    have bound := EnotsWolleyCofactors.sum_supported_reciprocal_powers_le X
      (α := -1) (by norm_num) primes inside
    have expInv (x : ℕ) : (x:ℝ)^(-1:ℝ) = 1/(x:ℝ) := by
      rw [𝔲             (by positivity), 𝔅            , one_div]
    simpa only [expInv] using bound
  have scaled :
      (1/(d:ℝ))*(∏ t : ↥support, (1-1/((t:ℕ):ℝ))⁻¹) =
        ∏ t ∈ support, (1:ℝ)/((t:ℝ)-1) := by
    have rewrite :
        (∏ t : ↥support, (1-1/((t:ℕ):ℝ))⁻¹) =
          ∏ t ∈ support, (1-1/(t:ℝ))⁻¹ :=
      (𝔬                   support (fun _ => Iff.rfl) (fun t => (1-1/(t:ℝ))⁻¹)).symm
    rw [rewrite, show (d:ℝ) = ∏ t ∈ support, (t:ℝ) by simp [d, 𝓼            ]]
    simp only [one_div]
    rw [← 𝓽                      , ← 𝕚                      ]
    apply 𝔹                 rfl
    intro t ht
    have tOne : 1 < (t:ℝ) := by exact_mod_cast (primes t ht).one_lt
    have tPos : 0 < (t:ℝ) := by linarith
    have other : 0 < (t:ℝ)-1 := by linarith
    field_simp [tPos.ne', other.ne']
  calc
    _ = (1/(d:ℝ))*(∑ v ∈ reduced, (1:ℝ)/(v:ℝ)) := by
      dsimp only [reduced]
      rw [𝓈             , 𝔚                injective]
      apply 𝒷                rfl
      intro c hc
      have eq : (c:ℝ) = (d:ℝ)*((c/d:ℕ):ℝ) := by exact_mod_cast (factor c hc).symm
      rw [eq]
      ring
    _ ≤ (1/(d:ℝ))*(∏ t : ↥support, (1-1/((t:ℕ):ℝ))⁻¹) :=
      mul_le_mul_of_nonneg_left euler (by positivity)
    _ = _ := scaled

/-- The upper endpoint of an exchange interval before excluding the mask. -/
noncomputable def exchangeCeiling (c r t : ℕ) : ℝ := (c:ℝ)*(r:ℝ)/(t:ℝ)

/-- The prime choices for one removed prime and one target. -/
noncomputable def admissibleInserted (E c r t : ℕ) : Finset ℕ :=
  (primesInOpenInterval (3*exchangeCeiling c r t/4) (exchangeCeiling c r t)).filter
    (fun ell => ¬ ell ∣ E)

/-- The window for the removed prime reconstructed from an incoming exchange. -/
noncomputable def incomingPrimes (c t ell : ℕ) : Finset ℕ :=
  let a := (t:ℝ)*(ell:ℝ)/(c:ℝ)
  primesInOpenInterval a (4*a/3)

/-- The weighted reverse interval is uniformly bounded at large record scales. -/
theorem reverse_window_weight_eventually_le
    (pnt : Tendsto (fun x : ℝ => Chebyshev.theta x/x) atTop (𝓝 1))
    {ε : ℝ} (εPos : 0 < ε) :
    ∀ᶠ X : ℕ in atTop, ∀ c t ell : ℕ, 0 < c → 0 < t →
      (c:ℝ) ≤ (𝒜        (𝒜        (X:ℝ)))^4 →
      EnotsWolleyExceptions.largePrimeThreshold X < ell →
      (∑ r ∈ incomingPrimes c t ell, 𝒜        (r:ℝ)/(r:ℝ)) ≤ 𝒜        (4/3)+ε := by
  obtain ⟨M, MPos, bound⟩ := incoming_prime_interval_weight pnt εPos
  have tNat : Tendsto (fun X : ℕ => (X:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have tLog := 𝒱.comp                      tNat
  have tDouble := 𝒱.comp                      tLog
  filter_upwards [tendsto_atTop.1 tLog (max 2 (16*M)), tendsto_atTop.1 tDouble (1:ℝ)]
    with X big loglogBig
  intro c t ell cPos tPos cLe ellBig
  let u := 𝒜        (X:ℝ)
  let L := 𝒜        u
  have uPos : 0 < u := by have h : 2 ≤ u := (le_max_left _ _).trans big; linarith
  have lPos : 0 < L := by change 1 ≤ L at loglogBig; linarith
  have upper : L ≤ 2*𝓇         u := by
    have h := 𝒰                          (𝔫                    uPos)
    rw [𝔳             uPos.le] at h
    change L/2 ≤ 𝓇         u - 1 at h
    linarith
  have cBound : (c:ℝ) ≤ 16*u^2 := by
    calc
      _ ≤ L^4 := cLe
      _ ≤ (2*𝓇         u)^4 := pow_le_pow_left₀ lPos.le upper 4
      _ = _ := by rw [mul_pow, show (𝓇         u)^4 = ((𝓇         u)^2)^2 by ring,
        𝕆            uPos.le]
                  norm_num
  have ellBound : u^3 < (ell:ℝ) := by
    have h := 𝓷                    (u^3)
    exact h.trans_le (by exact_mod_cast ellBig)
  have scale : 16*M ≤ u := (le_max_right _ _).trans big
  have base : M ≤ (t:ℝ)*(ell:ℝ)/(c:ℝ) := by
    apply (le_div_iff₀ (by exact_mod_cast cPos)).mpr
    calc
      _ ≤ M*(16*u^2) := mul_le_mul_of_nonneg_left cBound MPos.le
      _ ≤ u^3 := by
        have h := mul_le_mul_of_nonneg_right scale (sq_nonneg u)
        nlinarith only [h]
      _ ≤ (ell:ℝ) := ellBound.le
      _ ≤ _ := by
        have tOne : 1 ≤ (t:ℝ) := by exact_mod_cast tPos
        simpa only [one_mul] using mul_le_mul_of_nonneg_right tOne (𝔍               ell)
  exact bound _ base

/-- After removing the mask primes, each choice of target and removed prime still supplies
its required share of outgoing weight. -/
theorem outgoing_window_weight_eventually_ge
    (pnt : Tendsto (fun x : ℝ => Chebyshev.theta x/x) atTop (𝓝 1))
    {D ε : ℝ} (DNonneg : 0 ≤ D) (εPos : 0 < ε) :
    ∀ᶠ X : ℕ in atTop, ∀ c r t E : ℕ, 0 < t → 2*t ≤ c → 0 < E →
      EnotsWolleyExceptions.largePrimeThreshold X < r → r ≤ X →
      (c:ℝ) ≤ (𝒜        (𝒜        (X:ℝ)))^4 →
      (E.primeFactors.card:ℝ) ≤ D*𝒜        (X:ℝ) →
      1/(4*(t:ℝ))-ε ≤
        ((admissibleInserted E c r t).card:ℝ)*(𝒜        (r:ℝ)/((c:ℝ)*(r:ℝ))) := by
  classical
  let δ := min (1/8:ℝ) (ε/8)
  have δPos : 0 < δ := lt_min (by norm_num) (by positivity)
  have δSmall : δ ≤ 1/8 := min_le_left _ _
  have δErr : δ ≤ ε/8 := min_le_right _ _
  obtain ⟨M, _, supply⟩ := outgoing_prime_interval_supply pnt δPos
  have little : ∀ᶠ L : ℝ in atTop, |𝒜        L| ≤ (3*δ/4)*|L| :=
    ((isLittleO_iff.mp ŝ                          ) (show 0 < 3*δ/4 by positivity)).mono (fun L h =>
      by simpa only [𝓸               , id_eq] using h)
  have tNat : Tendsto (fun X : ℕ => (X:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have tLog := 𝒱.comp                      tNat
  have tDouble := 𝒱.comp                      tLog
  filter_upwards [tendsto_atTop.1 tLog (max 2 (max M (2*D/ε))),
    tendsto_atTop.1 tDouble (1:ℝ), tDouble.eventually little] with X logBig doubleBig logGrowth
  intro c r t E tPos doubleTarget ePos rLarge rLe cLe mask
  let u := 𝒜        (X:ℝ)
  let L := 𝒜        u
  let b := exchangeCeiling c r t
  let w := 𝒜        (r:ℝ)/((c:ℝ)*(r:ℝ))
  let candidates := primesInOpenInterval (3*b/4) b
  let allowed := admissibleInserted E c r t
  let forbidden := candidates.filter (fun ell => ell ∣ E)
  have uTwo : 2 ≤ u := (le_max_left _ _).trans logBig
  have uPos : 0 < u := by linarith
  have LPos : 0 < L := by change 1 ≤ L at doubleBig; linarith
  have tReal : 0 < (t:ℝ) := by exact_mod_cast tPos
  have tOne : 1 ≤ (t:ℝ) := by exact_mod_cast tPos
  have cTwo : 2*(t:ℝ) ≤ (c:ℝ) := by exact_mod_cast doubleTarget
  have cOne : 1 ≤ (c:ℝ) := by linarith
  have cPos : 0 < (c:ℝ) := by linarith
  have rCube : u^3 < (r:ℝ) := (𝓷                    (u^3)).trans_le (by exact_mod_cast rLarge)
  have rPos : 0 < (r:ℝ) := (by positivity : 0 < u^3).trans rCube
  have crPos : 0 < (c:ℝ)*(r:ℝ) := mul_pos cPos rPos
  have rLog : 3*L ≤ 𝒜        (r:ℝ) := by
    have h := 𝒬               (pow_pos uPos 3) rCube.le
    rw [𝔀           ] at h
    norm_num at h
    exact h
  have rLogPos : 0 < 𝒜        (r:ℝ) := by linarith
  have bLarge : M ≤ b := by
    have umax : M ≤ u := (le_max_left _ _).trans ((le_max_right _ _).trans logBig)
    have uCubed : u ≤ u^3 := by
      have square : 1 ≤ u^2 := by nlinarith [sq_nonneg (u-2)]
      nlinarith only [mul_le_mul_of_nonneg_right square uPos.le]
    have twoR : 2*(r:ℝ) ≤ b := by
      apply (le_div_iff₀ tReal).mpr
      nlinarith only [mul_le_mul_of_nonneg_right cTwo rPos.le]
    exact umax.trans (uCubed.trans (rCube.le.trans (by linarith)))
  have logB : 𝒜        b ≤ (1+δ)*𝒜        (r:ℝ) := by
    have cShare : (c:ℝ)/(t:ℝ) ≤ (c:ℝ) := by
      apply (div_le_iff₀ tReal).mpr
      simpa only [mul_one] using mul_le_mul_of_nonneg_left tOne cPos.le
    have sharePos : 0 < (c:ℝ)/(t:ℝ) := div_pos cPos tReal
    have logShare : 𝒜        ((c:ℝ)/(t:ℝ)) ≤ 4*𝒜        L := by
      calc
        _ ≤ 𝒜        (c:ℝ) := 𝒬               sharePos cShare
        _ ≤ 𝒜        (L^4) := 𝒬               cPos cLe
        _ = _ := by rw [𝔀           ]; norm_num
    change |𝒜        L| ≤ (3*δ/4)*|L| at logGrowth
    rw [abs_of_pos LPos] at logGrowth
    have small : 4*𝒜        L ≤ 3*δ*L := by linarith [le_abs_self (𝒜        L)]
    have eq : b = ((c:ℝ)/(t:ℝ))*(r:ℝ) := by dsimp [b, exchangeCeiling]; ring
    rw [eq, 𝔎            sharePos.ne' rPos.ne']
    nlinarith only [logShare, small, mul_le_mul_of_nonneg_left rLog δPos.le]
  have raw : (1/4-δ)*b ≤ (candidates.card:ℝ)*((1+δ)*𝒜        (r:ℝ)) :=
    (supply b bLarge).trans (mul_le_mul_of_nonneg_left logB (by positivity))
  have scaled : (1/4-δ)/((t:ℝ)*(1+δ)) ≤ (candidates.card:ℝ)*w := by
    apply (div_le_iff₀ (by positivity : 0 < (t:ℝ)*(1+δ))).mpr
    apply (mul_le_mul_iff_left₀ crPos).mp
    have bEq : b*(t:ℝ) = (c:ℝ)*(r:ℝ) := div_mul_cancel₀ _ tReal.ne'
    have step := mul_le_mul_of_nonneg_right raw tReal.le
    rw [mul_assoc (1/4-δ) b (t:ℝ), bEq] at step
    have eq : (candidates.card:ℝ)*w*((t:ℝ)*(1+δ))*((c:ℝ)*(r:ℝ)) =
        (candidates.card:ℝ)*((1+δ)*𝒜        (r:ℝ))*(t:ℝ) := by
      dsimp [w]
      field_simp [cPos.ne', rPos.ne']

    rw [eq]
    exact step
  have supplyWeighted : 1/(4*(t:ℝ))-ε/2 ≤ (candidates.card:ℝ)*w := by
    have first :
        1/(4*(t:ℝ))-ε/2 ≤ (1/4-2*δ)/(t:ℝ) := by
      apply (le_div_iff₀ tReal).mpr
      have four : (1/(4*(t:ℝ)))*(t:ℝ) = 1/4 := by field_simp [tReal.ne']
      rw [sub_mul, four]
      have mono := mul_le_mul_of_nonneg_left tOne (show 0 ≤ ε/2 by positivity)
      nlinarith only [δErr, εPos, mono]
    have next : 1/4-2*δ ≤ (1/4-δ)/(1+δ) := by
      apply (le_div_iff₀ (by positivity : 0 < 1+δ)).mpr
      nlinarith only [δPos, sq_nonneg δ]
    calc
      _ ≤ (1/4-2*δ)/(t:ℝ) := first
      _ ≤ ((1/4-δ)/(1+δ))/(t:ℝ) := div_le_div_of_nonneg_right next tReal.le
      _ = (1/4-δ)/((t:ℝ)*(1+δ)) := by
        have pos : 0 < 1+δ := by positivity
        field_simp [tReal.ne', pos.ne']
      _ ≤ _ := scaled
  have maskCount : forbidden.card ≤ E.primeFactors.card := by
    apply 𝒶                  
    intro ell hel
    obtain ⟨h, divides⟩ := 𝒞.mp                 hel
    have prime := (𝒞.mp                 h).2.1
    exact 𝒪.mpr                    ⟨prime, divides, ePos.ne'⟩
  have losses : (forbidden.card:ℝ)*w ≤ ε/2 := by
    have maskReal : (forbidden.card:ℝ) ≤ D*u :=
      (show (forbidden.card:ℝ) ≤ (E.primeFactors.card:ℝ) by exact_mod_cast maskCount).trans mask
    have rLogLe : 𝒜        (r:ℝ) ≤ u := 𝒬               rPos (by exact_mod_cast rLe)
    have den : u^3 ≤ (c:ℝ)*(r:ℝ) := rCube.le.trans (by
      simpa only [one_mul] using mul_le_mul_of_nonneg_right cOne rPos.le)
    have weightLe : w ≤ u/u^3 := by
      exact (div_le_div_of_nonneg_right rLogLe crPos.le).trans
        (div_le_div_of_nonneg_left uPos.le (by positivity) den)
    calc
      _ ≤ (D*u)*(u/u^3) := mul_le_mul maskReal weightLe (by dsimp [w]; positivity) (by positivity)
      _ = D/u := by field_simp [uPos.ne']
      _ ≤ ε/2 := by
        apply (div_le_iff₀ uPos).mpr
        have limit : 2*D/ε ≤ u := (le_max_right _ _).trans ((le_max_right _ _).trans logBig)
        have balanced := (div_le_iff₀ εPos).mp limit
        nlinarith only [balanced]
  have count : (forbidden.card:ℝ)+(allowed.card:ℝ) = (candidates.card:ℝ) := by
    exact_mod_cast (𝔪                                      (s := candidates) (fun ell => ell ∣ E))
  have split := congrArg (fun x : ℝ => x*w) count
  rw [add_mul] at split
  change 1/(4*(t:ℝ))-ε ≤ (allowed.card:ℝ)*w
  linarith only [supplyWeighted, losses, split]

theorem mem_admissibleInserted {E c r t ell : ℕ} (tPos : 0 < t) :
    ell ∈ admissibleInserted E c r t ↔
      ell.Prime ∧ 3*(c*r) < 4*(t*ell) ∧ t*ell < c*r ∧ ¬ ell ∣ E := by
  let b := exchangeCeiling c r t
  have bNonneg : 0 ≤ b := by dsimp [b, exchangeCeiling]; positivity
  have lowNonneg : 0 ≤ 3*b/4 := by positivity
  have tReal : 0 < (t:ℝ) := by exact_mod_cast tPos
  have scale : 0 < 4*(t:ℝ) := by positivity
  have left : (3*b/4)*(4*(t:ℝ)) = 3*((c:ℝ)*(r:ℝ)) := by
    dsimp [b, exchangeCeiling]
    field_simp [tReal.ne']
  have right : (ell:ℝ)*(4*(t:ℝ)) = 4*((t:ℝ)*(ell:ℝ)) := by ring
  have low : 3*b/4 < (ell:ℝ) ↔ 3*(c*r) < 4*(t*ell) := by
    rw [← mul_lt_mul_iff_left₀ scale, left, right]
    norm_cast
  have high : (ell:ℝ) < b ↔ t*ell < c*r := by
    change (ell:ℝ) < (c:ℝ)*(r:ℝ)/(t:ℝ) ↔ _
    rw [lt_div_iff₀ tReal, mul_comm (ell:ℝ) (t:ℝ)]
    norm_cast
  rw [admissibleInserted, 𝒞                , mem_primesInOpenInterval lowNonneg bNonneg, low, high]
  tauto

theorem mem_incomingPrimes_of_exchange {c r t ell : ℕ} (cPos : 0 < c) (rPrime : r.Prime)
    (low : 3*(c*r) < 4*(t*ell)) (high : t*ell < c*r) :
    r ∈ incomingPrimes c t ell := by
  let a := (t:ℝ)*(ell:ℝ)/(c:ℝ)
  have aNonneg : 0 ≤ a := by positivity
  obtain ⟨lo, hi⟩ := incoming_removed_interval cPos low high
  have eq : 4*a/3 = (4*(t:ℝ)*(ell:ℝ))/(3*(c:ℝ)) := by
    have pos : 0 < (c:ℝ) := by exact_mod_cast cPos
    dsimp [a]
    field_simp [pos.ne']
  change r ∈ primesInOpenInterval a (4*a/3)
  exact (mem_primesInOpenInterval aNonneg (by positivity)).mpr ⟨rPrime, lo, by rwa [eq]⟩

end EnotsWolleyExchange

end

-- WeightedExchangeGraph.lean
section

namespace EnotsWolleyPrimeRuns

open EnotsWolleyExchange EnotsWolleyExceptions
open scoped BigOperators

/-- Record parameters determining a finite exchange graph. -/
structure ExchangeGraph where
  support : Finset ℕ
  firstTarget : ℕ
  secondTarget : ℕ
  anchor : ℕ
  last : ℕ
  scale : ℕ

namespace ExchangeGraph

abbrev Choice := Σ _ : ℕ, Σ _ : ℕ, ℕ
abbrev Edge := Σ _ : ℕ, Choice

noncomputable def threshold (g : ExchangeGraph) : ℕ := largePrimeThreshold g.scale

def targets (g : ExchangeGraph) : Finset ℕ := {g.firstTarget, g.secondTarget}

open Classical in
noncomputable def sources (g : ExchangeGraph) : Finset ℕ :=
  (𝒵          g.anchor g.last).filter fun j =>
    g.support ⊆ (W j).primeFactors ∧ GoodSource g.support g.scale (W j)

open Classical in
noncomputable def properValues (g : ExchangeGraph) : Finset ℕ :=
  ((𝒹          1 g.last).filter (ProperAt g.support)).image W

noncomputable def protectedPrime (g : ExchangeGraph) (j : ℕ) : ℕ :=
  sInf {p : ℕ | ProtectedAt g.support (j-3) p}

noncomputable def part (g : ExchangeGraph) (j : ℕ) : ℕ := targetPart g.support (W j)

noncomputable def residual (g : ExchangeGraph) (j r : ℕ) : ℕ := W j/(g.part j*r)

noncomputable def mask (g : ExchangeGraph) (j r : ℕ) : ℕ := W (j-2)*g.residual j r

noncomputable def removals (g : ExchangeGraph) (j : ℕ) : Finset ℕ :=
  (largeFactors g.threshold (W j)).erase (g.protectedPrime j)

noncomputable def choices (g : ExchangeGraph) (j : ℕ) : Finset Choice :=
  (g.removals j).sigma fun r => g.targets.sigma fun t =>
    admissibleInserted (g.mask j r) (g.part j) r t

noncomputable def edges (g : ExchangeGraph) : Finset Edge := g.sources.sigma g.choices

noncomputable def destination (g : ExchangeGraph) (e : Edge) : ℕ :=
  e.2.2.1 * g.residual e.1 e.2.1 * e.2.2.2

noncomputable def weight (g : ExchangeGraph) (e : Edge) : ℝ :=
  𝒜        (e.2.1:ℝ)/((g.part e.1:ℝ)*(e.2.1:ℝ)*((largeFactors g.threshold (W e.1)).card:ℝ))

open Classical in
noncomputable def parts (g : ExchangeGraph) : Finset ℕ :=
  (𝒹          1 g.scale).filter fun c =>
    c.primeFactors = g.support ∧ (c:ℝ) ≤ (𝒜        (𝒜        (g.scale:ℝ)))^4

theorem mem_sources {g : ExchangeGraph} {j : ℕ} :
    j ∈ g.sources ↔ g.anchor < j ∧ j ≤ g.last ∧
      g.support ⊆ (W j).primeFactors ∧ GoodSource g.support g.scale (W j) := by
  simp only [sources, 𝒞                , 𝒻             , and_assoc]

theorem mem_choices {g : ExchangeGraph} {j : ℕ} {a : Choice} :
    a ∈ g.choices j ↔ a.1 ∈ g.removals j ∧ a.2.1 ∈ g.targets ∧
      a.2.2 ∈ admissibleInserted (g.mask j a.1) (g.part j) a.1 a.2.1 := by
  rw [choices, 𝓵               , 𝓵               ]

theorem target_or_other {g : ExchangeGraph} (prime : ∀ p ∈ g.support, p.Prime)
    (pIn : g.firstTarget ∈ g.support) (qIn : g.secondTarget ∈ g.support)
    (order : g.firstTarget < g.secondTarget) {t : ℕ} (ht : t ∈ g.targets) :
    t ∈ g.support ∧ t.Prime ∧ ∃ s : ℕ, s ∈ g.support ∧ s.Prime ∧ t ≠ s := by
  rcases 𝓙.mp                 ht with eq | h
  · subst t
    exact ⟨pIn, prime _ pIn, g.secondTarget, qIn, prime _ qIn, order.ne⟩
  · have eq := 𝓐.mp                    h
    subst t
    exact ⟨qIn, prime _ qIn, g.firstTarget, pIn, prime _ pIn, order.ne.symm⟩

theorem protected_of_after_anchor {g : ExchangeGraph} (primes : ∀ p ∈ g.support, p.Prime)
    (pIn : g.firstTarget ∈ g.support) {cutoff : ℕ}
    (blocked : ∀ n, cutoff < n → ¬ SupportAllowed g.support n)
    (anchorLate : cutoff+1 < g.anchor) (free : ¬ CoversAt g.support g.anchor)
    {j : ℕ} (hj : j ∈ g.sources) : ProtectedAt g.support (j-3) (g.protectedPrime j) := by
  obtain ⟨after, _, full, _⟩ := mem_sources.mp hj
  have shift : j-3+3 = j := by omega
  have prev := full_predecessor_free_or_full (i := j-3) primes pIn blocked anchorLate free
    (by omega) (by rwa [shift])
  obtain ⟨p, h⟩ := protected_prime_exists prev
  exact 𝕎            (show Set.Nonempty {x : ℕ | ProtectedAt g.support (j-3) x} from ⟨p, h⟩)

/-- The numerical data of an edge and the historical proper value it reaches. -/
structure EdgeFacts (g : ExchangeGraph) (e : Edge) : Prop where
  targetPrime : e.2.2.1.Prime
  sourcePartPositive : 0 < g.part e.1
  sourcePartSupport : (g.part e.1).primeFactors = g.support
  sourceFactorization : W e.1 = g.part e.1 * g.residual e.1 e.2.1 * e.2.1
  destinationProper : g.destination e ∈ g.properValues
  destinationSupport : (g.destination e).primeFactors ∩ g.support = {e.2.2.1}
  sameLargeCount :
    (largeFactors g.threshold (g.destination e)).card = (largeFactors g.threshold (W e.1)).card
  incomingInserted : e.2.2.2 ∈ largeFactors g.threshold (g.destination e)
  incomingRemoved : e.2.1 ∈ incomingPrimes (g.part e.1) e.2.2.1 e.2.2.2

theorem facts_of_edge {g : ExchangeGraph} {cutoff : ℕ} (primes : ∀ p ∈ g.support, p.Prime)
    (pIn : g.firstTarget ∈ g.support) (qIn : g.secondTarget ∈ g.support)
    (order : g.firstTarget < g.secondTarget) (small : ∀ p ∈ g.support, p ≤ g.threshold)
    (blocked : ∀ n, cutoff < n → ¬ SupportAllowed g.support n)
    (anchorLate : cutoff+1 < g.anchor) (free : ¬ CoversAt g.support g.anchor)
    {e : Edge} (he : e ∈ g.edges) : EdgeFacts g e := by
  classical
  rcases e with ⟨j, r, t, ell⟩
  obtain ⟨hj, chosen⟩ := 𝓵.mp                he
  change j ∈ g.sources at hj
  change (⟨r,t,ell⟩ : Choice) ∈ g.choices j at chosen
  obtain ⟨after, before, full, good⟩ := mem_sources.mp hj
  obtain ⟨hr, ht, hell⟩ := mem_choices.mp chosen
  change r ∈ g.removals j at hr
  change t ∈ g.targets at ht
  change ell ∈ admissibleInserted (g.mask j r) (g.part j) r t at hell
  obtain ⟨different, rl⟩ := 𝓫.mp                hr
  obtain ⟨rFactors, rLarge⟩ := 𝒞.mp                 rl
  obtain ⟨tIn, tPrime, s, sIn, sPrime, diffTarget⟩ := target_or_other primes pIn qIn order ht
  obtain ⟨ellPrime, low, high, exclude⟩ := (mem_admissibleInserted tPrime.pos).mp hell
  have backwards : g.protectedPrime j ≠ r := different.symm
  have jp : 0 < j := by omega
  have shift : j-3+3 = j := by omega
  have shiftMask : j-3+1 = j-2 := by omega
  have keep := protected_of_after_anchor primes pIn blocked anchorLate free hj
  have rPrime := 𝒩                             rFactors
  have rOutside : r ∉ g.support := fun h => (not_lt_of_ge (small r h)) rLarge
  have hDiv : g.protectedPrime j ∣ W j := by
    have h := keep.2.2.1
    rwa [shift] at h
  have cData := target_part_factorization (W_pos jp) full
  obtain ⟨d, dPos, dec, freePart, noR, protectedDiv⟩ :=
    remove_outside_prime (W_pos jp) full rPrime keep.1 rOutside keep.2.1 backwards
      (𝒢                           rFactors) hDiv (good.2.1 r rPrime rLarge)
  have cPos : 0 < g.part j := cData.1
  have cSupport : (g.part j).primeFactors = g.support := cData.2.1
  have factor : W j = g.part j*d*r := dec
  have dEq : g.residual j r = d := by
    calc
      _ = (g.part j*d*r)/(g.part j*r) := congrArg (fun n : ℕ => n/(g.part j*r)) factor
      _ = (d*(g.part j*r))/(g.part j*r) := by congr 1; ring
      _ = d := Nat.mul_div_cancel d (𝓃           cPos rPrime.pos)
  have safe : ¬ ell ∣ W (j-3+1)*d := by
    rw [shiftMask, ← dEq]
    exact exclude
  have none : ¬ ell ∣ d := fun hd => safe (dvd_trans hd (dvd_mul_left _ _))
  have factorAt : W (j-3+3) = g.part j*d*r := by rwa [shift]
  obtain ⟨i, ip, iLe, iEq, proper, _, _, intersect, count⟩ :=
    prime_exchange_is_historical cPos dPos cSupport factorAt small freePart
      rPrime tPrime sPrime ellPrime tIn sIn diffTarget rLarge noR keep protectedDiv safe low high
  have dest : g.destination ⟨j,r,t,ell⟩ = t*d*ell := by
    change t*g.residual j r*ell = _
    rw [dEq]
  have destIn : g.destination ⟨j,r,t,ell⟩ ∈ g.properValues := by
    exact 𝓘.mpr                ⟨i, 𝒞.mpr                
      ⟨𝒾.mpr              ⟨ip, by omega⟩, proper⟩, iEq.trans dest.symm⟩
  have increased := (exchange_preserves_large_count cPos dPos cSupport small freePart
      rPrime tPrime sPrime ellPrime tIn sIn diffTarget rLarge noR none low high).1
  have ellIn : ell ∈ largeFactors g.threshold (g.destination ⟨j,r,t,ell⟩) := by
    rw [dest]
    exact 𝒞.mpr                 ⟨𝒪.mpr                   
      ⟨ellPrime, dvd_mul_left _ _, (𝓃           (𝓃           tPrime.pos dPos) ellPrime.pos).ne'⟩,
      rLarge.trans increased⟩
  refine ⟨tPrime, cPos, cSupport, ?_, destIn, ?_, ?_, ellIn,
    mem_incomingPrimes_of_exchange cPos rPrime low high⟩
  · change W j = g.part j*g.residual j r*r
    rwa [dEq]
  · rwa [dest, ← iEq]
  · rw [shift] at count
    rwa [dest, ← iEq]

noncomputable def incomingEdges (g : ExchangeGraph) (w : ℕ) : Finset Edge :=
  g.edges.filter fun e => g.destination e = w

theorem total_weight_by_sources (g : ExchangeGraph) :
    (∑ e ∈ g.edges, g.weight e) =
      ∑ j ∈ g.sources, ∑ a ∈ g.choices j, g.weight ⟨j,a⟩ := by
  rw [edges, 𝔙               ]

theorem total_weight_by_destinations (g : ExchangeGraph)
    (facts : ∀ e ∈ g.edges, EdgeFacts g e) :
    (∑ e ∈ g.edges, g.weight e) =
      ∑ w ∈ g.properValues, ∑ e ∈ g.incomingEdges w, g.weight e :=
  (ħ                               (g := g.destination)
    (fun e he => (facts e he).destinationProper) g.weight).symm

private abbrev ReverseKey := Σ _ : ℕ, Σ _ : ℕ, ℕ

private noncomputable def incomingKey (g : ExchangeGraph) (e : Edge) : ReverseKey :=
  ⟨e.2.2.2, g.part e.1, e.2.1⟩

theorem source_mem_of_edge {g : ExchangeGraph} {e : Edge} (he : e ∈ g.edges) :
    e.1 ∈ g.sources := (𝓵.mp                he).1

private theorem incomingKey_injective {g : ExchangeGraph} {w : ℕ}
    (facts : ∀ e ∈ g.edges, EdgeFacts g e) :
    𝕔         g.incomingKey (↑(g.incomingEdges w) : Set Edge) := by
  rintro ⟨j,r,t,ell⟩ hj ⟨i,r',t',ell'⟩ hi equal
  have ellEq : ell = ell' := congrArg (fun x : ReverseKey => x.1) equal
  have partEq : g.part j = g.part i := congrArg (fun x : ReverseKey => x.2.1) equal
  have rEq : r = r' := congrArg (fun x : ReverseKey => x.2.2) equal
  subst ell'
  subst r'
  have hj' : (⟨j,r,t,ell⟩ : Edge) ∈ g.incomingEdges w := hj
  have hi' : (⟨i,r,t',ell⟩ : Edge) ∈ g.incomingEdges w := hi
  obtain ⟨ej, dj⟩ := 𝒞.mp                 hj'
  obtain ⟨ei, di⟩ := 𝒞.mp                 hi'
  have fj := facts _ ej
  have fi := facts _ ei
  have tj : w.primeFactors ∩ g.support = {t} := by rw [← dj]; exact fj.destinationSupport
  have ti : w.primeFactors ∩ g.support = {t'} := by rw [← di]; exact fi.destinationSupport
  have ellPos : 0 < ell := (𝒩                             (𝒞.mp                
    (show ell ∈ largeFactors g.threshold (g.destination ⟨j,r,t,ell⟩) from fj.incomingInserted)).1).pos
  have fEq : W i = g.part j*g.residual i r*r := by rw [partEq]; exact fi.sourceFactorization
  obtain ⟨targetEq, _, valueEq⟩ := incoming_exchange_unique fj.targetPrime.pos ellPos tj ti
    dj.symm di.symm fj.sourceFactorization fEq
  have jPos : 0 < j := 𝓴                 (mem_sources.mp (source_mem_of_edge ej)).1
  have iPos : 0 < i := 𝓴                 (mem_sources.mp (source_mem_of_edge ei)).1
  have indexEq : j = i := W_injOn jPos iPos valueEq
  subst i
  subst t'
  rfl

/-- An individual proper value receives at most the target reciprocal mass times the
uniform upper bound on its weighted prime intervals. -/
theorem incoming_weight_le (g : ExchangeGraph) (primes : ∀ p ∈ g.support, p.Prime)
    (facts : ∀ e ∈ g.edges, EdgeFacts g e) (sourceBound : ∀ j ∈ g.sources, W j ≤ g.scale)
    {ε : ℝ} (εPos : 0 < ε)
    (reverse : ∀ c t ell : ℕ, 0 < c → 0 < t →
      (c:ℝ) ≤ (𝒜        (𝒜        (g.scale:ℝ)))^4 → g.threshold < ell →
      (∑ r ∈ incomingPrimes c t ell, 𝒜        (r:ℝ)/(r:ℝ)) ≤ 𝒜        (4/3)+ε)
    (w : ℕ) :
    (∑ e ∈ g.incomingEdges w, g.weight e) ≤
      (∏ t ∈ g.support, (1:ℝ)/((t:ℝ)-1))*(𝒜        (4/3)+ε) := by
  classical
  let S := ∏ t ∈ g.support, (1:ℝ)/((t:ℝ)-1)
  let U := 𝒜        (4/3)+ε
  have uNonneg : 0 ≤ U := add_nonneg (𝓗               (by norm_num)) εPos.le
  have sNonneg : 0 ≤ S := 𝕺                  fun p hp => by
    have lt : 1 < (p:ℝ) := by exact_mod_cast (primes p hp).one_lt
    exact div_nonneg (by norm_num) (by linarith)
  change (∑ e ∈ g.incomingEdges w, g.weight e) ≤ S*U
  by_cases h : (g.incomingEdges w).Nonempty
  · obtain ⟨e₀, he₀⟩ := h
    have f₀ := facts e₀ (𝒞.mp                 he₀).1
    let t := e₀.2.2.1
    let large := largeFactors g.threshold w
    let κ := large.card
    have dest₀ := (𝒞.mp                 he₀).2
    have tPos : 0 < t := f₀.targetPrime.pos
    have ell₀ : e₀.2.2.2 ∈ large := by
      change e₀.2.2.2 ∈ largeFactors g.threshold w
      rw [← dest₀]
      exact f₀.incomingInserted
    have κPos : 0 < (κ:ℝ) := by exact_mod_cast 𝔣.mpr               ⟨_, ell₀⟩
    have fixed : w.primeFactors ∩ g.support = {t} := by
      rw [← dest₀]
      exact f₀.destinationSupport
    have atTarget (e : Edge) (he : e ∈ g.incomingEdges w) : e.2.2.1 = t := by
      have same := (facts e (𝒞.mp                 he).1).destinationSupport
      rw [(𝒞.mp                 he).2, fixed] at same
      exact ī                          same.symm
    have allowed (c : ℕ) (hc : c ∈ g.parts) :
        0 < c ∧ c ≤ g.scale ∧ c.primeFactors = g.support := by
      obtain ⟨h, shape, _⟩ := 𝒞.mp                 hc
      exact ⟨(𝒾.mp              h).1, (𝒾.mp              h).2, shape⟩
    have mass : (∑ c ∈ g.parts, (1:ℝ)/(c:ℝ)) ≤ S :=
      target_parts_reciprocal_sum_le g.scale primes allowed
    let possible := large.sigma fun ell => g.parts.sigma fun c => incomingPrimes c t ell
    let score (k : ReverseKey) : ℝ :=
      (1/(κ:ℝ))*((1/(k.2.1:ℝ))*(𝒜        (k.2.2:ℝ)/(k.2.2:ℝ)))
    have image : (g.incomingEdges w).image g.incomingKey ⊆ possible := by
      intro k hk
      obtain ⟨e, he, rfl⟩ := 𝓘.mp                hk
      obtain ⟨edge, dest⟩ := 𝒞.mp                 he
      have f := facts e edge
      have source := source_mem_of_edge edge
      have pos := 𝓴                 (mem_sources.mp source).1
      have div : g.part e.1 ∣ W e.1 := ⟨g.residual e.1 e.2.1*e.2.1, by
        rw [f.sourceFactorization]
        ring⟩
      have partLe := (𝒯             (W_pos pos) div).trans (sourceBound _ source)
      have partIn : g.part e.1 ∈ g.parts :=
        𝒞.mpr                 ⟨𝒾.mpr              ⟨f.sourcePartPositive, partLe⟩,
          f.sourcePartSupport, (mem_sources.mp source).2.2.2.1⟩
      have ellIn : e.2.2.2 ∈ large := by
        change e.2.2.2 ∈ largeFactors g.threshold w
        rw [← dest]
        exact f.incomingInserted
      have removed : e.2.1 ∈ incomingPrimes (g.part e.1) t e.2.2.2 := by
        rw [← atTarget e he]
        exact f.incomingRemoved
      exact 𝓵.mpr                ⟨ellIn, 𝓵.mpr                ⟨partIn, removed⟩⟩
    have usingScore (e : Edge) (he : e ∈ g.incomingEdges w) :
        g.weight e = score (g.incomingKey e) := by
      obtain ⟨edge, dest⟩ := 𝒞.mp                 he
      have f := facts e edge
      have eq : κ = (largeFactors g.threshold (W e.1)).card := by
        change (largeFactors g.threshold w).card = _
        rw [← dest]
        exact f.sameLargeCount
      have cPos : 0 < (g.part e.1:ℝ) := by exact_mod_cast f.sourcePartPositive
      have rPrime := (𝒞.mp                 f.incomingRemoved).2.1
      have rPos : 0 < (e.2.1:ℝ) := by exact_mod_cast rPrime.pos
      unfold weight
      rw [← eq]
      dsimp [score, incomingKey]
      field_simp [κPos.ne', cPos.ne', rPos.ne']
    have perInserted (ell : ℕ) (hℓ : ell ∈ large) :
        (∑ c ∈ g.parts, ∑ r ∈ incomingPrimes c t ell, score ⟨ell,c,r⟩) ≤ (1/(κ:ℝ))*(S*U) := by
      have ellLarge := (𝒞.mp                 hℓ).2
      calc
        _ = (1/(κ:ℝ))*(∑ c ∈ g.parts, (1/(c:ℝ))*
            (∑ r ∈ incomingPrimes c t ell, 𝒜        (r:ℝ)/(r:ℝ))) := by
          simp only [score, 𝓈             ]
        _ ≤ (1/(κ:ℝ))*(∑ c ∈ g.parts, (1/(c:ℝ))*U) := by
          apply mul_le_mul_of_nonneg_left _ (by positivity)
          apply 𝒳                
          intro c hc
          exact mul_le_mul_of_nonneg_left
            (reverse c t ell (allowed c hc).1 tPos (𝒞.mp                 hc).2.2 ellLarge) (by positivity)
        _ = (1/(κ:ℝ))*((∑ c ∈ g.parts, (1/(c:ℝ)))*U) := by rw [𝖐             ]
        _ ≤ _ := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right mass uNonneg) (by positivity)
    calc
      _ = ∑ k ∈ (g.incomingEdges w).image g.incomingKey, score k := by
        rw [𝔚                (incomingKey_injective facts)]
        exact 𝒷                rfl usingScore
      _ ≤ ∑ k ∈ possible, score k :=
        𝓋                                     image (fun k _ _ => by
          dsimp [score]
          have := 𝕧                       k.2.2
          positivity)
      _ = ∑ ell ∈ large, ∑ c ∈ g.parts, ∑ r ∈ incomingPrimes c t ell, score ⟨ell,c,r⟩ := by
        simp only [possible, 𝔙               ]
      _ ≤ ∑ _ ∈ large, (1/(κ:ℝ))*(S*U) := 𝒳                 perInserted
      _ = _ := by
        rw [𝓀               , nsmul_eq_mul]
        change (κ:ℝ)*((1/(κ:ℝ))*(S*U)) = _
        field_simp [κPos.ne']
  · rw [ĸ.mp                                h, 𝔛               ]
    exact mul_nonneg sNonneg uNonneg

/-- A good source sends the required weight after accounting for one protected prime. -/
theorem outgoing_weight_ge (g : ExchangeGraph)
    (primes : ∀ p ∈ g.support, p.Prime) (pIn : g.firstTarget ∈ g.support)
    (qIn : g.secondTarget ∈ g.support) (order : g.firstTarget < g.secondTarget)
    {ε : ℝ} (εNonneg : 0 ≤ ε)
    (window : ∀ j ∈ g.sources, ∀ r ∈ g.removals j, ∀ t ∈ g.targets,
      1/(4*(t:ℝ))-ε/2 ≤ ((admissibleInserted (g.mask j r) (g.part j) r t).card:ℝ)*
        (𝒜        (r:ℝ)/((g.part j:ℝ)*(r:ℝ))))
    {j : ℕ} (hj : j ∈ g.sources) :
    (3/16)*((1:ℝ)/(g.firstTarget:ℝ)+1/(g.secondTarget:ℝ))-ε ≤
      ∑ a ∈ g.choices j, g.weight ⟨j,a⟩ := by
  classical
  let κ := (largeFactors g.threshold (W j)).card
  let m := (g.removals j).card
  let A : ℝ := (1/4)*((1:ℝ)/(g.firstTarget:ℝ)+1/(g.secondTarget:ℝ))
  let ratio : ℝ := (m:ℝ)/(κ:ℝ)
  have APos : 0 ≤ A := by unfold A; positivity
  obtain ⟨after, _, full, good⟩ := mem_sources.mp hj
  have enough : 4 ≤ κ := good.2.2
  have κPos : 0 < (κ:ℝ) := by exact_mod_cast (show 0 < κ by omega)
  have cPos : 0 < (g.part j:ℝ) := by
    exact_mod_cast (target_part_factorization (W_pos (𝓴                 after)) full).1
  have pPos : 0 < (g.firstTarget:ℝ) := by exact_mod_cast (primes _ pIn).pos
  have qPos : 0 < (g.secondTarget:ℝ) := by exact_mod_cast (primes _ qIn).pos
  have ratioLower : (3/4:ℝ) ≤ ratio := by
    have le : 3*κ ≤ 4*m := eligible_removed_count enough
    have real : 3*(κ:ℝ) ≤ 4*(m:ℝ) := by exact_mod_cast le
    exact (le_div_iff₀ κPos).mpr (by linarith)
  have ratioUpper : ratio ≤ 1 := by
    have le : m ≤ κ := 𝒶                   (Ń                   _ _)
    exact (div_le_iff₀ κPos).mpr (by simpa using (show (m:ℝ) ≤ (κ:ℝ) by exact_mod_cast le))
  have perTarget (r : ℕ) (hr : r ∈ g.removals j) (t : ℕ) (ht : t ∈ g.targets) :
      (1/(κ:ℝ))*(1/(4*(t:ℝ))-ε/2) ≤
        ∑ ell ∈ admissibleInserted (g.mask j r) (g.part j) r t, g.weight ⟨j,r,t,ell⟩ := by
    let inserted := admissibleInserted (g.mask j r) (g.part j) r t
    have prime := 𝒩                             (𝒞.mp                 (𝓫.mp                hr).2).1
    have rPos : 0 < (r:ℝ) := by exact_mod_cast prime.pos
    calc
      _ ≤ (1/(κ:ℝ))*((inserted.card:ℝ)*(𝒜        (r:ℝ)/((g.part j:ℝ)*(r:ℝ)))) :=
        mul_le_mul_of_nonneg_left (window j hj r hr t ht) (by positivity)
      _ = _ := by
        change _ = ∑ _ ∈ inserted, 𝒜        (r:ℝ)/((g.part j:ℝ)*(r:ℝ)*(κ:ℝ))
        rw [𝓀               , nsmul_eq_mul]
        field_simp [κPos.ne', cPos.ne', rPos.ne']
  have perRemoved (r : ℕ) (hr : r ∈ g.removals j) :
      (1/(κ:ℝ))*(A-ε) ≤
        ∑ t ∈ g.targets, ∑ ell ∈ admissibleInserted (g.mask j r) (g.part j) r t,
          g.weight ⟨j,r,t,ell⟩ := by
    have first : g.firstTarget ∈ g.targets := 𝓖                      _ _
    have second : g.secondTarget ∈ g.targets := 𝒽                        (Ļ                         _)
    have outside : g.firstTarget ∉ ({g.secondTarget} : Finset ℕ) :=
      fun h => order.ne (𝓐.mp                    h)
    rw [targets, 𝓓                 outside, 𝔄                   ]
    have both := add_le_add (perTarget r hr _ first) (perTarget r hr _ second)
    refine le_trans ?_ both
    apply le_of_eq
    dsimp [A]
    field_simp [κPos.ne', pPos.ne', qPos.ne']
    ring
  have lowerSum : ratio*(A-ε) ≤ ∑ a ∈ g.choices j, g.weight ⟨j,a⟩ := by
    rw [choices, 𝔙               ]
    simp only [𝔙               ]
    calc
      _ = ∑ _ ∈ g.removals j, (1/(κ:ℝ))*(A-ε) := by
        rw [𝓀               , nsmul_eq_mul]
        change (m:ℝ)/(κ:ℝ)*(A-ε) = (m:ℝ)*((1/(κ:ℝ))*(A-ε))
        ring
      _ ≤ _ := 𝒳                 perRemoved
  calc
    _ = (3/4)*A-ε := by dsimp [A]; ring
    _ ≤ ratio*A-ratio*ε := sub_le_sub (mul_le_mul_of_nonneg_right ratioLower APos)
      (by simpa using mul_le_mul_of_nonneg_right ratioUpper εNonneg)
    _ = ratio*(A-ε) := by ring
    _ ≤ _ := lowerSum

end ExchangeGraph
end EnotsWolleyPrimeRuns

end

-- RecordExchange.lean
section

namespace EnotsWolleyPrimeRuns

open EnotsWolleyExchange EnotsWolleyCofactors EnotsWolleyExceptions
open scoped BigOperators

namespace ExchangeGraph

noncomputable def ofRecord (support : Finset ℕ) (p q anchor i : ℕ) : ExchangeGraph :=
  ⟨support, p, q, anchor, i+2, p*W (i+3)⟩

noncomputable def fullIndices (g : ExchangeGraph) : Finset ℕ :=
  (𝒹          1 g.last).filter fun j => g.support ⊆ (W j).primeFactors

theorem source_value_le_record_scale {support : Finset ℕ} {p q cutoff anchor i : ℕ}
    (primes : ∀ r ∈ support, r.Prime) (pMem : p ∈ support) (qMem : q ∈ support) (hne : q ≠ p)
    (blocked : ∀ n, cutoff < n → ¬ SupportAllowed support n)
    (anchorLate : cutoff+1 < anchor) (free : ¬ CoversAt support anchor)
    (record : ∀ j : ℕ, 0 < j → j < i+3 → ProperAt support j → W j < W (i+3))
    {j : ℕ} (hj : j ∈ (ofRecord support p q anchor i).sources) :
    W j ≤ (ofRecord support p q anchor i).scale := by
  obtain ⟨after, before, full, _⟩ := mem_sources.mp hj
  change anchor < j at after
  change j ≤ i+2 at before
  change support ⊆ (W j).primeFactors at full
  have shift : j-3+3 = j := by omega
  obtain ⟨m, mp, mLe, mProper, valueBound⟩ :=
    full_value_bound_after_free (i := j-3) primes pMem qMem hne blocked anchorLate free
      (by omega) (by rwa [shift])
  rw [shift] at valueBound
  exact valueBound.le.trans (𝒴                   p (record m mp (by omega) mProper).le)

theorem proper_card_le_full_add_anchor {g : ExchangeGraph} {cutoff : ℕ}
    (primes : ∀ r ∈ g.support, r.Prime)
    (blocked : ∀ n, cutoff < n → ¬ SupportAllowed g.support n)
    (anchorLate : cutoff+1 < g.anchor) (free : ¬ CoversAt g.support g.anchor) :
    g.properValues.card ≤ g.fullIndices.card+g.anchor := by
  classical
  let proper := (𝒹          1 g.last).filter (ProperAt g.support)
  let early := 𝒹          1 g.anchor
  let late := (𝒵          g.anchor g.last).filter fun j =>
    CoversAt g.support j ∧ ¬ g.support ⊆ (W j).primeFactors
  let lateFull := (𝒹          g.anchor g.last).filter fun j => g.support ⊆ (W j).primeFactors
  have included : proper ⊆ late ∪ early := by
    intro j hj
    obtain ⟨within, hProper⟩ := 𝒞.mp                 hj
    obtain ⟨first, last⟩ := 𝒾.mp              within
    by_cases earlyAt : j ≤ g.anchor
    · exact 𝓜                      _ (𝒾.mpr              ⟨first, earlyAt⟩)
    · exact 𝓣                     _ (𝒞.mpr                
        ⟨𝒻.mpr              ⟨lt_of_not_ge earlyAt, last⟩, hProper⟩)
  have lateSubset : lateFull ⊆ g.fullIndices := by
    intro j hj
    obtain ⟨within, full⟩ := 𝒞.mp                 hj
    obtain ⟨first, last⟩ := 𝒾.mp              within
    exact 𝒞.mpr                 ⟨𝒾.mpr              ⟨by omega, last⟩, full⟩
  have lateBound : late.card ≤ lateFull.card :=
    count_proper_le_full_after_free primes blocked anchorLate free g.last
  calc
    _ ≤ proper.card := Ŋ                   
    _ ≤ late.card+early.card := (𝒶                   included).trans (𝓉                    _ _)
    _ ≤ _ := 𝖛              (lateBound.trans (𝒶                   lateSubset)) (by simp [early])

private theorem selected_residual_pos {g : ExchangeGraph}
    {j r : ℕ} (jPos : 0 < j) (full : g.support ⊆ (W j).primeFactors)
    (rPrime : r.Prime) (rOutside : r ∉ g.support) (rDiv : r ∣ W j) :
    0 < g.residual j r := by
  obtain ⟨cPos, partSupport, d, _, factor, _⟩ := target_part_factorization (W_pos jPos) full
  change 0 < g.part j at cPos
  change (g.part j).primeFactors = g.support at partSupport
  change W j = g.part j*d at factor
  have noPart : ¬ r ∣ g.part j := fun h =>
    rOutside (partSupport ▸ 𝒪.mpr                    ⟨rPrime, h, cPos.ne'⟩)
  have rDivD := (rPrime.dvd_mul.mp (factor ▸ rDiv)).resolve_left noPart
  have div : g.part j*r ∣ W j := by
    refine ⟨d/r, ?_⟩
    calc
      W j = g.part j*d := factor
      _ = g.part j*((d/r)*r) := congrArg (g.part j*·) (𝖋                  rDivD).symm
      _ = (g.part j*r)*(d/r) := by ring
  exact Nat.div_pos (𝒯             (W_pos jPos) div) (𝓃           cPos rPrime.pos)

/-- The source masks have at most a uniform logarithmic number of prime divisors. -/
theorem masks_at_proper_records {support : Finset ℕ} {p q cutoff anchor : ℕ}
    (primes : ∀ r ∈ support, r.Prime) (pMem : p ∈ support) (qMem : q ∈ support) (hne : q ≠ p)
    (blocked : ∀ n, cutoff < n → ¬ SupportAllowed support n)
    (anchorLate : cutoff+1 < anchor) (free : ¬ CoversAt support anchor) :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ i : ℕ, (wtab anchor).sum ≤ W (i+3) →
      (∀ j : ℕ, 0 < j → j < i+3 → ProperAt support j → W j < W (i+3)) →
      let g := ofRecord support p q anchor i
      (∀ r ∈ support, r ≤ g.threshold) → 1 ≤ 𝒜        (g.scale:ℝ) →
      ∀ j ∈ g.sources, ∀ r ∈ g.removals j,
        0 < g.mask j r ∧ ((g.mask j r).primeFactors.card:ℝ) ≤ D*𝒜        (g.scale:ℝ) := by
  let A : ℕ := (16*(p+7)^2)^2
  have aPos : 0 < A := by dsimp [A]; positivity
  have aReal : 0 < (A:ℝ) := by exact_mod_cast aPos
  have logA : 0 ≤ 𝒜        (A:ℝ) := 𝕧                       A
  let D := (𝒜        (A:ℝ)+5)/𝒜        2
  have logTwo : 0 < 𝒜        2 := 𝓎            (by norm_num)
  refine ⟨D, div_nonneg (by linarith) logTwo.le, ?_⟩
  intro i high record g small logScale j hj r hr
  have Xpos : 0 < g.scale := 𝓃           (primes p pMem).pos (W_pos (by omega))
  have Xreal : 0 < (g.scale:ℝ) := by exact_mod_cast Xpos
  obtain ⟨after, before, full, _⟩ := mem_sources.mp hj
  change anchor < j at after
  change j ≤ i+2 at before
  have jPos : 0 < j := by omega
  obtain ⟨_, rLargeMem⟩ := 𝓫.mp                hr
  obtain ⟨rFactors, rLarge⟩ := 𝒞.mp                 rLargeMem
  have rPrime := 𝒩                             rFactors
  have rOutside : r ∉ g.support := fun h => (not_lt_of_ge (small r h)) rLarge
  have dPos := selected_residual_pos jPos full rPrime rOutside (𝒢                           rFactors)
  have maskPos : 0 < g.mask j r := 𝓃           (W_pos (by omega)) dPos
  have lagBound : W (j-2) < (16*((p+1)*g.scale+6)^2)^2 :=
    prefix_polynomial_at_proper_record primes pMem qMem hne blocked anchorLate free high record
      (by omega) (by omega)
  have scaleUp : (p+1)*g.scale+6 ≤ (p+7)*g.scale := by
    calc
      _ ≤ (p+1)*g.scale+6*g.scale :=
        𝖃                   (by simpa only [𝕾          ] using 𝒴                   6 Xpos) _
      _ = _ := by ring
  have prefixBound : W (j-2) ≤ A*g.scale^4 := by
    calc
      _ ≤ (16*((p+1)*g.scale+6)^2)^2 := lagBound.le
      _ ≤ (16*((p+7)*g.scale)^2)^2 :=
        𝓬                   (𝒴                   16 (𝓬                   scaleUp 2)) 2
      _ = _ := by unfold A; ring
  have sourceBound : W j ≤ g.scale :=
    source_value_le_record_scale primes pMem qMem hne blocked anchorLate free record hj
  have residualBound : g.residual j r ≤ g.scale := (𝖗               _ _).trans sourceBound
  have maskBound : g.mask j r ≤ A*g.scale^5 := by
    calc
      _ ≤ (A*g.scale^4)*g.scale := 𝕙              prefixBound residualBound
      _ = _ := by ring
  have maskReal : 0 < (g.mask j r:ℝ) := by exact_mod_cast maskPos
  have logMask : 𝒜        (g.mask j r:ℝ) ≤ 𝒜        (A:ℝ)+5*𝒜        (g.scale:ℝ) := by
    calc
      _ ≤ 𝒜        ((A:ℝ)*(g.scale:ℝ)^5) := 𝒬               maskReal (by exact_mod_cast maskBound)
      _ = _ := by rw [𝔎            aReal.ne' (pow_pos Xreal 5).ne', 𝔀           ]; norm_num
  refine ⟨maskPos, ?_⟩
  have count := (prime_divisor_card_mul_log_two maskPos).trans logMask
  have compare := mul_le_mul_of_nonneg_left logScale logA
  have countBound : ((g.mask j r).primeFactors.card:ℝ)*𝒜        2 ≤
      (𝒜        (A:ℝ)+5)*𝒜        (g.scale:ℝ) := by nlinarith only [count, compare]
  have final := (le_div_iff₀ logTwo).mpr countBound
  have eq : (𝒜        (A:ℝ)+5)*𝒜        (g.scale:ℝ)/𝒜        2 =
      D*𝒜        (g.scale:ℝ) := by unfold D; ring
  rwa [eq] at final

end ExchangeGraph
end EnotsWolleyPrimeRuns

end

-- WeightedCompletion.lean
section

namespace EnotsWolleyPrimeRuns

open EnotsWolleyExchange EnotsWolleyExceptions Filter
open scoped BigOperators Topology

private theorem eventually_record_scale (support : Finset ℕ) :
    ∀ᶠ X : ℕ in atTop, (∀ r ∈ support, r ≤ largePrimeThreshold X) ∧
      1 ≤ 𝒜        (X:ℝ) := by
  have tNat : Tendsto (fun X : ℕ => (X:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have tLog := 𝒱.comp                      tNat
  filter_upwards [tendsto_atTop.1 tLog (((support.sup id:ℕ):ℝ)+2)] with X logBig
  let u := 𝒜        (X:ℝ)
  change ((support.sup id:ℕ):ℝ)+2 ≤ u at logBig
  have uTwo : 2 ≤ u := by linarith [show 0 ≤ ((support.sup id:ℕ):ℝ) from 𝔍               _]
  have uPos : 0 < u := by linarith
  have sq : 1 ≤ u^2 := by nlinarith [sq_nonneg (u-2)]
  have cube : u ≤ u^3 := by nlinarith only [mul_le_mul_of_nonneg_right sq uPos.le]
  refine ⟨?_, by linarith⟩
  intro r hr
  have upper : r ≤ support.sup id := Ľ             (f := id) hr
  have cast : (r:ℝ) ≤ ((support.sup id:ℕ):ℝ) := by exact_mod_cast upper
  apply 𝖟           
  exact (cast.trans (by linarith : ((support.sup id:ℕ):ℝ) ≤ u)).trans cube

private theorem eventually_full_population_exceeds {c : ℝ} (cPos : 0 < c) (target : ℝ) :
    ∀ᶠ H : ℕ in atTop, target < c*(H:ℝ)/𝒜        (𝒜        (H:ℝ)) := by
  have tNat : Tendsto (fun H : ℕ => (H:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have tLog := 𝒱.comp                      tNat
  have tDouble := 𝒱.comp                      tLog
  filter_upwards [eventually_ge_atTop (2:ℕ), tendsto_atTop.1 tLog (2:ℝ),
    tendsto_atTop.1 tDouble (max 1 (4*(|target|+1)/c))] with H high logBig doubleBig
  let x : ℝ := H
  let L := 𝒜        (𝒜        x)
  have xPos : 0 < x := by dsimp [x]; exact_mod_cast (show 0 < H by omega)
  have lOne : 1 ≤ L := (le_max_left _ _).trans doubleBig
  have lPos : 0 < L := by linarith
  have logTwo : 2 ≤ 𝒜        x := logBig
  have logPos : 0 < 𝒜        x := by linarith
  have sq : L^2 ≤ 4*x := by
    have estimate := 𝒰                          (𝔫                    xPos)
    rw [𝔳             xPos.le] at estimate
    have logEstimate := 𝒰                          logPos
    change L ≤ 𝒜        x-1 at logEstimate
    have upper : L ≤ 2*𝓇         x := by linarith
    calc
      _ ≤ (2*𝓇         x)^2 := pow_le_pow_left₀ lPos.le upper 2
      _ = _ := by rw [mul_pow, 𝕆            xPos.le]; norm_num
  have large : 4*(|target|+1) ≤ L*c := (div_le_iff₀ cPos).mp
    ((le_max_right _ _).trans doubleBig)
  have lower : c*L/4 ≤ c*x/L := by
    apply (le_div_iff₀ lPos).mpr
    nlinarith only [mul_le_mul_of_nonneg_left sq cPos.le]
  have strict : target < c*L/4 := by linarith [le_abs_self target]
  exact strict.trans_le lower

/-- The weighted comparison excludes infinitely many covered episodes after a cutoff. -/
theorem finite_entries_after_cutoff
    (pnt : Tendsto (fun x : ℝ => Chebyshev.theta x/x) atTop (𝓝 1))
    {support : Finset ℕ} {p q cutoff : ℕ}
    (primes : ∀ r ∈ support, r.Prime) (pMem : p ∈ support) (qMem : q ∈ support)
    (order : p < q) (blocked : ∀ n, cutoff < n → ¬ SupportAllowed support n) :
    ∃ cutoff' : ℕ, ∀ i : ℕ, cutoff' < i → CoversAt support (i+1) → CoversAt support i := by
  classical
  by_contra noFinite
  have late (n : ℕ) : ∃ j : ℕ, n < j ∧ CoversAt support (j+1) ∧ ¬ CoversAt support j := by
    by_contra! none
    exact noFinite ⟨n, none⟩
  have starts (n : ℕ) : ∃ j : ℕ, n < j ∧ ¬ CoversAt support (j+1) ∧ CoversAt support (j+2) := by
    obtain ⟨k, kn, covered, free⟩ := late (n+1)
    refine ⟨k-1, by omega, ?_, ?_⟩
    · rwa [show k-1+1 = k by omega]
    · rwa [show k-1+2 = k+1 by omega]
  obtain ⟨start, startLe, free, _⟩ := starts (cutoff+1)
  let anchor := start+1
  have anchorLate : cutoff+1 < anchor := by dsimp [anchor]; omega
  have anchorFree : ¬ CoversAt support anchor := free
  have distinct : q ≠ p := order.ne.symm
  have unbounded := proper_values_unbounded_of_late_entries primes pMem qMem distinct blocked starts
  obtain ⟨C, CPos, populationHeight, population⟩ :=
    full_population_lower_at_proper_records primes pMem qMem distinct blocked anchorLate anchorFree
  obtain ⟨D, DNonneg, masks⟩ :=
    ExchangeGraph.masks_at_proper_records primes pMem qMem distinct blocked anchorLate anchorFree
  let S := ∏ t ∈ support, (1:ℝ)/((t:ℝ)-1)
  let α : ℝ := (3/16)*((1:ℝ)/(p:ℝ)+1/(q:ℝ))
  let β := S*𝒜        (4/3)
  have SPos : 0 < S := 𝓅               fun t ht => by
    have h : 1 < (t:ℝ) := by exact_mod_cast (primes t ht).one_lt
    exact div_pos (by norm_num) (by linarith)
  have βNonneg : 0 ≤ β := mul_nonneg SPos.le (𝓗               (by norm_num))
  have gap : β < α := outgoing_constant_gt_incoming primes pMem qMem order
  apply weighted_count_gap_impossible βNonneg gap (anchor:ℝ)
  intro δ η δPos ηPos threshold
  obtain ⟨goodHeight, goodCount⟩ :=
    good_source_population_at_proper_records primes pMem qMem distinct blocked anchorLate anchorFree ηPos
  obtain ⟨fullHeight, fullLarge⟩ := eventually_atTop.1 (eventually_full_population_exceeds CPos threshold)
  obtain ⟨outHeight, outAt⟩ := eventually_atTop.1
    (outgoing_window_weight_eventually_ge pnt DNonneg (div_pos δPos (by norm_num : (0:ℝ) < 2)))
  let ε := δ/S
  have εPos : 0 < ε := div_pos δPos SPos
  obtain ⟨inHeight, inAt⟩ := eventually_atTop.1 (reverse_window_weight_eventually_le pnt εPos)
  obtain ⟨smallHeight, scaleAt⟩ := eventually_atTop.1 (eventually_record_scale support)
  let minimum := (wtab anchor).sum+populationHeight+goodHeight+fullHeight+outHeight+inHeight+smallHeight
  obtain ⟨N, nLate, high, proper, record⟩ :=
    proper_records_arbitrarily_late unbounded (max anchor 2) minimum
  let i := N-3
  have nThree : 3 ≤ N := by have h := (𝔇                anchor 2).trans_lt nLate; omega
  have nAnchor : anchor < N := (𝔊               anchor 2).trans_lt nLate
  have index : i+3 = N := by dsimp [i]; omega
  have after : anchor < i+3 := by rwa [index]
  have properHere : ProperAt support (i+3) := by rwa [index]
  have atRecord : ∀ j : ℕ, 0 < j → j < i+3 → ProperAt support j → W j < W (i+3) := by
    simpa only [index] using record
  have height : minimum ≤ W (i+3) := by rw [index]; exact high.le
  dsimp only [minimum] at height
  let g := ExchangeGraph.ofRecord support p q anchor i
  have heightScale : W (i+3) ≤ g.scale := by
    have pOne : 1 ≤ p := (primes p pMem).pos
    change W (i+3) ≤ p*W (i+3)
    simpa only [ĉ          ] using 𝓁                    (W (i+3)) pOne
  obtain ⟨small, logScale⟩ := scaleAt g.scale ((show smallHeight ≤ W (i+3) by omega).trans heightScale)
  have sourceBound (j : ℕ) (hj : j ∈ g.sources) : W j ≤ g.scale :=
    ExchangeGraph.source_value_le_record_scale primes pMem qMem distinct blocked anchorLate anchorFree atRecord hj
  have facts : ∀ e ∈ g.edges, ExchangeGraph.EdgeFacts g e :=
    fun e he => ExchangeGraph.facts_of_edge primes pMem qMem order small blocked anchorLate anchorFree he
  have supplies := outAt g.scale ((show outHeight ≤ W (i+3) by omega).trans heightScale)
  have windows (j : ℕ) (hj : j ∈ g.sources) (r : ℕ) (hr : r ∈ g.removals j)
      (t : ℕ) (ht : t ∈ g.targets) :
      1/(4*(t:ℝ))-δ/2 ≤ ((admissibleInserted (g.mask j r) (g.part j) r t).card:ℝ)*
        (𝒜        (r:ℝ)/((g.part j:ℝ)*(r:ℝ))) := by
    obtain ⟨jAfter, _, full, good⟩ := ExchangeGraph.mem_sources.mp hj
    have jPos : 0 < j := 𝓴                 jAfter
    have partFacts := target_part_factorization (W_pos jPos) full
    obtain ⟨tMem, tPrime, s, sMem, sPrime, tDiff⟩ :=
      ExchangeGraph.target_or_other primes pMem qMem order ht
    have two : 2*t ≤ g.part j :=
      two_target_primes_bound partFacts.1 partFacts.2.1 tPrime sPrime tMem sMem tDiff
    obtain ⟨rFactors, rLarge⟩ := 𝒞.mp                 (𝓫.mp                hr).2
    have rSmall := (𝒯             (W_pos jPos) (𝒢                           rFactors)).trans (sourceBound j hj)
    obtain ⟨maskPos, maskCount⟩ := masks i (by omega) atRecord small logScale j hj r hr
    exact supplies _ _ _ _ tPrime.pos two maskPos rLarge rSmall good.1 maskCount
  let total := ∑ e ∈ g.edges, g.weight e
  have outLower : (α-δ)*(g.sources.card:ℝ) ≤ total := by
    unfold total
    rw [ExchangeGraph.total_weight_by_sources]
    calc
      _ = ∑ _ ∈ g.sources, (α-δ) := by rw [𝓀               , nsmul_eq_mul]; ring
      _ ≤ _ := 𝒳                 (fun j hj =>
        ExchangeGraph.outgoing_weight_ge g primes pMem qMem order δPos.le windows hj)
  have reverse := inAt g.scale ((show inHeight ≤ W (i+3) by omega).trans heightScale)
  have inUpper : total ≤ (β+δ)*(g.properValues.card:ℝ) := by
    unfold total
    rw [ExchangeGraph.total_weight_by_destinations g facts]
    calc
      _ ≤ ∑ _ ∈ g.properValues, S*(𝒜        (4/3)+ε) :=
        𝒳                 (fun w _ =>
          ExchangeGraph.incoming_weight_le g primes facts sourceBound εPos reverse w)
      _ = _ := by
        rw [𝓀               , nsmul_eq_mul]
        dsimp [ε,β]
        field_simp [SPos.ne']
  have manyFull := (fullLarge (W (i+3)) (by omega)).trans_le
    (population i after properHere (by omega) atRecord)
  have manyGood := goodCount i after properHere (by omega) atRecord
  have properUpper := ExchangeGraph.proper_card_le_full_add_anchor (g := g)
    primes blocked anchorLate anchorFree
  exact ⟨(g.fullIndices.card:ℝ), (g.sources.card:ℝ), (g.properValues.card:ℝ), total,
    manyFull, manyGood, outLower, inUpper, by exact_mod_cast properUpper⟩

/-- A missing value whose support has at least two primes has only finitely many late entries. -/
theorem finite_entries_of_missing
    (pnt : Tendsto (fun x : ℝ => Chebyshev.theta x/x) atTop (𝓝 1))
    (v : ℕ) (card : 2 ≤ v.primeFactors.card)
    (missing : ¬ ∃ i : ℕ, 0 < i ∧ W i = v) :
    ∃ cutoff : ℕ, ∀ i : ℕ, cutoff < i →
      CoversAt v.primeFactors (i+1) → CoversAt v.primeFactors i := by
  have vPos : 0 < v := 𝕀                  (fun h => by subst v; simp at card)
  obtain ⟨cutoff, blocked⟩ := omitted_support_eventually_blocked vPos missing
  obtain ⟨p, pMem, q, qMem, different⟩ := ķ.mp                  (show 1 < v.primeFactors.card from card)
  have primes (r : ℕ) (hr : r ∈ v.primeFactors) := 𝒩                             hr
  rcases lt_or_gt_of_ne different with ordered | ordered
  · exact finite_entries_after_cutoff pnt primes pMem qMem ordered blocked
  · exact finite_entries_after_cutoff pnt primes qMem pMem ordered blocked

end EnotsWolleyPrimeRuns

end

-- PrimeTheoremAudit.lean
section

open Filter Asymptotics
open scoped Topology

theorem enots_theta_pnt :
    Tendsto (fun x : ℝ => Chebyshev.theta x/x) atTop (𝓝 1) := by
  have h : Chebyshev.theta ~[atTop] (fun x : ℝ => x) := chebyshev_asymptotic
  rwa [isEquivalent_iff_tendsto_one (eventually_ne_atTop (0:ℝ))] at h

end

/-- Every positive non-prime-power value occurs at a positive index. -/
theorem base_coverage : ∀ v : ℕ, 0 < v → ¬ IsPrimePow v → ∃ i : ℕ, 0 < i ∧ W i = v :=
  EnotsWolleyPrimeRuns.base_coverage_of_finite_entries
    (EnotsWolleyPrimeRuns.finite_entries_of_missing enots_theta_pnt)

end OMA.S_oeis_a337066
/-! The continuation criterion and occurrence statement for A337066.
The fresh-prime tail construction adapts the same owner's oeis-a337645 bridge. -/

namespace OMA.S_oeis_a337066.EnotsWolleyPrimeRuns

private theorem table_getD {i k : ℕ} (hi : i < k) : (wtab k).getD i 0 = W (i+1) := by
  induction k with
  | zero => omega
  | succ k ih =>
    by_cases before : i < k
    · rw [table_succ k, 𝔞                _ _ _ _ (by rwa [table_length])]
      exact ih before
    · have e : i = k := by omega
      subst i
      simp only [W, 𝕂                 ]

private theorem W_valid : Valid W := by
  refine ⟨fun _ h => W_pos h, W_injOn, ?_⟩
  intro n hn
  obtain ⟨i, rfl⟩ : ∃ i, n = i+3 := ⟨n-3, by omega⟩
  simp only [show i+3-1 = i+2 by omega, show i+3-2 = i+1 by omega]
  exact ⟨(W_properties i).2.2.2.2.1, (W_lagTwo i).gcd_eq_one⟩

private theorem table_extendable (k : ℕ) : Extendable (wtab k) := by
  refine ⟨W, W_valid, fun i hi => (table_getD ?_).symm⟩
  rwa [table_length] at hi

private theorem agrees_after_append {f : ℕ → ℕ} {k m : ℕ}
    (hf : ∀ i < (wtab k ++ [m]).length, f (i+1) = (wtab k ++ [m]).getD i 0) :
    (∀ j, 0 < j → j ≤ k → f j = W j) ∧ f (k+1) = m := by
  constructor
  · intro j hj hjk
    have eq := hf (j-1) (by simp [table_length]; omega)
    rwa [𝔑                  hj, 𝔞                _ _ _ _ (by rw [table_length]; omega),
      table_getD (by omega), 𝔑                  hj] at eq
  · have eq := hf k (by simp [table_length])
    rw [𝔁                      _ _ _ _ (by rw [table_length]), table_length, 𝕍           ] at eq
    exact eq

private theorem candidate_of_extendable {i m : ℕ}
    (h : Extendable (wtab (i+2) ++ [m])) : m ∈ candidates i := by
  obtain ⟨f, valid, agrees⟩ := h
  obtain ⟨same, last⟩ := agrees_after_append agrees
  change f (i+3) = m at last
  have prev := same (i+2) (by omega) le_rfl
  have lag := same (i+1) (by omega) (by omega)
  have localRule := valid.2.2 (i+3) (by omega)
  simp only [show i+3-1 = i+2 by omega, show i+3-2 = i+1 by omega,
    last, prev, lag] at localRule
  have positive : 0 < m := last ▸ valid.1 (i+3) (by omega)
  refine ⟨positive, ?_, localRule.1, localRule.2, ?_⟩
  · intro mem
    obtain ⟨j, hj, hjle, eq⟩ := table_mem_iff.mp mem
    have coincide : f j = f (i+3) := (same j hj hjle).trans (eq.trans last.symm)
    have := valid.2.1 (show j ∈ {n | 1 ≤ n} from hj)
      (show i+3 ∈ {n | 1 ≤ n} by simp) coincide
    omega
  · intro contained
    have nextRule := valid.2.2 (i+4) (by omega)
    simp only [show i+4-1 = i+3 by omega, show i+4-2 = i+2 by omega, last, prev] at nextRule
    obtain ⟨q, hq, hqd⟩ := 𝓍                       
      (show Nat.gcd (f (i+4)) m ≠ 1 by have := nextRule.1; omega)
    have mem : q ∈ m.primeFactors :=
      𝒪.mpr                    ⟨hq, hqd.trans (𝕒                 _ _), positive.ne'⟩
    exact hq.not_dvd_one (nextRule.2 ▸ 𝓑          
      (hqd.trans (𝕕                _ _)) (𝒢                           (contained mem)))

private theorem one_lt_gcd_of_dvd {q a b : ℕ} (hq : q.Prime) (ha : q ∣ a) (hb : q ∣ b) (hb0 : 0 < b) :
    1 < Nat.gcd a b :=
  hq.one_lt.trans_le (𝒯             (Nat.gcd_pos_of_pos_right _ hb0) (𝓑           ha hb))

private theorem gcd_prime_mul_eq_one {q Q x : ℕ} (hq : q.Prime) (hQ : Q.Prime)
    (hqx : ¬ q ∣ x) (hQx : ¬ Q ∣ x) : Nat.gcd (q * Q) x = 1 :=
  ((hq.coprime_iff_not_dvd.mpr hqx).mul_left (hQ.coprime_iff_not_dvd.mpr hQx)).gcd_eq_one

private theorem not_dvd_of_lt {Q x : ℕ} (hx : 0 < x) (h : x < Q) : ¬ Q ∣ x :=
  fun hd => h.not_ge (𝒯             hx hd)

private theorem prime_dvd_mul_primes {a b c : ℕ} (ha : a.Prime) (hb : b.Prime) (hc : c.Prime)
    (h : a ∣ b*c) : a = b ∨ a = c :=
  (ha.dvd_mul.mp h).imp (prime_eq_of_dvd ha hb) (prime_eq_of_dvd ha hc)

private theorem extend_of_novel {k m r : ℕ} (hk : 2 ≤ k) (fresh : m ∉ wtab k)
    (hm0 : 0 < m) (hgk : 1 < Nat.gcd m (W k)) (hgk1 : Nat.gcd m (W (k-1)) = 1)
    (hr : r.Prime) (hrm : r ∣ m) (hrk : ¬ r ∣ W k) : Extendable (wtab k ++ [m]) := by
  have hfresh (j : ℕ) (hj1 : 0 < j) (hjk : j ≤ k) : W j ≠ m :=
    fun eq => fresh (table_mem_iff.mpr ⟨j, hj1, hjk, eq⟩)
  have hrle : r ≤ m := 𝒯             hm0 hrm
  have hpre : ∀ j, 1 ≤ j → j ≤ k → W j < (wtab k).sum + m + 1 := fun j hj1 hjk => by
    have hsum : W j ≤ (wtab k).sum := 𝓏                  (table_mem_iff.mpr ⟨j, hj1, hjk, rfl⟩)
    omega
  set B := (wtab k).sum + m + 1 with hB
  set Q : ℕ → ℕ := fun j => Nat.nth 𝓚         (B + j) with hQdef
  have hQp : ∀ j, (Q j).Prime := fun j => Nat.prime_nth_prime _
  have hQB : ∀ j, B + j + 2 ≤ Q j := fun j => Nat.add_two_le_nth_prime _
  have hQmono : StrictMono Q := fun i j hij =>
    Nat.nth_strictMono Nat.infinite_setOfPred_prime (by omega)
  have hQinj : ∀ i j, Q i = Q j → i = j := fun i j h => hQmono.injective h
  set t : ℕ → ℕ := fun j => if j = 0 then r * Q 0 else Q (j - 1) * Q j with htdef
  have ht0 : t 0 = r * Q 0 := by simp [htdef]
  have htS : ∀ j, t (j + 1) = Q j * Q (j + 1) := fun j => by simp [htdef]
  have htB : ∀ j, B < t j := by
    intro j
    rcases j with _ | j
    · rw [ht0]
      have := hQB 0
      have : Q 0 ≤ r * Q 0 := Nat.le_mul_of_pos_left _ hr.pos
      omega
    · rw [htS]
      have := hQB j
      have : Q j ≤ Q j * Q (j + 1) := Nat.le_mul_of_pos_right _ (hQp _).pos
      omega
  have htmono : StrictMono t := by
    apply strictMono_nat_of_lt_succ
    intro j
    rcases j with _ | j
    · rw [ht0, htS, 𝓰            (Q 0)]
      apply 𝓡                           _ (hQp 0).pos
      have := hQB (0 + 1)
      omega
    · rw [htS, htS]
      have h1 : Q j < Q (j + 2) := hQmono (by omega)
      rw [𝓰            (Q (j + 1))]
      exact 𝓡                           h1 (hQp _).pos
  set f : ℕ → ℕ := fun n => if n ≤ k then W n else if n = k + 1 then m else t (n - (k + 2))
    with hfdef
  have hf1 : ∀ n, n ≤ k → f n = W n := fun n hn => by simp [hfdef, hn]
  have hf2 : f (k + 1) = m := by simp [hfdef]
  have hf3 : ∀ j, f (k + 2 + j) = t j := fun j => by
    simp only [hfdef]
    rw [if_neg (by omega), if_neg (by omega)]
    congr 1
    omega
  -- small values: f n < B for 1 ≤ n ≤ k+1
  have hsmall : ∀ n, 1 ≤ n → n ≤ k + 1 → f n < B := by
    intro n hn1 hn2
    rcases 𝔐            n (k + 1) with h | h
    · rw [hf1 n (by omega)]; exact hpre n hn1 (by omega)
    · have : n = k + 1 := by omega
      subst this
      rw [hf2]
      omega
  have hbig : ∀ n, k + 2 ≤ n → B < f n := by
    intro n hn
    obtain ⟨j, rfl⟩ : ∃ j, n = k + 2 + j := ⟨n - (k + 2), by omega⟩
    rw [hf3]
    exact htB j
  refine ⟨f, ⟨?_, ?_, ?_⟩, ?_⟩
  · -- positivity
    intro n hn
    rcases 𝔐            n (k + 1) with h | h
    · rw [hf1 n (by omega)]; exact W_pos hn
    · rcases 𝕁                  h with h' | h'
      · rw [← h', hf2]; exact hm0
      · have := hbig n (by omega); omega
  · -- injectivity
    have key : ∀ i j, 1 ≤ i → i < j → f i ≠ f j := by
      intro i j hi hij
      rcases 𝔐            j (k + 1) with hj | hj
      · rw [hf1 i (by omega), hf1 j (by omega)]
        intro h
        exact hij.ne (W_injOn hi (show 0 < j by omega) h)
      · rcases 𝕁                  hj with hj' | hj'
        · subst hj'
          rw [hf1 i (by omega), hf2]
          exact hfresh i hi (by omega)
        · have hjb := hbig j (by omega)
          rcases 𝔐            i (k + 2) with hi' | hi'
          · have := hsmall i hi (by omega)
            omega
          · obtain ⟨a, rfl⟩ : ∃ a, i = k + 2 + a := ⟨i - (k + 2), by omega⟩
            obtain ⟨b, rfl⟩ : ∃ b, j = k + 2 + b := ⟨j - (k + 2), by omega⟩
            rw [hf3, hf3]
            exact (htmono (by omega : a < b)).ne
    intro i hi j hj hij
    simp only [𝔗                ] at hi hj
    rcases lt_trichotomy i j with h | h | h
    · exact absurd hij (key i j hi h)
    · exact h
    · exact absurd hij.symm (key j i hj h)
  · -- local conditions
    intro n hn
    rcases 𝔐            n (k + 1) with h | h
    · have hl := W_valid.2.2 n hn
      rw [hf1 n (by omega), hf1 (n - 1) (by omega), hf1 (n - 2) (by omega)]
      exact hl
    rcases 𝕁                  h with h1 | h1
    · subst h1
      simp only [show k + 1 - 1 = k by omega, show k + 1 - 2 = k - 1 by omega]
      rw [hf2, hf1 k le_rfl, hf1 (k - 1) (by omega)]
      exact ⟨hgk, hgk1⟩
    obtain ⟨j, rfl⟩ : ∃ j, n = k + 2 + j := ⟨n - (k + 2), by omega⟩
    have hk0 : 0 < W k := W_pos (by omega)
    rcases j with _ | j
    · -- n = k + 2
      simp only [Nat.add_zero, show k + 2 - 1 = k + 1 by omega, show k + 2 - 2 = k by omega]
      rw [show k + 2 = k + 2 + 0 from rfl, hf3, ht0, hf2, hf1 k le_rfl]
      refine ⟨one_lt_gcd_of_dvd hr (dvd_mul_right _ _) hrm hm0,
        gcd_prime_mul_eq_one hr (hQp 0) hrk (not_dvd_of_lt hk0 ?_)⟩
      have := hpre k (by omega) le_rfl
      have := hQB 0
      omega
    rcases j with _ | j
    · -- n = k + 3
      simp only [show k + 2 + (0 + 1) - 1 = k + 2 + 0 by omega,
        show k + 2 + (0 + 1) - 2 = k + 1 by omega]
      rw [hf3, hf3, htS, ht0, hf2]
      refine ⟨one_lt_gcd_of_dvd (hQp 0) (dvd_mul_right _ _) (dvd_mul_left _ _)
        (𝓃           hr.pos (hQp 0).pos), gcd_prime_mul_eq_one (hQp 0) (hQp 1)
        (not_dvd_of_lt hm0 ?_) (not_dvd_of_lt hm0 ?_)⟩
      · have := hQB 0; omega
      · have := hQB (0 + 1); omega
    · -- n = k + 2 + (j + 2)
      simp only [show k + 2 + (j + 1 + 1) - 1 = k + 2 + (j + 1) by omega,
        show k + 2 + (j + 1 + 1) - 2 = k + 2 + j by omega]
      rw [hf3, hf3, hf3, htS, htS]
      refine ⟨one_lt_gcd_of_dvd (hQp (j + 1)) (dvd_mul_right _ _) (dvd_mul_left _ _)
        (𝓃           (hQp _).pos (hQp _).pos), gcd_prime_mul_eq_one (hQp _) (hQp _) ?_ ?_⟩
      · -- ¬ Q (j+1) ∣ t j
        intro hd
        rcases j with _ | j
        · rw [ht0] at hd
          rcases prime_dvd_mul_primes (hQp _) hr (hQp 0) hd with h | h
          · have := hQB (0 + 1); omega
          · exact absurd (hQinj _ _ h) (by omega)
        · rw [htS] at hd
          rcases prime_dvd_mul_primes (hQp _) (hQp _) (hQp _) hd with h | h
          · exact absurd (hQinj _ _ h) (by omega)
          · exact absurd (hQinj _ _ h) (by omega)
      · intro hd
        rcases j with _ | j
        · rw [ht0] at hd
          rcases prime_dvd_mul_primes (hQp _) hr (hQp 0) hd with h | h
          · have := hQB (0 + 1 + 1); omega
          · exact absurd (hQinj _ _ h) (by omega)
        · rw [htS] at hd
          rcases prime_dvd_mul_primes (hQp _) (hQp _) (hQp _) hd with h | h
          · exact absurd (hQinj _ _ h) (by omega)
          · exact absurd (hQinj _ _ h) (by omega)
  · -- agreement with the list
    intro i hi
    simp only [𝖄                 , table_length, 𝕴                    ] at hi
    rcases 𝔐            i k with h | h
    · rw [hf1 (i + 1) (by omega), 𝔞                _ _ _ _ (by rw [table_length]; exact h),
        table_getD h]
    · have : i = k := by omega
      subst this
      rw [hf2, 𝔁                      _ _ _ _ (by rw [table_length]), table_length, 𝕍           ]
      rfl

private theorem extendable_iff_candidate (i m : ℕ) :
    Extendable (wtab (i+2) ++ [m]) ↔ m ∈ candidates i := by
  refine ⟨candidate_of_extendable, ?_⟩
  rintro ⟨hm, fresh, overlap, coprime, novelty⟩
  obtain ⟨r, hr, new⟩ := 𝔾.mp                 novelty
  obtain ⟨hrp, hrd, _⟩ := 𝒪.mp                    hr
  have avoid : ¬ r ∣ W (i+2) := fun hd =>
    new (𝒪.mpr                    ⟨hrp, hd, (W_pos (by omega : 0 < i+2)).ne'⟩)
  exact extend_of_novel (by omega) fresh hm overlap (by simpa using coprime) hrp hrd avoid

private theorem sInf_eq_of_least {s : Set ℕ} {m : ℕ} (hm : m ∈ s)
    (least : ∀ j < m, j ∉ s) : sInf s = m := by
  apply le_antisymm (𝕽           hm)
  by_contra! h
  exact least _ h (𝕎            ⟨m, hm⟩)

private theorem terms_one : terms 1 = [1] := by
  have h : sInf {m : ℕ | Extendable ([] ++ [m])} = 1 := by
    apply sInf_eq_of_least
    · exact table_extendable 1
    · intro m hm ext
      have e : m = 0 := by omega
      subst m
      obtain ⟨f, valid, agrees⟩ := ext
      have first := agrees 0 (by simp)
      have pos := valid.1 1 le_rfl
      simp_all
  change [] ++ [sInf {m : ℕ | Extendable ([] ++ [m])}] = [1]
  rw [h]
  rfl

private theorem terms_two : terms 2 = [1, 2] := by
  have h : sInf {m : ℕ | Extendable ([1] ++ [m])} = 2 := by
    apply sInf_eq_of_least
    · exact table_extendable 2
    · intro m hm ext
      obtain ⟨f, valid, agrees⟩ := ext
      have first : f 1 = 1 := agrees 0 (by simp)
      have second : f 2 = m := agrees 1 (by simp)
      have pos := valid.1 2 (by decide)
      have e : m = 1 := by omega
      have eq : f 1 = f 2 := first.trans (second.trans e).symm
      have := valid.2.1 (show 1 ∈ {n | 1 ≤ n} by decide) (show 2 ∈ {n | 1 ≤ n} by decide) eq
      omega
  change terms 1 ++ [sInf {m : ℕ | Extendable (terms 1 ++ [m])}] = [1, 2]
  rw [terms_one, h]
  rfl

private theorem terms_eq_table : ∀ k, terms k = wtab k := by
  intro k
  induction k with
  | zero => rfl
  | succ k ih =>
    rcases k with _ | _ | k
    · exact terms_one
    · exact terms_two
    · have same : {m : ℕ | Extendable (wtab (k+2) ++ [m])} = candidates k :=
        Set.ext (fun m => extendable_iff_candidate k m)
      rw [terms, ih, table_succ (k+2), W_is_inf, same]

private theorem A336957_eq_W (k : ℕ) : A336957 k = W k := by
  rw [A336957, terms_eq_table, W]

theorem occurs_iff_many_factors :
    ∀ n : ℕ, 3 ≤ n → ((∃ k, 1 ≤ k ∧ A336957 k = n) ↔ 2 ≤ n.primeFactors.card) := by
  intro n hn
  constructor
  · rintro ⟨k, hk, eq⟩
    rw [A336957_eq_W] at eq
    have kThree : 3 ≤ k := by
      by_contra! small
      have seed : k = 1 ∨ k = 2 := by omega
      rcases seed with rfl | rfl
      · rw [W_one] at eq; omega
      · rw [W_two] at eq; omega
    obtain ⟨i, rfl⟩ : ∃ i, k = i+3 := ⟨k-3, by omega⟩
    have nonPower := W_not_prime_power i
    rw [eq, isPrimePow_iff_card_primeFactors_eq_one] at nonPower
    have positive := 𝔣.mpr               (𝕠.mpr                         (by omega : 1 < n))
    omega
  · intro card
    have nonPower : ¬ IsPrimePow n := by
      rw [isPrimePow_iff_card_primeFactors_eq_one]
      omega
    obtain ⟨k, hk, eq⟩ := base_coverage n (by omega) nonPower
    exact ⟨k, hk, (A336957_eq_W k).trans eq⟩

end OMA.S_oeis_a337066.EnotsWolleyPrimeRuns

theorem OMA.solution : type_of% @OMA.S_oeis_a337066.main :=
  OMA.S_oeis_a337066.EnotsWolleyPrimeRuns.occurs_iff_many_factors
