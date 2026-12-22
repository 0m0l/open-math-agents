import OMAStatements.S_mo_294407
import Mathlib
open Bool renaming xor → 𝔟
open Complex renaming cpow_def_of_ne_zero → 𝓚,norm_exp → 𝔅,ofReal_log → 𝕛,re → ć,norm_ofNat → Ĉ,norm_natCast_cpow_of_pos → ĉ,norm_mul → Ċ,norm_div → ċ,ext_iff → Č,exp_sub → č,exp_add → Ď,cpow_add → ď
open ENNReal renaming tsum_mul_right → Ă,tsum_coe_ne_top_iff_summable_coe → ă,ofReal_pos → Ą,mul_ne_top → ą,mul_lt_top → Ć
open Filter.EventuallyEq renaming isEquivalent → 𝔇
open Finite renaming injective_iff_bijective → 𝔳
open Finset renaming sum_congr → 𝒢,sum_le_sum_of_subset_of_nonneg → 𝒥,sum_le_sum → 𝒩,mem_univ → 𝒱,range → 𝒴,disjoint_left → 𝒸,prod_pos → 𝒹,sum_sub_distrib → 𝒻,mul_sum → 𝒾,sum_nonneg → 𝒿,univ → 𝓇,sum_const → 𝓈,mem_filter → 𝓊,card_le_card → 𝓒,mem_image → 𝓓,Ico → 𝓖,dvd_prod_of_mem → 𝓗,sum_eq_single → 𝓦,filter_subset → 𝓧,card_filter_add_card_filter_not → 𝓨,abs_sum_le_sum_abs → 𝓪,sum_bij → 𝓰,sum_union → 𝓴,mem_sigma → 𝓵,prod_univ_sum → 𝓸,sum_eq_zero → 𝔀,sum_filter → 𝔄,mem_erase → 𝔍,card_univ → 𝔎,prod_inv_distrib → 𝔏,sum_add_distrib → 𝔑,card_bij → 𝔒,card_filter_le → 𝔖,sum_mul → 𝔙,mem_Ico → 𝔚,mem_Icc → 𝔛,sum_filter_add_sum_filter_not → 𝔥,sum_nonneg' → 𝔪,mem_biUnion → 𝔫,sum_insert → 𝔯,sum_empty → 𝔱,prod_bij → 𝔴,sum_range_by_parts → 𝔹,card_erase_of_mem → 𝕀,mem_image_of_mem → 𝕂,singleton_union → 𝕊,sum_range_succ → 𝕍,disjoint_right → 𝕎,sum_singleton → 𝕖,range_add_one → 𝕗,prod_le_prod' → 𝕘,prod_insert → 𝕝,mem_product → 𝕞,range_zero → 𝕤,prod_congr → 𝕥,sum_image → 𝕪,range_one → 𝕫,mem_range → 𝕬,prod_pow → 𝕰,val_eq_zero → Ē,sum_union_inter → ē,sum_sigma → Ĕ,sum_range_sub' → ĕ,sum_range_sub → Ė,sum_range_add → ė,sum_product' → Ę,sum_neg_distrib → ę,sum_erase_add → Ě,sum_comm → ě,sum_attach → Ĝ,sum_Ico_eq_sum_range → ĝ,single_le_sum → Ğ,range_eq_Ico → ğ,prod_union → Ġ,prod_pow_eq_pow_sum → ġ,prod_nonneg → Ģ,prod_le_prod → ģ,mem_union → Ĥ,mem_insert → ĥ,mem_coe → Ħ,mem_Ioc → ħ,le_sup → Ĩ,induction_on → ĩ,image_val_of_injOn → Ī,filter_subset_filter → ī,exists_ne_zero_of_sum_ne_zero → Ĭ,card_sigma → ĭ,card_range → Į,card_le_card_of_injOn → į,card_insert_of_notMem → İ,card_image_of_injective → ı,card_eq_zero → Ĳ,card_eq_sum_card_fiberwise → ĳ,card_biUnion_le → Ĵ,card_biUnion → ĵ,biUnion_insert → Ķ,Ico_disjoint_Ico_consecutive → ķ,Icc_subset_Icc_right → ĸ
open Fintype renaming piFinset → 𝓂,mem_piFinset → 𝓋,card → 𝓏,equivOfCardEq → 𝓙,card_fin → 𝓩,card_subtype → 𝓷,card_coe → 𝕣,card_perm → 𝖟,card_le_of_injective → Ā,card_congr → ā
open Function renaming Injective → 𝒦,support → 𝒵,comp_apply → 𝓺,support_div → 𝔔,uncurry → 𝔮,mem_support → 𝕆,support_subset_iff → 𝖘,support_mul → 𝖙,support_const → 𝖚,support_comp_eq → 𝖛,iterate_succ → 𝖜,iterate_one → 𝖝,HasFiniteSupport → 𝖞
open List renaming map_get_finRange → 𝓶,get_mem → 𝓾,finRange → 𝔉,mem_filter → 𝔵,toFinset_card_of_nodup → 𝔷,count_eq_length_filter → 𝔸,nodup_finRange → 𝕢,pairwise_cons → 𝕩,mem_toFinset → 𝕯,length_map → 𝕷,headD_cons → 𝕸,filter_map → 𝕹,mem_cons → 𝕼,sum_le_sum → Œ,mem_of_mem_filter → œ,filter → Ŕ,count_pos_iff → ŕ,count_filter → Ŗ,count_eq_zero → ŗ,count → Ř
open MeasureTheory renaming integral_integral_swap → 𝖁,integral_indicator → 𝖂,integral_eq_zero_of_ae → 𝖃,integral_deriv_smul_comp_Ioi → 𝖄,integral_Ici_eq_integral_Ioi → 𝖅
open Multiset renaming sort_eq → 𝓁,filter → 𝓑,pairwise_sort → 𝓔,count → 𝓼,coe_count → 𝓽,coe_eq_coe → 𝔜,replicate → 𝔡,map_congr → 𝔢,count_map → 𝔣,mem_sort → 𝔩,mem_map → 𝔭,count_add → 𝕕,toFinset_sum_count_eq → 𝖌,sum_coe → 𝖍,map_map → 𝖎,map_eq_zero → 𝖏,map_const' → 𝖐,map_coe → 𝖑,map_add → 𝖒,filter_map → 𝖓,filter_coe → 𝖔,count_replicate → 𝖕,count_eq_zero → 𝖖,count_eq_one_of_mem → 𝖗
open Nat renaming prime_of_mem_primeFactors → 𝒪,dvd_of_mem_primeFactors → 𝒬,Prime → 𝒰,cast_nonneg → 𝒳,support_factorization → 𝒷,Coprime → 𝒽,squarefree_iff_factorization_le_one → 𝓀,le_floor_iff → 𝓅,factorial_pos → 𝓆,prod_factorization_pow_eq_self → 𝓉,cast_one → 𝓌,mem_primeFactors → 𝓍,pos_of_ne_zero → 𝓘,infinite_setOfPred_prime → 𝓜,factorization_pow → 𝓥,cast_prod → 𝓯,factorization_prod → 𝓳,pos_iff_ne_zero → 𝓿,cast_add → 𝔁,sub_add_cancel → 𝔂,add_sub_cancel → 𝔃,floor_natCast → 𝔊,floor_le → 𝔗,cast_mul → 𝔘,factorization_mul → 𝔞,le_succ → 𝔦,toFinset_factors → 𝔧,primeFactors_mul → 𝔨,mul_div_cancel' → 𝔬,prime_of_mem_primeFactorsList → 𝔲,coprime_iff_gcd_eq_one → 𝕁,exists_prime_and_dvd → 𝕌,nth_mem_of_infinite → 𝕔,cast_sub → 𝕙,cast_pow → 𝕚,primeFactors_pow → 𝕟,pow_le_pow_right → 𝕠,lt_floor_add_one → 𝕡,ceil_lt_add_one → 𝕨,nth_strictMono → 𝕮,not_prime_one → 𝕲,gcd_dvd_right → 𝕳,gcd_dvd_left → 𝕶,floor_mono → 𝕻,le_of_dvd → 𝕽,le_floor → 𝕿,cast_sum → 𝖀,le_ceil → 𝖉,dvd_gcd → 𝖊,ceil_le → 𝖋
open Real renaming log → 𝒜,log_pos → 𝒞,rpow_nonneg → 𝒯,rpow_pos_of_pos → 𝒲,log_le_log → 𝒶,dist_eq → 𝓃,log_nonneg → 𝓎,tendsto_log_atTop → 𝓐,rpow_mul → 𝓛,rpow_natCast → 𝓠,rpow_le_rpow → 𝓣,norm_eq_abs → 𝓫,hasDerivAt_log → 𝓬,log_rpow → 𝓭,exp → 𝓱,rpow_le_rpow_of_exponent_le → 𝓲,rpow_one → 𝓹,log_lt_log → 𝓻,rpow_neg → 𝔈,log_div → 𝔓,log_exp → 𝔰,rpow_le_rpow_of_nonpos → 𝔶,log_le_sub_one_of_pos → 𝔾,rpow_add → 𝕃,div_rpow → 𝕄,exp_pos → 𝕏,exp_log → 𝕐,tendsto_exp_atTop → 𝕓,fourier_deriv → 𝕦,exp_one_lt_d9 → 𝕧,exp_monotone → 𝕭,log_prod → 𝕺,zero_lt_one → ĺ,zero_at_infty_fourier → Ļ,tsum_le_of_sum_range_le → ļ,tendsto_exp_atBot → Ľ,summable_nat_rpow_inv → ľ,summable_nat_pow_inv → Ŀ,rpow_sub → ŀ,rpow_def_of_pos → Ł,norm_natCast → ł,log_zero → Ń,log_pow → ń,log_mul → Ņ,hasDerivAt_exp → ņ,fourier_real_eq_integral_exp_smul → Ň,fourier_real_eq → ň,fourier_eq' → ŉ,fourier_eq → Ŋ,fourierChar_apply → ŋ,finsetProd_rpow → Ō,exp_neg → ō,continuousAt_log → Ŏ,arctan → ŏ,add_one_lt_exp → Ő,add_one_le_exp → ő
open Set renaming EqOn → 𝓮,indicator → 𝔐,Ioo_subset_Icc_self → 𝕒,mem_ofPred_eq → 𝕱,mem_Iic → 𝖆,mem_Ici → 𝖇,mem_Icc → 𝖈


/-!
The classification and asymptotic counting proof in this file are from @Cameron-Lyons, PR #210638.
Credits for the analytic prime number theorem are retained below.
We recover the sign vector and coordinate permutation uniquely, including in dimension zero, and derive the stated classification.
-/
section
/-!
# Asymptotic count of integers with a given prime-factor box isometry group

This file proves `OMA.S_mo_294407.Counting` (`OMA.S_mo_294407.Counting`) by:
1. Classifying the Euclidean isometry group `boxGroup n` of a prime-factor box via inner-product
   preservation on the Boolean hypercube, showing `boxGroup n` depends only on `signature n` and
   that `candidates G` captures the exact finite set of realizing signatures.
2. Deducing `π(x) ~ x / log x`, Mertens' reciprocal prime sum `∑_{p ≤ x} 1/p ~ log log x`,
   and Landau's theorem `π_h(Y) ~ Y (log log Y)^(h-1) / ((h-1)! log Y)` from `Chebyshev.theta ~ id`.
3. Summing over higher-exponent cofactors `v` with `signature v = rest` using dominated tails
   to obtain `sigCount a X ~ term a X` for each signature `a ∈ candidates G`.
-/

/- The analytic PNT proof is adapted from @marcusbuffett in the merged Erdős 950 proof. Its original notices are retained below. -/

-- Credit: @marcusbuffett
-- The Chebyshev asymptotic is taken from the checked Erdős 30 prime-interval proof.
/-
The proof of θ(x) ~ x (and of the weak prime number theorem it rests on, via the Wiener-Ikehara
tauberian theorem) is ported from the PrimeNumberTheoremAnd project,
  https://github.com/AlexKontorovich/PrimeNumberTheoremAnd , commit 55270df807,
by Alex Kontorovich, Terence Tao and the project's contributors, used under the Apache License 2.0.
Files used, in this order (each in its own section below):
  PrimeNumberTheoremAnd/Mathlib/Algebra/Notation/Support.lean
  PrimeNumberTheoremAnd/Mathlib/Analysis/Asymptotics/Asymptotics.lean
  PrimeNumberTheoremAnd/Mathlib/Analysis/SpecialFunctions/Log/Basic.lean
  PrimeNumberTheoremAnd/Sobolev.lean
  PrimeNumberTheoremAnd/Fourier.lean
  PrimeNumberTheoremAnd/SmoothExistence.lean
  PrimeNumberTheoremAnd/Wiener.lean (up to and including theorem WeakPNT)
  PrimeNumberTheoremAnd/Consequences.lean (only add_isLittleO'', WeakPNT', WeakPNT'',
    isLittleO_sqrt_mul_log and chebyshev_asymptotic)
Modifications: imports merged into the single import above; blueprint annotations and all
attributes (blueprint, ext, continuity, fun_prop, gcongr, norm_cast) and option settings removed,
with the call sites that relied on them adjusted (an explicit CS.ext lemma, explicit continuity
facts handed to fun_prop, an explicit monotonicity step in place of gcongr); the proofs of
second_fourier and limiting_cor_aux were rewritten so that they compile without the
backward.isDefEq.respectTransparency option; four unproved and unused lemmas of Wiener.lean
(prelim_decay_2, prelim_decay_3, decay_alt and the definition AbsolutelyContinuous) were deleted.
-/
-- Ported from PrimeNumberTheoremAnd: Mathlib/Algebra/Notation/Support.lean, Mathlib/Analysis/Asymptotics/Asymptotics.lean, Mathlib/Analysis/SpecialFunctions/Log/Basic.lean
section PNTX_Base

namespace Function

variable {α : Type*} [Zero α]

theorem support_id : support (id : α → α) = {0}ᶜ := by
  ext; simp

theorem support_id' {α : Type*} [Zero α] : support (fun x : α ↦ x) = {0}ᶜ :=
  support_id

end Function


open Filter Topology

namespace Asymptotics

variable {α : Type*} {β : Type*} {E : Type*} {F : Type*} {G : Type*} {E' : Type*}
  {F' : Type*} {G' : Type*} {E'' : Type*} {F'' : Type*} {G'' : Type*} {R : Type*}
  {R' : Type*} {𝕜 : Type*} {𝕜' : Type*}

variable [Norm E] [Norm F] [Norm G]

variable [SeminormedAddCommGroup E'] [SeminormedAddCommGroup F'] [SeminormedAddCommGroup G']
  [NormedAddCommGroup E''] [NormedAddCommGroup F''] [NormedAddCommGroup G''] [SeminormedRing R]
  [SeminormedRing R']


theorem _root_.Filter.Eventually.natCast {f : ℝ → Prop} (hf : ∀ᶠ x in atTop, f x) :
    ∀ᶠ n : ℕ in atTop, f n :=
  tendsto_natCast_atTop_atTop.eventually hf

theorem IsBigO.natCast {f g : ℝ → E} (h : f =O[atTop] g) :
    (fun n : ℕ => f n) =O[atTop] fun n : ℕ => g n :=
  h.comp_tendsto tendsto_natCast_atTop_atTop

end Asymptotics


open Filter Real

/-- log^b x / x^a goes to zero at infinity if a is positive. -/
theorem Real.tendsto_pow_log_div_pow_atTop (a : ℝ) (b : ℝ) (ha : 0 < a) :
    Filter.Tendsto (fun x ↦ log x ^ b / x^a) Filter.atTop (nhds 0) := by
  apply Asymptotics.isLittleO_iff_tendsto' _|>.mp <| isLittleO_log_rpow_rpow_atTop _ ha
  filter_upwards [eventually_gt_atTop 0] with x hx
  intro h
  rw [rpow_eq_zero hx.le ha.ne.symm] at h
  exfalso
  linarith

end PNTX_Base

-- Ported from PrimeNumberTheoremAnd: Sobolev.lean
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
  h4 : toFun ≤ 𝔐             (Set.Ioo (-2) (2)) 1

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
      · refine (norm_add_le _ _).trans ?_ ; apply add_le_add <;> simp only [Ċ               ,
        Ĉ                 , norm_real, norm_eq_abs] <;> gcongr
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

-- Ported from PrimeNumberTheoremAnd: Fourier.lean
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
  simp [f.hf, l1, add_mul, 𝕦                  f.hf' l5 f.hf'', 𝕦                  f.hf l4 f.hf']
  field_simp [pi_ne_zero] ; ring_nf ; simp

@[simp] lemma deriv_ofReal : deriv ofReal = fun _ => 1 := by
  ext x ; exact ((hasDerivAt_id x).ofReal_comp).deriv

end PNTX_Fourier

-- Ported from PrimeNumberTheoremAnd: SmoothExistence.lean
section PNTX_Smooth

open MeasureTheory Set Real
open scoped ContDiff

lemma smooth_urysohn_support_Ioo {a b c d : ℝ} (h1 : a < b) (h3 : c < d) :
    ∃ Ψ : ℝ → ℝ, (ContDiff ℝ ∞ Ψ) ∧ (HasCompactSupport Ψ) ∧
    𝔐             (Set.Icc b c) 1 ≤ Ψ ∧ Ψ ≤ 𝔐             (Set.Ioo a d) 1 ∧
    (𝒵                Ψ = Set.Ioo a d) := by
  have := exists_contMDiff_zero_iff_one_iff_of_isClosed (n := ⊤)
    (modelWithCornersSelf ℝ ℝ) (s := Set.Iic a ∪ Set.Ici d) (t := Set.Icc b c)
    (IsClosed.union isClosed_Iic isClosed_Ici) isClosed_Icc
    (by
      simp_rw [Set.disjoint_union_left, Set.disjoint_iff, Set.subset_def,
        Set.mem_inter_iff, 𝖆          , 𝖈          , Set.mem_empty_iff_false,
        and_imp, imp_false, not_le, 𝖇          ]
      constructor <;> intros <;> linarith)
  obtain ⟨Ψ, hΨSmooth, hΨrange, hΨ0, hΨ1⟩ := this
  simp only [Set.mem_union, 𝖆          , 𝖇          , 𝖈          ] at *
  use Ψ
  simp only [range_subset_iff, mem_Icc] at hΨrange
  refine ⟨ContMDiff.contDiff hΨSmooth, ?_, ?_, ?_, ?_⟩
  · apply HasCompactSupport.of_support_subset_isCompact (K := Set.Icc a d) isCompact_Icc
    simp only [𝖘                          , ne_eq, mem_Icc, ← hΨ0, not_or]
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
    simp only [𝕆                   , ne_eq, mem_Ioo, ← hΨ0, not_or, not_le]



lemma SmoothExistence :
    ∃ (ν : ℝ → ℝ), (ContDiff ℝ ∞ ν) ∧ (∀ x, 0 ≤ ν x) ∧
    ν.support ⊆ Icc (1 / 2) 2 ∧ ∫ x in Ici 0, ν x / x = 1 := by
  suffices h : ∃ (ν : ℝ → ℝ), (ContDiff ℝ ∞ ν) ∧ (∀ x, 0 ≤ ν x) ∧
      ν.support ⊆ Set.Icc (1 / 2) 2 ∧ 0 < ∫ x in Set.Ici 0, ν x / x by
    obtain ⟨ν, hν, hνnonneg, hνsupp, hνpos⟩ := h
    let c := (∫ x in Ici 0, ν x / x)
    use fun y ↦ ν y / c
    refine ⟨hν.div_const c, fun y ↦ div_nonneg (hνnonneg y) (le_of_lt hνpos), ?_, ?_⟩
    · rw [𝔔                   , 𝖚                      (ne_of_lt hνpos).symm, inter_univ]
      convert hνsupp
    · simp only [div_right_comm _ c _, integral_div c, div_self <| ne_of_gt hνpos, c]
  have := smooth_urysohn_support_Ioo (a := 1 / 2) (b := 1) (c := 3 / 2) (d := 2)
    (by linarith) (by linarith)
  obtain ⟨ν, hνContDiff, _, hν0, hν1, hνSupport⟩ := this
  use ν, hνContDiff
  unfold indicator at hν0 hν1
  simp only [mem_Icc, Pi.one_apply, Pi.le_def, mem_Ioo] at hν0 hν1
  simp only [hνSupport, subset_def, mem_Ioo, mem_Icc, and_imp]
  split_ands
  · exact fun x ↦ le_trans (by simp [apply_ite]) (hν0 x)
  · exact fun y hy hy' ↦ ⟨by linarith, by linarith⟩
  · rw [integral_pos_iff_support_of_nonneg]
    · simp only [𝔔                   , measurableSet_Ici, Measure.restrict_apply',
        hνSupport, Function.support_id']
      have : (Ioo (1 / 2 : ℝ) 2 ∩ {0}ᶜ ∩ Ici 0) = Ioo (1 / 2) 2 := by
        ext x
        simp only [one_div, mem_inter_iff, mem_Ioo, mem_compl_iff, mem_singleton_iff, mem_Ici]
        bound
      simp only [this, volume_Ioo, Ą                 , sub_pos, gt_iff_lt]
      linarith
    · simp_rw [Pi.le_def, Pi.zero_apply]
      intro y
      by_cases h : y ∈ 𝒵                ν
      · apply div_nonneg <| le_trans (by simp [apply_ite]) (hν0 y)
        rw [hνSupport, mem_Ioo] at h
        linarith [h.left]
      · simp only [𝕆                   , ne_eq, not_not] at h
        simp [h]
    · have : (fun x ↦ ν x / x).support ⊆ Icc (1 / 2) 2 := by
        rw [𝔔                   , hνSupport]
        exact (inter_subset_left).trans Ioo_subset_Icc_self
      apply (integrableOn_iff_integrable_of_support_subset this).mp
      apply ContinuousOn.integrableOn_compact isCompact_Icc
      apply hνContDiff.continuous.continuousOn.div continuousOn_id ?_
      simp only [mem_Icc, ne_eq, and_imp, id_eq]
      intros; linarith

end PNTX_Smooth

-- Ported from PrimeNumberTheoremAnd: Wiener.lean (up to and including theorem WeakPNT)
section PNTX_Wiener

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
  simp_rw [ă                                       , ← norm_toNNReal]
  norm_cast
  apply Summable.toNNReal
  convert hf σ' hσ with i
  simp [nterm_eq_norm_term]

instance instMeasurableSpace : MeasurableSpace Circle :=
  inferInstanceAs <| MeasurableSpace <| Subtype _
instance instBorelSpace : BorelSpace Circle :=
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
      have l1 : 0 < (n : ℝ) := by simpa using 𝓿.mpr                   hn
      have l2 : (x : ℂ) ≠ 0 := by simp [hx.ne.symm]
      have l3 : (n : ℂ) ≠ 0 := by simp [hn]
      rw [Ł                    l1, 𝓚                           l2, 𝓚                           l3]
      push_cast
      simp_rw [← č              ]
      congr 1
      rw [first_fourier_aux2a, 𝔓            l1.ne.symm hx.ne.symm]
      push_cast
      rw [𝕛                  hx.le]
      ring
    _ = _ := by simp ; group

lemma first_fourier (hf : ∀ (σ' : ℝ), 1 < σ' → Summable (nterm f σ'))
    (hsupp : Integrable ψ) (hx : 0 < x) (hσ : 1 < σ') :
    ∑' n : ℕ, term f σ' n * (𝓕 (ψ : ℝ → ℂ) (1 / (2 * π) * log (n / x))) =
    ∫ t : ℝ, LSeries f (σ' + t * I) * ψ t * x ^ (t * I) := by

  calc
    _ = ∑' n, term f σ' n * ∫ (v : ℝ), 𝐞 (-(v * ((1 : ℝ) /
        ((2 : ℝ) * π) * 𝒜        (n / x)))) • ψ v := by
      simp only [Ŋ              ]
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
            simp [Ă                     , enorm_eq_nnnorm]
          _ ≠ ⊤ := ą                  (hf_coe1 hf hσ)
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
    Integrable (𝔮                fun (u : ℝ) (a : ℝ) ↦ ((rexp (-u * (σ' - 1))) : ℂ) •
    (𝐞 (Multiplicative.ofAdd (-(a * (u / (2 * π))))) : ℂ) • ψ a) ν := by
  intro ν
  constructor
  · apply Measurable.aestronglyMeasurable
    -- `Multiplicative.ofAdd x` is definitionally `x`; unfold it by `change` since `fun_prop`
    -- does not see through it.
    change Measurable (𝔮                fun (u : ℝ) (a : ℝ) ↦ ((rexp (-u * (σ' - 1))) : ℂ) •
      (𝐞 (-(a * (u / (2 * π)))) : ℂ) • ψ a)
    simp only [neg_mul, ofReal_exp, ofReal_neg, ofReal_mul, ofReal_sub, ofReal_one, smul_eq_mul]
    fun_prop
  · let f1 : ℝ → ENNReal := fun a1 ↦ ‖cexp (-(↑a1 * (↑σ' - 1)))‖ₑ
    let f2 : ℝ → ENNReal := fun a2 ↦ ‖ψ a2‖ₑ
    suffices ∫⁻ (a : ℝ × ℝ), f1 a.1 * f2 a.2 ∂ν < ⊤ by
      simpa [hasFiniteIntegral_iff_enorm, enorm_eq_nnnorm, 𝔮               ]
    refine (lintegral_prod_mul ?_ ?_).trans_lt ?_ <;> try fun_prop
    exact Ć                  (second_fourier_integrable_aux1a hσ).2 hsupp.2

lemma second_fourier_integrable_aux2 (hσ : 1 < σ') :
    IntegrableOn (fun (u : ℝ) ↦ cexp ((1 - ↑σ' - ↑t * I) * ↑u)) (Ioi (-𝒜        x)) := by
  refine (integrable_norm_iff (Measurable.aestronglyMeasurable <| by fun_prop)).mp ?_
  suffices IntegrableOn (fun a ↦ rexp (-(σ' - 1) * a)) (Ioi (-x.log)) _ by simpa [𝔅               ]
  apply exp_neg_integrableOn_Ioi
  linarith

lemma second_fourier_aux (hx : 0 < x) :
    -(cexp (-((1 - ↑σ' - ↑t * I) * ↑(𝒜        x))) / (1 - ↑σ' - ↑t * I)) =
    ↑(x ^ (σ' - 1)) * (↑σ' + ↑t * I - 1)⁻¹ * ↑x ^ (↑t * I) := by
  calc
    _ = cexp (↑(𝒜        x) * ((↑σ' - 1) + ↑t * I)) * (↑σ' + ↑t * I - 1)⁻¹ := by
      rw [← div_neg]; ring_nf
    _ = (x ^ ((↑σ' - 1) + ↑t * I)) * (↑σ' + ↑t * I - 1)⁻¹ := by
      rw [𝓚                           (ofReal_ne_zero.mpr (ne_of_gt hx)), 𝕛                  hx.le]
    _ = (x ^ ((σ' : ℂ) - 1)) * (x ^ (↑t * I)) * (↑σ' + ↑t * I - 1)⁻¹ := by
      rw [ď                _ _ (ofReal_ne_zero.mpr (ne_of_gt hx))]
    _ = _ := by rw [ofReal_cpow hx.le]; push_cast; ring

lemma second_fourier (hcont : Measurable ψ) (hsupp : Integrable ψ)
    {x σ' : ℝ} (hx : 0 < x) (hσ : 1 < σ') :
    ∫ u in Ici (-log x), 𝓱        (-u * (σ' - 1)) * 𝓕 (ψ : ℝ → ℂ) (u / (2 * π)) =
    (x^(σ' - 1) : ℝ) * ∫ t, (1 / (σ' + t * I - 1)) * ψ t * x^(t * I) ∂ volume := by

  conv in ↑(rexp _) * _ => { rw [ň                   , ← smul_eq_mul, ← integral_smul] }
  rw [𝖁                                   ]
  swap
  · exact second_fourier_integrable_aux1 hcont hsupp hσ
  rw [← integral_const_mul]
  congr 1; ext t
  simp only [Circle.smul_def, ŋ                     , smul_eq_mul]
  rw [fun (a b d : ℂ) ↦ show a * (b * (ψ t) * d) = (a * b * d) * ψ t by ring]
  simp_rw [← mul_assoc]
  rw [integral_mul_const]
  congr 1
  push_cast
  simp_rw [← Ď              ]
  have (u : ℝ) :
      -↑u * (↑σ' - 1) + 2 * ↑π * -(↑t * (↑u / (2 * ↑π))) * I = (1 - σ' - t * I) * u := calc
    _ = -↑u * (↑σ' - 1) + (2 * ↑π) / (2 * ↑π) * -(↑t * ↑u) * I := by ring
    _ = -↑u * (↑σ' - 1) + 1 * -(↑t * ↑u) * I := by rw [div_self (by norm_num)]
    _ = _ := by ring
  simp_rw [this]
  let c : ℂ := (1 - ↑σ' - ↑t * I)
  have : c ≠ 0 := by simp [Č              , c, sub_ne_zero.mpr hσ.ne]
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
    suffices Tendsto (· * (1 - σ')) atTop atBot by simpa [𝔅               , mul_comm (1 - σ'), c]
    exact Tendsto.atTop_mul_const_of_neg (by linarith) fun ⦃s⦄ h ↦ h
  rw [integral_Ici_eq_integral_Ioi,
    integral_Ioi_of_hasDerivAt_of_tendsto' hderiv (second_fourier_integrable_aux2 hσ) hf]
  simpa [f, f'] using second_fourier_aux hx



lemma one_add_sq_pos (u : ℝ) : 0 < 1 + u ^ 2 := zero_lt_one.trans_le (by simpa using sq_nonneg u)

lemma decay_bounds_key (f : W21) (u : ℝ) : ‖𝓕 (f : ℝ → ℂ) u‖ ≤ ‖f‖ * (1 + u ^ 2)⁻¹ := by
  have l1 : 0 < 1 + u ^ 2 := one_add_sq_pos _
  have l2 : 1 + u ^ 2 = ‖(1 : ℂ) + u ^ 2‖ := by
    norm_cast ; simp only [𝓫               , abs_eq_self.2 l1.le]
  have l3 : ‖1 / ((4 : ℂ) * ↑π ^ 2)‖ ≤ (4 * π ^ 2)⁻¹ := by simp
  have key := fourierIntegral_self_add_deriv_deriv f u
  simp only [𝖜                     _ 1, 𝖝                   , 𝓺                  ] at key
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
        ĉ                                (𝓘                  h)]
  exact continuous_tsum l1 hf (fun n x => le_of_eq (l2 n x))

-- Here compact support is used but perhaps it is not necessary
lemma limiting_fourier_aux (hG' : 𝓮        G (fun s ↦ LSeries f s - A / (s - 1)) {s | 1 < s.re})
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
    intro h ; have := congr_arg ć          h ; simp at this ; linarith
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

def cumsum [AddCommMonoid E] (u : ℕ → E) (n : ℕ) : E := ∑ i ∈ 𝒴            n, u i

def nabla [Sub E] (u : α → E) (n : α) : E := u (n + 1) - u n

/- `nnabla` is the backward difference `u n - u (n+1)`; kept alongside `nabla`
   for summation-by-parts identities that prefer that orientation. -/
def nnabla [Sub E] (u : α → E) (n : α) : E := u n - u (n + 1)

def shift (u : α → E) (n : α) : E := u (n + 1)

@[simp] lemma cumsum_zero [AddCommMonoid E] {u : ℕ → E} : cumsum u 0 = 0 := by simp [cumsum]

lemma cumsum_succ [AddCommMonoid E] {u : ℕ → E} (n : ℕ) :
    cumsum u (n + 1) = cumsum u n + u n := by
  simp [cumsum, 𝕍                    ]

@[simp] lemma nabla_cumsum [AddCommGroup E] {u : ℕ → E} : nabla (cumsum u) = u := by
  ext n ; simp [nabla, cumsum, 𝕗                   ]

lemma neg_cumsum [AddCommGroup E] {u : ℕ → E} : -(cumsum u) = cumsum (-u) :=
  funext (fun n => by simp [cumsum])

lemma cumsum_nonneg {u : ℕ → ℝ} (hu : 0 ≤ u) : 0 ≤ cumsum u :=
  fun _ => 𝒿                 (fun i _ => hu i)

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

lemma Finset.sum_shift_front {E : Type*} [Ring E] {u : ℕ → E} {n : ℕ} :
    cumsum u (n + 1) = u 0 + cumsum (shift u) n := by
  simp_rw [add_comm n, cumsum, sum_range_add, sum_range_one, add_comm 1] ; rfl

lemma Finset.sum_shift_back {E : Type*} [Ring E] {u : ℕ → E} {n : ℕ} :
    cumsum u (n + 1) = cumsum u n + u n := by
  simp [cumsum, 𝕗                   , add_comm]

lemma summation_by_parts {E : Type*} [Ring E] {a A b : ℕ → E} (ha : a = nabla A) {n : ℕ} :
    cumsum (a * b) (n + 1) = A (n + 1) * b n - A 0 * b 0 -
    cumsum (shift A * fun i => (b (i + 1) - b i)) n := by
  have l1 : ∑ x ∈ 𝒴            (n + 1), A (x + 1) * b x = ∑ x ∈ 𝒴            n,
      A (x + 1) * b x + A (n + 1) * b n :=
    Finset.sum_shift_back
  have l2 : ∑ x ∈ 𝒴            (n + 1), A x * b x = A 0 * b 0 + ∑ x ∈ 𝒴            n,
      A (x + 1) * b (x + 1) :=
    Finset.sum_shift_front
  simp only [cumsum, ha, Pi.mul_apply, nabla, sub_mul, 𝒻                     , l1, l2, shift,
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

lemma Filter.EventuallyEq.summable {u v : ℕ → ℝ} (h : u =ᶠ[atTop] v) (hu : Summable v) :
    Summable u :=
  summable_of_isBigO_nat hu h.isBigO

lemma summable_congr_ae {u v : ℕ → ℝ} (huv : u =ᶠ[atTop] v) : Summable u ↔ Summable v := by
  constructor <;> intro h <;> simp [huv.summable, huv.symm.summable, h]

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
    ext n ; simp_rw [cumsum, add_comm _ N, ė                   ] ; ring
  rw [← summable_nat_add_iff N, summable_iff_bounded (fun n => hu _ <| Nat.le_add_left N n), e2]
  simp_rw [sub_eq_add_neg, BoundedAtFilter.add_const, BoundedAtFilter.comp_add]

lemma bounded_of_shift {u : ℕ → ℝ} (h : BoundedAtFilter atTop (shift u)) :
    BoundedAtFilter atTop u := by
  simp only [BoundedAtFilter, isBigO_iff, eventually_atTop] at h ⊢
  obtain ⟨C, N, hC⟩ := h
  refine ⟨C, N + 1, fun n hn => ?_⟩
  simp only [shift] at hC
  have r1 : n - 1 ≥ N := Nat.le_sub_one_of_lt hn
  have r2 : n - 1 + 1 = n := 𝔂                  (by omega)
  simpa [r2] using hC (n - 1) r1

lemma dirichlet_test' {a b : ℕ → ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hAb : BoundedAtFilter atTop (shift (cumsum a) * b)) (hbb : ∀ᶠ n in atTop, b (n + 1) ≤ b n)
    (h : Summable (shift (cumsum a) * nnabla b)) : Summable (a * b) := by
  have l1 : ∀ᶠ n in atTop, 0 ≤ (shift (cumsum a) * nnabla b) n := by
    filter_upwards [hbb] with n hb
    exact mul_nonneg (by simpa [shift] using! 𝔪                  ha) (sub_nonneg.mpr hb)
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
    exact (summable_congr_ae this).mpr <| (Ŀ.mpr                         one_lt_two).mul_right _
  have l5 : ∀ᶠ k in atTop, v (2 ^ k) = u (2 ^ k) :=
    l3.comp_tendsto <| tendsto_pow_atTop_atTop_of_one_lt Nat.le.refl
  filter_upwards [l5, l8] with k l5 l8
  simp only [l5, mul_inv_rev, 𝕚           , Nat.cast_ofNat, log_pow, u]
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
  simpa [abs_eq_self.mpr l2, abs_eq_self.mpr l3, ń           ] using
    𝒶               (by linarith) l1

lemma isBigO_log_mul_add {a : ℝ} (ha : 0 < a) (b : ℝ) :
    𝒜        =O[atTop] (fun x => 𝒜        (a * x + b)) := by
  convert! (log_mul_add_isBigO_log (b := -b / a) (inv_pos.mpr ha)).comp_tendsto
    (tendsto_mul_add_atTop (b := b) ha) using 1
  ext x
  simp only [𝓺                  ]
  congr
  field_simp
  simp

lemma log_isbigo_log_div {d : ℝ} (hb : 0 < d) :
    (fun n ↦ 𝒜        n) =O[atTop] (fun n ↦ 𝒜        (n / d)) := by
  convert isBigO_log_mul_add (inv_pos.mpr hb) 0 using 1; simp only [add_zero]; field_simp

lemma Asymptotics.IsBigO.add_isLittleO_right {f g : ℝ → ℝ} (h : g =o[atTop] f) :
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

lemma Asymptotics.IsBigO.sq {α : Type*} [Preorder α] {f g : α → ℝ} (h : f =O[atTop] g) :
    (fun n ↦ f n ^ 2) =O[atTop] (fun n => g n ^ 2) := by
  simpa [pow_two] using h.mul h

lemma log_sq_isbigo_mul {a b : ℝ} (hb : 0 < b) :
    (fun x ↦ 𝒜        x ^ 2) =O[atTop] (fun x ↦ a + 𝒜        (x / b) ^ 2) := by
  apply (log_isbigo_log_div hb).sq.trans ; simp_rw [add_comm a]
  refine IsBigO.add_isLittleO_right <| isLittleO_const_of_tendsto_atTop _ ?_
  exact (tendsto_pow_atTop two_ne_zero).comp <|
    tendsto_log_atTop.comp <| tendsto_id.atTop_div_const hb

theorem log_add_div_isBigO_log (a : ℝ) {b : ℝ} (hb : 0 < b) :
    (fun x ↦ 𝒜        ((x + a) / b)) =O[atTop] fun x ↦ 𝒜        x := by
  convert log_mul_add_isBigO_log (inv_pos.mpr hb) (a / b) using 3 ; ring

lemma log_add_one_sub_log_le {x : ℝ} (hx : 0 < x) : nabla 𝒜        x ≤ x⁻¹ := by
  have l1 : ContinuousOn 𝒜        (Icc x (x + 1)) := by
    apply continuousOn_log.mono ; intro t ⟨h1, _⟩ ; simp ; linarith
  have l2 t (ht : t ∈ Ioo x (x + 1)) : HasDerivAt 𝒜        t⁻¹ t :=
    𝓬                   (by linarith [ht.1])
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
  have l3 := (log_add_div_isBigO_log 1 hb).sq
  have l4 : (fun x => 𝒜        ((x + 1) / b) + 𝒜        (x / b)) =O[atTop] 𝒜        := by
    simpa using (log_add_div_isBigO_log _ hb).add (log_add_div_isBigO_log 0 hb)
  have e2 : (fun x : ℝ => x * (𝒜        x * (1 / x))) =ᶠ[atTop] 𝒜        := by
    filter_upwards [eventually_ge_atTop 1] with x hx using by field_simp
  have l5 : (fun n ↦ n * (𝒜        n * (1 / n))) =O[atTop] (fun n ↦ (𝒜        n) ^ 2) :=
    e2.trans_isBigO
      (by simpa using! (isLittleO_mul_add_sq 1 0).isBigO.comp_tendsto 𝓐                     )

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
  𝓐.eventually                      (eventually_gt_atTop a)

/-- Should this be a gcongr lemma? -/
theorem norm_lt_norm_of_nonneg (x y : ℝ) (hx : 0 ≤ x) (hxy : x ≤ y) :
    ‖x‖ ≤ ‖y‖ := by
  simp_rw [𝓫               ]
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
      gcongr <;> simp [𝓎              , *]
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
  rw [𝓫               , abs_eq_self.mpr (l1 n)]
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
    convert (nnabla_bound C hx).natCast ; simp [nnabla, a]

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
    have e3 := 𝔦           n
    gcongr
    refine div_nonneg (𝓎               e2) (by norm_num [pi_nonneg])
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
    refine mul_le_mul ?_ (hC _) (norm_nonneg _) (div_nonneg (norm_nonneg _) (𝒳               _))
    by_cases h : n = 0 <;> simp only [nterm, h, ↓reduceIte, CharP.cast_eq_zero, div_zero, le_refl]
    have : 1 ≤ (n : ℝ) := by simpa using! 𝓿.mpr                   h
    refine div_le_div₀ (norm_nonneg _) le_rfl (by simpa [𝓿                  ]) ?_
    simpa using 𝓲                                this hσ'.le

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
        have := 𝕭                 this
        apply this.trans
        have l1 : σ' - 1 ≤ 1 := by linarith
        have : 0 ≤ 𝒜        x := 𝓎               hx
        have := mul_le_mul_of_nonneg_left l1 this
        refine (𝕭                 this).trans ?_
        have hxabs : |x| = x := abs_of_nonneg (zero_le_one.trans hx)
        calc
          𝓱        (𝒜        x * 1) = |x| := by
            simpa [mul_one, hxabs] using (𝕐            (zero_lt_one.trans_le hx))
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
    · have : v ∉ 𝒵                ψ := fun a ↦ h (subset_tsupport ψ a)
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
    (hG' : 𝓮        G (fun s ↦ LSeries f s - A / (s - 1)) {s | 1 < s.re})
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
    rw [𝓚                           (ofReal_ne_zero.mpr hx), ofReal_log hx'] ; ring_nf

  have l2 : ∀ᶠ x : ℝ in atTop, ∫ t, f t * x ^ (t * I) = ∫ t, f t * exp (log x * t * I) := by
    filter_upwards [l1] with x hx
    refine integral_congr_ae (Eventually.of_forall (fun x => by simp [hx]))

  simp_rw [tendsto_congr' l2]
  convert_to Tendsto (fun x => 𝓕 f (-𝒜        x / (2 * π))) atTop (𝓝 0)
  · ext x
    rw [Ň                                     ]
    congr 1; ext t
    rw [smul_eq_mul, mul_comm (f t)]
    congr 2
    push_cast
    field_simp
  refine (Ļ                          f).comp <| Tendsto.mono_right ?_ _root_.atBot_le_cocompact
  exact (tendsto_neg_atBot_iff.mpr tendsto_log_atTop).atBot_mul_const (inv_pos.mpr two_pi_pos)

lemma limiting_cor (ψ : CS 2 ℂ) (hf : ∀ (σ' : ℝ), 1 < σ' → Summable (nterm f σ')) (hcheby : cheby f)
    (hG : ContinuousOn G {s | 1 ≤ s.re})
    (hG' : 𝓮        G (fun s ↦ LSeries f s - A / (s - 1)) {s | 1 < s.re}) :
    Tendsto (fun x : ℝ ↦ ∑' n, f n / n * 𝓕 (ψ : ℝ → ℂ) (1 / (2 * π) * log (n / x)) -
      A * ∫ u in Set.Ici (-log x), 𝓕 (ψ : ℝ → ℂ) (u / (2 * π))) atTop (𝓝 0) := by

  apply limiting_cor_aux.congr'
  filter_upwards [eventually_ge_atTop 1] with x hx using
    limiting_fourier hcheby hG hG' hf ψ hx |>.symm





lemma smooth_urysohn (a b c d : ℝ) (h1 : a < b) (h3 : c < d) : ∃ Ψ : ℝ → ℝ,
    (ContDiff ℝ ∞ Ψ) ∧ (HasCompactSupport Ψ) ∧
      𝔐             (Set.Icc b c) 1 ≤ Ψ ∧ Ψ ≤ 𝔐             (Set.Ioo a d) 1 := by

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
  have l5 : HasDerivAt (fun t : ℝ => log t) t⁻¹ t := 𝓬                   ht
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
    zero_div, Ń            , mul_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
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
    ∑ i ∈ 𝒴            n, f i * g i ≤ g (n - 1) * (C * n) + (C * (↑(n - 1 - 1) + 1) * g 0
      - C * (↑(n - 1 - 1) + 1) * g (n - 1) -
    ((n - 1 - 1) • (C * g 0) - ∑ x ∈ 𝒴            (n - 1 - 1), C * g (x + 1))) := by

  have l1 (n : ℕ) :
      (g n - g (n + 1)) * ∑ i ∈ 𝒴            (n + 1), f i ≤ (g n - g (n + 1)) * (C * (n + 1)) := by
    apply mul_le_mul le_rfl (by simpa using! hf' (n + 1)) (𝔪                  hf) ?_
    simp only [sub_nonneg] ; apply hg' ; simp
  have l2 (x : ℕ) : C * (↑(x + 1) + 1) - C * (↑x + 1) = C := by simp ; ring
  have l3 (n : ℕ) : 0 ≤ cumsum f n := 𝔪                  hf

  convert_to ∑ i ∈ 𝒴            n, (g i) • (f i) ≤ _
  · simp [mul_comm]
  rw [𝔹                        , sub_eq_add_neg, ← ę                     ]
  simp_rw [← neg_smul, neg_sub, smul_eq_mul]
  apply _root_.add_le_add
  · exact mul_le_mul le_rfl (hf' n) (l3 n) (hg _)
  · apply 𝒩                 (fun n _ => l1 n) |>.trans
    convert_to! ∑ i ∈ 𝒴            (n - 1), (C * (↑i + 1)) • (g i - g (i + 1)) ≤ _
    · congr ; ext i ; simp ; ring
    rw [𝔹                        ]
    simp_rw [ĕ                    , l2, smul_sub, smul_eq_mul, 𝒻                     ,
      𝓈               , Į                ]
    apply le_of_eq ; ring_nf

lemma sum_range_succ (a : ℕ → ℝ) (n : ℕ) :
    ∑ i ∈ 𝒴            n, a (i + 1) = (∑ i ∈ 𝒴            (n + 1), a i) - a 0 := by
  have := Ė                    a n
  rw [𝒻                     , sub_eq_iff_eq_add] at this
  rw [𝕍                    , this] ; ring

lemma cancel_aux' {C : ℝ} {f g : ℕ → ℝ} (hf : 0 ≤ f) (hg : 0 ≤ g)
    (hf' : ∀ n, cumsum f n ≤ C * n) (hg' : Antitone g) (n : ℕ) :
    ∑ i ∈ 𝒴            n, f i * g i ≤
        C * n * g (n - 1)
      + C * cumsum g (n - 1 - 1 + 1)
      - C * (↑(n - 1 - 1) + 1) * g (n - 1)
      := by
  have := cancel_aux hf hg hf' hg' n
  simp only [nsmul_eq_mul, ← 𝒾             , sum_range_succ] at this
  convert this using 1 ; unfold cumsum ; ring

lemma cancel_main' {C : ℝ} {f g : ℕ → ℝ} (hf : 0 ≤ f) (hf0 : f 0 = 0) (hg : 0 ≤ g)
    (hf' : ∀ n, cumsum f n ≤ C * n) (hg' : Antitone g) (n : ℕ) :
    cumsum (f * g) n ≤ C * cumsum g n := by
  match n with
  | 0 => simp [cumsum]
  | 1 => specialize hg 0 ; specialize hf' 1 ; simp only [cumsum, 𝕫               ,
    𝕖                   , hf0, 𝓌           , mul_one, Pi.zero_apply, Pi.mul_apply, zero_mul,
    ge_iff_le] at hf' hg ⊢ ; positivity
  | n + 2 => convert! cancel_aux' hf hg hf' hg' (n + 2) using 1 ; simp [cumsum_succ] ; ring

theorem sum_le_integral {x₀ : ℝ} {f : ℝ → ℝ} {n : ℕ} (hf : AntitoneOn f (Ioc x₀ (x₀ + n)))
    (hfi : IntegrableOn f (Icc x₀ (x₀ + n))) :
    (∑ i ∈ 𝒴            n, f (x₀ + ↑(i + 1))) ≤ ∫ x in x₀..x₀ + n, f x := by

  cases n with simp only [𝔁           , 𝓌           , CharP.cast_eq_zero, add_zero,
      lt_self_iff_false, not_false_eq_true,
    Ioc_eq_empty, 𝕤                , 𝔁           , 𝓌           , 𝔱               ,
    intervalIntegral.integral_same, le_refl] at hf ⊢
  | succ n =>
  have : 𝒴            (n + 1) = {0} ∪ 𝓖          1 (n + 1) := by
    ext i ; by_cases hi : i = 0 <;> simp [hi] ; omega
  simp only [this, 𝕊                     , 𝔚             , nonpos_iff_eq_zero, one_ne_zero,
    lt_add_iff_pos_left, add_pos_iff, zero_lt_one, or_true, and_true, not_false_eq_true,
    𝔯                , CharP.cast_eq_zero, zero_add, ge_iff_le]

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

  simp only [𝔁           , 𝓌           , intervalIntegral.integral_comp_add_left] at l3
  convert! _root_.add_le_add l1 l3

  have := @intervalIntegral.integral_comp_mul_add ℝ _ _ 1 (n + 1) 1 f one_ne_zero x₀
  rw [intervalIntegral.integral_add_adjacent_intervals]
  · exact l4
  · apply IntegrableOn.intervalIntegrable
    simp only [add_le_add_iff_left, le_add_iff_nonneg_left, 𝒳              , uIcc_of_le]
    apply hfi.mono_set
    apply Icc_subset_Icc
    · linarith
    · simp

lemma hh_integrable_aux (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) :
    (IntegrableOn (fun t ↦ a * hh b (t / c)) (Ici 0)) ∧
    (∫ (t : ℝ) in Ioi 0, a * hh b (t / c) = a * c / b * π) := by

  rw [integrableOn_Ici_iff_integrableOn_Ioi]
  simp only [hh]

  let g (x : ℝ) := (a * c / b) * ŏ           (b * log (x / c))
  let g₀ (x : ℝ) := if x = 0 then ((a * c / b) * (- (π / 2))) else g x
  let g' (x : ℝ) := a * (x / c * (1 + (b * 𝒜        (x / c)) ^ 2))⁻¹

  have l3 (x) (hx : 0 < x) : HasDerivAt 𝒜        x⁻¹ x := by apply 𝓬                   (by linarith)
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

  apply ļ                            (fun n => by positivity) ; intro n
  convert_to! ∑ i ∈ 𝒴            n, ‖f i‖ * ggg i ≤ _
  · congr ; ext i
    by_cases hi : i = 0
    · simp [hi, hf0]
    · simp only [gg, hi, ↓reduceIte, ggg]
      field_simp

  apply cancel_main' (fun _ => norm_nonneg _) (by simp [hf0]) l1 hf l2 n |>.trans
  gcongr ; simp only [cumsum, gg_of_hh l0, one_div, mul_inv_rev, ggg]

  by_cases hn : n = 0
  · simp only [hn, 𝕤                , 𝔱               ] ; positivity
  replace hn : 0 < n := by omega
  have : 𝒴            n = {0} ∪ 𝓖          1 n := by
    ext i ; simp ; by_cases hi : i = 0 <;> simp [hi, hn] ; omega
  simp only [this, 𝕊                     , 𝔚             , nonpos_iff_eq_zero, one_ne_zero,
    false_and, not_false_eq_true, 𝔯                , ↓reduceIte, add_le_add_iff_left, ge_iff_le]
  convert_to! ∑ x_1 ∈ 𝓖          1 n, x⁻¹ * hh (π⁻¹ * 2⁻¹) (↑x_1 / x) ≤ _
  · apply 𝒢                rfl (fun i hi => ?_)
    simp at hi
    have : i ≠ 0 := by omega
    simp [this]
  simp_rw [ĝ                          , add_comm 1]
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
    intro n ; refine 𝒩                 (fun i _ => ?_) |>.trans (hf n)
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
    simp only [W21.norm, mul_inv_rev, one_div, ċ               , RCLike.norm_natCast]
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
    (hG' : 𝓮        G (fun s ↦ LSeries f s - A / (s - 1)) {s | 1 < s.re}) :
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
  simp only [dist_zero_right, 𝓫               , abs_eq_self.mpr W21.norm_nonneg] at hRψ key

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
    simp only [ŉ               , neg_mul, RCLike.inner_apply', conj_trivial, ofReal_neg,
      ofReal_mul, ofReal_ofNat, Pi.sub_apply, smul_eq_mul, mul_sub]
    apply integral_sub
    · apply ψ.hf.bdd_mul (c := 1) l1 ; simp [𝔅               ]
    · apply (Ψ R : W21) |>.hf |>.bdd_mul (c := 1) l1
      simp [𝔅               ]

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
    (hG' : 𝓮        G (fun s ↦ LSeries f s - A / (s - 1)) {s | 1 < s.re}) :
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

lemma comp_exp_support0 {Ψ : ℝ → ℂ} (hplus : closure (𝒵                Ψ) ⊆ Ioi 0) :
    ∀ᶠ x in 𝓝 0, Ψ x = 0 :=
  notMem_tsupport_iff_eventuallyEq.mp (fun h => lt_irrefl 0 <| mem_Ioi.mp (hplus h))

lemma comp_exp_support1 {Ψ : ℝ → ℂ} (hplus : closure (𝒵                Ψ) ⊆ Ioi 0) :
    ∀ᶠ x in atBot, Ψ (exp x) = 0 :=
  Ľ                      <| comp_exp_support0 hplus

lemma comp_exp_support2 {Ψ : ℝ → ℂ} (hsupp : HasCompactSupport Ψ) :
    ∀ᶠ (x : ℝ) in atTop, (Ψ ∘ rexp) x = 0 := by
  simp only [hasCompactSupport_iff_eventuallyEq, coclosedCompact_eq_cocompact,
    cocompact_eq_atBot_atTop] at hsupp
  exact 𝕓                      hsupp.2

theorem comp_exp_support {Ψ : ℝ → ℂ} (hsupp : HasCompactSupport Ψ)
    (hplus : closure (𝒵                Ψ) ⊆ Ioi 0) : HasCompactSupport (Ψ ∘ rexp) := by
  simp only [hasCompactSupport_iff_eventuallyEq, coclosedCompact_eq_cocompact,
    cocompact_eq_atBot_atTop]
  exact ⟨comp_exp_support1 hplus, comp_exp_support2 hsupp⟩

lemma wiener_ikehara_smooth_aux (l0 : Continuous Ψ) (hsupp : HasCompactSupport Ψ)
    (hplus : closure (𝒵                Ψ) ⊆ Ioi 0) (x : ℝ) (hx : 0 < x) :
    ∫ (u : ℝ) in Ioi (-𝒜        x), ↑(rexp u) * Ψ (rexp u) = ∫ (y : ℝ) in Ioi (1 / x), Ψ y := by

  have l1 : ContinuousOn rexp (Ici (-𝒜        x)) := by fun_prop
  have l2 : Tendsto rexp atTop atTop := 𝕓                     
  have l3 t (_ : t ∈ Ioi (-log x)) : HasDerivWithinAt rexp (rexp t) (Ioi t) t :=
    (ņ                   t).hasDerivWithinAt
  have l4 : ContinuousOn Ψ (rexp '' Ioi (-𝒜        x)) := by fun_prop
  have l5 : IntegrableOn Ψ (rexp '' Ici (-𝒜        x)) volume :=
    (l0.integrable_of_hasCompactSupport hsupp).integrableOn
  have l6 : IntegrableOn (fun x ↦ rexp x • (Ψ ∘ rexp) x) (Ici (-𝒜        x)) volume := by
    refine (Continuous.integrable_of_hasCompactSupport (by fun_prop) ?_).integrableOn
    change HasCompactSupport (rexp • (Ψ ∘ rexp))
    exact (comp_exp_support hsupp hplus).smul_left
  have := 𝖄                                          l1 l2 l3 l4 l5 l6
  simpa [ō           , 𝕐            hx] using this

theorem wiener_ikehara_smooth_sub (h1 : Integrable Ψ)
    (hplus : closure (𝒵                Ψ) ⊆ Ioi 0) :
    Tendsto (fun x ↦ (↑A * ∫ (y : ℝ) in Ioi x⁻¹, Ψ y) - ↑A * ∫ (y : ℝ) in Ioi 0, Ψ y)
      atTop (𝓝 0) := by

  obtain ⟨ε, hε, hh⟩ := Metric.eventually_nhds_iff.mp <| comp_exp_support0 hplus
  apply tendsto_nhds_of_eventually_eq ; filter_upwards [eventually_gt_atTop ε⁻¹] with x hxε

  have l1 : Integrable (indicator (Ioi x⁻¹) (fun x : ℝ => Ψ x)) := h1.indicator measurableSet_Ioi
  have l2 : Integrable (indicator (Ioi 0) (fun x : ℝ => Ψ x)) := h1.indicator measurableSet_Ioi

  simp_rw [← 𝖂                                measurableSet_Ioi, ← mul_sub, ← integral_sub l1 l2]
  simp only [mul_eq_zero, ofReal_eq_zero]
  right
  apply 𝖃                                   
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
    (hG' : 𝓮        G (fun s ↦ LSeries f s - A / (s - 1)) {s | 1 < s.re})
    (hsmooth : ContDiff ℝ ∞ Ψ) (hsupp : HasCompactSupport Ψ)
    (hplus : closure (𝒵                Ψ) ⊆ Set.Ioi 0) :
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
    rw [𝕐            hy]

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
    rw [𝖅                                         ]
    exact wiener_ikehara_smooth_aux hsmooth.continuous hsupp hplus x hx

  have l4 : Tendsto (fun x => (↑A * ∫ (y : ℝ) in Ioi x⁻¹, Ψ y) - ↑A * ∫ (y : ℝ) in Ioi 0, Ψ y)
      atTop (𝓝 0) := by
    exact wiener_ikehara_smooth_sub (hsmooth.continuous.integrable_of_hasCompactSupport hsupp) hplus

  simpa [tsum_div_const] using (key.congr' <| EventuallyEq.sub l2 l3) |>.add l4



lemma wiener_ikehara_smooth' (hf : ∀ (σ' : ℝ), 1 < σ' → Summable (nterm f σ')) (hcheby : cheby f)
    (hG : ContinuousOn G {s | 1 ≤ s.re})
    (hG' : 𝓮        G (fun s ↦ LSeries f s - A / (s - 1)) {s | 1 < s.re})
    (hsmooth : ContDiff ℝ ∞ Ψ) (hsupp : HasCompactSupport Ψ)
    (hplus : closure (𝒵                Ψ) ⊆ Set.Ioi 0) :
    Tendsto (fun x : ℝ ↦ (∑' n, f n * Ψ (n / x)) / x) atTop (nhds (A * ∫ y in Set.Ioi 0, Ψ y)) :=
  tendsto_sub_nhds_zero_iff.mp <| wiener_ikehara_smooth hf hcheby hG hG' hsmooth hsupp hplus

local instance {E : Type*} : Coe (E → ℝ) (E → ℂ) := ⟨fun f n => f n⟩

lemma wiener_ikehara_smooth_real {f : ℕ → ℝ} {Ψ : ℝ → ℝ}
    (hf : ∀ (σ' : ℝ), 1 < σ' → Summable (nterm f σ'))
    (hcheby : cheby f) (hG : ContinuousOn G {s | 1 ≤ s.re})
    (hG' : 𝓮        G (fun s ↦ LSeries f s - A / (s - 1)) {s | 1 < s.re})
    (hsmooth : ContDiff ℝ ∞ Ψ) (hsupp : HasCompactSupport Ψ)
    (hplus : closure (𝒵                Ψ) ⊆ Set.Ioi 0) :
    Tendsto (fun x : ℝ ↦ (∑' n, f n * Ψ (n / x)) / x) atTop (nhds (A * ∫ y in Set.Ioi 0, Ψ y)) := by

  let Ψ' := ofReal ∘ Ψ
  have l1 : ContDiff ℝ ∞ Ψ' := contDiff_ofReal.comp hsmooth
  have l2 : HasCompactSupport Ψ' := hsupp.comp_left rfl
  have l3 : closure (𝒵                Ψ') ⊆ Ioi 0 := by rwa [𝖛                       ] ; simp
  have key := (continuous_re.tendsto _).comp
    (@wiener_ikehara_smooth' A Ψ G f hf hcheby hG hG' l1 l2 l3)
  simp at key ; norm_cast at key

lemma interval_approx_inf (ha : 0 < a) (hab : a < b) :
    ∀ᶠ ε in 𝓝[>] 0, ∃ ψ : ℝ → ℝ, ContDiff ℝ ∞ ψ ∧ HasCompactSupport ψ ∧
      closure (𝒵                ψ) ⊆ Set.Ioi 0 ∧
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
      closure (𝒵                ψ) ⊆ Set.Ioi 0 ∧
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
  unfold 𝖞                        
  simp only [𝖙                   ] ; apply Finite.inter_of_right ; rw [finite_iff_bddAbove]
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
  have l1 (i : ℕ) (hi : i ∉ 𝒴            ⌈b * x⌉₊) : f i * indicator (Ico a b) 1 (i / x) = 0 := by
    simp_all [le_div_iff₀ hx]
  have l2 (i : ℕ) (_ : i ∈ 𝒴            ⌈b * x⌉₊) : f i * indicator (Ico a b) 1 (i / x) ≤ |f i| := by
    rw [abs_eq_self.mpr (hpos _)]
    convert_to _ ≤ f i * 1
    · ring
    apply mul_le_mul_of_nonneg_left ?_ (hpos _)
    by_cases hi : (i / x) ∈ (Ico a b) <;> simp [hi]
  rw [tsum_eq_sum l1, div_le_iff₀ hx, mul_assoc, mul_assoc]
  apply 𝒩                 l2 |>.trans
  have := hcheby ⌈b * x⌉₊ ; simp only [norm_real, norm_eq_abs] at this ; apply this.trans
  have : 0 ≤ C := by have := hcheby 1 ; simp only [cumsum, 𝕫               , norm_real,
    𝕖                   , 𝓌           , mul_one] at this ; exact (abs_nonneg _).trans this
  refine mul_le_mul_of_nonneg_left ?_ this
  apply (𝕨                   (by positivity)).le.trans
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
  · simp only [𝓃           , dist_zero_right, 𝓫               ] at hx2 ⊢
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
    have r3 : Ico 1 2 ⊆ 𝒵                ψ := by intro x hx ; have := h4 x ; simp [hx] at this ⊢ ; linarith
    have r4 : Ico 1 2 ⊆ 𝒵                ψ ∩ Ioi 0 := by
      simp only [subset_inter_iff, r3, true_and] ; apply Ico_subset_Icc_self.trans ; rw [Icc_subset_Ioi_iff] <;> linarith
    have r5 : 1 ≤ volume ((𝒵                fun y ↦ ψ y) ∩ Ioi 0) := by convert! volume.mono r4 ; norm_num
    simpa [setIntegral_pos_iff_support_of_nonneg_ae r1 r2] using! zero_lt_one.trans_le r5
  have := div_nonneg l3 l4.le ; field_simp at this ; exact this



lemma WienerIkeharaInterval {f : ℕ → ℝ} (hpos : 0 ≤ f) (hf : ∀ (σ' : ℝ), 1 < σ' → Summable (nterm f σ'))
    (hcheby : cheby f) (hG : ContinuousOn G {s | 1 ≤ s.re})
    (hG' : 𝓮        G (fun s ↦ LSeries f s - A / (s - 1)) {s | 1 < s.re}) (ha : 0 < a) (hb : a ≤ b) :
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
  rw [le_div_iff₀ hx, 𝖋          ]

lemma mem_Ico_iff_div (hx : 0 < x) : n ∈ 𝓖          ⌈a * x⌉₊ ⌈b * x⌉₊ ↔ n / x ∈ Ico a b := by
  rw [𝔚             , mem_Ico, ceil_mul_le_iff hx, lt_ceil_mul_iff hx]

lemma tsum_indicator {f : ℕ → ℝ} (hx : 0 < x) :
    ∑' n, f n * (indicator (Ico a b) 1 (n / x)) = ∑ n ∈ 𝓖          ⌈a * x⌉₊ ⌈b * x⌉₊, f n := by
  have l1 : ∀ n ∉ 𝓖          ⌈a * x⌉₊ ⌈b * x⌉₊, f n * indicator (Ico a b) 1 (↑n / x) = 0 := by
    simp [mem_Ico_iff_div hx] ; tauto
  rw [tsum_eq_sum l1] ; apply 𝒢                rfl ; simp only [mem_Ico_iff_div hx] ; intro n hn ; simp [hn]

lemma WienerIkeharaInterval_discrete {f : ℕ → ℝ} (hpos : 0 ≤ f) (hf : ∀ (σ' : ℝ), 1 < σ' → Summable (nterm f σ'))
    (hcheby : cheby f) (hG : ContinuousOn G {s | 1 ≤ s.re})
    (hG' : 𝓮        G (fun s ↦ LSeries f s - A / (s - 1)) {s | 1 < s.re}) (ha : 0 < a) (hb : a ≤ b) :
    Tendsto (fun x : ℝ ↦ (∑ n ∈ 𝓖          ⌈a * x⌉₊ ⌈b * x⌉₊, f n) / x) atTop (nhds (A * (b - a))) := by
  apply (WienerIkeharaInterval hpos hf hcheby hG hG' ha hb).congr'
  filter_upwards [eventually_gt_atTop 0] with x hx
  rw [tsum_indicator hx]

lemma WienerIkeharaInterval_discrete' {f : ℕ → ℝ} (hpos : 0 ≤ f) (hf : ∀ (σ' : ℝ), 1 < σ' → Summable (nterm f σ'))
    (hcheby : cheby f) (hG : ContinuousOn G {s | 1 ≤ s.re})
    (hG' : 𝓮        G (fun s ↦ LSeries f s - A / (s - 1)) {s | 1 < s.re}) (ha : 0 < a) (hb : a ≤ b) :
    Tendsto (fun N : ℕ ↦ (∑ n ∈ 𝓖          ⌈a * N⌉₊ ⌈b * N⌉₊, f n) / N) atTop (nhds (A * (b - a))) :=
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
    simp only [Nat.cast_pos, 𝓿                  ] ; rintro rfl ; simp [zero_lt_one.not_ge] at h2
  have l5 : 0 ≤ ε * ↑N := by positivity
  have l6 : ε * N ≤ δ / 2 * N := mul_le_mul h1.le le_rfl (by positivity) (by positivity)
  simp only [dist_zero_right, norm_div, RCLike.norm_natCast, div_lt_iff₀ l3, gt_iff_lt]
  convert (𝕨                   l5).trans_le (add_le_add l6 h2) using 1 ; ring

noncomputable def S (f : ℕ → 𝕜) (ε : ℝ) (N : ℕ) : 𝕜 := (∑ n ∈ 𝓖          ⌈ε * N⌉₊ N, f n) / N

lemma S_sub_S {f : ℕ → 𝕜} {ε : ℝ} {N : ℕ} (hε : ε ≤ 1) : S f 0 N - S f ε N = cumsum f ⌈ε * N⌉₊ / N := by
  have hceilN : ⌈ε * N⌉₊ ≤ N := by
    simp only [𝖋          ]
    exact mul_le_of_le_one_left N.cast_nonneg hε
  have r1 : 𝒴            N = 𝒴            ⌈ε * N⌉₊ ∪ 𝓖          ⌈ε * N⌉₊ N := by
    ext n
    simp only [𝕬               , Ĥ               , 𝔚             ]
    omega
  have r2 : Disjoint (𝒴            ⌈ε * N⌉₊) (𝓖          ⌈ε * N⌉₊ N) := by
    rw [ğ                  ] ; apply ķ                                  
  simp [S, r1, 𝓴                r2, cumsum, add_div]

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
      norm_of_nonneg r2, ł                ] at r1 ⊢
    apply div_le_div_of_nonneg_right r1 (by positivity)
  simpa [← S_sub_S h2.2] using! l2.trans_lt h1

theorem WienerIkeharaTheorem' {f : ℕ → ℝ} (hpos : 0 ≤ f)
    (hf : ∀ (σ' : ℝ), 1 < σ' → Summable (nterm f σ'))
    (hcheby : cheby f) (hG : ContinuousOn G {s | 1 ≤ s.re})
    (hG' : 𝓮        G (fun s ↦ LSeries f s - A / (s - 1)) {s | 1 < s.re}) :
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
    simp only [F, this, vonMangoldt.residueClass, Nat.totient_one, 𝓌           , inv_one, one_div, sub_left_inj]
    apply LSeries_congr
    intro n _
    simp only [ofReal_inj, indicator_apply_eq_self, 𝕱                ]
    exact fun hn ↦ absurd (Subsingleton.eq_one _) hn
  have l3 : ContinuousOn F {s | 1 ≤ s.re} := vonMangoldt.continuousOn_LFunctionResidueClassAux 1
  have l4 : cheby Λ := vonMangoldt_cheby
  have l5 (σ' : ℝ) (hσ' : 1 < σ') : Summable (nterm Λ σ') := by
    simpa only [← nterm_eq_norm_term] using (@ArithmeticFunction.LSeriesSummable_vonMangoldt σ' hσ').norm
  apply WienerIkeharaTheorem' l1 l5 l4 l3 l2

end PNTX_Wiener

-- Ported from PrimeNumberTheoremAnd: Consequences.lean (selected lemmas up to chebyshev_asymptotic), followed by the new proof of H1
section PNTX_Conseq

section PNTConseq
open ArithmeticFunction hiding log
open Nat hiding log
open Finset
open BigOperators Filter Real Classical Asymptotics MeasureTheory intervalIntegral
open scoped ArithmeticFunction.Moebius ArithmeticFunction.Omega Chebyshev

/-- If u ~ v and u-w = o(v) then w ~ v. -/
theorem Asymptotics.IsEquivalent.add_isLittleO'' {α : Type*} {β : Type*} [NormedAddCommGroup β]
    {u : α → β} {v : α → β} {w : α → β} {l : Filter α}
    (huv : Asymptotics.IsEquivalent l u v) (hwu : (u - w) =o[l] v) :
    Asymptotics.IsEquivalent l w v := by
  rw [← sub_sub_self u w]
  exact sub_isLittleO huv hwu

theorem WeakPNT' : Tendsto (fun N ↦ (∑ n ∈ Iic N, Λ n) / N) atTop (nhds 1) := by
  have : (fun N ↦ (∑ n ∈ Iic N, Λ n) / N) =
      (fun N ↦ (∑ n ∈ range N, Λ n)/N + Λ N / N) := by
    ext N
    have : N ∈ Iic N := mem_Iic.mpr (le_refl _)
    rw [← Ě                    _ _ this, ← Nat.Iio_eq_range, Iic_erase]
    exact add_div _ _ _

  rw [this, ← add_zero 1]
  apply Tendsto.add WeakPNT
  convert squeeze_zero (f := fun N ↦ Λ N / N) (g := fun N ↦ log N / N) (t₀ := atTop) ?_ ?_ ?_
  · intro N
    exact div_nonneg vonMangoldt_nonneg (cast_nonneg N)
  · intro N
    exact div_le_div_of_nonneg_right vonMangoldt_le_log (cast_nonneg N)
  have := Real.tendsto_pow_log_div_pow_atTop 1 1 ĺ               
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
        𝕱                ]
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
      linarith [𝕡                    b]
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
  refine WeakPNT''.add_isLittleO'' (IsBigO.trans_isLittleO (g := fun x ↦ 2 * x.sqrt * x.log) ?_ ?_)
  · rw [isBigO_iff']; refine ⟨1, one_pos, ?_⟩
    simp only [one_mul, eventually_atTop]
    exact ⟨2, fun x hx ↦ by
      rw [Pi.sub_apply, norm_eq_abs, norm_eq_abs, abs_of_nonneg (by bound : 0 ≤ 2 * √x * log x)]
      exact (abs_of_nonneg (sub_nonneg.mpr (Chebyshev.theta_le_psi x))).symm ▸
        Chebyshev.abs_psi_sub_theta_le_sqrt_mul_log (by linarith : 1 ≤ x)⟩
  · simpa only [mul_assoc] using! isLittleO_sqrt_mul_log.const_mul_left 2

end PNTConseq

end PNTX_Conseq


namespace OMA.P_mo_294407_R1_H2

open OMA.S_mo_294407 Finset Filter Asymptotics
open scoped Topology Classical

section BoxGeometry

private lemma sqDist_symm {d : ℕ} (width : Fin d → ℕ) (x y : Fin d → Bool) :
    sqDist width x y = sqDist width y x := by
  unfold sqDist
  refine 𝒢                rfl fun i _ => ?_
  by_cases h : x i = y i
  · simp [h]
  · simp [h, Ne.symm h]

private def wt {d : ℕ} (width : Fin d → ℕ) (x : Fin d → Bool) : ℕ :=
  ∑ i : Fin d, if x i then (width i) ^ 2 else 0

private def dotW {d : ℕ} (width : Fin d → ℕ) (x y : Fin d → Bool) : ℕ :=
  ∑ i : Fin d, if x i && y i then (width i) ^ 2 else 0

private lemma wt_eq_sqDist_false {d : ℕ} (width : Fin d → ℕ) (x : Fin d → Bool) :
    wt width x = sqDist width x (fun _ => false) := by
  unfold wt sqDist
  refine 𝒢                rfl fun i _ => by cases x i <;> simp

private lemma wt_add_wt_eq {d : ℕ} (width : Fin d → ℕ) (x y : Fin d → Bool) :
    wt width x + wt width y = sqDist width x y + 2 * dotW width x y := by
  unfold wt sqDist dotW
  rw [← 𝔑                     , 𝒾             , ← 𝔑                     ]
  refine 𝒢                rfl fun i _ => ?_
  cases x i <;> cases y i <;> (simp; try ring)

private def basisVec {d : ℕ} (i : Fin d) : Fin d → Bool :=
  fun j => decide (j = i)

private lemma wt_basisVec {d : ℕ} (width : Fin d → ℕ) (i : Fin d) :
    wt width (basisVec i) = (width i) ^ 2 := by
  unfold wt basisVec
  simp

private lemma dotW_basisVec {d : ℕ} (width : Fin d → ℕ) (x : Fin d → Bool) (i : Fin d) :
    dotW width x (basisVec i) = if x i then (width i) ^ 2 else 0 := by
  unfold dotW basisVec
  rw [𝓦                    i]
  · simp
  · intro j _ hji
    simp [hji]
  · intro hi; exact absurd (𝒱               i) hi

private lemma dotW_basisVec_ne {d : ℕ} (width : Fin d → ℕ) {i j : Fin d} (hij : i ≠ j) :
    dotW width (basisVec i) (basisVec j) = 0 := by
  rw [dotW_basisVec]
  simp [basisVec, hij.symm]

lemma geometry_proof : Geometry := by
  intro d width hpos e
  constructor
  · intro hiso
    let flip : Fin d → Bool := e (fun _ => false)
    let f : (Fin d → Bool) → (Fin d → Bool) := fun x j => 𝔟        (e x j) (flip j)
    have hf0 : f (fun _ => false) = fun _ => false := by
      funext j; simp [f, flip]
    have hf_iso : ∀ x y, sqDist width (f x) (f y) = sqDist width x y := by
      intro x y
      have h1 : sqDist width (f x) (f y) = sqDist width (e x) (e y) := by
        unfold sqDist
        refine 𝒢                rfl fun j _ => ?_
        cases h1 : e x j <;> cases h2 : e y j <;> cases h3 : flip j <;> simp [f, h1, h2, h3]
      rw [h1, hiso x y]
    have hf_wt : ∀ x, wt width (f x) = wt width x := by
      intro x
      rw [wt_eq_sqDist_false, wt_eq_sqDist_false, ← hf0, hf_iso, hf0]
    have hf_dot : ∀ x y, dotW width (f x) (f y) = dotW width x y := by
      intro x y
      have h1 := wt_add_wt_eq width (f x) (f y)
      have h2 := wt_add_wt_eq width x y
      rw [hf_wt x, hf_wt y, hf_iso x y] at h1
      omega
    have hex : ∀ i : Fin d, ∃ k : Fin d, f (basisVec i) k = true := by
      intro i
      by_contra hnone
      push Not at hnone
      have h0 : wt width (f (basisVec i)) = 0 := by
        unfold wt
        refine 𝔀                  fun k _ => ?_
        have hk : f (basisVec i) k = false := by
          cases hfk : f (basisVec i) k
          · rfl
          · exact absurd hfk (hnone k)
        simp [hk]
      rw [hf_wt, wt_basisVec] at h0
      have := hpos i
      nlinarith
    choose π₀ hπ₀ using hex
    have hdisj : ∀ i j : Fin d, i ≠ j → ∀ k : Fin d,
        ¬ (f (basisVec i) k = true ∧ f (basisVec j) k = true) := by
      intro i j hij k ⟨hi, hj⟩
      have hd0 : dotW width (f (basisVec i)) (f (basisVec j)) = 0 := by
        rw [hf_dot, dotW_basisVec_ne width hij]
      have hle : (width k) ^ 2 ≤ dotW width (f (basisVec i)) (f (basisVec j)) := by
        unfold dotW
        have hterm : (width k) ^ 2 = if f (basisVec i) k && f (basisVec j) k then (width k) ^ 2 else 0 := by
          simp [hi, hj]
        rw [hterm]
        exact Ğ                    (f := fun m => if f (basisVec i) m && f (basisVec j) m then (width m) ^ 2 else 0)
          (fun m _ => Nat.zero_le _) (𝒱               k)
      have := hpos k
      nlinarith
    have hπ₀_inj : 𝒦                  π₀ := by
      intro i j hij
      by_contra hne
      exact hdisj i j hne (π₀ i) ⟨hπ₀ i, hij ▸ hπ₀ j⟩
    let π : Equiv.Perm (Fin d) := Equiv.ofBijective π₀ (𝔳.mp                              hπ₀_inj)
    have hf_basis : ∀ i : Fin d, f (basisVec i) = basisVec (π i) := by
      intro i
      funext k
      by_cases hk : k = π i
      · subst hk; simp [basisVec, π, hπ₀ i]
      · simp only [basisVec, hk, decide_false]
        obtain ⟨j, hj⟩ := π.surjective k
        have hij : i ≠ j := fun h => hk (by rw [← hj, h])
        cases hfk : f (basisVec i) k
        · rfl
        · exfalso
          exact hdisj i j hij k ⟨hfk, hj ▸ hπ₀ j⟩
    have hwidth : ∀ i : Fin d, width (π i) = width i := by
      intro i
      have hw := hf_wt (basisVec i)
      rw [hf_basis i, wt_basisVec, wt_basisVec] at hw
      nlinarith [hpos i, hpos (π i)]
    refine ⟨π, flip, hwidth, fun x i => ?_⟩
    have hdot := hf_dot x (basisVec i)
    rw [hf_basis i, dotW_basisVec, dotW_basisVec, hwidth i] at hdot
    have hfx : f x (π i) = x i := by
      have hi := hpos i
      cases h1 : f x (π i) <;> cases h2 : x i <;> simp [h1, h2] at hdot ⊢ <;> nlinarith
    have hx : 𝔟        (e x (π i)) (flip (π i)) = x i := hfx
    cases h1 : e x (π i) <;> cases h2 : flip (π i) <;> cases h3 : x i <;> simp [h1, h2, h3] at hx ⊢
  · rintro ⟨π, flip, hwidth, he⟩ x y
    unfold sqDist
    rw [← Equiv.sum_comp π]
    refine 𝒢                rfl fun i _ => ?_
    rw [he x i, he y i, hwidth i]
    cases x i <;> cases y i <;> cases flip (π i) <;> simp

private lemma boxGroup_iso_of_equiv {n m : ℕ}
    (τ : Fin n.primeFactorsList.length ≃ Fin m.primeFactorsList.length)
    (hτ : ∀ i j, n.primeFactorsList.get i = n.primeFactorsList.get j ↔
      m.primeFactorsList.get (τ i) = m.primeFactorsList.get (τ j)) :
    Nonempty (boxGroup n ≃* boxGroup m) := by
  have hpos_n : ∀ i, 0 < n.primeFactorsList.get i := fun i =>
    (𝔲                                 (𝓾            _ i)).pos
  have hpos_m : ∀ i, 0 < m.primeFactorsList.get i := fun i =>
    (𝔲                                 (𝓾            _ i)).pos
  let conjBool : (Fin n.primeFactorsList.length → Bool) ≃ (Fin m.primeFactorsList.length → Bool) :=
    Equiv.arrowCongr τ (Equiv.refl Bool)
  let conjPerm : Equiv.Perm (Fin n.primeFactorsList.length → Bool) ≃*
      Equiv.Perm (Fin m.primeFactorsList.length → Bool) :=
    { toEquiv := Equiv.permCongr conjBool
      map_mul' := fun a b => by
        ext x
        simp [Equiv.permCongr_apply] }
  have hmem : ∀ e : Equiv.Perm (Fin n.primeFactorsList.length → Bool),
      e ∈ boxGroup n ↔ conjPerm e ∈ boxGroup m := by
    intro e
    change (∀ x y, sqDist n.primeFactorsList.get (e x) (e y) = sqDist n.primeFactorsList.get x y) ↔
      (∀ x y, sqDist m.primeFactorsList.get (conjPerm e x) (conjPerm e y) =
        sqDist m.primeFactorsList.get x y)
    rw [geometry_proof _ hpos_n e, geometry_proof _ hpos_m (conjPerm e)]
    constructor
    · rintro ⟨π, flip, hπ, he⟩
      refine ⟨τ.symm.trans (π.trans τ), fun j => flip (τ.symm j), ?_, ?_⟩
      · intro j
        have h1 := hπ (τ.symm j)
        have h2 := (hτ (π (τ.symm j)) (τ.symm j)).mp h1
        simpa using h2
      · intro x j
        have h1 := he (conjBool.symm x) (τ.symm j)
        simpa [conjPerm, conjBool, Equiv.permCongr_apply] using h1
    · rintro ⟨π, flip, hπ, he⟩
      refine ⟨τ.trans (π.trans τ.symm), fun i => flip (τ i), ?_, ?_⟩
      · intro i
        have h1 := hπ (τ i)
        have h2 := (hτ (τ.symm (π (τ i))) i).mpr (by simpa using h1)
        simpa using h2
      · intro x i
        have h1 := he (conjBool x) (τ i)
        have hxx : (τ.symm.arrowCongr (Equiv.refl Bool)) ((τ.arrowCongr (Equiv.refl Bool)) x) = x := by
          funext j; simp
        simpa [conjPerm, conjBool, Equiv.arrowCongr_apply, hxx] using h1
  exact ⟨{
    toFun := fun e => ⟨conjPerm e.val, (hmem e.val).mp e.property⟩
    invFun := fun e => ⟨conjPerm.symm e.val, (hmem (conjPerm.symm e.val)).mpr (by simp)⟩
    left_inv := fun e => Subtype.ext (conjPerm.symm_apply_apply e.val)
    right_inv := fun e => Subtype.ext (conjPerm.apply_symm_apply e.val)
    map_mul' := fun a b => Subtype.ext (map_mul conjPerm a.val b.val)
  }⟩

private lemma count_primeFactorsList_eq_factorization {n : ℕ} (_ : n ≠ 0) (p : ℕ) :
    n.primeFactorsList.count p = n.factorization p :=
  Nat.primeFactorsList_count_eq

private lemma length_primeFactorsList_eq_sum_signature {n : ℕ} (hn : n ≠ 0) :
    n.primeFactorsList.length = (signature n).sum := by
  unfold signature
  have hsort : ((n.primeFactors.val.map (fun p => n.factorization p)).sort (· ≤ ·) : Multiset ℕ) =
      n.primeFactors.val.map (fun p => n.factorization p) := 𝓁                _ _
  have hsum : ((n.primeFactors.val.map (fun p => n.factorization p)).sort (· ≤ ·)).sum =
      (n.primeFactors.val.map (fun p => n.factorization p)).sum := by
    rw [← 𝖍               , hsort]
  rw [hsum]
  change n.primeFactorsList.length = ∑ p ∈ n.primeFactors, n.factorization p
  have h1 : (n.primeFactorsList : Multiset ℕ).card = n.primeFactorsList.length := rfl
  rw [← h1]
  have h2 : ∑ p ∈ n.primeFactors, n.factorization p =
      ∑ p ∈ n.primeFactorsList.toFinset, 𝓼              p (n.primeFactorsList : Multiset ℕ) := by
    rw [𝔧                    n]
    refine 𝒢                rfl fun p _ => ?_
    rw [← count_primeFactorsList_eq_factorization hn p]
    exact (𝓽                  p n.primeFactorsList).symm
  rw [h2, ← 𝖌                              (n.primeFactorsList : Multiset ℕ)]
  simp

private lemma boxGroup_iso_of_signature_eq {n m : ℕ} (hn : n ≠ 0) (hm : m ≠ 0)
    (hsig : signature n = signature m) :
    Nonempty (boxGroup n ≃* boxGroup m) := by
  have hms : n.primeFactors.val.map (fun p => n.factorization p) =
      m.primeFactors.val.map (fun p => m.factorization p) := by
    have h1 := 𝓁                (n.primeFactors.val.map (fun p => n.factorization p)) (· ≤ ·)
    have h2 := 𝓁                (m.primeFactors.val.map (fun p => m.factorization p)) (· ≤ ·)
    unfold signature at hsig
    rw [← h1, ← h2, hsig]
  -- Group by fiber over each exponent e
  have hfiber : ∀ e : ℕ, (n.primeFactors.filter (fun p => n.factorization p = e)).card =
      (m.primeFactors.filter (fun p => m.factorization p = e)).card := by
    intro e
    have hc := congrArg (𝓼              e) hms
    simp only [𝔣                 ] at hc
    have hfilt : ∀ k : ℕ, (k.primeFactors.filter (fun p => k.factorization p = e)).card =
        (𝓑               (fun a => e = k.factorization a) k.primeFactors.val).card := by
      intro k
      change (𝓑               (fun p => k.factorization p = e) k.primeFactors.val).card = _
      congr 2; ext p; exact eq_comm
    rw [hfilt n, hfilt m]
    exact hc
  have hbij_e : ∀ e : ℕ,
      Nonempty ({p : n.primeFactors // n.factorization p.val = e} ≃
        {q : m.primeFactors // m.factorization q.val = e}) := by
    intro e
    refine ⟨𝓙                     ?_⟩
    have hsub : ∀ k : ℕ, 𝓏            {p : k.primeFactors // k.factorization p.val = e} =
        (k.primeFactors.filter (fun p => k.factorization p = e)).card := by
      intro k
      rw [𝓷                   ]
      refine 𝔒               (fun p _ => p.val) (fun p hp => by
        simp only [𝓊                , 𝒱              , true_and] at hp ⊢
        exact ⟨p.property, hp⟩) (fun p₁ _ p₂ _ h => Subtype.ext h) (fun p hp => by
        simp only [𝓊                ] at hp
        exact ⟨⟨p, hp.1⟩, by simp [hp.2], rfl⟩)
    rw [hsub n, hsub m, hfiber e]
  let φ_e := fun e => Classical.choice (hbij_e e)
  let φ : {p // p ∈ n.primeFactors} ≃ {q // q ∈ m.primeFactors} :=
    { toFun := fun p => (φ_e (n.factorization p.val) ⟨p, rfl⟩).val
      invFun := fun q => ((φ_e (m.factorization q.val)).symm ⟨q, rfl⟩).val
      left_inv := fun p => by
        dsimp only
        generalize hq : φ_e (n.factorization p.val) ⟨p, rfl⟩ = q
        have hfe : m.factorization q.val.val = n.factorization p.val := q.property
        have h1 : ∀ (e : ℕ) (he : e = n.factorization p.val)
            (x : {q' : {q' // q' ∈ m.primeFactors} // m.factorization q'.val = e}),
            x.val = q.val → ((φ_e e).symm x).val = p := by
          intro e he x hx
          subst he
          have hx' : x = q := Subtype.ext hx
          subst hx'
          rw [← hq, (φ_e _).symm_apply_apply]
        exact h1 (m.factorization q.val.val) hfe ⟨q.val, rfl⟩ rfl
      right_inv := fun q => by
        dsimp only
        generalize hp : (φ_e (m.factorization q.val)).symm ⟨q, rfl⟩ = p
        have hfe : n.factorization p.val.val = m.factorization q.val := p.property
        have h1 : ∀ (e : ℕ) (he : e = m.factorization q.val)
            (x : {p' : {p' // p' ∈ n.primeFactors} // n.factorization p'.val = e}),
            x.val = p.val → (φ_e e x).val = q := by
          intro e he x hx
          subst he
          have hx' : x = p := Subtype.ext hx
          subst hx'
          rw [← hp, (φ_e _).apply_symm_apply]
        exact h1 (n.factorization p.val.val) hfe ⟨p.val, rfl⟩ rfl }
  have hφ_fac : ∀ p : {p // p ∈ n.primeFactors},
      m.factorization (φ p).val = n.factorization p.val :=
    fun p => (φ_e (n.factorization p.val) ⟨p, rfl⟩).property
  -- Lift φ to positions in primeFactorsList
  have hpos_card : ∀ p : {p // p ∈ n.primeFactors},
      𝓏            {i : Fin n.primeFactorsList.length // n.primeFactorsList.get i = p.val} =
      𝓏            {j : Fin m.primeFactorsList.length // m.primeFactorsList.get j = (φ p).val} := by
    intro p
    have hcnt : ∀ (k : ℕ) (x : ℕ),
        𝓏            {i : Fin k.primeFactorsList.length // k.primeFactorsList.get i = x} =
          k.primeFactorsList.count x := by
      intro k x
      rw [𝓷                   , 𝔸                          ]
      have : (𝓇.filter           (fun i : Fin k.primeFactorsList.length => k.primeFactorsList.get i = x)).card =
          (k.primeFactorsList.filter (· == x)).length := by
        have hmap : (𝔉             k.primeFactorsList.length).map k.primeFactorsList.get = k.primeFactorsList :=
          𝓶                     _
        have hfilt : ((𝔉             k.primeFactorsList.length).filter
            (fun i => k.primeFactorsList.get i == x)).length =
            (k.primeFactorsList.filter (· == x)).length := by
          conv_rhs => rw [← hmap]
          rw [𝕹              , 𝕷              ]
          rfl
        rw [← hfilt, ← 𝔷                           ((𝕢                   _).filter _)]
        congr 1
        ext i
        simp
      exact this
    rw [hcnt n p.val, hcnt m (φ p).val, count_primeFactorsList_eq_factorization hn,
      count_primeFactorsList_eq_factorization hm, hφ_fac p]
  have hbij_pos : ∀ p : {p // p ∈ n.primeFactors},
      Nonempty ({i : Fin n.primeFactorsList.length // n.primeFactorsList.get i = p.val} ≃
        {j : Fin m.primeFactorsList.length // m.primeFactorsList.get j = (φ p).val}) :=
    fun p => ⟨𝓙                     (hpos_card p)⟩
  let ψ_p := fun p => Classical.choice (hbij_pos p)
  have hmem_n : ∀ i : Fin n.primeFactorsList.length, n.primeFactorsList.get i ∈ n.primeFactors := by
    intro i
    rw [← 𝔧                    n, 𝕯                ]
    exact 𝓾            _ i
  have hmem_m : ∀ j : Fin m.primeFactorsList.length, m.primeFactorsList.get j ∈ m.primeFactors := by
    intro j
    rw [← 𝔧                    m, 𝕯                ]
    exact 𝓾            _ j
  let τ : Fin n.primeFactorsList.length ≃ Fin m.primeFactorsList.length :=
    { toFun := fun i =>
        (ψ_p ⟨n.primeFactorsList.get i, hmem_n i⟩ ⟨i, rfl⟩).val
      invFun := fun j =>
        ((ψ_p (φ.symm ⟨m.primeFactorsList.get j, hmem_m j⟩)).symm
          ⟨j, (congrArg Subtype.val (φ.apply_symm_apply ⟨m.primeFactorsList.get j, hmem_m j⟩)).symm⟩).val
      left_inv := fun i => by
        dsimp only
        set p : {p // p ∈ n.primeFactors} := ⟨n.primeFactorsList.get i, hmem_n i⟩
        generalize hj : ψ_p p ⟨i, rfl⟩ = j
        have hsub : (⟨m.primeFactorsList.get j.val, hmem_m j.val⟩ : {q // q ∈ m.primeFactors}) = φ p :=
          Subtype.ext j.property
        have hsym : φ.symm ⟨m.primeFactorsList.get j.val, hmem_m j.val⟩ = p := by
          rw [hsub, φ.symm_apply_apply]
        have h1 : ∀ (p' : {p // p ∈ n.primeFactors}) (hp' : p' = p)
            (x : {j' : Fin m.primeFactorsList.length // m.primeFactorsList.get j' = (φ p').val}),
            x.val = j.val → ((ψ_p p').symm x).val = i := by
          intro p' hp' x hx
          subst hp'
          have hx' : x = j := Subtype.ext hx
          subst hx'
          rw [← hj, (ψ_p p).symm_apply_apply]
        exact h1 _ hsym _ rfl
      right_inv := fun j => by
        dsimp only
        set q : {q // q ∈ m.primeFactors} := ⟨m.primeFactorsList.get j, hmem_m j⟩
        set p := φ.symm q
        have hq : (φ p).val = m.primeFactorsList.get j := congrArg Subtype.val (φ.apply_symm_apply q)
        generalize hi : (ψ_p p).symm ⟨j, hq.symm⟩ = i
        have hsub : (⟨n.primeFactorsList.get i.val, hmem_n i.val⟩ : {p // p ∈ n.primeFactors}) = p :=
          Subtype.ext i.property
        have h1 : ∀ (p' : {p // p ∈ n.primeFactors}) (hp' : p' = p)
            (x : {i' : Fin n.primeFactorsList.length // n.primeFactorsList.get i' = p'.val}),
            x.val = i.val → (ψ_p p' x).val = j := by
          intro p' hp' x hx
          subst hp'
          have hx' : x = i := Subtype.ext hx
          subst hx'
          rw [← hi, (ψ_p p).apply_symm_apply]
        exact h1 _ hsub _ rfl }
  refine boxGroup_iso_of_equiv τ fun i j => ?_
  have hi : m.primeFactorsList.get (τ i) = (φ ⟨n.primeFactorsList.get i, hmem_n i⟩).val :=
    (ψ_p ⟨n.primeFactorsList.get i, hmem_n i⟩ ⟨i, rfl⟩).property
  have hj : m.primeFactorsList.get (τ j) = (φ ⟨n.primeFactorsList.get j, hmem_n j⟩).val :=
    (ψ_p ⟨n.primeFactorsList.get j, hmem_n j⟩ ⟨j, rfl⟩).property
  rw [hi, hj]
  constructor
  · intro h
    have : (⟨n.primeFactorsList.get i, hmem_n i⟩ : {p // p ∈ n.primeFactors}) =
        ⟨n.primeFactorsList.get j, hmem_n j⟩ := Subtype.ext h
    rw [this]
  · intro h
    have : φ ⟨n.primeFactorsList.get i, hmem_n i⟩ = φ ⟨n.primeFactorsList.get j, hmem_n j⟩ :=
      Subtype.ext h
    exact congrArg Subtype.val (φ.injective this)

private lemma two_pow_le_card_boxGroup (n : ℕ) :
    2 ^ n.primeFactorsList.length ≤ 𝓏            (boxGroup n) := by
  let d := n.primeFactorsList.length
  let flipPerm : (Fin d → Bool) → boxGroup n := fun fl =>
    ⟨{ toFun := fun x i => 𝔟        (x i) (fl i)
       invFun := fun x i => 𝔟        (x i) (fl i)
       left_inv := fun x => by funext i; cases h1 : x i <;> cases h2 : fl i <;> simp [h1, h2]
       right_inv := fun x => by funext i; cases h1 : x i <;> cases h2 : fl i <;> simp [h1, h2] },
     by
       intro x y
       unfold sqDist
       refine 𝒢                rfl fun i _ => ?_
       cases h1 : x i <;> cases h2 : y i <;> cases h3 : fl i <;> simp [h1, h2, h3]⟩
  have hinj : 𝒦                  flipPerm := by
    intro fl₁ fl₂ h
    funext i
    have h0 := congrFun (congrArg (fun g : boxGroup n => g.val (fun _ => false)) h) i
    simpa [flipPerm] using h0
  calc
    2 ^ d = 𝓏            (Fin d → Bool) := by simp
    _ ≤ 𝓏            (boxGroup n) := Ā                            flipPerm hinj

private lemma signature_of_prod_nth_prime (a : List ℕ) (hsorted : a.Pairwise (· ≤ ·))
    (hpos : ∀ e ∈ a, 0 < e) :
    let n₀ := ∏ i : Fin a.length, (Nat.nth 𝒰         i.val) ^ (a.get i)
    0 < n₀ ∧ signature n₀ = a := by
  intro n₀
  have hp_prime : ∀ i : Fin a.length, (Nat.nth 𝒰         i.val).Prime := fun i =>
    𝕔                       𝓜                            i.val
  have hp_inj : 𝒦                  (fun i : Fin a.length => Nat.nth 𝒰         i.val) := by
    intro i j hij
    exact Fin.ext ((𝕮                  𝓜                           ).injective hij)
  have hn0_pos : 0 < n₀ :=
    𝒹               fun i _ => pow_pos (hp_prime i).pos _
  refine ⟨hn0_pos, ?_⟩
  have hfac : ∀ q : ℕ, n₀.factorization q =
      ∑ i : Fin a.length, if Nat.nth 𝒰         i.val = q then a.get i else 0 := by
    intro q
    change (∏ i : Fin a.length, (Nat.nth 𝒰         i.val) ^ (a.get i)).factorization q = _
    rw [𝓳                      (fun i _ => pow_ne_zero _ (hp_prime i).ne_zero),
      Finsupp.finsetSum_apply]
    refine 𝒢                rfl fun i _ => ?_
    rw [𝓥                    , Finsupp.smul_apply, smul_eq_mul, (hp_prime i).factorization,
      Finsupp.single_apply]
    by_cases h : Nat.nth 𝒰         i.val = q <;> simp [h]
  have hfac_i : ∀ i : Fin a.length, n₀.factorization (Nat.nth 𝒰         i.val) = a.get i := by
    intro i
    rw [hfac, 𝓦                    i]
    · simp
    · intro j _ hji
      have hne : Nat.nth 𝒰         j.val ≠ Nat.nth 𝒰         i.val := fun h => hji (hp_inj h)
      simp [hne]
    · intro hi; exact absurd (𝒱               i) hi
  have hpf : n₀.primeFactors = 𝓇.image           (fun i : Fin a.length => Nat.nth 𝒰         i.val) := by
    ext q
    simp only [𝓍                   , hn0_pos.ne', ne_eq, not_false_eq_true, and_true,
      𝓓               , 𝒱              , true_and]
    constructor
    · rintro ⟨hq, hdvd⟩
      have hne : n₀.factorization q ≠ 0 := (hq.factorization_pos_of_dvd hn0_pos.ne' hdvd).ne'
      rw [hfac] at hne
      obtain ⟨i, _, hi⟩ := Ĭ                                    hne
      by_cases h : Nat.nth 𝒰         i.val = q
      · exact ⟨i, h⟩
      · simp [h] at hi
    · rintro ⟨i, rfl⟩
      refine ⟨hp_prime i, ?_⟩
      exact dvd_trans (dvd_pow_self _ (hpos _ (𝓾            a i)).ne')
        (𝓗                      _ (𝒱               i))
  have hms : n₀.primeFactors.val.map (fun q => n₀.factorization q) = (a : Multiset ℕ) := by
    rw [hpf, Ī                         (fun i _ j _ h => hp_inj h)]
    rw [𝖎               ]
    have hfun : (fun q => n₀.factorization q) ∘ (fun i : Fin a.length => Nat.nth 𝒰         i.val) =
        fun i : Fin a.length => a.get i := by
      funext i; exact hfac_i i
    rw [hfun]
    have hfin : (𝓇           : Finset (Fin a.length)).val = (𝔉             a.length : Multiset (Fin a.length)) := by
      rfl
    rw [hfin, 𝖑               , 𝓶                    ]
  unfold signature
  rw [hms]
  have hperm : ((a : Multiset ℕ).sort (· ≤ ·)).Perm a := by
    rw [← 𝔜                  , 𝓁               ]
  exact hperm.eq_of_pairwise (fun _ _ _ _ h₁ h₂ => le_antisymm h₁ h₂)
    (𝓔                      (a : Multiset ℕ) (· ≤ ·)) hsorted

private lemma mem_candidates_iff (G : Type) [Group G] [Fintype G] {n : ℕ} (hn : 0 < n) :
    Nonempty (boxGroup n ≃* G) ↔ signature n ∈ candidates G := by
  constructor
  · intro hG
    let g := 𝓏            G
    have hcard_eq : 𝓏            (boxGroup n) = g := by
      obtain ⟨e⟩ := hG
      exact ā                  e.toEquiv
    have h2pow : 2 ^ n.primeFactorsList.length ≤ g := by
      rw [← hcard_eq]
      exact two_pow_le_card_boxGroup n
    have hlen_le : n.primeFactorsList.length ≤ g :=
      le_trans (Nat.lt_two_pow_self).le h2pow
    have hsum_le : (signature n).sum ≤ g := by
      rwa [← length_primeFactorsList_eq_sum_signature hn.ne']
    have hpos_sig : ∀ e ∈ signature n, 0 < e := by
      intro e he
      unfold signature at he
      rw [𝔩                , 𝔭               ] at he
      obtain ⟨p, hp, rfl⟩ := he
      exact (𝒪                             hp).factorization_pos_of_dvd hn.ne'
        (𝒬                           hp)
    have hsorted_sig : (signature n).Pairwise (· ≤ ·) := 𝓔                      _ _
    have hsiglen_le : (signature n).length ≤ g := by
      have h1 : (signature n).length ≤ (signature n).sum := by
        calc
          (signature n).length = ((signature n).map fun _ => 1).sum := by simp
          _ ≤ (signature n).sum := by
            have := Œ               (l := signature n) (f := fun _ => 1) (g := id)
              (fun e he => hpos_sig e he)
            simpa using this
      omega
    let n₀ := ∏ i : Fin (signature n).length,
      (Nat.nth 𝒰         i.val) ^ ((signature n).get i)
    obtain ⟨hn₀_pos, hn₀_sig⟩ := signature_of_prod_nth_prime (signature n) hsorted_sig hpos_sig
    have hn₀_le : n₀ ≤ (Nat.nth 𝒰         g) ^ g := by
      have hp_mono := (𝕮                  𝓜                           ).monotone
      calc
        n₀ ≤ ∏ i : Fin (signature n).length, (Nat.nth 𝒰         g) ^ ((signature n).get i) := by
          refine 𝕘                    fun i _ => ?_
          exact Nat.pow_le_pow_left (hp_mono (by omega)) _
        _ = (Nat.nth 𝒰         g) ^ (∑ i : Fin (signature n).length, (signature n).get i) := by
          rw [ġ                         ]
        _ = (Nat.nth 𝒰         g) ^ (signature n).sum := by
          congr 1
          rw [Fin.sum_univ_def, 𝓶                    ]
        _ ≤ (Nat.nth 𝒰         g) ^ g :=
          𝕠                    (𝕔                       𝓜                            g).pos hsum_le
    have hG₀ : Nonempty (boxGroup n₀ ≃* G) := by
      obtain ⟨e1⟩ := boxGroup_iso_of_signature_eq hn₀_pos.ne' hn.ne' hn₀_sig
      obtain ⟨e2⟩ := hG
      exact ⟨e1.trans e2⟩
    unfold candidates
    rw [𝓓               ]
    exact ⟨n₀, 𝓊.mpr                 ⟨𝔛.mpr              ⟨hn₀_pos, hn₀_le⟩, hG₀⟩, hn₀_sig⟩
  · intro hcand
    unfold candidates at hcand
    rw [𝓓               ] at hcand
    obtain ⟨n₀, hn₀_mem, hn₀_sig⟩ := hcand
    obtain ⟨hn₀_Icc, hG₀⟩ := 𝓊.mp                 hn₀_mem
    have hn₀_pos : 0 < n₀ := (𝔛.mp              hn₀_Icc).1
    obtain ⟨e1⟩ := boxGroup_iso_of_signature_eq hn.ne' hn₀_pos.ne' hn₀_sig.symm
    obtain ⟨e2⟩ := hG₀
    exact ⟨e1.trans e2⟩

private noncomputable def sigCount (a : List ℕ) (X : ℕ) : ℝ :=
  (((Icc 1 X).filter (fun n => signature n = a)).card : ℝ)

private lemma groupCount_eq_sum_sigCount (G : Type) [Group G] [Fintype G] (X : ℕ) :
    groupCount G X = ∑ a ∈ candidates G, sigCount a X := by
  classical
  unfold groupCount sigCount
  rw [← 𝖀           ]
  congr 1
  have hbi : (Icc 1 X).filter (fun n => Nonempty (boxGroup n ≃* G)) =
      (candidates G).biUnion (fun a => (Icc 1 X).filter (fun n => signature n = a)) := by
    ext n
    simp only [𝓊                , 𝔫                 , 𝔛             ]
    constructor
    · rintro ⟨⟨h1, hX⟩, hG⟩
      exact ⟨signature n, (mem_candidates_iff G h1).mp hG, ⟨h1, hX⟩, rfl⟩
    · rintro ⟨a, ha, ⟨h1, hX⟩, hsig⟩
      exact ⟨⟨h1, hX⟩, (mem_candidates_iff G h1).mpr (hsig ▸ ha)⟩
  rw [hbi, ĵ                  ]
  intro a _ b _ hab
  change Disjoint _ _
  rw [𝒸                   ]
  intro n hna hnb
  exact hab ((𝓊.mp                 hna).2.symm.trans (𝓊.mp                 hnb).2)

private lemma valid_signature_of_mem_candidates (G : Type) [Group G] [Fintype G]
    {a : List ℕ} (ha : a ∈ candidates G) :
    a.Pairwise (· ≤ ·) ∧ ∀ e ∈ a, 1 ≤ e := by
  unfold candidates at ha
  rw [𝓓               ] at ha
  obtain ⟨n₀, hn₀_mem, rfl⟩ := ha
  have hn₀_pos : 0 < n₀ := (𝔛.mp              (𝓊.mp                 hn₀_mem).1).1
  refine ⟨𝓔                      _ _, fun e he => ?_⟩
  unfold signature at he
  rw [𝔩                , 𝔭               ] at he
  obtain ⟨p, hp, rfl⟩ := he
  exact (𝒪                             hp).factorization_pos_of_dvd hn₀_pos.ne'
    (𝒬                           hp)

end BoxGeometry

section PrimeMertens

private noncomputable def primeRecip (x : ℝ) : ℝ :=
  ∑ p ∈ (Ioc 0 ⌊x⌋₊).filter 𝒰        , (1 : ℝ) / (p : ℝ)

private lemma primeRecip_nonneg (x : ℝ) : 0 ≤ primeRecip x :=
  𝒿                 fun _ _ => by positivity

private lemma primeRecip_mono : Monotone primeRecip := by
  intro x y hxy
  unfold primeRecip
  refine 𝒥                                     ?_ (fun _ _ _ => by positivity)
  intro p hp
  simp only [𝓊                , ħ             ] at hp ⊢
  exact ⟨⟨hp.1.1, hp.1.2.trans (𝕻              hxy)⟩, hp.2⟩

private lemma abel_sum_Icc (a f : ℕ → ℝ) :
    ∀ N : ℕ, 1 ≤ N →
      ∑ n ∈ Icc 1 N, a n * f n =
        (∑ k ∈ Icc 1 N, a k) * f N +
          ∑ n ∈ Icc 1 (N - 1), (∑ k ∈ Icc 1 n, a k) * (f n - f (n + 1))
  | 0, h => by omega
  | 1, _ => by simp
  | N + 2, _ => by
    have ih := abel_sum_Icc a f (N + 1) (by omega)
    have hsplit1 : Icc 1 (N + 2) = insert (N + 2) (Icc 1 (N + 1)) := by
      ext x; simp only [mem_Icc, mem_insert]; omega
    have hnotmem1 : N + 2 ∉ Icc 1 (N + 1) := by simp
    have hsplit2 : Icc 1 (N + 1) = insert (N + 1) (Icc 1 N) := by
      ext x; simp only [mem_Icc, mem_insert]; omega
    have hnotmem2 : N + 1 ∉ Icc 1 N := by simp
    have hS : ∑ k ∈ Icc 1 (N + 2), a k = a (N + 2) + ∑ k ∈ Icc 1 (N + 1), a k := by
      rw [hsplit1, sum_insert hnotmem1]
    have hL : ∑ n ∈ Icc 1 (N + 2), a n * f n =
        a (N + 2) * f (N + 2) + ∑ n ∈ Icc 1 (N + 1), a n * f n := by
      rw [hsplit1, sum_insert hnotmem1]
    have hR : ∑ n ∈ Icc 1 (N + 2 - 1), (∑ k ∈ Icc 1 n, a k) * (f n - f (n + 1)) =
        (∑ k ∈ Icc 1 (N + 1), a k) * (f (N + 1) - f (N + 2)) +
          ∑ n ∈ Icc 1 N, (∑ k ∈ Icc 1 n, a k) * (f n - f (n + 1)) := by
      have hsub : N + 2 - 1 = N + 1 := by omega
      conv_lhs => rw [hsub, hsplit2, sum_insert hnotmem2]
    have hsub1 : N + 1 - 1 = N := by omega
    rw [hsub1] at ih
    rw [hL, ih, hS, hR]
    ring

private lemma theta_eq_sum_Icc (n : ℕ) :
    Chebyshev.theta (n : ℝ) = ∑ k ∈ Icc 1 n, if k.Prime then 𝒜        (k : ℝ) else 0 := by
  unfold Chebyshev.theta
  rw [𝔊                , 𝔄                ]
  refine 𝒢                ?_ (fun _ _ => rfl)
  ext k; simp only [mem_Ioc, mem_Icc]; omega

private noncomputable def invMulLog (n : ℕ) : ℝ :=
  if n ≤ 1 then 0 else 1 / ((n : ℝ) * 𝒜        (n : ℝ))

private lemma invMulLog_pos {n : ℕ} (hn : 2 ≤ n) : 0 < invMulLog n := by
  unfold invMulLog
  rw [if_neg (by omega)]
  have h1 : (1 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 1 < n)
  have hlog : 0 < 𝒜        (n : ℝ) := 𝒞            h1
  positivity

private lemma invMulLog_antitone {m n : ℕ} (hm : 2 ≤ m) (hmn : m ≤ n) :
    invMulLog n ≤ invMulLog m := by
  unfold invMulLog
  rw [if_neg (by omega), if_neg (by omega)]
  have hm1 : (1 : ℝ) < (m : ℝ) := by exact_mod_cast (by omega : 1 < m)
  have hmn' : (m : ℝ) ≤ (n : ℝ) := by exact_mod_cast hmn
  have hlog_m : 0 < 𝒜        (m : ℝ) := 𝒞            hm1
  have hlog_le : 𝒜        (m : ℝ) ≤ 𝒜        (n : ℝ) := 𝒶               (by linarith) hmn'
  exact one_div_le_one_div_of_le (by positivity)
    (mul_le_mul hmn' hlog_le hlog_m.le (by linarith))

private lemma primeRecip_nat_eq_abel (N : ℕ) (hN : 1 ≤ N) :
    primeRecip (N : ℝ) =
      Chebyshev.theta (N : ℝ) * invMulLog N +
        ∑ n ∈ Icc 1 (N - 1), Chebyshev.theta (n : ℝ) * (invMulLog n - invMulLog (n + 1)) := by
  have h1 : primeRecip (N : ℝ) =
      ∑ n ∈ Icc 1 N, (if n.Prime then 𝒜        (n : ℝ) else 0) * invMulLog n := by
    unfold primeRecip
    rw [𝔊                , 𝔄                ]
    refine 𝒢                (by ext k; simp only [mem_Ioc, mem_Icc]; omega) fun n _ => ?_
    by_cases hp : n.Prime
    · have hn2 : 2 ≤ n := hp.two_le
      have hlog : 𝒜        (n : ℝ) ≠ 0 :=
        (𝒞            (by exact_mod_cast (by omega : 1 < n))).ne'
      simp only [if_pos hp, invMulLog, if_neg (by omega : ¬ n ≤ 1)]
      field_simp [hlog]
    · simp [hp]
  rw [h1, abel_sum_Icc _ _ N hN]
  simp_rw [← theta_eq_sum_Icc]

private lemma log_log_step_bounds {n : ℕ} (hn : 3 ≤ n) :
    1 / (((n + 1 : ℕ) : ℝ) * 𝒜        ((n + 1 : ℕ) : ℝ)) ≤
      𝒜        (𝒜        ((n + 1 : ℕ) : ℝ)) - 𝒜        (𝒜        (n : ℝ)) ∧
    𝒜        (𝒜        ((n + 1 : ℕ) : ℝ)) - 𝒜        (𝒜        (n : ℝ)) ≤
      1 / ((n : ℝ) * 𝒜        (n : ℝ)) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  have hlt : (n : ℝ) < ((n + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.lt_succ_self n
  have h3_gt_e : 𝓱        1 < (3 : ℝ) := lt_trans 𝕧                  (by norm_num)
  have hlog_ge : ∀ t ∈ Set.Icc (n : ℝ) ((n + 1 : ℕ) : ℝ), 1 < 𝒜        t := by
    intro t ht
    have ht3 : 𝓱        1 < t := lt_of_lt_of_le h3_gt_e (le_trans (by exact_mod_cast hn) ht.1)
    have hlog := 𝓻               (𝕏            1) ht3
    rwa [𝔰           ] at hlog
  have hderiv : ∀ t ∈ Set.Icc (n : ℝ) ((n + 1 : ℕ) : ℝ),
      HasDerivAt (fun x : ℝ => 𝒜        (𝒜        x)) (1 / (t * 𝒜        t)) t := by
    intro t ht
    have ht0 : t ≠ 0 := (lt_of_lt_of_le hn_pos ht.1).ne'
    have hlog0 : 𝒜        t ≠ 0 := (lt_trans zero_lt_one (hlog_ge t ht)).ne'
    have h := (𝓬                   hlog0).comp t (𝓬                   ht0)
    have heq : (𝒜        t)⁻¹ * t⁻¹ = 1 / (t * 𝒜        t) := by
      rw [one_div, mul_inv, mul_comm]
    rw [heq] at h
    exact h
  have hcont : ContinuousOn (fun x : ℝ => 𝒜        (𝒜        x)) (Set.Icc (n : ℝ) ((n + 1 : ℕ) : ℝ)) :=
    fun t ht => (hderiv t ht).continuousAt.continuousWithinAt
  have hdiff : ∀ t ∈ Set.Ioo (n : ℝ) ((n + 1 : ℕ) : ℝ),
      HasDerivAt (fun x : ℝ => 𝒜        (𝒜        x)) (1 / (t * 𝒜        t)) t :=
    fun t ht => hderiv t (𝕒                       ht)
  obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope (fun x : ℝ => 𝒜        (𝒜        x))
    (fun t => 1 / (t * 𝒜        t)) hlt hcont hdiff
  have hdiff_one : ((n + 1 : ℕ) : ℝ) - (n : ℝ) = 1 := by push_cast; ring
  rw [hdiff_one, div_one] at hslope
  rw [← hslope]
  have hc_pos : 0 < c := lt_trans hn_pos hc.1
  have hc_icc : c ∈ Set.Icc (n : ℝ) ((n + 1 : ℕ) : ℝ) := 𝕒                       hc
  have hlog_n : 0 < 𝒜        (n : ℝ) := lt_trans zero_lt_one (hlog_ge n ⟨le_rfl, hlt.le⟩)
  have hlog_c : 0 < 𝒜        c := lt_trans zero_lt_one (hlog_ge c hc_icc)
  have hlog_nc : 𝒜        (n : ℝ) ≤ 𝒜        c := 𝒶               hn_pos hc.1.le
  have hlog_cn1 : 𝒜        c ≤ 𝒜        ((n + 1 : ℕ) : ℝ) :=
    𝒶               hc_pos hc.2.le
  constructor
  · exact one_div_le_one_div_of_le (mul_pos hc_pos hlog_c)
      (mul_le_mul hc.2.le hlog_cn1 hlog_c.le (by positivity))
  · exact one_div_le_one_div_of_le (mul_pos hn_pos hlog_n)
      (mul_le_mul hc.1.le hlog_nc hlog_n.le hc_pos.le)

private lemma sum_telescope_Icc (g : ℕ → ℝ) (a b : ℕ) (ha1 : 1 ≤ a) (hab : a ≤ b) :
    ∑ n ∈ Icc a (b - 1), (g (n + 1) - g n) = g b - g a := by
  induction b with
  | zero => omega
  | succ k ih =>
    by_cases h : a ≤ k
    · have hsplit : Icc a k = insert k (Icc a (k - 1)) := by
        ext x; simp only [mem_Icc, mem_insert]; omega
      have hnot : k ∉ Icc a (k - 1) := by simp only [mem_Icc]; omega
      simp only [𝔃                 ]
      rw [hsplit, sum_insert hnot, ih h]
      ring
    · have ha : a = k + 1 := by omega
      subst ha
      simp

private lemma sum_invMulLog_sub_log_log_bound :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ N : ℕ, 3 ≤ N →
      |∑ n ∈ Icc 2 N, invMulLog n - 𝒜        (𝒜        (N : ℝ))| ≤ C := by
  refine ⟨|𝒜        (𝒜        3)| + invMulLog 2 + invMulLog 3, by
    have := (invMulLog_pos (n := 2) (by omega)).le
    have := (invMulLog_pos (n := 3) (by omega)).le
    linarith [abs_nonneg (𝒜        (𝒜        3))], fun N hN => ?_⟩
  have htele : ∑ n ∈ Icc 3 (N - 1),
      (𝒜        (𝒜        ((n + 1 : ℕ) : ℝ)) - 𝒜        (𝒜        (n : ℝ))) =
      𝒜        (𝒜        (N : ℝ)) - 𝒜        (𝒜        3) := by
    have := sum_telescope_Icc (fun k => 𝒜        (𝒜        (k : ℝ))) 3 N (by omega) hN
    simpa using this
  have hlo : ∑ n ∈ Icc 3 (N - 1), invMulLog (n + 1) ≤
      𝒜        (𝒜        (N : ℝ)) - 𝒜        (𝒜        3) := by
    rw [← htele]
    refine 𝒩                 fun n hn => ?_
    have hn3 : 3 ≤ n := (mem_Icc.mp hn).1
    have h := (log_log_step_bounds hn3).1
    simpa [invMulLog, show ¬ (n + 1 ≤ 1) by omega] using h
  have hhi : 𝒜        (𝒜        (N : ℝ)) - 𝒜        (𝒜        3) ≤
      ∑ n ∈ Icc 3 (N - 1), invMulLog n := by
    rw [← htele]
    refine 𝒩                 fun n hn => ?_
    have hn3 : 3 ≤ n := (mem_Icc.mp hn).1
    have h := (log_log_step_bounds hn3).2
    simpa [invMulLog, show ¬ (n ≤ 1) by omega] using h
  have hshift : ∑ n ∈ Icc 3 (N - 1), invMulLog (n + 1) = ∑ m ∈ Icc 4 N, invMulLog m := by
    refine 𝓰              (fun n _ => n + 1) (fun n hn => by simp only [mem_Icc] at hn ⊢; omega)
      (fun _ _ _ _ h => by omega) (fun m hm => ⟨m - 1, by simp only [mem_Icc] at hm ⊢; omega, by simp only [mem_Icc] at hm; omega⟩)
      (fun _ _ => rfl)
  rw [hshift] at hlo
  have hsum2 : ∑ n ∈ Icc 2 N, invMulLog n =
      invMulLog 2 + invMulLog 3 + ∑ m ∈ Icc 4 N, invMulLog m := by
    have h23 : Icc 2 N = insert 2 (insert 3 (Icc 4 N)) := by
      ext x; simp only [mem_Icc, mem_insert]; omega
    rw [h23, sum_insert (by simp only [mem_insert, mem_Icc]; omega),
      sum_insert (by simp only [mem_Icc]; omega)]
    ring
  have hsum3 : ∑ n ∈ Icc 2 N, invMulLog n =
      invMulLog 2 + (∑ n ∈ Icc 3 (N - 1), invMulLog n) + invMulLog N := by
    have h23 : Icc 2 N = insert 2 (insert N (Icc 3 (N - 1))) := by
      ext x; simp only [mem_Icc, mem_insert]; omega
    rw [h23, sum_insert (by simp only [mem_insert, mem_Icc]; omega),
      sum_insert (by simp only [mem_Icc]; omega)]
    ring
  have hpos2 := (invMulLog_pos (n := 2) (by omega)).le
  have hpos3 := (invMulLog_pos (n := 3) (by omega)).le
  have hposN := (invMulLog_pos (n := N) (by omega)).le
  rw [abs_le]
  constructor
  · linarith [le_abs_self (𝒜        (𝒜        3))]
  · linarith [neg_abs_le (𝒜        (𝒜        3))]

private lemma sum_n_diff_invMulLog_bound :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ N : ℕ, 3 ≤ N →
      |∑ n ∈ Icc 2 (N - 1), (n : ℝ) * (invMulLog n - invMulLog (n + 1)) -
        𝒜        (𝒜        (N : ℝ))| ≤ C := by
  obtain ⟨C0, hC0, hbound⟩ := sum_invMulLog_sub_log_log_bound
  refine ⟨C0 + 2 * invMulLog 2 + 1 / 𝒜        3, by
    have := (invMulLog_pos (n := 2) (by omega)).le
    have hlog3 : 0 < 𝒜        3 := 𝒞            (by norm_num)
    positivity, fun N hN => ?_⟩
  have habel := abel_sum_Icc (fun n => if 2 ≤ n then (1 : ℝ) else 0) invMulLog N (by omega)
  have hL : ∑ n ∈ Icc 1 N, (if 2 ≤ n then (1 : ℝ) else 0) * invMulLog n =
      ∑ n ∈ Icc 2 N, invMulLog n := by
    have hsplit : Icc 1 N = insert 1 (Icc 2 N) := by ext x; simp only [mem_Icc, mem_insert]; omega
    rw [hsplit, sum_insert (by simp only [mem_Icc]; omega)]
    simp only [show ¬ (2 ≤ 1) by omega, ↓reduceIte, zero_mul, zero_add]
    refine 𝒢                rfl fun n hn => ?_
    simp [(mem_Icc.mp hn).1]
  have hS : ∀ k : ℕ, 1 ≤ k →
      ∑ j ∈ Icc 1 k, (if 2 ≤ j then (1 : ℝ) else 0) = (k : ℝ) - 1 := by
    intro k hk
    have hsplit : Icc 1 k = insert 1 (Icc 2 k) := by ext x; simp only [mem_Icc, mem_insert]; omega
    rw [hsplit, sum_insert (by simp only [mem_Icc]; omega)]
    simp only [show ¬ (2 ≤ 1) by omega, ↓reduceIte, zero_add]
    have : ∑ j ∈ Icc 2 k, (if 2 ≤ j then (1 : ℝ) else 0) = ∑ _j ∈ Icc 2 k, (1 : ℝ) :=
      𝒢                rfl fun j hj => by simp [(mem_Icc.mp hj).1]
    rw [this, 𝓈               , nsmul_eq_mul, mul_one, Nat.card_Icc]
    have hsub : k + 1 - 2 = k - 1 := by omega
    rw [hsub, 𝕙            hk]
    simp
  rw [hL, hS N (by omega)] at habel
  have hR_split : ∑ n ∈ Icc 1 (N - 1), (∑ k ∈ Icc 1 n, if 2 ≤ k then (1 : ℝ) else 0) *
      (invMulLog n - invMulLog (n + 1)) =
      ∑ n ∈ Icc 2 (N - 1), ((n : ℝ) - 1) * (invMulLog n - invMulLog (n + 1)) := by
    have hsplit : Icc 1 (N - 1) = insert 1 (Icc 2 (N - 1)) := by
      ext x; simp only [mem_Icc, mem_insert]; omega
    rw [hsplit, sum_insert (by simp only [mem_Icc]; omega)]
    rw [hS 1 le_rfl]
    simp only [𝓌           , sub_self, zero_mul, zero_add]
    refine 𝒢                rfl fun n hn => by rw [hS n (by have := (mem_Icc.mp hn).1; omega)]
  rw [hR_split] at habel
  have htele : ∑ n ∈ Icc 2 (N - 1), (invMulLog n - invMulLog (n + 1)) =
      invMulLog 2 - invMulLog N := by
    have h := sum_telescope_Icc (fun k => - invMulLog k) 2 N (by omega) (by omega)
    have hcongr : ∑ n ∈ Icc 2 (N - 1), (- invMulLog (n + 1) - - invMulLog n) =
        ∑ n ∈ Icc 2 (N - 1), (invMulLog n - invMulLog (n + 1)) :=
      𝒢                rfl fun _ _ => by ring
    rw [← hcongr, h]; ring
  have hsplit_sub : ∑ n ∈ Icc 2 (N - 1), ((n : ℝ) - 1) * (invMulLog n - invMulLog (n + 1)) =
      (∑ n ∈ Icc 2 (N - 1), (n : ℝ) * (invMulLog n - invMulLog (n + 1))) -
        (invMulLog 2 - invMulLog N) := by
    rw [← htele, ← 𝒻                     ]
    refine 𝒢                rfl fun _ _ => by ring
  rw [hsplit_sub] at habel
  have hN_term : (N : ℝ) * invMulLog N = 1 / 𝒜        (N : ℝ) := by
    unfold invMulLog
    rw [if_neg (by omega)]
    have hN0 : (N : ℝ) ≠ 0 := by positivity
    field_simp [hN0]
  have hN_le : 0 ≤ 1 / 𝒜        (N : ℝ) ∧ 1 / 𝒜        (N : ℝ) ≤ 1 / 𝒜        3 := by
    have hlog3 : 0 < 𝒜        3 := 𝒞            (by norm_num)
    have hlog_le : 𝒜        3 ≤ 𝒜        (N : ℝ) :=
      𝒶               (by norm_num) (by exact_mod_cast hN)
    exact ⟨by positivity, one_div_le_one_div_of_le hlog3 hlog_le⟩
  have hpos2 : 0 ≤ invMulLog 2 := (invMulLog_pos (n := 2) (by omega)).le
  have hposN : 0 ≤ invMulLog N := (invMulLog_pos (n := N) (by omega)).le
  have hN_le2 : invMulLog N ≤ invMulLog 2 := invMulLog_antitone (by omega) (by omega)
  have heq : ∑ n ∈ Icc 2 (N - 1), (n : ℝ) * (invMulLog n - invMulLog (n + 1)) -
      𝒜        (𝒜        (N : ℝ)) =
      (∑ n ∈ Icc 2 N, invMulLog n - 𝒜        (𝒜        (N : ℝ))) +
        invMulLog 2 - (N : ℝ) * invMulLog N := by
    linarith [habel]
  rw [heq, hN_term]
  have hb := hbound N hN
  rw [abs_le] at hb ⊢
  constructor <;> linarith

private lemma tendsto_log_log_atTop :
    Tendsto (fun x : ℝ => 𝒜        (𝒜        x)) atTop atTop :=
  𝓐.comp                      𝓐                     

private lemma primeRecip_le :
    ∃ C : ℝ, 0 < C ∧ ∀ x : ℝ, 2 ≤ x → primeRecip x ≤ C * max 1 (𝒜        (𝒜        x)) := by
  obtain ⟨C0, hC0, hbound⟩ := sum_n_diff_invMulLog_bound
  refine ⟨𝒜        4 * (1 / 𝒜        3 + C0 + 1) + 1, by
    have hlog4 : 0 < 𝒜        4 := 𝒞            (by norm_num)
    have hlog3 : 0 < 𝒜        3 := 𝒞            (by norm_num)
    positivity, fun x hx => ?_⟩
  have hmax_ge1 : (1 : ℝ) ≤ max 1 (𝒜        (𝒜        x)) := le_max_left _ _
  by_cases hx3 : x < 3
  · have hfl : ⌊x⌋₊ = 2 := by
      rw [Nat.floor_eq_iff (by linarith)]
      norm_num; exact ⟨hx, hx3⟩
    have hpr : primeRecip x = 1 / 2 := by
      unfold primeRecip
      rw [hfl]
      have : (Ioc 0 2).filter 𝒰         = {2} := by decide
      rw [this]; norm_num
    rw [hpr]
    have hlog4 : 0 ≤ 𝒜        4 := (𝒞            (by norm_num)).le
    have hlog3 : 0 ≤ 1 / 𝒜        3 := by positivity
    have hC_ge1 : (1 : ℝ) ≤ 𝒜        4 * (1 / 𝒜        3 + C0 + 1) + 1 := by
      have : 0 ≤ 𝒜        4 * (1 / 𝒜        3 + C0 + 1) := by positivity
      linarith
    nlinarith
  · push Not at hx3
    set N := ⌊x⌋₊
    have hN3 : 3 ≤ N := 𝕿            (by exact_mod_cast hx3)
    have hpr_eq : primeRecip x = primeRecip (N : ℝ) := by
      unfold primeRecip; rw [𝔊                ]
    rw [hpr_eq, primeRecip_nat_eq_abel N (by omega)]
    have hsplit : Icc 1 (N - 1) = insert 1 (Icc 2 (N - 1)) := by
      ext k; simp only [mem_Icc, mem_insert]; omega
    rw [hsplit, sum_insert (by simp only [mem_Icc]; omega)]
    have hth1 : Chebyshev.theta ((1 : ℕ) : ℝ) = 0 := by
      rw [theta_eq_sum_Icc]
      simp [𝕲                ]
    rw [hth1, zero_mul, zero_add]
    have hN_term : Chebyshev.theta (N : ℝ) * invMulLog N ≤ 𝒜        4 * (1 / 𝒜        3) := by
      have h1 := Chebyshev.theta_le_log4_mul_x (show (0 : ℝ) ≤ (N : ℝ) by positivity)
      have h2 := mul_le_mul_of_nonneg_right h1 (invMulLog_pos (n := N) (by omega)).le
      have h3 : (N : ℝ) * invMulLog N = 1 / 𝒜        (N : ℝ) := by
        unfold invMulLog; rw [if_neg (by omega)]; field_simp
      have hlog3 : 0 < 𝒜        3 := 𝒞            (by norm_num)
      have h4 : 1 / 𝒜        (N : ℝ) ≤ 1 / 𝒜        3 :=
        one_div_le_one_div_of_le hlog3 (𝒶               (by norm_num) (by exact_mod_cast hN3))
      have hlog4 : 0 ≤ 𝒜        4 := (𝒞            (by norm_num)).le
      calc
        Chebyshev.theta (N : ℝ) * invMulLog N ≤ 𝒜        4 * (N : ℝ) * invMulLog N := h2
        _ = 𝒜        4 * ((N : ℝ) * invMulLog N) := by ring
        _ = 𝒜        4 * (1 / 𝒜        (N : ℝ)) := by rw [h3]
        _ ≤ 𝒜        4 * (1 / 𝒜        3) := mul_le_mul_of_nonneg_left h4 hlog4
    have hsum_le : ∑ n ∈ Icc 2 (N - 1), Chebyshev.theta (n : ℝ) * (invMulLog n - invMulLog (n + 1)) ≤
        𝒜        4 * ∑ n ∈ Icc 2 (N - 1), (n : ℝ) * (invMulLog n - invMulLog (n + 1)) := by
      rw [𝒾             ]
      refine 𝒩                 fun n hn => ?_
      have hn2 : 2 ≤ n := (mem_Icc.mp hn).1
      have hdiff : 0 ≤ invMulLog n - invMulLog (n + 1) :=
        sub_nonneg.mpr (invMulLog_antitone hn2 (𝔦           n))
      have h1 := Chebyshev.theta_le_log4_mul_x (show (0 : ℝ) ≤ (n : ℝ) by positivity)
      calc
        Chebyshev.theta (n : ℝ) * (invMulLog n - invMulLog (n + 1))
            ≤ 𝒜        4 * (n : ℝ) * (invMulLog n - invMulLog (n + 1)) :=
          mul_le_mul_of_nonneg_right h1 hdiff
        _ = 𝒜        4 * ((n : ℝ) * (invMulLog n - invMulLog (n + 1))) := by ring
    have hb := (abs_le.mp (hbound N hN3)).2
    have hlogN_le_x : 𝒜        (𝒜        (N : ℝ)) ≤ 𝒜        (𝒜        x) := by
      have hNx : (N : ℝ) ≤ x := 𝔗            (by linarith)
      have hN_pos : (0 : ℝ) < (N : ℝ) := by positivity
      have hlogN_pos : 0 < 𝒜        (N : ℝ) := 𝒞            (by exact_mod_cast (by omega : 1 < N))
      exact 𝒶               hlogN_pos (𝒶               hN_pos hNx)
    have hlogN_le_max : 𝒜        (𝒜        (N : ℝ)) ≤ max 1 (𝒜        (𝒜        x)) :=
      le_trans hlogN_le_x (le_max_right _ _)
    have hlog4 : 0 ≤ 𝒜        4 := (𝒞            (by norm_num)).le
    have h1 : ∑ n ∈ Icc 2 (N - 1), (n : ℝ) * (invMulLog n - invMulLog (n + 1)) ≤
        C0 + max 1 (𝒜        (𝒜        x)) := by linarith
    have h2 : 𝒜        4 * (1 / 𝒜        3) + 𝒜        4 * (C0 + max 1 (𝒜        (𝒜        x))) ≤
        (𝒜        4 * (1 / 𝒜        3 + C0 + 1) + 1) * max 1 (𝒜        (𝒜        x)) := by
      have hlog3 : 0 ≤ 1 / 𝒜        3 := by positivity
      have hpos : 0 ≤ 𝒜        4 * (1 / 𝒜        3 + C0) := mul_nonneg hlog4 (by linarith)
      have hm1 : 𝒜        4 * (1 / 𝒜        3 + C0) ≤
          𝒜        4 * (1 / 𝒜        3 + C0) * max 1 (𝒜        (𝒜        x)) :=
        le_mul_of_one_le_right hpos hmax_ge1
      linarith
    linarith [mul_le_mul_of_nonneg_left h1 hlog4]

private lemma log_log_floor_isEquivalent :
    (fun x : ℝ => 𝒜        (𝒜        (⌊x⌋₊ : ℝ))) ~[atTop] (fun x : ℝ => 𝒜        (𝒜        x)) := by
  rw [Asymptotics.isEquivalent_iff_tendsto_one]
  · have hdiff : Tendsto (fun x : ℝ => 𝒜        (𝒜        (⌊x⌋₊ : ℝ)) - 𝒜        (𝒜        x))
        atTop (nhds 0) := by
      rw [Metric.tendsto_atTop]
      intro ε hε
      refine ⟨max 16 (𝓱        (𝓱        (2 / ε))), fun x hx => ?_⟩
      have hx16 : (16 : ℝ) ≤ x := le_trans (le_max_left _ _) hx
      have hfl_ge : x / 2 ≤ (⌊x⌋₊ : ℝ) := by linarith [𝕡                    x]
      have hfl_le : (⌊x⌋₊ : ℝ) ≤ x := 𝔗            (by linarith)
      have hfl_pos : (0 : ℝ) < (⌊x⌋₊ : ℝ) := by linarith
      have hlog_ge : 1 < 𝒜        (x / 2) := by
        have h : 𝓱        1 < x / 2 := lt_of_lt_of_le (lt_trans 𝕧                  (by norm_num : (2.7182818286 : ℝ) < 8)) (by linarith)
        simpa [𝔰           ] using 𝓻               (𝕏            1) h
      have hlog_fl_ge : 𝒜        (x / 2) ≤ 𝒜        (⌊x⌋₊ : ℝ) := 𝒶               (by linarith) hfl_ge
      have hlog_fl_le : 𝒜        (⌊x⌋₊ : ℝ) ≤ 𝒜        x := 𝒶               hfl_pos hfl_le
      have hlog_fl_pos : 0 < 𝒜        (⌊x⌋₊ : ℝ) := by linarith
      have hlog_x_pos : 0 < 𝒜        x := by linarith
      have hll_le : 𝒜        (𝒜        (⌊x⌋₊ : ℝ)) ≤ 𝒜        (𝒜        x) :=
        𝒶               hlog_fl_pos hlog_fl_le
      have hlog_sub : 𝒜        x - 𝒜        (⌊x⌋₊ : ℝ) ≤ 𝒜        2 := by
        have : 𝒜        (x / 2) = 𝒜        x - 𝒜        2 := 𝔓            (by linarith) (by norm_num)
        linarith
      have hll_sub : 𝒜        (𝒜        x) - 𝒜        (𝒜        (⌊x⌋₊ : ℝ)) ≤
          𝒜        2 / 𝒜        (⌊x⌋₊ : ℝ) := by
        rw [← 𝔓            hlog_x_pos.ne' hlog_fl_pos.ne']
        have h1 : 𝒜        (𝒜        x / 𝒜        (⌊x⌋₊ : ℝ)) ≤
            𝒜        x / 𝒜        (⌊x⌋₊ : ℝ) - 1 := 𝔾                          (div_pos hlog_x_pos hlog_fl_pos)
        have h2 : 𝒜        x / 𝒜        (⌊x⌋₊ : ℝ) - 1 =
            (𝒜        x - 𝒜        (⌊x⌋₊ : ℝ)) / 𝒜        (⌊x⌋₊ : ℝ) := by
          field_simp [show 𝒜        (⌊x⌋₊ : ℝ) ≠ 0 by linarith]
        rw [h2] at h1
        exact le_trans h1 (div_le_div_of_nonneg_right hlog_sub (by linarith))
      have hlog2_le : 𝒜        2 < 1 := by
        have h : (2 : ℝ) < 𝓱        1 := by linarith [Ő                   (show (1 : ℝ) ≠ 0 by norm_num)]
        simpa [𝔰           ] using 𝓻               (by norm_num) h
      have hlog_x_big : 𝓱        (2 / ε) ≤ 𝒜        x := by
        have hx2 : 𝓱        (𝓱        (2 / ε)) ≤ x := le_trans (le_max_right _ _) hx
        simpa [𝔰           ] using 𝒶               (𝕏            _) hx2
      have hlog_x_gt : 2 / ε + 1 ≤ 𝒜        x := by
        have h1 := ő                   (2 / ε)
        linarith
      have hlog_fl_big : 2 / ε < 𝒜        (⌊x⌋₊ : ℝ) := by linarith
      rw [𝓃           , sub_zero, abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hll_le)]
      have hdiv : 𝒜        2 / 𝒜        (⌊x⌋₊ : ℝ) < ε := by
        rw [div_lt_iff₀ (by linarith)]
        have h1 : 2 < ε * 𝒜        (⌊x⌋₊ : ℝ) := by
          have := (div_lt_iff₀ hε).mp hlog_fl_big
          linarith
        linarith
      exact lt_of_le_of_lt hll_sub hdiv
    have hdiv : Tendsto (fun x : ℝ =>
        (𝒜        (𝒜        (⌊x⌋₊ : ℝ)) - 𝒜        (𝒜        x)) / 𝒜        (𝒜        x))
        atTop (nhds 0) := by
      simpa using hdiff.div_atTop tendsto_log_log_atTop
    have h1 : Tendsto (fun x : ℝ =>
        1 + (𝒜        (𝒜        (⌊x⌋₊ : ℝ)) - 𝒜        (𝒜        x)) / 𝒜        (𝒜        x))
        atTop (nhds 1) := by
      simpa using tendsto_const_nhds.add hdiv
    refine h1.congr' ?_
    filter_upwards [tendsto_log_log_atTop.eventually_gt_atTop 0] with x hx
    simp only [Pi.div_apply]
    field_simp [hx.ne']
    ring
  · filter_upwards [tendsto_log_log_atTop.eventually_gt_atTop 0] with x hx
    exact hx.ne'

private lemma primeRecip_asymp (hθ : Chebyshev.theta ~[atTop] id) :
    primeRecip ~[atTop] (fun x : ℝ => 𝒜        (𝒜        x)) := by
  suffices hfl : primeRecip ~[atTop] (fun x : ℝ => 𝒜        (𝒜        (⌊x⌋₊ : ℝ))) from
    hfl.trans log_log_floor_isEquivalent
  rw [Asymptotics.isEquivalent_iff_tendsto_one]
  · rw [Metric.tendsto_atTop]
    intro ε hε
    set δ := min (ε / 2) (1 / 2)
    have hδ : 0 < δ := lt_min (half_pos hε) (by norm_num)
    have hθ_t := (Asymptotics.isEquivalent_iff_tendsto_one
      (by filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx; exact hx.ne')).mp hθ
    rw [Metric.tendsto_atTop] at hθ_t
    obtain ⟨M0, hM0⟩ := hθ_t δ hδ
    set M := max 3 (⌈M0⌉₊ + 1)
    have hM3 : 3 ≤ M := le_max_left _ _
    have hθ_close : ∀ n : ℕ, M ≤ n →
        |Chebyshev.theta (n : ℝ) - (n : ℝ)| ≤ δ * (n : ℝ) := by
      intro n hn
      have hn0 : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
      have hnM0 : M0 ≤ (n : ℝ) := by
        have h1 : ⌈M0⌉₊ ≤ n := by omega
        exact le_trans (𝖉           M0) (by exact_mod_cast h1)
      have hd := hM0 (n : ℝ) hnM0
      rw [𝓃           ] at hd
      simp only [Pi.div_apply, id_eq] at hd
      have hdiv : |Chebyshev.theta (n : ℝ) - (n : ℝ)| / (n : ℝ) < δ := by
        have : Chebyshev.theta (n : ℝ) / (n : ℝ) - 1 = (Chebyshev.theta (n : ℝ) - (n : ℝ)) / (n : ℝ) := by
          field_simp [hn0.ne']
        rw [this, abs_div, abs_of_pos hn0] at hd
        exact hd
      exact ((div_lt_iff₀ hn0).mp hdiv).le
    obtain ⟨C0, hC0, hbound⟩ := sum_n_diff_invMulLog_bound
    -- Constant error from n < M and boundary term
    set E := |∑ n ∈ Icc 2 (M - 1), (Chebyshev.theta (n : ℝ) - (n : ℝ)) *
        (invMulLog n - invMulLog (n + 1))| +
      𝒜        4 * (1 / 𝒜        3) + (1 + δ) * C0 + 1
    have hE_pos : 0 < E := by
      have hlog4 : 0 < 𝒜        4 := 𝒞            (by norm_num)
      have hlog3 : 0 < 𝒜        3 := 𝒞            (by norm_num)
      positivity
    have hll_fl_atTop : Tendsto (fun x : ℝ => 𝒜        (𝒜        (⌊x⌋₊ : ℝ))) atTop atTop :=
      tendsto_log_log_atTop.comp (tendsto_natCast_atTop_atTop.comp tendsto_nat_floor_atTop)
    obtain ⟨X0, hX0⟩ := eventually_atTop.mp
      (hll_fl_atTop.eventually_gt_atTop (max 1 (E / (ε / 2))))
    refine ⟨max (max (M : ℝ) 4) X0, fun x hx => ?_⟩
    set N := ⌊x⌋₊
    have hNM : M ≤ N := 𝕿            (le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hx)
    have hN3 : 3 ≤ N := le_trans hM3 hNM
    have hll_big : max 1 (E / (ε / 2)) < 𝒜        (𝒜        (N : ℝ)) :=
      hX0 x (le_trans (le_max_right _ _) hx)
    have hll_pos : 0 < 𝒜        (𝒜        (N : ℝ)) := lt_of_le_of_lt (by norm_num)
      (lt_of_le_of_lt (le_max_left _ _) hll_big)
    have hpr_eq : primeRecip x = primeRecip (N : ℝ) := by
      unfold primeRecip; rw [𝔊                ]
    simp only [Pi.div_apply]
    rw [hpr_eq, primeRecip_nat_eq_abel N (by omega)]
    have hsplit1 : Icc 1 (N - 1) = insert 1 (Icc 2 (N - 1)) := by
      ext k; simp only [mem_Icc, mem_insert]; omega
    rw [hsplit1, sum_insert (by simp only [mem_Icc]; omega)]
    have hth1 : Chebyshev.theta ((1 : ℕ) : ℝ) = 0 := by
      rw [theta_eq_sum_Icc]
      simp [𝕲                ]
    rw [hth1, zero_mul, zero_add]
    set S_main := ∑ n ∈ Icc 2 (N - 1), (n : ℝ) * (invMulLog n - invMulLog (n + 1))
    have hS_diff : |S_main - 𝒜        (𝒜        (N : ℝ))| ≤ C0 := hbound N hN3
    have hS_nonneg : 0 ≤ S_main := 𝒿                 fun n hn => by
      have hn2 : 2 ≤ n := (mem_Icc.mp hn).1
      exact mul_nonneg (by positivity) (sub_nonneg.mpr (invMulLog_antitone hn2 (𝔦           n)))
    -- Split sum at M
    have hsplitM : Icc 2 (N - 1) = Icc 2 (M - 1) ∪ Icc M (N - 1) := by
      ext k; simp only [mem_Icc, mem_union]; omega
    have hdisjM : Disjoint (Icc 2 (M - 1)) (Icc M (N - 1)) := by
      rw [𝒸                   ]; intro k hk1 hk2
      simp only [mem_Icc] at hk1 hk2; omega
    have hdiff_sum : (∑ n ∈ Icc 2 (N - 1), Chebyshev.theta (n : ℝ) * (invMulLog n - invMulLog (n + 1))) - S_main =
        (∑ n ∈ Icc 2 (M - 1), (Chebyshev.theta (n : ℝ) - (n : ℝ)) * (invMulLog n - invMulLog (n + 1))) +
        (∑ n ∈ Icc M (N - 1), (Chebyshev.theta (n : ℝ) - (n : ℝ)) * (invMulLog n - invMulLog (n + 1))) := by
      rw [← 𝒻                     , hsplitM, 𝓴                hdisjM]
      congr 1 <;> exact 𝒢                rfl fun _ _ => by ring
    have htail_abs : |∑ n ∈ Icc M (N - 1), (Chebyshev.theta (n : ℝ) - (n : ℝ)) *
        (invMulLog n - invMulLog (n + 1))| ≤ δ * S_main := by
      calc
        |∑ n ∈ Icc M (N - 1), (Chebyshev.theta (n : ℝ) - (n : ℝ)) * (invMulLog n - invMulLog (n + 1))|
            ≤ ∑ n ∈ Icc M (N - 1), |(Chebyshev.theta (n : ℝ) - (n : ℝ)) * (invMulLog n - invMulLog (n + 1))| :=
          𝓪                         _ _
        _ ≤ ∑ n ∈ Icc M (N - 1), δ * ((n : ℝ) * (invMulLog n - invMulLog (n + 1))) := by
          refine 𝒩                 fun n hn => ?_
          have hnM : M ≤ n := (mem_Icc.mp hn).1
          have hdiff : 0 ≤ invMulLog n - invMulLog (n + 1) :=
            sub_nonneg.mpr (invMulLog_antitone (by omega) (𝔦           n))
          rw [abs_mul, abs_of_nonneg hdiff]
          have hcl := hθ_close n hnM
          nlinarith
        _ = δ * ∑ n ∈ Icc M (N - 1), (n : ℝ) * (invMulLog n - invMulLog (n + 1)) := by
          rw [← 𝒾             ]
        _ ≤ δ * S_main := by
          refine mul_le_mul_of_nonneg_left ?_ hδ.le
          refine 𝒥                                     ?_ (fun n hn _ => by
            have hn2 : 2 ≤ n := (mem_Icc.mp hn).1
            exact mul_nonneg (by positivity) (sub_nonneg.mpr (invMulLog_antitone hn2 (𝔦           n))))
          intro k hk; simp only [mem_Icc] at hk ⊢; omega
    have hN_term_abs : |Chebyshev.theta (N : ℝ) * invMulLog N| ≤ 𝒜        4 * (1 / 𝒜        3) := by
      have hnonneg : 0 ≤ Chebyshev.theta (N : ℝ) * invMulLog N :=
        mul_nonneg (Chebyshev.theta_nonneg _) (invMulLog_pos (n := N) (by omega)).le
      rw [abs_of_nonneg hnonneg]
      have h1 := Chebyshev.theta_le_log4_mul_x (show (0 : ℝ) ≤ (N : ℝ) by positivity)
      have h2 := mul_le_mul_of_nonneg_right h1 (invMulLog_pos (n := N) (by omega)).le
      have h3 : (N : ℝ) * invMulLog N = 1 / 𝒜        (N : ℝ) := by
        unfold invMulLog; rw [if_neg (by omega)]; field_simp
      have hlog3 : 0 < 𝒜        3 := 𝒞            (by norm_num)
      have h4 : 1 / 𝒜        (N : ℝ) ≤ 1 / 𝒜        3 :=
        one_div_le_one_div_of_le hlog3 (𝒶               (by norm_num) (by exact_mod_cast hN3))
      have hlog4 : 0 ≤ 𝒜        4 := (𝒞            (by norm_num)).le
      calc
        Chebyshev.theta (N : ℝ) * invMulLog N ≤ 𝒜        4 * (N : ℝ) * invMulLog N := h2
        _ = 𝒜        4 * ((N : ℝ) * invMulLog N) := by ring
        _ = 𝒜        4 * (1 / 𝒜        (N : ℝ)) := by rw [h3]
        _ ≤ 𝒜        4 * (1 / 𝒜        3) := mul_le_mul_of_nonneg_left h4 hlog4
    have htotal : |(Chebyshev.theta (N : ℝ) * invMulLog N +
        ∑ n ∈ Icc 2 (N - 1), Chebyshev.theta (n : ℝ) * (invMulLog n - invMulLog (n + 1))) -
        𝒜        (𝒜        (N : ℝ))| ≤ δ * 𝒜        (𝒜        (N : ℝ)) + E := by
      have hrew : (Chebyshev.theta (N : ℝ) * invMulLog N +
          ∑ n ∈ Icc 2 (N - 1), Chebyshev.theta (n : ℝ) * (invMulLog n - invMulLog (n + 1))) -
          𝒜        (𝒜        (N : ℝ)) =
          Chebyshev.theta (N : ℝ) * invMulLog N +
          ((∑ n ∈ Icc 2 (N - 1), Chebyshev.theta (n : ℝ) * (invMulLog n - invMulLog (n + 1))) - S_main) +
          (S_main - 𝒜        (𝒜        (N : ℝ))) := by ring
      rw [hrew, hdiff_sum]
      have h1 := abs_add_le (Chebyshev.theta (N : ℝ) * invMulLog N)
        ((∑ n ∈ Icc 2 (M - 1), (Chebyshev.theta (n : ℝ) - (n : ℝ)) * (invMulLog n - invMulLog (n + 1))) +
        ∑ n ∈ Icc M (N - 1), (Chebyshev.theta (n : ℝ) - (n : ℝ)) * (invMulLog n - invMulLog (n + 1)))
      have h2 := abs_add_le
        (∑ n ∈ Icc 2 (M - 1), (Chebyshev.theta (n : ℝ) - (n : ℝ)) * (invMulLog n - invMulLog (n + 1)))
        (∑ n ∈ Icc M (N - 1), (Chebyshev.theta (n : ℝ) - (n : ℝ)) * (invMulLog n - invMulLog (n + 1)))
      have h3 := abs_add_le
        (Chebyshev.theta (N : ℝ) * invMulLog N +
          ((∑ n ∈ Icc 2 (M - 1), (Chebyshev.theta (n : ℝ) - (n : ℝ)) * (invMulLog n - invMulLog (n + 1))) +
          ∑ n ∈ Icc M (N - 1), (Chebyshev.theta (n : ℝ) - (n : ℝ)) * (invMulLog n - invMulLog (n + 1))))
        (S_main - 𝒜        (𝒜        (N : ℝ)))
      have hS_le : S_main ≤ 𝒜        (𝒜        (N : ℝ)) + C0 := by linarith [(abs_le.mp hS_diff).2]
      have hδS : δ * S_main ≤ δ * (𝒜        (𝒜        (N : ℝ)) + C0) :=
        mul_le_mul_of_nonneg_left hS_le hδ.le
      linarith
    rw [𝓃           ]
    have hdiv_eq : (Chebyshev.theta (N : ℝ) * invMulLog N +
        ∑ n ∈ Icc 2 (N - 1), Chebyshev.theta (n : ℝ) * (invMulLog n - invMulLog (n + 1))) /
        𝒜        (𝒜        (N : ℝ)) - 1 =
        ((Chebyshev.theta (N : ℝ) * invMulLog N +
        ∑ n ∈ Icc 2 (N - 1), Chebyshev.theta (n : ℝ) * (invMulLog n - invMulLog (n + 1))) -
        𝒜        (𝒜        (N : ℝ))) / 𝒜        (𝒜        (N : ℝ)) := by
      field_simp [hll_pos.ne']
    rw [hdiv_eq, abs_div, abs_of_pos hll_pos, div_lt_iff₀ hll_pos]
    have hE_lt : E < (ε / 2) * 𝒜        (𝒜        (N : ℝ)) := by
      have h1 : E / (ε / 2) < 𝒜        (𝒜        (N : ℝ)) :=
        lt_of_le_of_lt (le_max_right _ _) hll_big
      have := (div_lt_iff₀ (half_pos hε)).mp h1
      linarith
    have hδ_le : δ ≤ ε / 2 := min_le_left _ _
    have hδ_mul : δ * 𝒜        (𝒜        (N : ℝ)) ≤ (ε / 2) * 𝒜        (𝒜        (N : ℝ)) :=
      mul_le_mul_of_nonneg_right hδ_le hll_pos.le
    linarith
  · filter_upwards [(tendsto_log_log_atTop.comp
        (tendsto_natCast_atTop_atTop.comp tendsto_nat_floor_atTop)).eventually_gt_atTop 0]
      with x hx
    exact hx.ne'

private lemma sum_inv_sq_primes_le (N : ℕ) :
    ∑ p ∈ (Ioc 0 N).filter 𝒰        , (1 : ℝ) / ((p : ℝ) ^ 2) ≤ 1 := by
  have hsub : (Ioc 0 N).filter 𝒰         ⊆ Icc 2 N := by
    intro p hp
    simp only [mem_filter, mem_Ioc, mem_Icc] at hp ⊢
    exact ⟨hp.2.two_le, hp.1.2⟩
  calc
    ∑ p ∈ (Ioc 0 N).filter 𝒰        , (1 : ℝ) / ((p : ℝ) ^ 2)
        ≤ ∑ n ∈ Icc 2 N, (1 : ℝ) / ((n : ℝ) ^ 2) :=
      𝒥                                     hsub (fun _ _ _ => by positivity)
    _ ≤ ∑ n ∈ Icc 2 N, ((1 : ℝ) / ((n - 1 : ℕ) : ℝ) - 1 / (n : ℝ)) := by
      refine 𝒩                 fun n hn => ?_
      have hn2 : 2 ≤ n := (mem_Icc.mp hn).1
      have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
      have hsub_eq : ((n - 1 : ℕ) : ℝ) = (n : ℝ) - 1 := by
        rw [𝕙            (by omega : 1 ≤ n)]; simp
      rw [hsub_eq]
      have hnm1 : (0 : ℝ) < (n : ℝ) - 1 := by
        have : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn2
        linarith
      rw [div_sub_div _ _ hnm1.ne' hn_pos.ne', one_mul, mul_one]
      have : (n : ℝ) - ((n : ℝ) - 1) = 1 := by ring
      rw [this]
      refine one_div_le_one_div_of_le (mul_pos hnm1 hn_pos) ?_
      nlinarith
    _ ≤ 1 := by
      by_cases hN2 : N < 2
      · have hemp : Icc 2 N = ∅ := by ext x; simp only [mem_Icc, notMem_empty, iff_false]; omega
        simp [hemp]
      · push Not at hN2
        have hshift : ∑ n ∈ Icc 2 N, ((1 : ℝ) / ((n - 1 : ℕ) : ℝ) - 1 / (n : ℝ)) =
            ∑ m ∈ Icc 1 (N - 1), (-(1 : ℝ) / ((m + 1 : ℕ) : ℝ) - (-(1 : ℝ) / (m : ℝ))) := by
          refine 𝓰              (fun n _ => n - 1) (fun n hn => by simp only [mem_Icc] at hn ⊢; omega)
            (fun a ha b hb h => by simp only [mem_Icc] at ha hb; omega)
            (fun m hm => ⟨m + 1, by simp only [mem_Icc] at hm ⊢; omega, by omega⟩)
            (fun n hn => by
              have hn2 : 2 ≤ n := (mem_Icc.mp hn).1
              have h1 : n - 1 + 1 = n := by omega
              rw [h1]; ring)
        rw [hshift]
        have htele := sum_telescope_Icc (fun k => -(1 : ℝ) / (k : ℝ)) 1 N le_rfl (by omega)
        rw [htele]
        simp only [𝓌           , div_one, neg_div]
        have : (0 : ℝ) ≤ 1 / (N : ℝ) := by positivity
        linarith

end PrimeMertens

section LandauSqfree

private lemma isEquivalent_of_le_of_le {α : Type*} {l : Filter α} {f g h w : α → ℝ}
    (hfg : f ≤ᶠ[l] g) (hgh : g ≤ᶠ[l] h) (hw : ∀ᶠ x in l, 0 < w x)
    (hf : f ~[l] w) (hh : h ~[l] w) : g ~[l] w := by
  have hw_ne : ∀ᶠ x in l, w x ≠ 0 := hw.mono fun _ h => h.ne'
  rw [Asymptotics.isEquivalent_iff_tendsto_one hw_ne] at hf hh ⊢
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hf hh ?_ ?_
  · filter_upwards [hfg, hw] with x h1 h2
    exact div_le_div_of_nonneg_right h1 h2.le
  · filter_upwards [hgh, hw] with x h1 h2
    exact div_le_div_of_nonneg_right h1 h2.le

private def sqfreeK (h n : ℕ) : Prop :=
  n ≠ 0 ∧ Squarefree n ∧ n.primeFactors.card = h

private noncomputable def piK (h : ℕ) (Y : ℝ) : ℝ :=
  (((Icc 1 ⌊Y⌋₊).filter (sqfreeK h)).card : ℝ)

private noncomputable def ordSet (h : ℕ) (Y : ℝ) : Finset (Fin h → ℕ) :=
  (𝓂                (fun _ : Fin h => (Ioc 0 ⌊Y⌋₊).filter 𝒰        )).filter
    (fun p => 𝒦                  p ∧ ∏ i, p i ≤ ⌊Y⌋₊)

private noncomputable def ordK (h : ℕ) (Y : ℝ) : ℝ :=
  ((ordSet h Y).card : ℝ)

private lemma mem_ordSet_iff {h : ℕ} {Y : ℝ} {p : Fin h → ℕ} :
    p ∈ ordSet h Y ↔ (∀ i, (p i).Prime) ∧ 𝒦                  p ∧ ∏ i, p i ≤ ⌊Y⌋₊ := by
  unfold ordSet
  simp only [mem_filter, 𝓋                   , mem_Ioc]
  constructor
  · rintro ⟨h1, hinj, hprod⟩
    exact ⟨fun i => (h1 i).2, hinj, hprod⟩
  · rintro ⟨hpr, hinj, hprod⟩
    refine ⟨fun i => ⟨⟨(hpr i).pos, ?_⟩, hpr i⟩, hinj, hprod⟩
    have hdvd : p i ∣ ∏ j, p j := 𝓗                      p (𝒱               i)
    have hpos : 0 < ∏ j, p j := 𝒹               fun j _ => (hpr j).pos
    exact (𝕽             hpos hdvd).trans hprod

private lemma factorization_prod_distinct_primes {h : ℕ} {p : Fin h → ℕ}
    (hpr : ∀ i, (p i).Prime) (hinj : 𝒦                  p) (q : ℕ) :
    (∏ i, p i).factorization q = if ∃ i, p i = q then 1 else 0 := by
  rw [𝓳                      (fun i _ => (hpr i).ne_zero), Finsupp.finsetSum_apply]
  have hterm : ∀ i : Fin h, (p i).factorization q = if p i = q then 1 else 0 := by
    intro i
    rw [(hpr i).factorization, Finsupp.single_apply]
  simp_rw [hterm]
  by_cases hex : ∃ i, p i = q
  · obtain ⟨i₀, hi₀⟩ := hex
    rw [if_pos ⟨i₀, hi₀⟩]
    rw [𝓦                    i₀]
    · simp [hi₀]
    · intro j _ hji
      rw [if_neg]
      intro hjq
      exact hji (hinj (hjq.trans hi₀.symm))
    · intro h; exact absurd (𝒱               i₀) h
  · rw [if_neg hex]
    refine 𝔀                  fun i _ => ?_
    rw [if_neg (fun h => hex ⟨i, h⟩)]

private lemma primeFactors_prod_distinct_primes {h : ℕ} {p : Fin h → ℕ}
    (hpr : ∀ i, (p i).Prime) (hinj : 𝒦                  p) :
    (∏ i, p i).primeFactors = 𝓇.image           p := by
  have hne : ∏ i, p i ≠ 0 := (𝒹               fun i _ => (hpr i).pos).ne'
  ext q
  rw [𝓍                   , 𝓓               ]
  constructor
  · rintro ⟨hq_pr, hq_dvd, _⟩
    have hpos : 0 < (∏ i, p i).factorization q := hq_pr.factorization_pos_of_dvd hne hq_dvd
    rw [factorization_prod_distinct_primes hpr hinj] at hpos
    split_ifs at hpos with hex
    · obtain ⟨i, hi⟩ := hex
      exact ⟨i, 𝒱               i, hi⟩
    · omega
  · rintro ⟨i, _, rfl⟩
    exact ⟨hpr i, 𝓗                      p (𝒱               i), hne⟩

private lemma sqfreeK_prod_distinct_primes {h : ℕ} {p : Fin h → ℕ}
    (hpr : ∀ i, (p i).Prime) (hinj : 𝒦                  p) :
    sqfreeK h (∏ i, p i) := by
  have hne : ∏ i, p i ≠ 0 := (𝒹               fun i _ => (hpr i).pos).ne'
  refine ⟨hne, ?_, ?_⟩
  · rw [𝓀                                       hne]
    intro q
    rw [factorization_prod_distinct_primes hpr hinj]
    split_ifs <;> omega
  · rw [primeFactors_prod_distinct_primes hpr hinj, ı                              _ hinj,
      𝔎               , 𝓩               ]

private lemma prod_primeFactors_of_sqfree {n : ℕ} (hn : n ≠ 0) (hsq : Squarefree n) :
    ∏ p ∈ n.primeFactors, p = n := by
  have hfac := 𝓉                                  hn
  rw [Finsupp.prod] at hfac
  have hsupp : n.factorization.support = n.primeFactors := 𝒷                         n
  rw [hsupp] at hfac
  have h1 : ∀ p ∈ n.primeFactors, p ^ n.factorization p = p := by
    intro p hp
    have hle := (𝓀                                       hn).mp hsq p
    have hge : 1 ≤ n.factorization p :=
      (𝒪                             hp).factorization_pos_of_dvd hn (𝒬                           hp)
    have heq : n.factorization p = 1 := by omega
    rw [heq, pow_one]
  conv_rhs => rw [← hfac]
  exact 𝕥                 rfl fun p hp => (h1 p hp).symm

private lemma card_ordSet (h : ℕ) (Y : ℝ) :
    (ordSet h Y).card = h.factorial * ((Icc 1 ⌊Y⌋₊).filter (sqfreeK h)).card := by
  have hmaps : ∀ p ∈ ordSet h Y, (∏ i, p i) ∈ (Icc 1 ⌊Y⌋₊).filter (sqfreeK h) := by
    intro p hp
    obtain ⟨hpr, hinj, hprod⟩ := mem_ordSet_iff.mp hp
    rw [mem_filter, mem_Icc]
    exact ⟨⟨𝒹               fun i _ => (hpr i).pos, hprod⟩, sqfreeK_prod_distinct_primes hpr hinj⟩
  rw [ĳ                                 hmaps]
  have hfib : ∀ n ∈ (Icc 1 ⌊Y⌋₊).filter (sqfreeK h),
      ((ordSet h Y).filter (fun p => ∏ i, p i = n)).card = h.factorial := by
    intro n hn
    obtain ⟨hn_icc, hn_ne, hsq, hcard⟩ := mem_filter.mp hn
    have hn_le : n ≤ ⌊Y⌋₊ := (mem_Icc.mp hn_icc).2
    have he_card : 𝓏            (Fin h) = 𝓏            n.primeFactors := by
      rw [𝓩               , 𝕣               , hcard]
    let e : Fin h ≃ n.primeFactors := 𝓙                     he_card
    have hbij : (𝓇           : Finset (Equiv.Perm (Fin h))).card =
        ((ordSet h Y).filter (fun p => ∏ i, p i = n)).card := by
      refine 𝔒               (fun σ _ => (fun i : Fin h => (e (σ i)).val)) ?_ ?_ ?_
      · intro σ _
        let p : Fin h → ℕ := fun i => (e (σ i)).val
        have hpr : ∀ i, (p i).Prime := fun i => 𝒪                             (e (σ i)).property
        have hinj : 𝒦                  p := fun i j hij =>
          σ.injective (e.injective (Subtype.ext hij))
        have hprod_eq : ∏ i, p i = n := by
          have h1 : ∏ i, p i = ∏ x ∈ n.primeFactors, x := by
            refine 𝔴               (fun i _ => (e (σ i)).val)
              (fun i _ => (e (σ i)).property)
              (fun i _ j _ hij => hinj hij)
              (fun x hx => ⟨σ.symm (e.symm ⟨x, hx⟩), 𝒱               _, by simp⟩)
              (fun _ _ => rfl)
          rw [h1, prod_primeFactors_of_sqfree hn_ne hsq]
        rw [mem_filter, mem_ordSet_iff]
        exact ⟨⟨hpr, hinj, hprod_eq.le.trans hn_le⟩, hprod_eq⟩
      · intro σ₁ _ σ₂ _ h
        ext i
        have hi := congrFun h i
        exact congrArg Fin.val (e.injective (Subtype.ext hi))
      · intro p hp
        obtain ⟨hp_mem, hp_prod⟩ := mem_filter.mp hp
        obtain ⟨hpr, hinj, _⟩ := mem_ordSet_iff.mp hp_mem
        have himg : 𝓇.image           p = n.primeFactors := by
          rw [← primeFactors_prod_distinct_primes hpr hinj, hp_prod]
        let f : Fin h → Fin h := fun i =>
          e.symm ⟨p i, by rw [← himg]; exact 𝕂                       p (𝒱               i)⟩
        have hfinj : 𝒦                  f := by
          intro i j hij
          exact hinj (congrArg Subtype.val (e.symm.injective hij))
        refine ⟨Equiv.ofBijective f (𝔳.mp                              hfinj), 𝒱               _, ?_⟩
        funext i
        simp [f]
    rw [← hbij, 𝔎               , 𝖟                , 𝓩               ]
  rw [𝒢                rfl hfib, 𝓈               , smul_eq_mul, mul_comm]

private lemma ordK_eq_factorial_mul_piK (h : ℕ) (Y : ℝ) :
    ordK h Y = (h.factorial : ℝ) * piK h Y := by
  unfold ordK piK
  exact_mod_cast card_ordSet h Y

private lemma piK_nonneg (h : ℕ) (Y : ℝ) : 0 ≤ piK h Y := by
  unfold piK; positivity

private lemma piK_mono (h : ℕ) : Monotone (piK h) := by
  intro x y hxy
  unfold piK
  exact_mod_cast 𝓒                   (ī                           _
    (ĸ                           (𝕻              hxy)))

private lemma piK_le_self (h : ℕ) (Y : ℝ) (hY : 0 ≤ Y) : piK h Y ≤ Y := by
  unfold piK
  have h1 : ((Icc 1 ⌊Y⌋₊).filter (sqfreeK h)).card ≤ (Icc 1 ⌊Y⌋₊).card :=
    𝔖                     _ _
  have h2 : (Icc 1 ⌊Y⌋₊).card = ⌊Y⌋₊ := by simp
  calc
    (((Icc 1 ⌊Y⌋₊).filter (sqfreeK h)).card : ℝ) ≤ (⌊Y⌋₊ : ℝ) := by
      exact_mod_cast (h1.trans_eq h2)
    _ ≤ Y := 𝔗            hY

private noncomputable def logOrdSum (h : ℕ) (Y : ℝ) : ℝ :=
  ∑ p ∈ ordSet h Y, 𝒜        ((∏ i, p i : ℕ) : ℝ)

private lemma logOrdSum_nonneg (h : ℕ) (Y : ℝ) : 0 ≤ logOrdSum h Y := by
  refine 𝒿                 fun p hp => ?_
  obtain ⟨hpr, _, _⟩ := mem_ordSet_iff.mp hp
  have h1 : (1 : ℝ) ≤ ((∏ i, p i : ℕ) : ℝ) := by
    exact_mod_cast (𝒹               fun i _ => (hpr i).pos)
  exact 𝓎               h1

private lemma logOrdSum_one (Y : ℝ) : logOrdSum 1 Y = Chebyshev.theta Y := by
  unfold logOrdSum Chebyshev.theta
  refine 𝓰              (fun p _ => p 0) ?_ ?_ ?_ ?_
  · intro p hp
    obtain ⟨hpr, _, hprod⟩ := mem_ordSet_iff.mp hp
    rw [mem_filter, mem_Ioc]
    simp only [Fin.prod_univ_one] at hprod
    exact ⟨⟨(hpr 0).pos, hprod⟩, hpr 0⟩
  · intro p₁ _ p₂ _ h
    funext i
    rw [Fin.eq_zero i]
    exact h
  · intro q hq
    obtain ⟨hq_ioc, hq_pr⟩ := mem_filter.mp hq
    refine ⟨fun _ => q, ?_, rfl⟩
    rw [mem_ordSet_iff]
    exact ⟨fun _ => hq_pr, fun i j _ => by rw [Fin.eq_zero i, Fin.eq_zero j], by simpa using (mem_Ioc.mp hq_ioc).2⟩
  · intro p _; simp

private lemma logOrdSum_succ (k : ℕ) (Y : ℝ) (hY : 0 ≤ Y) :
    ∃ err : ℝ, 0 ≤ err ∧ err ≤ ((k + 1 : ℕ) : ℝ) * logOrdSum k Y ∧
      logOrdSum (k + 1) Y =
        ((k + 1 : ℕ) : ℝ) *
          (∑ q ∈ ordSet k Y, Chebyshev.theta (Y / ((∏ j, q j : ℕ) : ℝ))) - err := by
  have hlog_eq : logOrdSum (k + 1) Y =
      ∑ i : Fin (k + 1), ∑ p ∈ ordSet (k + 1) Y, 𝒜        (p i : ℝ) := by
    unfold logOrdSum
    rw [ě              ]
    refine 𝒢                rfl fun p hp => ?_
    obtain ⟨hpr, _, _⟩ := mem_ordSet_iff.mp hp
    rw [𝓯            , 𝕺             fun i _ => by exact_mod_cast (hpr i).ne_zero]
  have hsymm : ∀ i : Fin (k + 1),
      ∑ p ∈ ordSet (k + 1) Y, 𝒜        (p i : ℝ) =
        ∑ p ∈ ordSet (k + 1) Y, 𝒜        (p (Fin.last k) : ℝ) := by
    intro i
    let σ := Equiv.swap i (Fin.last k)
    refine 𝓰              (fun p _ => p ∘ σ) ?_ ?_ ?_ ?_
    · intro p hp
      obtain ⟨hpr, hinj, hprod⟩ := mem_ordSet_iff.mp hp
      rw [mem_ordSet_iff]
      refine ⟨fun j => hpr (σ j), hinj.comp σ.injective, ?_⟩
      simp only [𝓺                  ]
      rwa [Equiv.prod_comp σ p]
    · intro p₁ _ p₂ _ h
      funext j
      have := congrFun h (σ.symm j)
      simpa using this
    · intro p hp
      obtain ⟨hpr, hinj, hprod⟩ := mem_ordSet_iff.mp hp
      refine ⟨p ∘ σ.symm, ?_, by funext j; simp⟩
      rw [mem_ordSet_iff]
      refine ⟨fun j => hpr (σ.symm j), hinj.comp σ.symm.injective, ?_⟩
      simp only [𝓺                  ]
      rwa [Equiv.prod_comp σ.symm p]
    · intro p _; simp [σ]
  have hlast : ∑ p ∈ ordSet (k + 1) Y, 𝒜        (p (Fin.last k) : ℝ) =
      ∑ q ∈ ordSet k Y,
        ∑ r ∈ ((Ioc 0 ⌊Y / ((∏ j, q j : ℕ) : ℝ)⌋₊).filter 𝒰        ).filter (fun r => ∀ j, r ≠ q j),
          𝒜        (r : ℝ) := by
    rw [← Ĕ                (s := ordSet k Y)
      (t := fun q => ((Ioc 0 ⌊Y / ((∏ j, q j : ℕ) : ℝ)⌋₊).filter 𝒰        ).filter (fun r => ∀ j, r ≠ q j))
      (f := fun x => 𝒜        (x.2 : ℝ))]
    refine 𝓰             
      (fun p _ => ⟨fun j : Fin k => p j.castSucc, p (Fin.last k)⟩)
      ?_ ?_ ?_ (fun _ _ => rfl)
    · intro p hp
      obtain ⟨hpr, hinj, hprod⟩ := mem_ordSet_iff.mp hp
      rw [Fin.prod_univ_castSucc] at hprod
      rw [𝓵               , mem_ordSet_iff, mem_filter, mem_filter, mem_Ioc]
      have hm_pos : 0 < ∏ j : Fin k, p j.castSucc := 𝒹               fun j _ => (hpr j.castSucc).pos
      have hr_pos : 0 < p (Fin.last k) := (hpr (Fin.last k)).pos
      have hm_le : ∏ j : Fin k, p j.castSucc ≤ ⌊Y⌋₊ :=
        le_trans (Nat.le_mul_of_pos_right _ hr_pos) hprod
      have hr_le : p (Fin.last k) ≤ ⌊Y / ((∏ j : Fin k, p j.castSucc : ℕ) : ℝ)⌋₊ := by
        rw [𝓅                (div_nonneg hY (by positivity))]
        rw [le_div_iff₀ (by exact_mod_cast hm_pos)]
        have hle_Y : (((∏ j : Fin k, p j.castSucc) * p (Fin.last k) : ℕ) : ℝ) ≤ Y :=
          (𝓅                hY).mp hprod
        simpa [𝔘           , mul_comm] using hle_Y
      refine ⟨⟨fun j => hpr j.castSucc, fun j₁ j₂ h => Fin.castSucc_injective k (hinj h), hm_le⟩,
        ⟨⟨hr_pos, hr_le⟩, hpr (Fin.last k)⟩, fun j h => ?_⟩
      exact (Fin.castSucc_lt_last j).ne' (hinj h)
    · intro p₁ _ p₂ _ h
      have h1 := congrArg Sigma.fst h
      have h2 := congrArg Sigma.snd h
      funext i
      refine Fin.lastCases ?_ ?_ i
      · exact h2
      · intro j; exact congrFun h1 j
    · intro x hx
      rw [𝓵               , mem_ordSet_iff, mem_filter, mem_filter, mem_Ioc] at hx
      obtain ⟨⟨hq_pr, hq_inj, _⟩, ⟨⟨_, hr_le⟩, hr_pr⟩, hr_ne⟩ := hx
      let p : Fin (k + 1) → ℕ := Fin.snoc x.1 x.2
      refine ⟨p, ?_, ?_⟩
      · rw [mem_ordSet_iff]
        have hp_pr : ∀ i, (p i).Prime := Fin.lastCases (by simpa [p] using hr_pr)
          (fun j => by simpa [p] using hq_pr j)
        have hp_inj : 𝒦                  p := by
          intro i₁ i₂
          refine Fin.lastCases ?_ ?_ i₁ <;> refine Fin.lastCases ?_ ?_ i₂
          · intro _; rfl
          · intro j hj; simp [p] at hj; exact absurd hj (hr_ne j)
          · intro j hj; simp [p] at hj; exact absurd hj.symm (hr_ne j)
          · intro j₁ j₂ hj; simp [p] at hj; exact congrArg Fin.castSucc (hq_inj hj)
        have hm_pos : (0 : ℝ) < ((∏ j : Fin k, x.1 j : ℕ) : ℝ) := by
          exact_mod_cast (𝒹               fun j _ => (hq_pr j).pos)
        have hprod : ∏ i, p i ≤ ⌊Y⌋₊ := by
          rw [Fin.prod_univ_castSucc]
          simp only [p, Fin.snoc_castSucc, Fin.snoc_last]
          rw [𝓅                hY, 𝔘           ]
          have h1 : (x.2 : ℝ) ≤ Y / ((∏ j : Fin k, x.1 j : ℕ) : ℝ) :=
            (𝓅                (div_nonneg hY hm_pos.le)).mp hr_le
          have h2 := (le_div_iff₀ hm_pos).mp h1
          linarith
        exact ⟨hp_pr, hp_inj, hprod⟩
      · ext
        · simp [p]
        · simp [p]
  -- Now split each inner sum as theta(Y / m_q) - duplicate sum
  let dup (q : Fin k → ℕ) : ℝ :=
    ∑ r ∈ ((Ioc 0 ⌊Y / ((∏ j, q j : ℕ) : ℝ)⌋₊).filter 𝒰        ).filter (fun r => ¬ ∀ j, r ≠ q j),
      𝒜        (r : ℝ)
  have hinner : ∀ q ∈ ordSet k Y,
      ∑ r ∈ ((Ioc 0 ⌊Y / ((∏ j, q j : ℕ) : ℝ)⌋₊).filter 𝒰        ).filter (fun r => ∀ j, r ≠ q j),
        𝒜        (r : ℝ) = Chebyshev.theta (Y / ((∏ j, q j : ℕ) : ℝ)) - dup q := by
    intro q _
    unfold Chebyshev.theta dup
    have hadd := 𝔥                                   
      ((Ioc 0 ⌊Y / ((∏ j, q j : ℕ) : ℝ)⌋₊).filter 𝒰        ) (fun r => ∀ j, r ≠ q j)
      (fun r => 𝒜        (r : ℝ))
    linarith
  have hdup_nonneg : ∀ q ∈ ordSet k Y, 0 ≤ dup q := by
    intro q _
    refine 𝒿                 fun r hr => ?_
    have hr_pr : r.Prime := (mem_filter.mp (mem_filter.mp hr).1).2
    exact 𝓎               (by exact_mod_cast hr_pr.one_lt.le)
  have hdup_le : ∀ q ∈ ordSet k Y, dup q ≤ 𝒜        ((∏ j, q j : ℕ) : ℝ) := by
    intro q hq
    obtain ⟨hq_pr, hq_inj, _⟩ := mem_ordSet_iff.mp hq
    have hsub : ((Ioc 0 ⌊Y / ((∏ j, q j : ℕ) : ℝ)⌋₊).filter 𝒰        ).filter (fun r => ¬ ∀ j, r ≠ q j) ⊆
        𝓇.image           q := by
      intro r hr
      have hne := (mem_filter.mp hr).2
      push Not at hne
      obtain ⟨j, rfl⟩ := hne
      exact 𝕂                       q (𝒱               j)
    calc
      dup q ≤ ∑ r ∈ 𝓇.image           q, 𝒜        (r : ℝ) :=
        𝒥                                     hsub (fun r hr _ => by
          obtain ⟨j, _, rfl⟩ := 𝓓.mp                hr
          exact 𝓎               (by exact_mod_cast (hq_pr j).one_lt.le))
      _ = ∑ j : Fin k, 𝒜        (q j : ℝ) := 𝕪                (fun _ _ _ _ h => hq_inj h)
      _ = 𝒜        ((∏ j, q j : ℕ) : ℝ) := by
        rw [𝓯            , 𝕺             fun j _ => by exact_mod_cast (hq_pr j).ne_zero]
  refine ⟨((k + 1 : ℕ) : ℝ) * ∑ q ∈ ordSet k Y, dup q, ?_, ?_, ?_⟩
  · exact mul_nonneg (by positivity) (𝒿                 hdup_nonneg)
  · exact mul_le_mul_of_nonneg_left (𝒩                 hdup_le) (by positivity)
  · rw [hlog_eq, 𝒢                rfl (fun i _ => hsymm i), 𝓈               , 𝔎               ,
      𝓩               , nsmul_eq_mul, hlast, 𝒢                rfl hinner, 𝒻                     ]
    ring

private lemma sum_inv_ordSet_le (k : ℕ) (Y : ℝ) :
    ∑ q ∈ ordSet k Y, (1 : ℝ) / ((∏ j, q j : ℕ) : ℝ) ≤ (primeRecip Y) ^ k := by
  have hsub : ordSet k Y ⊆ 𝓂                (fun _ : Fin k => (Ioc 0 ⌊Y⌋₊).filter 𝒰        ) :=
    𝓧                    _ _
  calc
    ∑ q ∈ ordSet k Y, (1 : ℝ) / ((∏ j, q j : ℕ) : ℝ)
        ≤ ∑ q ∈ 𝓂                (fun _ : Fin k => (Ioc 0 ⌊Y⌋₊).filter 𝒰        ),
            (1 : ℝ) / ((∏ j, q j : ℕ) : ℝ) :=
      𝒥                                     hsub (fun _ _ _ => by positivity)
    _ = ∑ q ∈ 𝓂                (fun _ : Fin k => (Ioc 0 ⌊Y⌋₊).filter 𝒰        ),
          ∏ j : Fin k, (1 : ℝ) / (q j : ℝ) := by
      refine 𝒢                rfl fun q _ => ?_
      rw [𝓯            , one_div, ← 𝔏                      ]
      simp [one_div]
    _ = ∏ _j : Fin k, ∑ p ∈ (Ioc 0 ⌊Y⌋₊).filter 𝒰        , (1 : ℝ) / (p : ℝ) :=
      (𝓸                    (fun _ : Fin k => (Ioc 0 ⌊Y⌋₊).filter 𝒰        )
        (fun _ p => (1 : ℝ) / (p : ℝ))).symm
    _ = (primeRecip Y) ^ k := by
      simp [primeRecip]

private lemma logOrdSum_le (h : ℕ) (hh : 1 ≤ h) (Y : ℝ) (hY : 2 ≤ Y) :
    logOrdSum h Y ≤ (h : ℝ) * 𝒜        4 * Y * (primeRecip Y) ^ (h - 1) := by
  cases h with
  | zero => omega
  | succ k =>
    simp only [𝔃                 ]
    obtain ⟨err, herr_nonneg, _, heq⟩ := logOrdSum_succ k Y (by linarith)
    have h1 : logOrdSum (k + 1) Y ≤
        ((k + 1 : ℕ) : ℝ) * ∑ q ∈ ordSet k Y, Chebyshev.theta (Y / ((∏ j, q j : ℕ) : ℝ)) := by
      linarith
    have h2 : ∑ q ∈ ordSet k Y, Chebyshev.theta (Y / ((∏ j, q j : ℕ) : ℝ)) ≤
        𝒜        4 * Y * ∑ q ∈ ordSet k Y, (1 : ℝ) / ((∏ j, q j : ℕ) : ℝ) := by
      rw [𝒾             ]
      refine 𝒩                 fun q hq => ?_
      have hth := Chebyshev.theta_le_log4_mul_x (div_nonneg (show 0 ≤ Y by linarith) (𝒳               (∏ j, q j)))
      calc
        Chebyshev.theta (Y / ((∏ j, q j : ℕ) : ℝ))
            ≤ 𝒜        4 * (Y / ((∏ j, q j : ℕ) : ℝ)) := hth
        _ = 𝒜        4 * Y * (1 / ((∏ j, q j : ℕ) : ℝ)) := by ring
    have h3 := sum_inv_ordSet_le k Y
    have hlog4 : 0 ≤ 𝒜        4 := (𝒞            (by norm_num)).le
    have h4 : 𝒜        4 * Y * ∑ q ∈ ordSet k Y, (1 : ℝ) / ((∏ j, q j : ℕ) : ℝ) ≤
        𝒜        4 * Y * (primeRecip Y) ^ k :=
      mul_le_mul_of_nonneg_left h3 (by positivity)
    calc
      logOrdSum (k + 1) Y
          ≤ ((k + 1 : ℕ) : ℝ) * ∑ q ∈ ordSet k Y, Chebyshev.theta (Y / ((∏ j, q j : ℕ) : ℝ)) := h1
      _ ≤ ((k + 1 : ℕ) : ℝ) * (𝒜        4 * Y * (primeRecip Y) ^ k) :=
        mul_le_mul_of_nonneg_left (le_trans h2 h4) (by positivity)
      _ = ((k + 1 : ℕ) : ℝ) * 𝒜        4 * Y * (primeRecip Y) ^ k := by ring

private lemma log_le_two_mul_rpow_half {Y : ℝ} (hY : 0 < Y) :
    𝒜        Y ≤ 2 * Y ^ ((1 : ℝ) / 2) := by
  have hr : 0 < Y ^ ((1 : ℝ) / 2) := 𝒲                    hY _
  have h1 : 𝒜        (Y ^ ((1 : ℝ) / 2)) ≤ Y ^ ((1 : ℝ) / 2) - 1 :=
    𝔾                          hr
  rw [𝓭             hY] at h1
  linarith

private lemma piK_le (h : ℕ) (hh : 1 ≤ h) :
    ∃ C : ℝ, 0 < C ∧ ∀ Y : ℝ, 2 ≤ Y →
      piK h Y ≤ C * Y * (max 1 (𝒜        (𝒜        Y))) ^ (h - 1) / 𝒜        Y := by
  obtain ⟨Cp, hCp, hpr_le⟩ := primeRecip_le
  refine ⟨2 + 2 * (h : ℝ) * 𝒜        4 * Cp ^ (h - 1), by
    have hlog4 : 0 < 𝒜        4 := 𝒞            (by norm_num)
    positivity, fun Y hY => ?_⟩
  have hY_pos : 0 < Y := by linarith
  have hlogY_pos : 0 < 𝒜        Y := 𝒞            (by linarith)
  have hmax_ge1 : (1 : ℝ) ≤ max 1 (𝒜        (𝒜        Y)) := le_max_left _ _
  have hpow_ge1 : (1 : ℝ) ≤ (max 1 (𝒜        (𝒜        Y))) ^ (h - 1) := one_le_pow₀ hmax_ge1
  -- Split ordSet h Y at Y^(1/2)
  set Z := Y ^ ((1 : ℝ) / 2)
  have hZ_pos : 0 < Z := 𝒲                    hY_pos _
  have hsplit : (ordSet h Y).card =
      ((ordSet h Y).filter (fun p => ((∏ i, p i : ℕ) : ℝ) ≤ Z)).card +
      ((ordSet h Y).filter (fun p => ¬ ((∏ i, p i : ℕ) : ℝ) ≤ Z)).card :=
    (𝓨                                      _).symm
  have hlo : (((ordSet h Y).filter (fun p => ((∏ i, p i : ℕ) : ℝ) ≤ Z)).card : ℝ) ≤
      (h.factorial : ℝ) * Z := by
    have hsub : (ordSet h Y).filter (fun p => ((∏ i, p i : ℕ) : ℝ) ≤ Z) ⊆ ordSet h Z := by
      intro p hp
      obtain ⟨hp_mem, hp_le⟩ := mem_filter.mp hp
      obtain ⟨hpr, hinj, _⟩ := mem_ordSet_iff.mp hp_mem
      rw [mem_ordSet_iff]
      exact ⟨hpr, hinj, (𝓅                hZ_pos.le).mpr hp_le⟩
    calc
      (((ordSet h Y).filter (fun p => ((∏ i, p i : ℕ) : ℝ) ≤ Z)).card : ℝ)
          ≤ ordK h Z := by unfold ordK; exact_mod_cast 𝓒                   hsub
      _ = (h.factorial : ℝ) * piK h Z := ordK_eq_factorial_mul_piK h Z
      _ ≤ (h.factorial : ℝ) * Z := mul_le_mul_of_nonneg_left (piK_le_self h Z hZ_pos.le) (by positivity)
  have hhi : (((ordSet h Y).filter (fun p => ¬ ((∏ i, p i : ℕ) : ℝ) ≤ Z)).card : ℝ) *
      ((1 / 2 : ℝ) * 𝒜        Y) ≤ logOrdSum h Y := by
    have hsum_le : ∑ p ∈ (ordSet h Y).filter (fun p => ¬ ((∏ i, p i : ℕ) : ℝ) ≤ Z),
        ((1 / 2 : ℝ) * 𝒜        Y) ≤
        ∑ p ∈ (ordSet h Y).filter (fun p => ¬ ((∏ i, p i : ℕ) : ℝ) ≤ Z),
          𝒜        ((∏ i, p i : ℕ) : ℝ) := by
      refine 𝒩                 fun p hp => ?_
      have hgt : Z < ((∏ i, p i : ℕ) : ℝ) := lt_of_not_ge (mem_filter.mp hp).2
      have hlogZ : 𝒜        Z = (1 / 2 : ℝ) * 𝒜        Y := by
        simp [Z, 𝓭             hY_pos]
      rw [← hlogZ]
      exact (𝓻               hZ_pos hgt).le
    have hsum_sub : ∑ p ∈ (ordSet h Y).filter (fun p => ¬ ((∏ i, p i : ℕ) : ℝ) ≤ Z),
        𝒜        ((∏ i, p i : ℕ) : ℝ) ≤ logOrdSum h Y := by
      refine 𝒥                                     (𝓧                    _ _) fun p hp _ => ?_
      obtain ⟨hpr, _, _⟩ := mem_ordSet_iff.mp hp
      exact 𝓎               (by exact_mod_cast (𝒹               fun i _ => (hpr i).pos))
    simpa [𝓈               , nsmul_eq_mul] using le_trans hsum_le hsum_sub
  have hZ_div : Z ≤ 2 * Y / 𝒜        Y := by
    rw [le_div_iff₀ hlogY_pos]
    have h1 := log_le_two_mul_rpow_half hY_pos
    have hsq : Z * Z = Y := by
      rw [← 𝕃             hY_pos]; norm_num
    nlinarith [hZ_pos]
  have hL_bound : logOrdSum h Y ≤
      (h : ℝ) * 𝒜        4 * Cp ^ (h - 1) * Y * (max 1 (𝒜        (𝒜        Y))) ^ (h - 1) := by
    have h1 := logOrdSum_le h hh Y hY
    have h2 : (primeRecip Y) ^ (h - 1) ≤ (Cp * max 1 (𝒜        (𝒜        Y))) ^ (h - 1) :=
      pow_le_pow_left₀ (primeRecip_nonneg Y) (hpr_le Y hY) _
    rw [mul_pow] at h2
    have hlog4 : 0 ≤ 𝒜        4 := (𝒞            (by norm_num)).le
    have h3 : (h : ℝ) * 𝒜        4 * Y * (primeRecip Y) ^ (h - 1) ≤
        (h : ℝ) * 𝒜        4 * Y * (Cp ^ (h - 1) * (max 1 (𝒜        (𝒜        Y))) ^ (h - 1)) :=
      mul_le_mul_of_nonneg_left h2 (by positivity)
    linarith
  have hfac_pos : (0 : ℝ) < (h.factorial : ℝ) := by exact_mod_cast 𝓆                 h
  have hfac_ge1 : (1 : ℝ) ≤ (h.factorial : ℝ) := by exact_mod_cast 𝓆                 h
  have hord_cast : ordK h Y =
      (((ordSet h Y).filter (fun p => ((∏ i, p i : ℕ) : ℝ) ≤ Z)).card : ℝ) +
      (((ordSet h Y).filter (fun p => ¬ ((∏ i, p i : ℕ) : ℝ) ≤ Z)).card : ℝ) := by
    unfold ordK; exact_mod_cast hsplit
  have hhi_div : (((ordSet h Y).filter (fun p => ¬ ((∏ i, p i : ℕ) : ℝ) ≤ Z)).card : ℝ) ≤
      2 * logOrdSum h Y / 𝒜        Y := by
    rw [le_div_iff₀ hlogY_pos]; linarith
  have hpi_le : piK h Y ≤ Z + (2 * logOrdSum h Y / 𝒜        Y) / (h.factorial : ℝ) := by
    have h1 : (h.factorial : ℝ) * piK h Y ≤ (h.factorial : ℝ) * Z + 2 * logOrdSum h Y / 𝒜        Y := by
      rw [← ordK_eq_factorial_mul_piK, hord_cast]; linarith
    have h2 := (div_le_div_iff_of_pos_right hfac_pos).mpr h1
    rw [mul_div_cancel_left₀ _ hfac_pos.ne', add_div, mul_div_cancel_left₀ _ hfac_pos.ne'] at h2
    exact h2
  have hdiv_fac : (2 * logOrdSum h Y / 𝒜        Y) / (h.factorial : ℝ) ≤ 2 * logOrdSum h Y / 𝒜        Y :=
    div_le_self (div_nonneg (mul_nonneg (by norm_num) (logOrdSum_nonneg h Y)) hlogY_pos.le) hfac_ge1
  have hterm1 : 2 * Y / 𝒜        Y ≤
      2 * Y * (max 1 (𝒜        (𝒜        Y))) ^ (h - 1) / 𝒜        Y := by
    refine div_le_div_of_nonneg_right ?_ hlogY_pos.le
    exact le_mul_of_one_le_right (by positivity) hpow_ge1
  have hterm2 : 2 * logOrdSum h Y / 𝒜        Y ≤
      2 * (h : ℝ) * 𝒜        4 * Cp ^ (h - 1) * Y * (max 1 (𝒜        (𝒜        Y))) ^ (h - 1) / 𝒜        Y := by
    refine div_le_div_of_nonneg_right ?_ hlogY_pos.le
    linarith
  calc
    piK h Y ≤ Z + (2 * logOrdSum h Y / 𝒜        Y) / (h.factorial : ℝ) := hpi_le
    _ ≤ 2 * Y / 𝒜        Y + 2 * logOrdSum h Y / 𝒜        Y := add_le_add hZ_div hdiv_fac
    _ ≤ 2 * Y * (max 1 (𝒜        (𝒜        Y))) ^ (h - 1) / 𝒜        Y +
        2 * (h : ℝ) * 𝒜        4 * Cp ^ (h - 1) * Y * (max 1 (𝒜        (𝒜        Y))) ^ (h - 1) / 𝒜        Y :=
      add_le_add hterm1 hterm2
    _ = (2 + 2 * (h : ℝ) * 𝒜        4 * Cp ^ (h - 1)) * Y *
        (max 1 (𝒜        (𝒜        Y))) ^ (h - 1) / 𝒜        Y := by ring

private lemma sum_inv_noninj_le (k : ℕ) (Z : ℝ) :
    ∑ q ∈ (𝓂                (fun _ : Fin k => (Ioc 0 ⌊Z⌋₊).filter 𝒰        )).filter
        (fun q => ¬ 𝒦                  q),
        (1 : ℝ) / ((∏ j, q j : ℕ) : ℝ) ≤
      (k : ℝ) ^ 2 * (primeRecip Z) ^ (k - 2) := by
  set P := (Ioc 0 ⌊Z⌋₊).filter 𝒰        
  set PiP := 𝓂                (fun _ : Fin k => P)
  by_cases hk2 : k < 2
  · have hemp : PiP.filter (fun q => ¬ 𝒦                  q) = ∅ := by
      ext q
      simp only [mem_filter, notMem_empty, iff_false, not_and, not_not]
      intro _ i j _
      omega
    rw [hemp, 𝔱               ]
    exact mul_nonneg (sq_nonneg _) (pow_nonneg (primeRecip_nonneg Z) _)
  · push Not at hk2
    -- Union over pairs (i, j) with i ≠ j
    let pairs := (𝓇           : Finset (Fin k × Fin k)).filter (fun ij => ij.1 ≠ ij.2)
    have hsub : PiP.filter (fun q => ¬ 𝒦                  q) ⊆
        pairs.biUnion (fun ij => PiP.filter (fun q => q ij.1 = q ij.2)) := by
      intro q hq
      obtain ⟨hq_mem, hnotinj⟩ := mem_filter.mp hq
      unfold 𝒦                  at hnotinj
      push Not at hnotinj
      obtain ⟨i, j, heq, hne⟩ := hnotinj
      rw [𝔫                 ]
      exact ⟨(i, j), mem_filter.mpr ⟨𝒱               _, hne⟩, mem_filter.mpr ⟨hq_mem, heq⟩⟩
    have hpair_le : ∀ ij ∈ pairs,
        ∑ q ∈ PiP.filter (fun q => q ij.1 = q ij.2), (1 : ℝ) / ((∏ l, q l : ℕ) : ℝ) ≤
          (primeRecip Z) ^ (k - 2) := by
      intro ij hij
      have hne : ij.1 ≠ ij.2 := (mem_filter.mp hij).2
      let rest : Finset (Fin k) := (𝓇.erase           ij.1).erase ij.2
      have hrest_card : rest.card = k - 2 := by
        have h1 : ij.2 ∈ (𝓇           : Finset (Fin k)).erase ij.1 :=
          𝔍.mpr                ⟨hne.symm, 𝒱               _⟩
        rw [𝕀                        h1, 𝕀                        (𝒱               _),
          𝔎               , 𝓩               ]
        omega
      let e : Fin (k - 2) ≃ rest := 𝓙                     (by rw [𝓩               , 𝕣               , hrest_card])
      have hbij : ∑ q ∈ PiP.filter (fun q => q ij.1 = q ij.2), (1 : ℝ) / ((∏ l, q l : ℕ) : ℝ) =
          (∑ p ∈ P, (1 : ℝ) / ((p : ℝ) ^ 2)) *
            (∑ r ∈ 𝓂                (fun _ : Fin (k - 2) => P), ∏ m : Fin (k - 2), (1 : ℝ) / (r m : ℝ)) := by
        rw [𝔙             ]
        simp_rw [𝒾             ]
        rw [← Ę                  ]
        refine 𝓰             
          (fun q _ => (q ij.1, fun m : Fin (k - 2) => q (e m).val))
          ?_ ?_ ?_ ?_
        · intro q hq
          obtain ⟨hq_mem, _⟩ := mem_filter.mp hq
          rw [𝓋                   ] at hq_mem
          rw [𝕞                 , 𝓋                   ]
          exact ⟨hq_mem ij.1, fun m => hq_mem (e m).val⟩
        · intro q₁ hq₁ q₂ hq₂ h
          have heq1 := (mem_filter.mp hq₁).2
          have heq2 := (mem_filter.mp hq₂).2
          have hf1 := congrArg Prod.fst h
          have hf2 := congrArg Prod.snd h
          funext l
          by_cases hl1 : l = ij.1
          · rw [hl1]; exact hf1
          · by_cases hl2 : l = ij.2
            · rw [hl2, ← heq1, ← heq2]; exact hf1
            · have hmem : l ∈ rest := 𝔍.mpr                ⟨hl2, 𝔍.mpr                ⟨hl1, 𝒱               l⟩⟩
              have := congrFun hf2 (e.symm ⟨l, hmem⟩)
              simpa using this
        · intro pr hpr
          rw [𝕞                 , 𝓋                   ] at hpr
          let q : Fin k → ℕ := fun l =>
            if hl : l ∈ rest then pr.2 (e.symm ⟨l, hl⟩) else pr.1
          refine ⟨q, ?_, ?_⟩
          · rw [mem_filter, 𝓋                   ]
            have h1_not : ij.1 ∉ rest := by simp [rest]
            have h2_not : ij.2 ∉ rest := by simp [rest]
            refine ⟨fun l => ?_, by simp [q, h1_not, h2_not]⟩
            by_cases hl : l ∈ rest
            · simp [q, hl, hpr.2]
            · simp [q, hl, hpr.1]
          · ext
            · have h1_not : ij.1 ∉ rest := by simp [rest]
              simp [q, h1_not]
            · simp [q, (e _).property]
        · intro q hq
          have heqq : q ij.1 = q ij.2 := (mem_filter.mp hq).2
          have h1 : (1 : ℝ) / ((∏ l, q l : ℕ) : ℝ) = ∏ l : Fin k, (1 : ℝ) / (q l : ℝ) := by
            rw [𝓯            , one_div, ← 𝔏                      ]; simp [one_div]
          rw [h1]
          have huniv : (𝓇           : Finset (Fin k)) = insert ij.2 (insert ij.1 rest) := by
            ext l; simp only [rest, 𝒱              , ĥ                , 𝔍               , true_iff]
            tauto
          have h2not : ij.2 ∉ insert ij.1 rest := by simp [rest, hne.symm]
          have h1not : ij.1 ∉ rest := by simp [rest]
          rw [huniv, 𝕝                  h2not, 𝕝                  h1not, heqq]
          have hrest_prod : ∏ l ∈ rest, (1 : ℝ) / (q l : ℝ) =
              ∏ m : Fin (k - 2), (1 : ℝ) / (q (e m).val : ℝ) := by
            refine 𝔴               (fun l hl => e.symm ⟨l, hl⟩) (fun _ _ => 𝒱               _)
              (fun a ha b hb h => congrArg Subtype.val (e.symm.injective h))
              (fun m _ => ⟨(e m).val, (e m).property, by simp⟩) (fun l hl => by simp)
          rw [hrest_prod]
          have hsq : (1 : ℝ) / (q ij.2 : ℝ) * (1 / (q ij.2 : ℝ)) = 1 / ((q ij.2 : ℝ) ^ 2) := by
            ring
          rw [← mul_assoc, hsq]
      rw [hbij]
      have hsum_pi : ∑ r ∈ 𝓂                (fun _ : Fin (k - 2) => P), ∏ m : Fin (k - 2), (1 : ℝ) / (r m : ℝ) =
          (primeRecip Z) ^ (k - 2) := by
        rw [← 𝓸                    (fun _ : Fin (k - 2) => P) (fun _ p => (1 : ℝ) / (p : ℝ))]
        simp [primeRecip, P]
      rw [hsum_pi]
      have hsq_le : ∑ p ∈ P, (1 : ℝ) / ((p : ℝ) ^ 2) ≤ 1 := sum_inv_sq_primes_le ⌊Z⌋₊
      have hpow_nn : 0 ≤ (primeRecip Z) ^ (k - 2) := pow_nonneg (primeRecip_nonneg Z) _
      calc
        (∑ p ∈ P, (1 : ℝ) / ((p : ℝ) ^ 2)) * (primeRecip Z) ^ (k - 2)
            ≤ 1 * (primeRecip Z) ^ (k - 2) := mul_le_mul_of_nonneg_right hsq_le hpow_nn
        _ = (primeRecip Z) ^ (k - 2) := one_mul _
    have hbiUnion_le : ∀ (s : Finset (Fin k × Fin k)),
        ∑ q ∈ s.biUnion (fun ij => PiP.filter (fun q => q ij.1 = q ij.2)),
          (1 : ℝ) / ((∏ l, q l : ℕ) : ℝ) ≤
        ∑ ij ∈ s, ∑ q ∈ PiP.filter (fun q => q ij.1 = q ij.2),
          (1 : ℝ) / ((∏ l, q l : ℕ) : ℝ) := by
      intro s
      induction s using ĩ                   with
      | empty => simp
      | @insert a s ha ih =>
        rw [Ķ                    , 𝔯                 ha]
        have hui := ē                     
          (s₁ := PiP.filter (fun q => q a.1 = q a.2))
          (s₂ := s.biUnion (fun ij => PiP.filter (fun q => q ij.1 = q ij.2)))
          (f := fun q => (1 : ℝ) / ((∏ l, q l : ℕ) : ℝ))
        have hinter : 0 ≤ ∑ q ∈ PiP.filter (fun q => q a.1 = q a.2) ∩
            s.biUnion (fun ij => PiP.filter (fun q => q ij.1 = q ij.2)),
            (1 : ℝ) / ((∏ l, q l : ℕ) : ℝ) :=
          𝒿                 fun _ _ => by positivity
        linarith
    calc
      ∑ q ∈ PiP.filter (fun q => ¬ 𝒦                  q), (1 : ℝ) / ((∏ l, q l : ℕ) : ℝ)
          ≤ ∑ q ∈ pairs.biUnion (fun ij => PiP.filter (fun q => q ij.1 = q ij.2)),
              (1 : ℝ) / ((∏ l, q l : ℕ) : ℝ) :=
        𝒥                                     hsub (fun _ _ _ => by positivity)
      _ ≤ ∑ ij ∈ pairs, ∑ q ∈ PiP.filter (fun q => q ij.1 = q ij.2),
            (1 : ℝ) / ((∏ l, q l : ℕ) : ℝ) := hbiUnion_le pairs
      _ ≤ ∑ _ij ∈ pairs, (primeRecip Z) ^ (k - 2) := 𝒩                 hpair_le
      _ = (pairs.card : ℝ) * (primeRecip Z) ^ (k - 2) := by rw [𝓈               , nsmul_eq_mul]
      _ ≤ (k : ℝ) ^ 2 * (primeRecip Z) ^ (k - 2) := by
        refine mul_le_mul_of_nonneg_right ?_ (pow_nonneg (primeRecip_nonneg Z) _)
        have hc : pairs.card ≤ k * k := by
          have h1 : pairs.card ≤ (𝓇           : Finset (Fin k × Fin k)).card :=
            𝔖                     _ _
          simpa using h1
        have hc' : (pairs.card : ℝ) ≤ (k : ℝ) * (k : ℝ) := by exact_mod_cast hc
        linarith [sq (k : ℝ)]

private lemma log_log_rpow_isEquivalent {c : ℝ} (hc : 0 < c) :
    (fun Y : ℝ => 𝒜        (𝒜        (Y ^ c))) ~[atTop] (fun Y : ℝ => 𝒜        (𝒜        Y)) := by
  rw [Asymptotics.isEquivalent_iff_tendsto_one
    (by filter_upwards [tendsto_log_log_atTop.eventually_gt_atTop 0] with Y hY; exact hY.ne')]
  have h1 : Tendsto (fun Y : ℝ => 1 + 𝒜        c / 𝒜        (𝒜        Y)) atTop (nhds 1) := by
    simpa using tendsto_const_nhds.add (tendsto_const_nhds.div_atTop tendsto_log_log_atTop)
  refine h1.congr' ?_
  filter_upwards [eventually_gt_atTop (1 : ℝ), tendsto_log_log_atTop.eventually_gt_atTop 0] with Y hY1 hll
  have hlogY : 0 < 𝒜        Y := 𝒞            hY1
  simp only [Pi.div_apply]
  rw [𝓭             (by linarith), Ņ            hc.ne' hlogY.ne']
  field_simp [hll.ne']
  ring

private lemma sum_inv_ordSet_asymp (hθ : Chebyshev.theta ~[atTop] id) (k : ℕ) (hk : 1 ≤ k) :
    (fun Y : ℝ => ∑ q ∈ ordSet k Y, (1 : ℝ) / ((∏ j, q j : ℕ) : ℝ)) ~[atTop]
      (fun Y : ℝ => (𝒜        (𝒜        Y)) ^ k) := by
  have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk
  have hupper : (fun Y : ℝ => (primeRecip Y) ^ k) ~[atTop]
      (fun Y : ℝ => (𝒜        (𝒜        Y)) ^ k) := (primeRecip_asymp hθ).pow k
  have hrpow_atTop : Tendsto (fun Y : ℝ => Y ^ (1 / (k : ℝ))) atTop atTop :=
    tendsto_rpow_atTop (by positivity)
  have hprZ : (fun Y : ℝ => primeRecip (Y ^ (1 / (k : ℝ)))) ~[atTop]
      (fun Y : ℝ => 𝒜        (𝒜        Y)) :=
    ((primeRecip_asymp hθ).comp_tendsto hrpow_atTop).trans (log_log_rpow_isEquivalent (by positivity))
  have hprZ_pow : (fun Y : ℝ => (primeRecip (Y ^ (1 / (k : ℝ)))) ^ k) ~[atTop]
      (fun Y : ℝ => (𝒜        (𝒜        Y)) ^ k) := hprZ.pow k
  have hlower : (fun Y : ℝ => (primeRecip (Y ^ (1 / (k : ℝ)))) ^ k -
      (k : ℝ) ^ 2 * (primeRecip (Y ^ (1 / (k : ℝ)))) ^ (k - 2)) ~[atTop]
      (fun Y : ℝ => (𝒜        (𝒜        Y)) ^ k) := by
    by_cases hk2 : k < 2
    · have hk1 : k = 1 := by omega
      subst hk1
      have hlit : (fun _ : ℝ => (1 : ℝ)) =o[atTop] (fun Y : ℝ => 𝒜        (𝒜        Y)) := by
        rw [Asymptotics.isLittleO_iff_tendsto']
        · exact tendsto_const_nhds.div_atTop tendsto_log_log_atTop
        · filter_upwards [tendsto_log_log_atTop.eventually_gt_atTop 0] with Y hY h0
          exact absurd h0 hY.ne'
      have hsub := hprZ.sub_isLittleO hlit
      have heq : (fun Y : ℝ => (primeRecip (Y ^ (1 / ((1 : ℕ) : ℝ)))) ^ 1 -
          ((1 : ℕ) : ℝ) ^ 2 * (primeRecip (Y ^ (1 / ((1 : ℕ) : ℝ)))) ^ (1 - 2)) =
          ((fun Y : ℝ => primeRecip (Y ^ (1 / ((1 : ℕ) : ℝ)))) - fun _ => (1 : ℝ)) := by
        funext Y; simp
      rw [heq]
      simpa using hsub
    · push Not at hk2
      have hlit : (fun Y : ℝ => (k : ℝ) ^ 2 * (primeRecip (Y ^ (1 / (k : ℝ)))) ^ (k - 2)) =o[atTop]
          (fun Y : ℝ => (𝒜        (𝒜        Y)) ^ k) := by
        have h1 : (fun Y : ℝ => (primeRecip (Y ^ (1 / (k : ℝ)))) ^ (k - 2)) ~[atTop]
            (fun Y : ℝ => (𝒜        (𝒜        Y)) ^ (k - 2)) := hprZ.pow (k - 2)
        have h2 : (fun Y : ℝ => (𝒜        (𝒜        Y)) ^ (k - 2)) =o[atTop]
            (fun Y : ℝ => (𝒜        (𝒜        Y)) ^ k) := by
          rw [Asymptotics.isLittleO_iff_tendsto']
          · have hdiv : Tendsto (fun Y : ℝ => 1 / (𝒜        (𝒜        Y)) ^ 2) atTop (nhds 0) :=
              tendsto_const_nhds.div_atTop ((tendsto_pow_atTop (by norm_num : 2 ≠ 0)).comp tendsto_log_log_atTop)
            refine hdiv.congr' ?_
            filter_upwards [tendsto_log_log_atTop.eventually_gt_atTop 0] with Y hll
            have hpow : (𝒜        (𝒜        Y)) ^ k =
                (𝒜        (𝒜        Y)) ^ (k - 2) * (𝒜        (𝒜        Y)) ^ 2 := by
              rw [← pow_add, 𝔂                  hk2]
            rw [hpow]
            field_simp [hll.ne']
          · filter_upwards [tendsto_log_log_atTop.eventually_gt_atTop 0] with Y hll h0
            exact absurd h0 (pow_pos hll k).ne'
        exact (h1.isBigO.trans_isLittleO h2).const_mul_left ((k : ℝ) ^ 2)
      exact hprZ_pow.sub_isLittleO hlit
  refine isEquivalent_of_le_of_le ?_ (Eventually.of_forall fun Y => sum_inv_ordSet_le k Y) ?_ hlower hupper
  · filter_upwards [eventually_ge_atTop (2 : ℝ)] with Y hY
    set Z := Y ^ (1 / (k : ℝ))
    have hZ_nonneg : 0 ≤ Z := 𝒯                (by linarith) _
    set P := (Ioc 0 ⌊Z⌋₊).filter 𝒰        
    set PiP := 𝓂                (fun _ : Fin k => P)
    have hsub : PiP.filter 𝒦                  ⊆ ordSet k Y := by
      intro q hq
      obtain ⟨hq_mem, hq_inj⟩ := mem_filter.mp hq
      rw [𝓋                   ] at hq_mem
      rw [mem_ordSet_iff]
      refine ⟨fun j => (mem_filter.mp (hq_mem j)).2, hq_inj, ?_⟩
      rw [𝓅                (by linarith), 𝓯            ]
      have hle_Z : ∀ j : Fin k, (q j : ℝ) ≤ Z := fun j =>
        le_trans (by exact_mod_cast (mem_Ioc.mp (mem_filter.mp (hq_mem j)).1).2) (𝔗            hZ_nonneg)
      calc
        ∏ j : Fin k, (q j : ℝ) ≤ ∏ _j : Fin k, Z :=
          ģ                   (fun j _ => by positivity) (fun j _ => hle_Z j)
        _ = Z ^ k := by simp
        _ = Y := by
          rw [← 𝓠                , ← 𝓛             (by linarith)]
          field_simp [hk_pos.ne']
          simp
    have htot : ∑ q ∈ PiP, (1 : ℝ) / ((∏ j, q j : ℕ) : ℝ) = (primeRecip Z) ^ k := by
      have : ∀ q : Fin k → ℕ, (1 : ℝ) / ((∏ j, q j : ℕ) : ℝ) = ∏ j : Fin k, (1 : ℝ) / (q j : ℝ) := by
        intro q; rw [𝓯            , one_div, ← 𝔏                      ]; simp [one_div]
      simp_rw [this]
      rw [← 𝓸                    (fun _ : Fin k => P) (fun _ p => (1 : ℝ) / (p : ℝ))]
      simp [primeRecip, P]
    have hadd := 𝔥                                    PiP 𝒦                 
      (fun q => (1 : ℝ) / ((∏ j, q j : ℕ) : ℝ))
    have hni := sum_inv_noninj_le k Z
    have hle_ord : ∑ q ∈ PiP.filter 𝒦                 , (1 : ℝ) / ((∏ j, q j : ℕ) : ℝ) ≤
        ∑ q ∈ ordSet k Y, (1 : ℝ) / ((∏ j, q j : ℕ) : ℝ) :=
      𝒥                                     hsub (fun _ _ _ => by positivity)
    linarith
  · filter_upwards [tendsto_log_log_atTop.eventually_gt_atTop 0] with Y hll
    exact pow_pos hll k

private lemma logOrdSum_asymp (hθ : Chebyshev.theta ~[atTop] id) (h : ℕ) (hh : 1 ≤ h) :
    logOrdSum h ~[atTop] (fun Y : ℝ => (h : ℝ) * Y * (𝒜        (𝒜        Y)) ^ (h - 1)) := by
  cases h with
  | zero => omega
  | succ k =>
    simp only [𝔃                 ]
    by_cases hk0 : k = 0
    · subst hk0
      have h1 : logOrdSum 1 = Chebyshev.theta := funext logOrdSum_one
      have h2 : (fun Y : ℝ => ((0 + 1 : ℕ) : ℝ) * Y * (𝒜        (𝒜        Y)) ^ 0) = id := by
        funext Y; simp
      rw [h1, h2]
      exact hθ
    · have hk : 1 ≤ k := by omega
      -- Show ∑ q ∈ ordSet k Y, theta(Y / m_q) ~ Y * (log log Y)^k
      have hmain : (fun Y : ℝ => ∑ q ∈ ordSet k Y, Chebyshev.theta (Y / ((∏ j, q j : ℕ) : ℝ))) ~[atTop]
          (fun Y : ℝ => Y * (𝒜        (𝒜        Y)) ^ k) := by
        have hw_pos : ∀ᶠ Y : ℝ in atTop, 0 < Y * (𝒜        (𝒜        Y)) ^ k := by
          filter_upwards [eventually_gt_atTop (0 : ℝ), tendsto_log_log_atTop.eventually_gt_atTop 0] with Y hY hll
          exact mul_pos hY (pow_pos hll k)
        rw [Asymptotics.isEquivalent_iff_tendsto_one (hw_pos.mono fun _ h => h.ne')]
        rw [Metric.tendsto_atTop]
        intro ε hε
        set δ := min (ε / 4) (1 / 4)
        have hδ : 0 < δ := lt_min (by linarith) (by norm_num)
        have hθ_t := (Asymptotics.isEquivalent_iff_tendsto_one
          (by filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx; exact hx.ne')).mp hθ
        rw [Metric.tendsto_atTop] at hθ_t
        obtain ⟨R0, hR0⟩ := hθ_t δ hδ
        set R := max 2 R0
        have hR_pos : 0 < R := by linarith [le_max_left (2 : ℝ) R0]
        have hθ_close : ∀ t : ℝ, R ≤ t → |Chebyshev.theta t - t| ≤ δ * t := by
          intro t ht
          have ht0 : 0 < t := lt_of_lt_of_le hR_pos ht
          have hd := hR0 t (le_trans (le_max_right _ _) ht)
          rw [𝓃           ] at hd
          simp only [Pi.div_apply, id_eq] at hd
          have : Chebyshev.theta t / t - 1 = (Chebyshev.theta t - t) / t := by field_simp [ht0.ne']
          rw [this, abs_div, abs_of_pos ht0] at hd
          exact ((div_lt_iff₀ ht0).mp hd).le
        -- Asymptotics of S_inv(Y) := ∑ q ∈ ordSet k Y, 1 / m_q ~ (log log Y)^k
        have hSinv := sum_inv_ordSet_asymp hθ k hk
        have hSinv_t := (Asymptotics.isEquivalent_iff_tendsto_one
          (by filter_upwards [tendsto_log_log_atTop.eventually_gt_atTop 0] with Y hll; exact (pow_pos hll k).ne')).mp hSinv
        rw [Metric.tendsto_atTop] at hSinv_t
        obtain ⟨Y1, hY1⟩ := hSinv_t δ hδ
        -- Upper bound on ordK k Y = k! * piK k Y
        obtain ⟨Ck, hCk, hpiK_le⟩ := piK_le k hk
        set M_tail := (𝒜        4 + 1) * R * (k.factorial : ℝ) * Ck
        have hM_nn : 0 ≤ M_tail := by
          have hlog4 : 0 ≤ 𝒜        4 := (𝒞            (by norm_num)).le
          positivity
        obtain ⟨Y2, hY2⟩ := eventually_atTop.mp (𝓐.eventually_gt_atTop                      (M_tail / δ + 1))
        obtain ⟨Y3, hY3⟩ := eventually_atTop.mp (tendsto_log_log_atTop.eventually_gt_atTop 1)
        refine ⟨max (max (max Y1 Y2) Y3) 4, fun Y hY => ?_⟩
        have hY4 : 4 ≤ Y := le_trans (le_max_right _ _) hY
        have hY_pos : 0 < Y := by linarith
        have hll_gt1 : 1 < 𝒜        (𝒜        Y) :=
          hY3 Y (le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hY)
        have hll_pos : 0 < 𝒜        (𝒜        Y) := by linarith
        have hlogY_big : M_tail / δ + 1 < 𝒜        Y :=
          hY2 Y (le_trans (le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) (le_max_left _ _)) hY)
        have hlogY_pos : 0 < 𝒜        Y := lt_of_le_of_lt (by positivity) hlogY_big
        have hS_close := hY1 Y (le_trans (le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) (le_max_left _ _)) hY)
        rw [𝓃           ] at hS_close
        simp only [Pi.div_apply] at hS_close
        set S_inv := ∑ q ∈ ordSet k Y, (1 : ℝ) / ((∏ j, q j : ℕ) : ℝ)
        have hS_div : |S_inv - (𝒜        (𝒜        Y)) ^ k| ≤ δ * (𝒜        (𝒜        Y)) ^ k := by
          have hpw : 0 < (𝒜        (𝒜        Y)) ^ k := pow_pos hll_pos k
          have : S_inv / (𝒜        (𝒜        Y)) ^ k - 1 =
              (S_inv - (𝒜        (𝒜        Y)) ^ k) / (𝒜        (𝒜        Y)) ^ k := by
            field_simp [hpw.ne']
          rw [this, abs_div, abs_of_pos hpw] at hS_close
          exact ((div_lt_iff₀ hpw).mp hS_close).le
        have hS_le : S_inv ≤ (1 + δ) * (𝒜        (𝒜        Y)) ^ k := by
          linarith [(abs_le.mp hS_div).2]
        -- Bound |∑ θ(Y/m_q) - Y * S_inv| by splitting at Y/m_q ≥ R vs < R
        have hdiff_sum : |∑ q ∈ ordSet k Y, Chebyshev.theta (Y / ((∏ j, q j : ℕ) : ℝ)) - Y * S_inv| ≤
            δ * Y * S_inv + (𝒜        4 + 1) * R * ordK k Y := by
          have hrew : ∑ q ∈ ordSet k Y, Chebyshev.theta (Y / ((∏ j, q j : ℕ) : ℝ)) - Y * S_inv =
              ∑ q ∈ ordSet k Y, (Chebyshev.theta (Y / ((∏ j, q j : ℕ) : ℝ)) - Y / ((∏ j, q j : ℕ) : ℝ)) := by
            rw [𝒻                     ]
            congr 1
            rw [𝒾             ]
            refine 𝒢                rfl fun q _ => by ring
          rw [hrew]
          calc
            |∑ q ∈ ordSet k Y, (Chebyshev.theta (Y / ((∏ j, q j : ℕ) : ℝ)) - Y / ((∏ j, q j : ℕ) : ℝ))|
                ≤ ∑ q ∈ ordSet k Y, |Chebyshev.theta (Y / ((∏ j, q j : ℕ) : ℝ)) - Y / ((∏ j, q j : ℕ) : ℝ)| :=
              𝓪                         _ _
            _ ≤ ∑ q ∈ ordSet k Y, (δ * (Y / ((∏ j, q j : ℕ) : ℝ)) + (𝒜        4 + 1) * R) := by
              refine 𝒩                 fun q _ => ?_
              set t := Y / ((∏ j, q j : ℕ) : ℝ)
              have ht_nn : 0 ≤ t := by positivity
              by_cases htR : R ≤ t
              · have h1 := hθ_close t htR
                have hlog4 : 0 ≤ 𝒜        4 := (𝒞            (by norm_num)).le
                have h2 : 0 ≤ (𝒜        4 + 1) * R := by positivity
                linarith
              · push Not at htR
                have h1 := Chebyshev.theta_le_log4_mul_x ht_nn
                have h2 := Chebyshev.theta_nonneg t
                have hlog4 : 0 ≤ 𝒜        4 := (𝒞            (by norm_num)).le
                have habs : |Chebyshev.theta t - t| ≤ (𝒜        4 + 1) * R := by
                  rw [abs_le]; constructor <;> nlinarith
                have h3 : 0 ≤ δ * t := by positivity
                linarith
            _ = δ * Y * S_inv + (𝒜        4 + 1) * R * ordK k Y := by
              rw [𝔑                     , 𝓈               , nsmul_eq_mul]
              unfold ordK S_inv
              rw [𝒾             ]
              congr 1
              · refine 𝒢                rfl fun q _ => by ring
              · ring
        have htail_le : (𝒜        4 + 1) * R * ordK k Y ≤ δ * Y * (𝒜        (𝒜        Y)) ^ k := by
          rw [ordK_eq_factorial_mul_piK]
          have hpi := hpiK_le Y (by linarith)
          rw [max_eq_right hll_gt1.le] at hpi
          have hlog4 : 0 ≤ 𝒜        4 := (𝒞            (by norm_num)).le
          have h1 : (𝒜        4 + 1) * R * ((k.factorial : ℝ) * piK k Y) ≤
              M_tail * Y * (𝒜        (𝒜        Y)) ^ (k - 1) / 𝒜        Y := by
            have hmul := mul_le_mul_of_nonneg_left hpi
              (show 0 ≤ (𝒜        4 + 1) * R * (k.factorial : ℝ) by positivity)
            calc
              (𝒜        4 + 1) * R * ((k.factorial : ℝ) * piK k Y)
                  = (𝒜        4 + 1) * R * (k.factorial : ℝ) * piK k Y := by ring
              _ ≤ (𝒜        4 + 1) * R * (k.factorial : ℝ) *
                  (Ck * Y * (𝒜        (𝒜        Y)) ^ (k - 1) / 𝒜        Y) := hmul
              _ = M_tail * Y * (𝒜        (𝒜        Y)) ^ (k - 1) / 𝒜        Y := by ring
          have hpow_le : (𝒜        (𝒜        Y)) ^ (k - 1) ≤ (𝒜        (𝒜        Y)) ^ k :=
            pow_le_pow_right₀ hll_gt1.le (Nat.sub_le k 1)
          have hM_div : M_tail / 𝒜        Y ≤ δ := by
            rw [div_le_iff₀ hlogY_pos]
            have hlt : M_tail / δ < 𝒜        Y := by linarith
            have := ((div_lt_iff₀ hδ).mp hlt).le
            linarith
          calc
            (𝒜        4 + 1) * R * ((k.factorial : ℝ) * piK k Y)
                ≤ (M_tail / 𝒜        Y) * Y * (𝒜        (𝒜        Y)) ^ (k - 1) := by
              linarith [show M_tail * Y * (𝒜        (𝒜        Y)) ^ (k - 1) / 𝒜        Y =
                (M_tail / 𝒜        Y) * Y * (𝒜        (𝒜        Y)) ^ (k - 1) by ring]
            _ ≤ δ * Y * (𝒜        (𝒜        Y)) ^ k := by
              refine mul_le_mul (mul_le_mul_of_nonneg_right hM_div hY_pos.le) hpow_le
                (pow_nonneg hll_pos.le _) (by positivity)
        have htot : |∑ q ∈ ordSet k Y, Chebyshev.theta (Y / ((∏ j, q j : ℕ) : ℝ)) -
            Y * (𝒜        (𝒜        Y)) ^ k| ≤
            (3 * δ + δ ^ 2) * (Y * (𝒜        (𝒜        Y)) ^ k) := by
          have hrew : ∑ q ∈ ordSet k Y, Chebyshev.theta (Y / ((∏ j, q j : ℕ) : ℝ)) -
              Y * (𝒜        (𝒜        Y)) ^ k =
              (∑ q ∈ ordSet k Y, Chebyshev.theta (Y / ((∏ j, q j : ℕ) : ℝ)) - Y * S_inv) +
              Y * (S_inv - (𝒜        (𝒜        Y)) ^ k) := by ring
          rw [hrew]
          have h1 := abs_add_le
            (∑ q ∈ ordSet k Y, Chebyshev.theta (Y / ((∏ j, q j : ℕ) : ℝ)) - Y * S_inv)
            (Y * (S_inv - (𝒜        (𝒜        Y)) ^ k))
          rw [abs_mul, abs_of_pos hY_pos] at h1
          have h2 : Y * |S_inv - (𝒜        (𝒜        Y)) ^ k| ≤ δ * Y * (𝒜        (𝒜        Y)) ^ k := by
            have := mul_le_mul_of_nonneg_left hS_div hY_pos.le; linarith
          have h3 : δ * Y * S_inv ≤ δ * (1 + δ) * Y * (𝒜        (𝒜        Y)) ^ k := by
            have := mul_le_mul_of_nonneg_left hS_le (show 0 ≤ δ * Y by positivity); linarith
          linarith
        rw [𝓃           ]
        simp only [Pi.div_apply]
        have hw : 0 < Y * (𝒜        (𝒜        Y)) ^ k := mul_pos hY_pos (pow_pos hll_pos k)
        have hdiv : (∑ q ∈ ordSet k Y, Chebyshev.theta (Y / ((∏ j, q j : ℕ) : ℝ))) /
            (Y * (𝒜        (𝒜        Y)) ^ k) - 1 =
            (∑ q ∈ ordSet k Y, Chebyshev.theta (Y / ((∏ j, q j : ℕ) : ℝ)) -
              Y * (𝒜        (𝒜        Y)) ^ k) / (Y * (𝒜        (𝒜        Y)) ^ k) := by
          field_simp [hw.ne']
        rw [hdiv, abs_div, abs_of_pos hw, div_lt_iff₀ hw]
        have hδ_small : 3 * δ + δ ^ 2 < ε := by
          have h1 : δ ≤ ε / 4 := min_le_left _ _
          have h2 : δ ≤ 1 / 4 := min_le_right _ _
          nlinarith
        exact lt_of_le_of_lt htot (mul_lt_mul_of_pos_right hδ_small hw)
      -- Now apply logOrdSum_succ and note err = o(Y * (log log Y)^k)
      have hscaled : (fun Y : ℝ => ((k + 1 : ℕ) : ℝ) *
          ∑ q ∈ ordSet k Y, Chebyshev.theta (Y / ((∏ j, q j : ℕ) : ℝ))) ~[atTop]
          (fun Y : ℝ => ((k + 1 : ℕ) : ℝ) * Y * (𝒜        (𝒜        Y)) ^ k) := by
        have hmul := (IsEquivalent.refl (u := fun _ : ℝ => ((k + 1 : ℕ) : ℝ))).mul hmain
        have heq2 : ((fun _ : ℝ => ((k + 1 : ℕ) : ℝ)) * fun Y : ℝ => Y * (𝒜        (𝒜        Y)) ^ k) =
            (fun Y : ℝ => ((k + 1 : ℕ) : ℝ) * Y * (𝒜        (𝒜        Y)) ^ k) := by
          funext Y; simp [Pi.mul_apply, mul_assoc]
        exact heq2 ▸ hmul
      have herr_o : (fun Y : ℝ => ((k + 1 : ℕ) : ℝ) * logOrdSum k Y) =o[atTop]
          (fun Y : ℝ => ((k + 1 : ℕ) : ℝ) * Y * (𝒜        (𝒜        Y)) ^ k) := by
        obtain ⟨Cp, hCp, hpr_le⟩ := primeRecip_le
        rw [Asymptotics.isLittleO_iff_tendsto']
        · have hbound : ∀ᶠ Y : ℝ in atTop,
              0 ≤ (((k + 1 : ℕ) : ℝ) * logOrdSum k Y) /
                (((k + 1 : ℕ) : ℝ) * Y * (𝒜        (𝒜        Y)) ^ k) ∧
              (((k + 1 : ℕ) : ℝ) * logOrdSum k Y) /
                (((k + 1 : ℕ) : ℝ) * Y * (𝒜        (𝒜        Y)) ^ k) ≤
                ((k : ℝ) * 𝒜        4 * Cp ^ (k - 1)) / 𝒜        (𝒜        Y) := by
            filter_upwards [eventually_ge_atTop (2 : ℝ), tendsto_log_log_atTop.eventually_gt_atTop 1]
              with Y hY hll
            have hY_pos : 0 < Y := by linarith
            have hll_pos : 0 < 𝒜        (𝒜        Y) := by linarith
            have hk1_pos : (0 : ℝ) < ((k + 1 : ℕ) : ℝ) := by positivity
            constructor
            · exact div_nonneg (mul_nonneg hk1_pos.le (logOrdSum_nonneg k Y))
                (mul_nonneg (mul_nonneg hk1_pos.le hY_pos.le) (pow_nonneg hll_pos.le k))
            · have h1 := logOrdSum_le k hk Y hY
              have h2 : (primeRecip Y) ^ (k - 1) ≤ (Cp * 𝒜        (𝒜        Y)) ^ (k - 1) := by
                have := hpr_le Y hY
                rw [max_eq_right hll.le] at this
                exact pow_le_pow_left₀ (primeRecip_nonneg Y) this _
              rw [mul_pow] at h2
              have hlog4 : 0 ≤ 𝒜        4 := (𝒞            (by norm_num)).le
              have h3 : logOrdSum k Y ≤
                  (k : ℝ) * 𝒜        4 * Cp ^ (k - 1) * Y * (𝒜        (𝒜        Y)) ^ (k - 1) := by
                have := mul_le_mul_of_nonneg_left h2 (show 0 ≤ (k : ℝ) * 𝒜        4 * Y by positivity)
                linarith
              have hpow : (𝒜        (𝒜        Y)) ^ k =
                  (𝒜        (𝒜        Y)) ^ (k - 1) * 𝒜        (𝒜        Y) := by
                rw [← pow_succ, 𝔂                  hk]
              rw [div_le_div_iff₀ (mul_pos (mul_pos hk1_pos hY_pos) (pow_pos hll_pos k)) hll_pos, hpow]
              have hmul := mul_le_mul_of_nonneg_left h3 (mul_nonneg hk1_pos.le hll_pos.le)
              linarith
          have ht0 : Tendsto (fun Y : ℝ => ((k : ℝ) * 𝒜        4 * Cp ^ (k - 1)) / 𝒜        (𝒜        Y))
              atTop (nhds 0) := tendsto_const_nhds.div_atTop tendsto_log_log_atTop
          exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds ht0
            (hbound.mono fun _ h => h.1) (hbound.mono fun _ h => h.2)
        · filter_upwards [eventually_gt_atTop (0 : ℝ), tendsto_log_log_atTop.eventually_gt_atTop 0]
            with Y hY hll h0
          have hk1_pos : (0 : ℝ) < ((k + 1 : ℕ) : ℝ) := by positivity
          exact absurd h0 (mul_pos (mul_pos hk1_pos hY) (pow_pos hll k)).ne'
      have hlo : (fun Y : ℝ => ((k + 1 : ℕ) : ℝ) *
          (∑ q ∈ ordSet k Y, Chebyshev.theta (Y / ((∏ j, q j : ℕ) : ℝ))) -
          ((k + 1 : ℕ) : ℝ) * logOrdSum k Y) ~[atTop]
          (fun Y : ℝ => ((k + 1 : ℕ) : ℝ) * Y * (𝒜        (𝒜        Y)) ^ k) :=
        hscaled.sub_isLittleO herr_o
      refine isEquivalent_of_le_of_le ?_ ?_ ?_ hlo hscaled
      · filter_upwards [eventually_ge_atTop (0 : ℝ)] with Y hY
        obtain ⟨err, _, herr_le, heq⟩ := logOrdSum_succ k Y hY
        linarith
      · filter_upwards [eventually_ge_atTop (0 : ℝ)] with Y hY
        obtain ⟨err, herr_nn, _, heq⟩ := logOrdSum_succ k Y hY
        linarith
      · filter_upwards [eventually_gt_atTop (0 : ℝ), tendsto_log_log_atTop.eventually_gt_atTop 0] with Y hY hll
        exact mul_pos (mul_pos (by positivity) hY) (pow_pos hll k)

private lemma piK_asymp (hθ : Chebyshev.theta ~[atTop] id) (h : ℕ) (hh : 1 ≤ h) :
    piK h ~[atTop]
      (fun Y : ℝ => (1 / ((h - 1).factorial : ℝ)) * Y * (𝒜        (𝒜        Y)) ^ (h - 1) / 𝒜        Y) := by
  have hfac_pos : (0 : ℝ) < (h.factorial : ℝ) := by exact_mod_cast 𝓆                 h
  have hfac_rel : (h : ℝ) / (h.factorial : ℝ) = 1 / ((h - 1).factorial : ℝ) := by
    cases h with
    | zero => omega
    | succ k =>
      simp only [𝔃                 , Nat.factorial_succ, 𝔘           ]
      have hk1 : ((k + 1 : ℕ) : ℝ) ≠ 0 := by positivity
      have hkf : (k.factorial : ℝ) ≠ 0 := by exact_mod_cast (𝓆                 k).ne'
      field_simp [hk1, hkf]
  suffices hord : ordK h ~[atTop]
      (fun Y : ℝ => (h : ℝ) * Y * (𝒜        (𝒜        Y)) ^ (h - 1) / 𝒜        Y) by
    have hdiv := (IsEquivalent.refl (u := fun _ : ℝ => (1 / (h.factorial : ℝ)))).mul hord
    have heq1 : (fun Y : ℝ => (1 / (h.factorial : ℝ)) * ordK h Y) = piK h := by
      funext Y; rw [ordK_eq_factorial_mul_piK]; field_simp [hfac_pos.ne']
    have heq2 : (fun Y : ℝ => (1 / (h.factorial : ℝ)) * ((h : ℝ) * Y * (𝒜        (𝒜        Y)) ^ (h - 1) / 𝒜        Y)) =
        (fun Y : ℝ => (1 / ((h - 1).factorial : ℝ)) * Y * (𝒜        (𝒜        Y)) ^ (h - 1) / 𝒜        Y) := by
      funext Y; rw [← hfac_rel]; ring
    exact heq1 ▸ heq2 ▸ hdiv
  have hL := logOrdSum_asymp hθ h hh
  have hL_div : (fun Y : ℝ => logOrdSum h Y / 𝒜        Y) ~[atTop]
      (fun Y : ℝ => (h : ℝ) * Y * (𝒜        (𝒜        Y)) ^ (h - 1) / 𝒜        Y) :=
    hL.div (IsEquivalent.refl)
  have hw_pos : ∀ᶠ Y : ℝ in atTop,
      0 < (h : ℝ) * Y * (𝒜        (𝒜        Y)) ^ (h - 1) / 𝒜        Y := by
    filter_upwards [eventually_gt_atTop (1 : ℝ), tendsto_log_log_atTop.eventually_gt_atTop 0] with Y hY hll
    have hh_pos : (0 : ℝ) < (h : ℝ) := by exact_mod_cast hh
    exact div_pos (mul_pos (mul_pos hh_pos (by linarith)) (pow_pos hll _)) (𝒞            hY)
  rw [Asymptotics.isEquivalent_iff_tendsto_one (hw_pos.mono fun _ h => h.ne')]
  rw [Metric.tendsto_atTop]
  intro ε hε
  set δ := min (ε / 4) (1 / 4)
  have hδ : 0 < δ := lt_min (by linarith) (by norm_num)
  have hL_t := (Asymptotics.isEquivalent_iff_tendsto_one (hw_pos.mono fun _ h => h.ne')).mp hL_div
  rw [Metric.tendsto_atTop] at hL_t
  obtain ⟨Y1, hY1⟩ := hL_t δ hδ
  -- Y^(1 - δ) * log Y / Y → 0
  have hsmall : Tendsto (fun Y : ℝ => (h.factorial : ℝ) * Y ^ (1 - δ) * 𝒜        Y / ((h : ℝ) * Y))
      atTop (nhds 0) := by
    have hlit := (isLittleO_log_rpow_atTop hδ).tendsto_div_nhds_zero
    have hsc := hlit.const_mul ((h.factorial : ℝ) / (h : ℝ))
    simp only [mul_zero] at hsc
    refine hsc.congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with Y hY
    have hh_pos : (0 : ℝ) < (h : ℝ) := by exact_mod_cast hh
    have hpow : Y ^ (1 - δ) / Y = (Y ^ δ)⁻¹ := by
      rw [ŀ             hY, 𝓹            , div_div, mul_comm, ← div_div, div_self hY.ne', one_div]
    calc
      (h.factorial : ℝ) / (h : ℝ) * (𝒜        Y / Y ^ δ)
          = (h.factorial : ℝ) * (Y ^ δ)⁻¹ * 𝒜        Y / (h : ℝ) := by ring
      _ = (h.factorial : ℝ) * (Y ^ (1 - δ) / Y) * 𝒜        Y / (h : ℝ) := by rw [hpow]
      _ = (h.factorial : ℝ) * Y ^ (1 - δ) * 𝒜        Y / ((h : ℝ) * Y) := by ring
  obtain ⟨Y2, hY2⟩ := (Metric.tendsto_atTop.mp hsmall) δ hδ
  obtain ⟨Y3, hY3⟩ := eventually_atTop.mp (tendsto_log_log_atTop.eventually_gt_atTop 1)
  refine ⟨max (max (max Y1 Y2) Y3) 4, fun Y hY => ?_⟩
  have hY4 : 4 ≤ Y := le_trans (le_max_right _ _) hY
  have hY_pos : 0 < Y := by linarith
  have hlogY_pos : 0 < 𝒜        Y := 𝒞            (by linarith)
  have hll_gt1 : 1 < 𝒜        (𝒜        Y) :=
    hY3 Y (le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hY)
  have hll_pow_ge1 : (1 : ℝ) ≤ (𝒜        (𝒜        Y)) ^ (h - 1) := one_le_pow₀ hll_gt1.le
  have hh_pos : (0 : ℝ) < (h : ℝ) := by exact_mod_cast hh
  set W := (h : ℝ) * Y * (𝒜        (𝒜        Y)) ^ (h - 1) / 𝒜        Y
  have hW_pos : 0 < W := div_pos (mul_pos (mul_pos hh_pos hY_pos) (by linarith)) hlogY_pos
  have hL_close := hY1 Y (le_trans (le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) (le_max_left _ _)) hY)
  rw [𝓃           ] at hL_close
  simp only [Pi.div_apply] at hL_close
  change |(logOrdSum h Y / 𝒜        Y) / W - 1| < δ at hL_close
  have hL_lo : (1 - δ) * W ≤ logOrdSum h Y / 𝒜        Y := by
    have h1 := (abs_lt.mp hL_close).1
    have := (lt_div_iff₀ hW_pos).mp (by linarith : 1 - δ < (logOrdSum h Y / 𝒜        Y) / W)
    linarith
  have hL_hi : logOrdSum h Y / 𝒜        Y ≤ (1 + δ) * W := by
    have h1 := (abs_lt.mp hL_close).2
    have := (div_lt_iff₀ hW_pos).mp (by linarith : (logOrdSum h Y / 𝒜        Y) / W < 1 + δ)
    linarith
  -- Lower bound: logOrdSum h Y ≤ ordK h Y * log Y
  have hord_ge : logOrdSum h Y / 𝒜        Y ≤ ordK h Y := by
    rw [div_le_iff₀ hlogY_pos]
    calc
      logOrdSum h Y ≤ ∑ _p ∈ ordSet h Y, 𝒜        Y := by
        refine 𝒩                 fun p hp => ?_
        obtain ⟨hpr, _, hprod⟩ := mem_ordSet_iff.mp hp
        have hm_pos : (0 : ℝ) < ((∏ i, p i : ℕ) : ℝ) := by
          exact_mod_cast (𝒹               fun i _ => (hpr i).pos)
        have hm_le : ((∏ i, p i : ℕ) : ℝ) ≤ Y := (𝓅                hY_pos.le).mp hprod
        exact 𝒶               hm_pos hm_le
      _ = ordK h Y * 𝒜        Y := by rw [𝓈               , nsmul_eq_mul]; rfl
  -- Upper bound: split ordSet h Y at Z := Y^(1 - δ)
  set Z := Y ^ (1 - δ)
  have hZ_pos : 0 < Z := 𝒲                    hY_pos _
  have hsplit : ordK h Y =
      (((ordSet h Y).filter (fun p => ((∏ i, p i : ℕ) : ℝ) ≤ Z)).card : ℝ) +
      (((ordSet h Y).filter (fun p => ¬ ((∏ i, p i : ℕ) : ℝ) ≤ Z)).card : ℝ) := by
    unfold ordK
    exact_mod_cast (𝓨                                      _).symm
  have hlo_card : (((ordSet h Y).filter (fun p => ((∏ i, p i : ℕ) : ℝ) ≤ Z)).card : ℝ) ≤
      (h.factorial : ℝ) * Z := by
    have hsub : (ordSet h Y).filter (fun p => ((∏ i, p i : ℕ) : ℝ) ≤ Z) ⊆ ordSet h Z := by
      intro p hp
      obtain ⟨hp_mem, hp_le⟩ := mem_filter.mp hp
      obtain ⟨hpr, hinj, _⟩ := mem_ordSet_iff.mp hp_mem
      rw [mem_ordSet_iff]
      exact ⟨hpr, hinj, (𝓅                hZ_pos.le).mpr hp_le⟩
    calc
      (((ordSet h Y).filter (fun p => ((∏ i, p i : ℕ) : ℝ) ≤ Z)).card : ℝ)
          ≤ ordK h Z := by unfold ordK; exact_mod_cast 𝓒                   hsub
      _ = (h.factorial : ℝ) * piK h Z := ordK_eq_factorial_mul_piK h Z
      _ ≤ (h.factorial : ℝ) * Z := mul_le_mul_of_nonneg_left (piK_le_self h Z hZ_pos.le) (by positivity)
  have hhi_card : (((ordSet h Y).filter (fun p => ¬ ((∏ i, p i : ℕ) : ℝ) ≤ Z)).card : ℝ) ≤
      (logOrdSum h Y / 𝒜        Y) / (1 - δ) := by
    have h1md : 0 < 1 - δ := by linarith [min_le_right (ε / 4) (1 / 4 : ℝ)]
    rw [le_div_iff₀ h1md]
    have hsum_le : ∑ _p ∈ (ordSet h Y).filter (fun p => ¬ ((∏ i, p i : ℕ) : ℝ) ≤ Z),
        ((1 - δ) * 𝒜        Y) ≤ logOrdSum h Y := by
      calc
        ∑ _p ∈ (ordSet h Y).filter (fun p => ¬ ((∏ i, p i : ℕ) : ℝ) ≤ Z), ((1 - δ) * 𝒜        Y)
            ≤ ∑ p ∈ (ordSet h Y).filter (fun p => ¬ ((∏ i, p i : ℕ) : ℝ) ≤ Z),
                𝒜        ((∏ i, p i : ℕ) : ℝ) := by
          refine 𝒩                 fun p hp => ?_
          have hgt : Z < ((∏ i, p i : ℕ) : ℝ) := lt_of_not_ge (mem_filter.mp hp).2
          have hlogZ : 𝒜        Z = (1 - δ) * 𝒜        Y := by simp [Z, 𝓭             hY_pos]
          rw [← hlogZ]
          exact (𝓻               hZ_pos hgt).le
        _ ≤ logOrdSum h Y := by
          refine 𝒥                                     (𝓧                    _ _) fun p hp _ => ?_
          obtain ⟨hpr, _, _⟩ := mem_ordSet_iff.mp hp
          exact 𝓎               (by exact_mod_cast (𝒹               fun i _ => (hpr i).pos))
    rw [𝓈               , nsmul_eq_mul] at hsum_le
    rw [le_div_iff₀ hlogY_pos]
    linarith
  have hZ_small : (h.factorial : ℝ) * Z ≤ δ * W := by
    have hsm := hY2 Y (le_trans (le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) (le_max_left _ _)) hY)
    rw [𝓃           , sub_zero, abs_of_nonneg (by positivity)] at hsm
    have h1 : (h.factorial : ℝ) * Z * 𝒜        Y < δ * ((h : ℝ) * Y) :=
      (div_lt_iff₀ (mul_pos hh_pos hY_pos)).mp hsm
    have h2 : (h.factorial : ℝ) * Z < δ * ((h : ℝ) * Y / 𝒜        Y) := by
      rw [mul_div_assoc', lt_div_iff₀ hlogY_pos]; linarith
    have h3 : (h : ℝ) * Y / 𝒜        Y ≤ W := by
      refine div_le_div_of_nonneg_right ?_ hlogY_pos.le
      exact le_mul_of_one_le_right (by positivity) hll_pow_ge1
    have h4 := mul_le_mul_of_nonneg_left h3 hδ.le
    linarith
  rw [𝓃           ]
  simp only [Pi.div_apply]
  change |ordK h Y / W - 1| < ε
  have h1md : 0 < 1 - δ := by linarith [min_le_right (ε / 4) (1 / 4 : ℝ)]
  have hord_le : ordK h Y ≤ ((1 + δ) / (1 - δ) + δ) * W := by
    have hhi2 : (logOrdSum h Y / 𝒜        Y) / (1 - δ) ≤ (1 + δ) / (1 - δ) * W := by
      have := div_le_div_of_nonneg_right hL_hi h1md.le
      linarith [show (1 + δ) * W / (1 - δ) = (1 + δ) / (1 - δ) * W by ring]
    linarith
  have hdiv_lo : 1 - δ ≤ ordK h Y / W := by
    rw [le_div_iff₀ hW_pos]; linarith
  have hdiv_hi : ordK h Y / W ≤ (1 + δ) / (1 - δ) + δ := by
    rw [div_le_iff₀ hW_pos]; exact hord_le
  have hdiff_hi : (1 + δ) / (1 - δ) + δ - 1 < ε := by
    have h1 : δ ≤ ε / 4 := min_le_left _ _
    have h2 : δ ≤ 1 / 4 := min_le_right _ _
    have h3 : (1 + δ) / (1 - δ) - 1 = 2 * δ / (1 - δ) := by field_simp [h1md.ne']; ring
    have h4 : 2 * δ / (1 - δ) ≤ 2 * δ / (3 / 4 : ℝ) :=
      div_le_div_of_nonneg_left (by positivity) (by norm_num) (by linarith)
    linarith
  rw [abs_lt]
  constructor
  · have : δ ≤ ε / 4 := min_le_left _ _
    linarith
  · linarith

end LandauSqfree

section SignatureCounting

private lemma signature_eq_nil_iff {n : ℕ} (hn : 1 ≤ n) :
    signature n = [] ↔ n = 1 := by
  unfold signature
  constructor
  · intro h
    have hms : n.primeFactors.val.map (fun p => n.factorization p) = 0 := by
      have h1 := 𝓁                (n.primeFactors.val.map (fun p => n.factorization p)) (· ≤ ·)
      rw [h] at h1
      exact h1.symm
    have hpf : n.primeFactors = ∅ := by
      rw [← Ē                 ]
      exact 𝖏.mp                    hms
    have hfac := 𝓉                                  (by omega : n ≠ 0)
    rw [Finsupp.prod, 𝒷                        , hpf] at hfac
    simpa using hfac.symm
  · rintro rfl
    simp

private lemma sigCount_nil_asymp : sigCount [] ~[atTop] term [] := by
  refine 𝔇                                ?_
  filter_upwards [eventually_ge_atTop 1] with X hX
  unfold sigCount term
  simp only [↓reduceIte]
  have hf : (Icc 1 X).filter (fun n => signature n = []) = {1} := by
    ext n
    simp only [mem_filter, mem_Icc, mem_singleton]
    constructor
    · rintro ⟨⟨h1, _⟩, hsig⟩
      exact (signature_eq_nil_iff h1).mp hsig
    · rintro rfl
      exact ⟨⟨le_rfl, hX⟩, (signature_eq_nil_iff le_rfl).mpr rfl⟩
  rw [hf]
  simp

private lemma list_filter_ne_sorted_eq {l : List ℕ} (hsorted : l.Pairwise (· ≤ ·)) (d : ℕ) :
    ((l : Multiset ℕ).filter (· ≠ d)).sort (· ≤ ·) = l.filter (· != d) := by
  have h1 : (((l.filter (· != d) : List ℕ) : Multiset ℕ)) = (l : Multiset ℕ).filter (· ≠ d) := by
    have hbool : (fun x : ℕ => x != d) = (fun x : ℕ => decide (x ≠ d)) := by
      funext x; by_cases hx : x = d <;> simp [hx]
    rw [hbool, 𝖔                  ]
  have hperm : (((l : Multiset ℕ).filter (· ≠ d)).sort (· ≤ ·)).Perm (l.filter (· != d)) := by
    rw [← 𝔜                  , 𝓁               , h1]
  exact hperm.eq_of_pairwise (fun _ _ _ _ h1 h2 => le_antisymm h1 h2)
    (𝓔                      _ _) (hsorted.filter _)

private lemma prod_pow_primeFactors_of_subset {n : ℕ} (hn : n ≠ 0) (S : Finset ℕ) (hS : S ⊆ n.primeFactors) :
    let m := ∏ p ∈ S, p ^ (n.factorization p)
    m ≠ 0 ∧ m.primeFactors = S ∧ ∀ p ∈ S, m.factorization p = n.factorization p := by
  intro m
  have hpr : ∀ p ∈ S, p.Prime := fun p hp => 𝒪                             (hS hp)
  have hpos : ∀ p ∈ S, 1 ≤ n.factorization p := fun p hp =>
    (hpr p hp).factorization_pos_of_dvd hn (𝒬                           (hS hp))
  have hm_ne : m ≠ 0 := (𝒹               fun p hp => pow_pos (hpr p hp).pos _).ne'
  have hfac : ∀ q : ℕ, m.factorization q = if q ∈ S then n.factorization q else 0 := by
    intro q
    rw [𝓳                      (fun p hp => (pow_pos (hpr p hp).pos _).ne'), Finsupp.finsetSum_apply]
    have hterm : ∀ p ∈ S, (p ^ n.factorization p).factorization q =
        if p = q then n.factorization p else 0 := by
      intro p hp
      rw [𝓥                    , Finsupp.smul_apply, (hpr p hp).factorization, Finsupp.single_apply]
      split_ifs <;> simp
    rw [𝒢                rfl hterm]
    by_cases hq : q ∈ S
    · rw [if_pos hq, 𝓦                    q]
      · simp
      · intro p _ hpq; rw [if_neg hpq]
      · intro h; exact absurd hq h
    · rw [if_neg hq]
      refine 𝔀                  fun p hp => ?_
      rw [if_neg (fun h : p = q => hq (h ▸ hp))]
  refine ⟨hm_ne, ?_, fun p hp => by rw [hfac p, if_pos hp]⟩
  ext q
  rw [𝓍                   ]
  constructor
  · rintro ⟨hq_pr, hq_dvd, _⟩
    have h1 := hq_pr.factorization_pos_of_dvd hm_ne hq_dvd
    rw [hfac q] at h1
    by_contra hq
    rw [if_neg hq] at h1
    omega
  · intro hq
    refine ⟨hpr q hq, ?_, hm_ne⟩
    have hdvd1 : q ∣ q ^ n.factorization q := dvd_pow_self q (by have := hpos q hq; omega)
    exact dvd_trans hdvd1 (𝓗                      _ hq)

private lemma signature_decomp_iff {a : List ℕ} (ha_ne : a ≠ [])
    (hsorted : a.Pairwise (· ≤ ·)) (hpos : ∀ e ∈ a, 1 ≤ e) (n : ℕ) :
    let d := a.headD 1
    let h := a.count d
    let rest := a.filter (· != d)
    (n ≠ 0 ∧ signature n = a) ↔
      ∃ u v : ℕ, sqfreeK h u ∧ v ≠ 0 ∧ signature v = rest ∧ 𝒽           u v ∧ u ^ d * v = n := by
  intro d h rest
  have hd_mem : d ∈ a := by
    cases a with
    | nil => exact absurd rfl ha_ne
    | cons x xs => simp [d]
  have hd_ge1 : 1 ≤ d := hpos d hd_mem
  have hd_le_all : ∀ e ∈ a, d ≤ e := by
    cases a with
    | nil => exact absurd rfl ha_ne
    | cons x xs =>
      intro e he
      simp only [d, 𝕸              ]
      rcases 𝕼.mp             he with rfl | hxs
      · exact le_rfl
      · exact (𝕩.mp                  hsorted).1 e hxs
  constructor
  · rintro ⟨hn, hsig⟩
    set Pd := n.primeFactors.filter (fun p => n.factorization p = d)
    set Pr := n.primeFactors.filter (fun p => n.factorization p ≠ d)
    let u := ∏ p ∈ Pd, p
    let v := ∏ p ∈ Pr, p ^ (n.factorization p)
    have hPd_sub : Pd ⊆ n.primeFactors := 𝓧                    _ _
    have hPr_sub : Pr ⊆ n.primeFactors := 𝓧                    _ _
    have hu_pr : ∀ p ∈ Pd, p.Prime := fun p hp => 𝒪                             (hPd_sub hp)
    have hu_ne : u ≠ 0 := (𝒹               fun p hp => (hu_pr p hp).pos).ne'
    have hu_fac : ∀ q : ℕ, u.factorization q = if q ∈ Pd then 1 else 0 := by
      intro q
      rw [𝓳                      (fun p hp => (hu_pr p hp).ne_zero), Finsupp.finsetSum_apply]
      have hterm : ∀ p ∈ Pd, p.factorization q = if p = q then 1 else 0 := fun p hp => by
        rw [(hu_pr p hp).factorization, Finsupp.single_apply]
      rw [𝒢                rfl hterm]
      by_cases hq : q ∈ Pd
      · rw [if_pos hq, 𝓦                    q (fun p _ hpq => if_neg hpq) (fun h => absurd hq h), if_pos rfl]
      · rw [if_neg hq]; exact 𝔀                  fun p hp => if_neg (fun h : p = q => hq (h ▸ hp))
    have hu_pf : u.primeFactors = Pd := by
      ext q
      rw [𝓍                   ]
      constructor
      · rintro ⟨hq_pr, hq_dvd, _⟩
        have h1 := hq_pr.factorization_pos_of_dvd hu_ne hq_dvd
        rw [hu_fac q] at h1
        by_contra hq; rw [if_neg hq] at h1; omega
      · intro hq
        exact ⟨hu_pr q hq, 𝓗                      _ hq, hu_ne⟩
    have hu_sqf : Squarefree u := by
      rw [𝓀                                       hu_ne]
      intro q; rw [hu_fac q]; split_ifs <;> omega
    have hu_card : u.primeFactors.card = h := by
      rw [hu_pf]
      have hms : n.primeFactors.val.map (fun p => n.factorization p) = (a : Multiset ℕ) := by
        have h1 := 𝓁                (n.primeFactors.val.map (fun p => n.factorization p)) (· ≤ ·)
        unfold signature at hsig
        rw [← h1, hsig]
      have hc := congrArg (𝓼              d) hms
      rw [𝔣                 , 𝓽                 ] at hc
      change (𝓑               (fun p => n.factorization p = d) n.primeFactors.val).card = h
      have hfilt : 𝓑               (fun p => n.factorization p = d) n.primeFactors.val =
          𝓑               (fun p => d = n.factorization p) n.primeFactors.val := by
        congr 1; funext p; exact propext eq_comm
      rw [hfilt]; exact hc
    obtain ⟨hv_ne, hv_pf, hv_fac⟩ := prod_pow_primeFactors_of_subset hn Pr hPr_sub
    have hcop : 𝒽           u v := by
      rw [𝕁                         ]
      by_contra hg
      obtain ⟨p, hp_pr, hp_dvd⟩ := 𝕌                        hg
      have hpu : p ∈ u.primeFactors := 𝓍.mpr                    ⟨hp_pr, dvd_trans hp_dvd (𝕶                u v), hu_ne⟩
      have hpv : p ∈ v.primeFactors := 𝓍.mpr                    ⟨hp_pr, dvd_trans hp_dvd (𝕳                 u v), hv_ne⟩
      rw [hu_pf] at hpu; rw [hv_pf] at hpv
      exact (mem_filter.mp hpv).2 (mem_filter.mp hpu).2
    have hprod_eq : u ^ d * v = n := by
      have hud : u ^ d = ∏ p ∈ Pd, p ^ (n.factorization p) := by
        dsimp only [u]
        rw [← 𝕰              ]
        refine 𝕥                 rfl fun p hp => by rw [(mem_filter.mp hp).2]
      rw [hud]
      have hdisj : Disjoint Pd Pr := by
        rw [𝒸                   ]; intro p hp1 hp2
        exact (mem_filter.mp hp2).2 (mem_filter.mp hp1).2
      have hunion : Pd ∪ Pr = n.primeFactors := by
        ext p; simp only [Pd, Pr, mem_union, mem_filter]; tauto
      rw [← Ġ                 hdisj, hunion]
      have hfac := 𝓉                                  hn
      rw [Finsupp.prod, 𝒷                        ] at hfac
      exact hfac
    have hv_sig : signature v = rest := by
      unfold signature
      have hmap : v.primeFactors.val.map (fun p => v.factorization p) =
          (n.primeFactors.val.map (fun p => n.factorization p)).filter (· ≠ d) := by
        rw [hv_pf]
        have h1 : Pr.val.map (fun p => v.factorization p) = Pr.val.map (fun p => n.factorization p) :=
          𝔢                  rfl fun p hp => hv_fac p hp
        rw [h1]
        change (𝓑               (fun p => n.factorization p ≠ d) n.primeFactors.val).map (fun p => n.factorization p) = _
        rw [𝖓                  ]; rfl
      have hms : n.primeFactors.val.map (fun p => n.factorization p) = (a : Multiset ℕ) := by
        have h1 := 𝓁                (n.primeFactors.val.map (fun p => n.factorization p)) (· ≤ ·)
        unfold signature at hsig
        rw [← h1, hsig]
      rw [hmap, hms]
      exact list_filter_ne_sorted_eq hsorted d
    exact ⟨u, v, ⟨hu_ne, hu_sqf, hu_card⟩, hv_ne, hv_sig, hcop, hprod_eq⟩
  · rintro ⟨u, v, ⟨hu_ne, hu_sqf, hu_card⟩, hv_ne, hv_sig, hcop, rfl⟩
    have hud_ne : u ^ d ≠ 0 := pow_ne_zero d hu_ne
    have hn_ne : u ^ d * v ≠ 0 := mul_ne_zero hud_ne hv_ne
    refine ⟨hn_ne, ?_⟩
    have hdisj : Disjoint u.primeFactors v.primeFactors := by
      rw [𝒸                   ]
      intro p hpu hpv
      have hp_pr := 𝒪                             hpu
      have hdvd : p ∣ Nat.gcd u v :=
        𝖊           (𝒬                           hpu) (𝒬                           hpv)
      rw [hcop.gcd_eq_one] at hdvd
      exact hp_pr.not_dvd_one hdvd
    have hpf : (u ^ d * v).primeFactors = u.primeFactors ∪ v.primeFactors := by
      rw [𝔨                    hud_ne hv_ne, 𝕟                    u (by omega : d ≠ 0)]
    have hfac_u : ∀ p ∈ u.primeFactors, (u ^ d * v).factorization p = d := by
      intro p hp
      rw [𝔞                     hud_ne hv_ne, Finsupp.add_apply, 𝓥                    , Finsupp.smul_apply]
      have hpv : p ∉ v.primeFactors := 𝒸.mp                    hdisj hp
      have hvf : v.factorization p = 0 := by
        by_contra h0
        exact hpv (𝒷                         v ▸ Finsupp.mem_support_iff.mpr h0)
      have huf_le := (𝓀                                       hu_ne).mp hu_sqf p
      have huf_ge : 1 ≤ u.factorization p :=
        (𝒪                             hp).factorization_pos_of_dvd hu_ne (𝒬                           hp)
      have huf : u.factorization p = 1 := by omega
      rw [huf, hvf]; simp
    have hfac_v : ∀ p ∈ v.primeFactors, (u ^ d * v).factorization p = v.factorization p := by
      intro p hp
      rw [𝔞                     hud_ne hv_ne, Finsupp.add_apply, 𝓥                    , Finsupp.smul_apply]
      have hpu : p ∉ u.primeFactors := 𝕎.mp                     hdisj hp
      have huf : u.factorization p = 0 := by
        by_contra h0
        exact hpu (𝒷                         u ▸ Finsupp.mem_support_iff.mpr h0)
      rw [huf]; simp
    have hunion_val : (u.primeFactors ∪ v.primeFactors).val = u.primeFactors.val + v.primeFactors.val := by
      ext p
      rw [𝕕                 ]
      have hcnt : ∀ (s : Finset ℕ), 𝓼              p s.val = if p ∈ s then 1 else 0 := fun s => by
        by_cases hp : p ∈ s
        · rw [if_pos hp]; exact 𝖗                            s.nodup hp
        · rw [if_neg hp]; exact 𝖖.mpr                      hp
      rw [hcnt (u.primeFactors ∪ v.primeFactors), hcnt u.primeFactors, hcnt v.primeFactors]
      by_cases hpu : p ∈ u.primeFactors
      · have hpv : p ∉ v.primeFactors := 𝒸.mp                    hdisj hpu
        simp [hpu, hpv]
      · by_cases hpv : p ∈ v.primeFactors <;> simp [hpu, hpv]
    have hms_n : (u ^ d * v).primeFactors.val.map (fun p => (u ^ d * v).factorization p) = (a : Multiset ℕ) := by
      rw [hpf, hunion_val, 𝖒               ]
      have h1 : u.primeFactors.val.map (fun p => (u ^ d * v).factorization p) = 𝔡                  h d := by
        have hc : u.primeFactors.val.map (fun p => (u ^ d * v).factorization p) =
            u.primeFactors.val.map (fun _ => d) := 𝔢                  rfl fun p hp => hfac_u p hp
        rw [hc, 𝖐                  ]
        change 𝔡                  u.primeFactors.card d = 𝔡                  h d
        rw [hu_card]
      have h2 : v.primeFactors.val.map (fun p => (u ^ d * v).factorization p) = (rest : Multiset ℕ) := by
        have hc : v.primeFactors.val.map (fun p => (u ^ d * v).factorization p) =
            v.primeFactors.val.map (fun p => v.factorization p) := 𝔢                  rfl fun p hp => hfac_v p hp
        rw [hc]
        have hs := 𝓁                (v.primeFactors.val.map (fun p => v.factorization p)) (· ≤ ·)
        unfold signature at hv_sig
        rw [← hs, hv_sig]
      rw [h1, h2]
      ext x
      simp only [𝕕                 , 𝖕                       , 𝓽                 , rest]
      by_cases hxd : x = d
      · subst hxd
        have hcnt0 : Ř          d (Ŕ           (fun y => y != d) a) = 0 :=
          ŗ.mpr                  (fun hm => by have := (𝔵.mp               hm).2; simp at this)
        simp [h, hcnt0]
      · have hne : (x != d) = true := bne_iff_ne.mpr hxd
        simp [Ne.symm hxd, Ŗ                , hne]
    have hperm : (signature (u ^ d * v)).Perm a := by
      rw [← 𝔜                  ]
      unfold signature
      rw [𝓁               , hms_n]
    exact hperm.eq_of_pairwise (fun _ _ _ _ h1 h2 => le_antisymm h1 h2)
      (𝓔                      _ _) hsorted

private lemma signature_decomp_unique {a : List ℕ}
    {u₁ v₁ u₂ v₂ : ℕ}
    (hu₁ : sqfreeK (a.count (a.headD 1)) u₁) (hv₁ : v₁ ≠ 0) (hs₁ : signature v₁ = a.filter (· != a.headD 1))
    (hc₁ : 𝒽           u₁ v₁)
    (hu₂ : sqfreeK (a.count (a.headD 1)) u₂) (hv₂ : v₂ ≠ 0) (hs₂ : signature v₂ = a.filter (· != a.headD 1))
    (hc₂ : 𝒽           u₂ v₂)
    (heq : u₁ ^ (a.headD 1) * v₁ = u₂ ^ (a.headD 1) * v₂)
    (hd_pos : 1 ≤ a.headD 1) :
    u₁ = u₂ ∧ v₁ = v₂ := by
  set d := a.headD 1
  have hpf_eq : ∀ u v : ℕ, sqfreeK (a.count d) u → v ≠ 0 → signature v = a.filter (· != d) →
      𝒽           u v →
      u.primeFactors = (u ^ d * v).primeFactors.filter (fun p => (u ^ d * v).factorization p = d) := by
    intro u v ⟨hu_ne, hu_sqf, _⟩ hv_ne hv_sig hcop
    have hud_ne : u ^ d ≠ 0 := pow_ne_zero d hu_ne
    have hdisj : Disjoint u.primeFactors v.primeFactors := by
      rw [𝒸                   ]; intro p hpu hpv
      have hdvd := 𝖊           (𝒬                           hpu) (𝒬                           hpv)
      rw [hcop.gcd_eq_one] at hdvd
      exact (𝒪                             hpu).not_dvd_one hdvd
    ext p
    rw [mem_filter, 𝔨                    hud_ne hv_ne, 𝕟                    u (by omega : d ≠ 0),
      mem_union, 𝔞                     hud_ne hv_ne, Finsupp.add_apply, 𝓥                    , Finsupp.smul_apply]
    constructor
    · intro hpu
      refine ⟨Or.inl hpu, ?_⟩
      have hpv : p ∉ v.primeFactors := 𝒸.mp                    hdisj hpu
      have hvf : v.factorization p = 0 := by
        by_contra h0; exact hpv (𝒷                         v ▸ Finsupp.mem_support_iff.mpr h0)
      have huf_le := (𝓀                                       hu_ne).mp hu_sqf p
      have huf_ge : 1 ≤ u.factorization p :=
        (𝒪                             hpu).factorization_pos_of_dvd hu_ne (𝒬                           hpu)
      have huf : u.factorization p = 1 := by omega
      rw [huf, hvf]; simp
    · rintro ⟨hpu | hpv, hfac⟩
      · exact hpu
      · exfalso
        have hpu : p ∉ u.primeFactors := 𝕎.mp                     hdisj hpv
        have huf : u.factorization p = 0 := by
          by_contra h0; exact hpu (𝒷                         u ▸ Finsupp.mem_support_iff.mpr h0)
        rw [huf] at hfac
        simp only [smul_eq_mul, mul_zero, zero_add] at hfac
        have hmem : v.factorization p ∈ a.filter (· != d) := by
          rw [← hv_sig]; unfold signature
          rw [𝔩                , 𝔭               ]
          exact ⟨p, hpv, rfl⟩
        have hne : v.factorization p ≠ d := by
          have := (𝔵.mp               hmem).2
          simpa using this
        exact hne hfac
  have hu_pf : u₁.primeFactors = u₂.primeFactors := by
    rw [hpf_eq u₁ v₁ hu₁ hv₁ hs₁ hc₁, hpf_eq u₂ v₂ hu₂ hv₂ hs₂ hc₂, heq]
  have hu_eq : u₁ = u₂ := by
    rw [← prod_primeFactors_of_sqfree hu₁.1 hu₁.2.1, ← prod_primeFactors_of_sqfree hu₂.1 hu₂.2.1, hu_pf]
  refine ⟨hu_eq, ?_⟩
  subst hu_eq
  have hud_pos : 0 < u₁ ^ d := pow_pos (𝓘                  hu₁.1) d
  exact Nat.eq_of_mul_eq_mul_left hud_pos heq

private noncomputable def copCount (h v : ℕ) (Y : ℝ) : ℝ :=
  (((Icc 1 ⌊Y⌋₊).filter (fun u => sqfreeK h u ∧ 𝒽           u v)).card : ℝ)

private lemma sigCount_eq_sum_copCount {a : List ℕ} (ha_ne : a ≠ [])
    (hsorted : a.Pairwise (· ≤ ·)) (hpos : ∀ e ∈ a, 1 ≤ e) (X : ℕ) :
    let d := a.headD 1
    let h := a.count d
    let rest := a.filter (· != d)
    sigCount a X =
      ∑ v ∈ (Icc 1 X).filter (fun v => signature v = rest),
        copCount h v (((X : ℝ) / (v : ℝ)) ^ (1 / (d : ℝ))) := by
  intro d h rest
  have hd_mem : d ∈ a := by cases a with | nil => exact absurd rfl ha_ne | cons x xs => simp [d]
  have hd_ge1 : 1 ≤ d := hpos d hd_mem
  have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd_ge1
  unfold sigCount copCount
  rw [← 𝖀           ]
  congr 1
  rw [← ĭ                ]
  symm
  refine 𝔒               (fun x _ => x.2 ^ d * x.1) ?_ ?_ ?_
  · intro x hx
    rw [𝓵               , mem_filter, mem_filter, mem_Icc, mem_Icc] at hx
    obtain ⟨⟨⟨hv_pos, _⟩, hv_sig⟩, ⟨⟨hu_pos, hu_le⟩, hu_sq, hcop⟩⟩ := hx
    set v := x.1
    set u := x.2
    have hprod_le : u ^ d * v ≤ X := by
      have h1 : (u : ℝ) ≤ ((X : ℝ) / (v : ℝ)) ^ (1 / (d : ℝ)) :=
        (𝓅                (𝒯                (by positivity) _)).mp hu_le
      have h2 := 𝓣                 (by positivity) h1 (show 0 ≤ (d : ℝ) by positivity)
      rw [← 𝓛             (by positivity), one_div_mul_cancel hd_pos.ne', 𝓹            ,
        𝓠                ] at h2
      have h3 := (le_div_iff₀ (show (0 : ℝ) < (v : ℝ) by positivity)).mp h2
      have h4 : ((u ^ d * v : ℕ) : ℝ) ≤ (X : ℝ) := by simpa [𝔘           , 𝕚           ] using h3
      exact_mod_cast h4
    have hprod_pos : 1 ≤ u ^ d * v := Nat.mul_pos (pow_pos hu_pos d) hv_pos
    have hsig : (u ^ d * v ≠ 0 ∧ signature (u ^ d * v) = a) :=
      (signature_decomp_iff ha_ne hsorted hpos (u ^ d * v)).mpr
        ⟨u, v, hu_sq, by omega, hv_sig, hcop, rfl⟩
    exact mem_filter.mpr ⟨mem_Icc.mpr ⟨hprod_pos, hprod_le⟩, hsig.2⟩
  · intro x₁ hx₁ x₂ hx₂ heq
    rw [𝓵               , mem_filter, mem_filter, mem_Icc, mem_Icc] at hx₁ hx₂
    obtain ⟨⟨⟨hv₁_pos, _⟩, hv₁_sig⟩, ⟨_, hu₁_sq, hc₁⟩⟩ := hx₁
    obtain ⟨⟨⟨hv₂_pos, _⟩, hv₂_sig⟩, ⟨_, hu₂_sq, hc₂⟩⟩ := hx₂
    obtain ⟨hu_eq, hv_eq⟩ := signature_decomp_unique hu₁_sq (by omega) hv₁_sig hc₁
      hu₂_sq (by omega) hv₂_sig hc₂ heq hd_ge1
    exact Sigma.ext hv_eq (heq_of_eq hu_eq)
  · intro n hn
    obtain ⟨hn_icc, hn_sig⟩ := mem_filter.mp hn
    obtain ⟨hn_pos, hn_le⟩ := mem_Icc.mp hn_icc
    obtain ⟨u, v, hu_sq, hv_ne, hv_sig, hcop, hprod⟩ :=
      (signature_decomp_iff ha_ne hsorted hpos n).mp ⟨by omega, hn_sig⟩
    have hu_pos : 1 ≤ u := 𝓘                  hu_sq.1
    have hv_pos : 1 ≤ v := 𝓘                  hv_ne
    have hv_le : v ≤ X := by
      have hud : 1 ≤ u ^ d := Nat.one_le_pow d u hu_pos
      calc v = 1 * v := (one_mul v).symm
        _ ≤ u ^ d * v := Nat.mul_le_mul_right v hud
        _ = n := hprod
        _ ≤ X := hn_le
    have hu_le : u ≤ ⌊((X : ℝ) / (v : ℝ)) ^ (1 / (d : ℝ))⌋₊ := by
      rw [𝓅                (𝒯                (by positivity) _)]
      have h1 : (u : ℝ) ^ d ≤ (X : ℝ) / (v : ℝ) := by
        rw [le_div_iff₀ (by positivity)]
        have : ((u ^ d * v : ℕ) : ℝ) ≤ (X : ℝ) := by exact_mod_cast (hprod.le.trans hn_le)
        simpa [𝔘           , 𝕚           ] using this
      have h2 := 𝓣                 (by positivity) h1 (show 0 ≤ 1 / (d : ℝ) by positivity)
      rw [← 𝓠                , ← 𝓛             (by positivity)] at h2
      have hmul : (d : ℝ) * (1 / (d : ℝ)) = 1 := by field_simp [hd_pos.ne']
      rw [hmul, 𝓹            ] at h2
      exact h2
    refine ⟨⟨v, u⟩, ?_, hprod⟩
    rw [𝓵               , mem_filter, mem_filter, mem_Icc, mem_Icc]
    exact ⟨⟨⟨hv_pos, hv_le⟩, hv_sig⟩, ⟨⟨hu_pos, hu_le⟩, hu_sq, hcop⟩⟩

private noncomputable def restTerm (rest : List ℕ) (s : ℝ) (v : ℕ) : ℝ :=
  if v ≠ 0 ∧ signature v = rest then (v : ℝ) ^ (-s) else 0

private lemma restTerm_nonneg (rest : List ℕ) (s : ℝ) (v : ℕ) :
    0 ≤ restTerm rest s v := by
  unfold restTerm
  split_ifs
  · exact 𝒯                (𝒳               v) _
  · exact le_rfl

private lemma summable_restTerm {rest : List ℕ} {d : ℕ} {s : ℝ}
    (hrest_ge : ∀ e ∈ rest, d + 1 ≤ e) (hs_pos : 0 < s) (hα : 1 < ((d + 1 : ℕ) : ℝ) * s) :
    Summable (restTerm rest s) := by
  set r := rest.length
  set α := ((d + 1 : ℕ) : ℝ) * s
  have hsum_α : Summable (fun n : ℕ => ((n : ℝ) ^ α)⁻¹) := ľ.mpr                          hα
  have hsum_neg : Summable (fun n : ℕ => (n : ℝ) ^ (-α)) := by
    refine hsum_α.congr fun n => ?_
    rw [𝔈             (𝒳               n)]
  refine summable_of_sum_le (fun v => restTerm_nonneg rest s v) (c := (∑' n : ℕ, (n : ℝ) ^ (-α)) ^ r) fun F => ?_
  set M := F.sup id
  -- Each v ∈ F with v ≠ 0 and signature v = rest can be written as ∏ i : Fin r, (p i) ^ (rest.get i)
  have hex_tuple : ∀ v : ℕ, v ≠ 0 ∧ signature v = rest →
      ∃ p : Fin r → ℕ, (∀ i, 1 ≤ p i ∧ p i ≤ v) ∧ v = ∏ i : Fin r, (p i) ^ (rest.get i) := by
    intro v ⟨hv_ne, hv_sig⟩
    have hcard : v.primeFactors.card = r := by
      have h1 : (signature v).length = v.primeFactors.card := by
        unfold signature; simp
      rw [hv_sig] at h1; exact h1.symm
    have hms : v.primeFactors.val.map (fun q => v.factorization q) = (rest : Multiset ℕ) := by
      have h1 := 𝓁                (v.primeFactors.val.map (fun q => v.factorization q)) (· ≤ ·)
      unfold signature at hv_sig
      rw [← h1, hv_sig]
    -- Match each element of v.primeFactors with a position in Fin r having the same exponent
    have hfiber : ∀ e : ℕ, (v.primeFactors.filter (fun q => v.factorization q = e)).card =
        ((𝓇           : Finset (Fin r)).filter (fun i => rest.get i = e)).card := by
      intro e
      have hc := congrArg (𝓼              e) hms
      rw [𝔣                 , 𝓽                 ] at hc
      have hL : (v.primeFactors.filter (fun q => v.factorization q = e)).card =
          (𝓑               (fun q => e = v.factorization q) v.primeFactors.val).card := by
        change (𝓑               (fun q => v.factorization q = e) v.primeFactors.val).card = _
        congr 2; ext q; exact eq_comm
      have hR : ((𝓇           : Finset (Fin r)).filter (fun i => rest.get i = e)).card = rest.count e := by
        rw [𝔸                          ]
        have hmap : (𝔉             r).map rest.get = rest := 𝓶                     rest
        have hfilt : ((𝔉             r).filter (fun i => rest.get i == e)).length =
            (rest.filter (· == e)).length := by
          conv_rhs => rw [← hmap]
          rw [𝕹              , 𝕷              ]; rfl
        rw [← hfilt, ← 𝔷                           ((𝕢                   r).filter _)]
        congr 1; ext i; simp
      rw [hL, hR]; exact hc
    have hbij_e : ∀ e : ℕ,
        Nonempty ({i : Fin r // rest.get i = e} ≃ {q : v.primeFactors // v.factorization q.val = e}) := by
      intro e
      refine ⟨𝓙                     ?_⟩
      rw [𝓷                   , 𝓷                   , ← hfiber e]
      symm
      refine 𝔒               (fun q _ => q.val) (fun q hq => by
        simp only [mem_filter, mem_univ, true_and] at hq ⊢; exact ⟨q.property, hq⟩)
        (fun _ _ _ _ h => Subtype.ext h) (fun q hq => by
        simp only [mem_filter] at hq; exact ⟨⟨q, hq.1⟩, by simp [hq.2], rfl⟩)
    let ψ_e := fun e => Classical.choice (hbij_e e)
    let p : Fin r → ℕ := fun i => (ψ_e (rest.get i) ⟨i, rfl⟩).val.val
    have hp_mem : ∀ i, p i ∈ v.primeFactors := fun i => (ψ_e (rest.get i) ⟨i, rfl⟩).val.property
    have hp_fac : ∀ i, v.factorization (p i) = rest.get i := fun i => (ψ_e (rest.get i) ⟨i, rfl⟩).property
    have hp_inj : 𝒦                  p := by
      intro i j hij
      have hfe : rest.get i = rest.get j := by rw [← hp_fac i, ← hp_fac j, hij]
      have h1 : ∀ (e : ℕ) (he : e = rest.get i) (j' : Fin r) (hj' : rest.get j' = e),
          (ψ_e e ⟨j', hj'⟩).val.val = p i → j' = i := by
        intro e he j' hj' hval
        subst he
        have hsub : ψ_e (rest.get i) ⟨j', hj'⟩ = ψ_e (rest.get i) ⟨i, rfl⟩ :=
          Subtype.ext (Subtype.ext hval)
        exact congrArg Subtype.val ((ψ_e (rest.get i)).injective hsub)
      exact (h1 (rest.get j) hfe.symm j rfl hij.symm).symm
    have hp_surj : ∀ q ∈ v.primeFactors, ∃ i : Fin r, p i = q := by
      intro q hq
      set e := v.factorization q
      set x := (ψ_e e).symm ⟨⟨q, hq⟩, rfl⟩
      refine ⟨x.val, ?_⟩
      have hx_e : rest.get x.val = e := x.property
      have h1 : ∀ (e' : ℕ) (he' : e' = e) (i' : Fin r) (hi' : rest.get i' = e'),
          i' = x.val → (ψ_e e' ⟨i', hi'⟩).val.val = q := by
        intro e' he' i' hi' hix
        subst he'
        have hx' : (⟨i', hi'⟩ : {i : Fin r // rest.get i = e}) = x := Subtype.ext hix
        rw [hx']
        exact congrArg (fun y => y.val.val) ((ψ_e e).apply_symm_apply ⟨⟨q, hq⟩, rfl⟩)
      exact h1 (rest.get x.val) hx_e x.val rfl rfl
    refine ⟨p, fun i => ⟨(𝒪                             (hp_mem i)).pos,
        𝕽             (𝓘                  hv_ne) (𝒬                           (hp_mem i))⟩, ?_⟩
    have hfac := 𝓉                                  hv_ne
    rw [Finsupp.prod, 𝒷                        ] at hfac
    rw [← hfac]
    symm
    refine 𝔴               (fun i _ => p i) (fun i _ => hp_mem i)
      (fun _ _ _ _ h => hp_inj h) (fun q hq => by obtain ⟨i, rfl⟩ := hp_surj q hq; exact ⟨i, 𝒱               i, rfl⟩)
      (fun i _ => by rw [hp_fac i])
  -- Bound ∑ v ∈ F, restTerm rest s v by ∑ p ∈ piFinset (Icc 1 M), ∏ i, (p i)^(-α)
  have hF_filt : ∑ v ∈ F, restTerm rest s v =
      ∑ v ∈ F.filter (fun v => v ≠ 0 ∧ signature v = rest), (v : ℝ) ^ (-s) := by
    rw [𝔄                ]
    rfl
  rw [hF_filt]
  set G := F.filter (fun v => v ≠ 0 ∧ signature v = rest)
  let tup : (v : ℕ) → v ∈ G → (Fin r → ℕ) := fun v hv => (hex_tuple v (mem_filter.mp hv).2).choose
  have htup_mem : ∀ v (hv : v ∈ G), tup v hv ∈ 𝓂                (fun _ : Fin r => Icc 1 M) := by
    intro v hv
    rw [𝓋                   ]
    intro i
    have h1 := (hex_tuple v (mem_filter.mp hv).2).choose_spec.1 i
    have hvM : v ≤ M := Ĩ             (f := id) (mem_filter.mp hv).1
    exact mem_Icc.mpr ⟨h1.1, h1.2.trans hvM⟩
  have htup_inj : ∀ v₁ (hv₁ : v₁ ∈ G) v₂ (hv₂ : v₂ ∈ G), tup v₁ hv₁ = tup v₂ hv₂ → v₁ = v₂ := by
    intro v₁ hv₁ v₂ hv₂ h
    have h1 := (hex_tuple v₁ (mem_filter.mp hv₁).2).choose_spec.2
    have h2 := (hex_tuple v₂ (mem_filter.mp hv₂).2).choose_spec.2
    dsimp only [tup] at h
    rw [h1, h2, h]
  have hterm_le : ∀ v (hv : v ∈ G), (v : ℝ) ^ (-s) ≤ ∏ i : Fin r, ((tup v hv i : ℕ) : ℝ) ^ (-α) := by
    intro v hv
    have hprod := (hex_tuple v (mem_filter.mp hv).2).choose_spec.2
    have hbnd := (hex_tuple v (mem_filter.mp hv).2).choose_spec.1
    have hv_ge : ((∏ i : Fin r, tup v hv i : ℕ) : ℝ) ^ (d + 1) ≤ (v : ℝ) := by
      have hnat : (∏ i : Fin r, tup v hv i) ^ (d + 1) ≤ v := by
        conv_rhs => rw [hprod]
        rw [← 𝕰              ]
        refine 𝕘                    fun i _ => ?_
        exact 𝕠                    (hbnd i).1 (hrest_ge (rest.get i) (𝓾            _ i))
      exact_mod_cast hnat
    have hprod_pos : (0 : ℝ) < ((∏ i : Fin r, tup v hv i : ℕ) : ℝ) ^ (d + 1) := by
      have : 0 < ∏ i : Fin r, tup v hv i := 𝒹               fun i _ => (hbnd i).1
      positivity
    have h1 : (v : ℝ) ^ (-s) ≤ (((∏ i : Fin r, tup v hv i : ℕ) : ℝ) ^ (d + 1)) ^ (-s) :=
      𝔶                           hprod_pos hv_ge (by linarith)
    have h2 : (((∏ i : Fin r, tup v hv i : ℕ) : ℝ) ^ (d + 1)) ^ (-s) =
        ((∏ i : Fin r, tup v hv i : ℕ) : ℝ) ^ (-α) := by
      rw [← 𝓠                , ← 𝓛             (by positivity)]
      congr 1; ring
    have h3 : ((∏ i : Fin r, tup v hv i : ℕ) : ℝ) ^ (-α) = ∏ i : Fin r, ((tup v hv i : ℕ) : ℝ) ^ (-α) := by
      rw [𝓯            , Ō                    _ _ (fun i _ => 𝒳               _)]
    linarith
  calc
    ∑ v ∈ G, (v : ℝ) ^ (-s)
        ≤ ∑ v ∈ G.attach, ∏ i : Fin r, ((tup v.1 v.2 i : ℕ) : ℝ) ^ (-α) := by
      rw [← Ĝ                 G (fun v => (v : ℝ) ^ (-s))]
      exact 𝒩                 fun v _ => hterm_le v.1 v.2
    _ = ∑ p ∈ G.attach.image (fun v => tup v.1 v.2), ∏ i : Fin r, ((p i : ℕ) : ℝ) ^ (-α) := by
      rw [𝕪               ]
      intro v₁ _ v₂ _ h
      exact Subtype.ext (htup_inj v₁.1 v₁.2 v₂.1 v₂.2 h)
    _ ≤ ∑ p ∈ 𝓂                (fun _ : Fin r => Icc 1 M), ∏ i : Fin r, ((p i : ℕ) : ℝ) ^ (-α) := by
      refine 𝒥                                     ?_ (fun _ _ _ => Ģ                  fun _ _ => 𝒯                (𝒳               _) _)
      intro p hp
      obtain ⟨v, _, rfl⟩ := 𝓓.mp                hp
      exact htup_mem v.1 v.2
    _ = (∑ n ∈ Icc 1 M, (n : ℝ) ^ (-α)) ^ r := by
      rw [← 𝓸                    (fun _ : Fin r => Icc 1 M) (fun _ n => (n : ℝ) ^ (-α))]
      simp
    _ ≤ (∑' n : ℕ, (n : ℝ) ^ (-α)) ^ r := by
      refine pow_le_pow_left₀ (𝒿                 fun _ _ => 𝒯                (𝒳               _) _) ?_ r
      exact hsum_neg.sum_le_tsum (Icc 1 M) (fun n _ => 𝒯                (𝒳               n) _)

private lemma tsum_restTerm_pos {rest : List ℕ} {d : ℕ}
    (hsorted : rest.Pairwise (· ≤ ·)) (hpos : ∀ e ∈ rest, 1 ≤ e)
    (hrest_ge : ∀ e ∈ rest, d + 1 ≤ e) (hd : 1 ≤ d) :
    0 < ∑' v : ℕ, restTerm rest (1 / (d : ℝ)) v := by
  have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd
  have hα : 1 < ((d + 1 : ℕ) : ℝ) * (1 / (d : ℝ)) := by
    rw [𝔁           , 𝓌           ]
    have : ((d : ℝ) + 1) * (1 / (d : ℝ)) = 1 + 1 / (d : ℝ) := by field_simp [hd_pos.ne']
    rw [this]; linarith [one_div_pos.mpr hd_pos]
  have hsum := summable_restTerm hrest_ge (one_div_pos.mpr hd_pos) hα
  let v₀ := ∏ i : Fin rest.length, (Nat.nth 𝒰         i.val) ^ (rest.get i)
  obtain ⟨hv₀_pos, hv₀_sig⟩ := signature_of_prod_nth_prime rest hsorted (fun e he => hpos e he)
  have hv₀_term : 0 < restTerm rest (1 / (d : ℝ)) v₀ := by
    unfold restTerm
    rw [if_pos ⟨hv₀_pos.ne', hv₀_sig⟩]
    exact 𝒲                    (by exact_mod_cast hv₀_pos) _
  exact lt_of_lt_of_le hv₀_term
    (hsum.le_tsum v₀ (fun v _ => restTerm_nonneg rest (1 / (d : ℝ)) v))

private lemma copCount_le_piK (h v : ℕ) (Y : ℝ) : copCount h v Y ≤ piK h Y := by
  unfold copCount piK
  exact_mod_cast 𝓒                   (fun u hu => by
    rw [mem_filter] at hu ⊢
    exact ⟨hu.1, hu.2.1⟩)

private lemma piK_sub_copCount_le (h : ℕ) (hh : 1 ≤ h) (v : ℕ) (hv : 1 ≤ v) (Y : ℝ) :
    piK h Y - copCount h v Y ≤ (v.primeFactors.card : ℝ) * piK (h - 1) Y := by
  unfold piK copCount
  set S := (Icc 1 ⌊Y⌋₊).filter (sqfreeK h)
  have hdiff_card : (S.filter (fun u => ¬ 𝒽           u v)).card +
      (S.filter (fun u => 𝒽           u v)).card = S.card := by
    rw [add_comm]
    exact 𝓨                                      _
  have hcop_eq : (Icc 1 ⌊Y⌋₊).filter (fun u => sqfreeK h u ∧ 𝒽           u v) =
      S.filter (fun u => 𝒽           u v) := by
    ext u; simp [S, and_assoc]
  rw [hcop_eq]
  have hsub_nat : S.card - (S.filter (fun u => 𝒽           u v)).card =
      (S.filter (fun u => ¬ 𝒽           u v)).card := by omega
  have hcast : (S.card : ℝ) - ((S.filter (fun u => 𝒽           u v)).card : ℝ) =
      ((S.filter (fun u => ¬ 𝒽           u v)).card : ℝ) := by
    have hle : (S.filter (fun u => 𝒽           u v)).card ≤ S.card := 𝔖                     _ _
    rw [← 𝕙            hle, hsub_nat]
  rw [hcast]
  -- Each u ∈ S with ¬ Coprime u v is divisible by some p ∈ v.primeFactors
  have hcov : S.filter (fun u => ¬ 𝒽           u v) ⊆
      v.primeFactors.biUnion (fun p => S.filter (fun u => p ∣ u)) := by
    intro u hu
    obtain ⟨huS, hnc⟩ := mem_filter.mp hu
    rw [𝕁                         ] at hnc
    obtain ⟨p, hp_pr, hp_dvd⟩ := 𝕌                        hnc
    rw [𝔫                 ]
    exact ⟨p, 𝓍.mpr                    ⟨hp_pr, dvd_trans hp_dvd (𝕳                 u v), by omega⟩,
      mem_filter.mpr ⟨huS, dvd_trans hp_dvd (𝕶                u v)⟩⟩
  have hper_p : ∀ p ∈ v.primeFactors,
      (S.filter (fun u => p ∣ u)).card ≤ ((Icc 1 ⌊Y⌋₊).filter (sqfreeK (h - 1))).card := by
    intro p hp
    have hp_pr := 𝒪                             hp
    refine į                            (fun u => u / p) ?_ ?_
    · intro u hu
      obtain ⟨huS, hpu⟩ := mem_filter.mp hu
      obtain ⟨hu_icc, hu_ne, hu_sq, hu_card⟩ := mem_filter.mp huS
      obtain ⟨hu_ge1, hu_leY⟩ := mem_Icc.mp hu_icc
      set w := u / p
      have hu_eq : p * w = u := 𝔬                   hpu
      have hw_ne : w ≠ 0 := by
        intro hw0; rw [hw0, mul_zero] at hu_eq; exact hu_ne hu_eq.symm
      have hw_le : w ≤ ⌊Y⌋₊ := le_trans (Nat.div_le_self u p) hu_leY
      have hw_sq : Squarefree w := by
        intro x hx
        exact hu_sq x (dvd_trans hx (hu_eq ▸ dvd_mul_left w p))
      have hp_not_dvd_w : ¬ p ∣ w := by
        intro hpw
        have hp2 : p * p ∣ u := by
          obtain ⟨k, hk⟩ := hpw
          exact ⟨k, by rw [← hu_eq, hk]; ring⟩
        exact hp_pr.ne_one (Nat.isUnit_iff.mp (hu_sq p hp2))
      have hcop_pw : 𝒽           p w := (hp_pr.coprime_iff_not_dvd).mpr hp_not_dvd_w
      have hpf_u : u.primeFactors = insert p w.primeFactors := by
        rw [← hu_eq, 𝔨                    hp_pr.ne_zero hw_ne, hp_pr.primeFactors]
        ext q; simp
      have hp_not_w : p ∉ w.primeFactors := by
        intro hmem; exact hp_not_dvd_w (𝒬                           hmem)
      have hw_card : w.primeFactors.card = h - 1 := by
        rw [hpf_u, İ                            hp_not_w] at hu_card
        omega
      rw [Ħ             , mem_filter, mem_Icc]
      exact ⟨⟨𝓘                  hw_ne, hw_le⟩, hw_ne, hw_sq, hw_card⟩
    · intro u₁ hu₁ u₂ hu₂ hdiv
      dsimp only at hdiv
      have h1 : p ∣ u₁ := (mem_filter.mp hu₁).2
      have h2 : p ∣ u₂ := (mem_filter.mp hu₂).2
      rw [← 𝔬                   h1, ← 𝔬                   h2, hdiv]
  have hcard_le : (S.filter (fun u => ¬ 𝒽           u v)).card ≤
      v.primeFactors.card * ((Icc 1 ⌊Y⌋₊).filter (sqfreeK (h - 1))).card := by
    calc
      (S.filter (fun u => ¬ 𝒽           u v)).card
          ≤ (v.primeFactors.biUnion (fun p => S.filter (fun u => p ∣ u))).card :=
        𝓒                   hcov
      _ ≤ ∑ p ∈ v.primeFactors, (S.filter (fun u => p ∣ u)).card := Ĵ                     
      _ ≤ ∑ _p ∈ v.primeFactors, ((Icc 1 ⌊Y⌋₊).filter (sqfreeK (h - 1))).card :=
        𝒩                 hper_p
      _ = v.primeFactors.card * ((Icc 1 ⌊Y⌋₊).filter (sqfreeK (h - 1))).card := by
        rw [𝓈               , smul_eq_mul]
  exact_mod_cast hcard_le

private lemma copCount_asymp (hθ : Chebyshev.theta ~[atTop] id) (h : ℕ) (hh : 1 ≤ h) (v : ℕ) (hv : 1 ≤ v) :
    copCount h v ~[atTop]
      (fun Y : ℝ => (1 / ((h - 1).factorial : ℝ)) * Y * (𝒜        (𝒜        Y)) ^ (h - 1) / 𝒜        Y) := by
  have hpi := piK_asymp hθ h hh
  have herr_o : (fun Y : ℝ => (v.primeFactors.card : ℝ) * piK (h - 1) Y) =o[atTop]
      (fun Y : ℝ => (1 / ((h - 1).factorial : ℝ)) * Y * (𝒜        (𝒜        Y)) ^ (h - 1) / 𝒜        Y) := by
    by_cases hh1 : h = 1
    · subst hh1
      simp only [Nat.sub_self, Nat.factorial_zero, 𝓌           , div_one, one_mul, pow_zero, mul_one]
      have hle1 : ∀ Y : ℝ, piK 0 Y ≤ 1 := by
        intro Y
        unfold piK
        have hsub : (Icc 1 ⌊Y⌋₊).filter (sqfreeK 0) ⊆ {1} := by
          intro n hn
          obtain ⟨_, hn_ne, _, hcard⟩ := mem_filter.mp hn
          rw [mem_singleton]
          have hpf : n.primeFactors = ∅ := Ĳ.mp                   hcard
          have hfac := 𝓉                                  hn_ne
          rw [Finsupp.prod, 𝒷                        , hpf] at hfac
          simpa using hfac.symm
        exact_mod_cast (𝓒                   hsub).trans (by simp)
      have hdiv0 : Tendsto (fun Y : ℝ => ((v.primeFactors.card : ℝ) * piK 0 Y) / (Y / 𝒜        Y))
          atTop (nhds 0) := by
        have ht : Tendsto (fun Y : ℝ => (v.primeFactors.card : ℝ) * (𝒜        Y / Y)) atTop (nhds 0) := by
          have h1 := (isLittleO_log_rpow_atTop zero_lt_one).tendsto_div_nhds_zero
          have h2 : (fun Y : ℝ => 𝒜        Y / Y) =ᶠ[atTop] (fun Y : ℝ => 𝒜        Y / Y ^ (1 : ℝ)) := by
            filter_upwards [eventually_gt_atTop (0 : ℝ)] with Y hY; rw [𝓹            ]
          simpa using (h1.congr' h2.symm).const_mul (v.primeFactors.card : ℝ)
        refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds ht ?_ ?_
        · filter_upwards [eventually_gt_atTop (1 : ℝ)] with Y hY
          exact div_nonneg (mul_nonneg (𝒳               _) (piK_nonneg 0 Y))
            (div_nonneg (by linarith) (𝒞            hY).le)
        · filter_upwards [eventually_gt_atTop (1 : ℝ)] with Y hY
          have hlog : 0 < 𝒜        Y := 𝒞            hY
          have h1 : (v.primeFactors.card : ℝ) * piK 0 Y ≤ (v.primeFactors.card : ℝ) * 1 :=
            mul_le_mul_of_nonneg_left (hle1 Y) (𝒳               _)
          calc
            ((v.primeFactors.card : ℝ) * piK 0 Y) / (Y / 𝒜        Y)
                ≤ ((v.primeFactors.card : ℝ) * 1) / (Y / 𝒜        Y) :=
              div_le_div_of_nonneg_right h1 (div_nonneg (by linarith) hlog.le)
            _ = (v.primeFactors.card : ℝ) * (𝒜        Y / Y) := by
              field_simp [hlog.ne', (show Y ≠ 0 by linarith)]
      rw [Asymptotics.isLittleO_iff_tendsto']
      · exact hdiv0
      · filter_upwards [eventually_gt_atTop (1 : ℝ)] with Y hY h0
        exact absurd h0 (div_pos (by linarith) (𝒞            hY)).ne'
    · have hh2 : 1 ≤ h - 1 := by omega
      obtain ⟨C, hC, hpi_le⟩ := piK_le (h - 1) hh2
      rw [Asymptotics.isLittleO_iff_tendsto']
      · have ht : Tendsto (fun Y : ℝ =>
            ((v.primeFactors.card : ℝ) * C * ((h - 1).factorial : ℝ)) / 𝒜        (𝒜        Y))
            atTop (nhds 0) := tendsto_const_nhds.div_atTop tendsto_log_log_atTop
        refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds ht ?_ ?_
        · filter_upwards [eventually_gt_atTop (2 : ℝ), tendsto_log_log_atTop.eventually_gt_atTop 1] with Y hY hll
          have hfac : (0 : ℝ) < ((h - 1).factorial : ℝ) := by exact_mod_cast 𝓆                 (h - 1)
          exact div_nonneg (mul_nonneg (𝒳               _) (piK_nonneg (h - 1) Y))
            (div_nonneg (mul_nonneg (mul_nonneg (by positivity) (by linarith)) (pow_nonneg (by linarith) _))
              (𝒞            (by linarith)).le)
        · filter_upwards [eventually_gt_atTop (2 : ℝ), tendsto_log_log_atTop.eventually_gt_atTop 1] with Y hY hll
          have hY_pos : 0 < Y := by linarith
          have hlog_pos : 0 < 𝒜        Y := 𝒞            (by linarith)
          have hll_pos : 0 < 𝒜        (𝒜        Y) := by linarith
          have hfac : (0 : ℝ) < ((h - 1).factorial : ℝ) := by exact_mod_cast 𝓆                 (h - 1)
          have h1 := hpi_le Y hY.le
          rw [max_eq_right hll.le] at h1
          have hpow : (𝒜        (𝒜        Y)) ^ (h - 1) =
              (𝒜        (𝒜        Y)) ^ (h - 1 - 1) * 𝒜        (𝒜        Y) := by
            rw [← pow_succ, 𝔂                  hh2]
          have hden_pos : 0 < (1 / ((h - 1).factorial : ℝ)) * Y * (𝒜        (𝒜        Y)) ^ (h - 1) / 𝒜        Y :=
            div_pos (mul_pos (mul_pos (by positivity) hY_pos) (pow_pos hll_pos _)) hlog_pos
          rw [div_le_div_iff₀ hden_pos hll_pos]
          have hmul := mul_le_mul_of_nonneg_left h1 (𝒳               v.primeFactors.card)
          have hmul2 := mul_le_mul_of_nonneg_right hmul hll_pos.le
          calc
            (v.primeFactors.card : ℝ) * piK (h - 1) Y * 𝒜        (𝒜        Y)
                ≤ (v.primeFactors.card : ℝ) * (C * Y * (𝒜        (𝒜        Y)) ^ (h - 1 - 1) / 𝒜        Y) *
                  𝒜        (𝒜        Y) := hmul2
            _ = (v.primeFactors.card : ℝ) * C * ((h - 1).factorial : ℝ) *
                ((1 / ((h - 1).factorial : ℝ)) * Y * ((𝒜        (𝒜        Y)) ^ (h - 1 - 1) * 𝒜        (𝒜        Y)) / 𝒜        Y) := by
              field_simp [hfac.ne', hlog_pos.ne']
            _ = (v.primeFactors.card : ℝ) * C * ((h - 1).factorial : ℝ) *
                ((1 / ((h - 1).factorial : ℝ)) * Y * (𝒜        (𝒜        Y)) ^ (h - 1) / 𝒜        Y) := by
              rw [← hpow]
      · filter_upwards [eventually_gt_atTop (2 : ℝ), tendsto_log_log_atTop.eventually_gt_atTop 1] with Y hY hll h0
        have hfac : (0 : ℝ) < ((h - 1).factorial : ℝ) := by exact_mod_cast 𝓆                 (h - 1)
        exact absurd h0 (div_pos (mul_pos (mul_pos (by positivity) (by linarith)) (pow_pos (by linarith) _))
          (𝒞            (by linarith))).ne'
  refine isEquivalent_of_le_of_le ?_ (Eventually.of_forall fun Y => copCount_le_piK h v Y) ?_
    (hpi.sub_isLittleO herr_o) hpi
  · exact Eventually.of_forall fun Y => by
      simp only [Pi.sub_apply]
      linarith [piK_sub_copCount_le h hh v hv Y]
  · filter_upwards [eventually_gt_atTop (2 : ℝ), tendsto_log_log_atTop.eventually_gt_atTop 1] with Y hY hll
    have hfac : (0 : ℝ) < ((h - 1).factorial : ℝ) := by exact_mod_cast 𝓆                 (h - 1)
    exact div_pos (mul_pos (mul_pos (by positivity) (by linarith)) (pow_pos (by linarith) _))
      (𝒞            (by linarith))

private lemma copCount_comp_asymp (hθ : Chebyshev.theta ~[atTop] id)
    {d h v : ℕ} (hd : 1 ≤ d) (hh : 1 ≤ h) (hv : 1 ≤ v) :
    (fun X : ℕ => copCount h v (((X : ℝ) / (v : ℝ)) ^ (1 / (d : ℝ)))) ~[atTop]
      (fun X : ℕ => (d : ℝ) / ((h - 1).factorial : ℝ) * (v : ℝ) ^ (-(1 / (d : ℝ))) *
        (X : ℝ) ^ (1 / (d : ℝ)) * (𝒜        (𝒜        (X : ℝ))) ^ (h - 1) / 𝒜        (X : ℝ)) := by
  have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd
  have hv_pos : (0 : ℝ) < (v : ℝ) := by exact_mod_cast hv
  have hY_atTop : Tendsto (fun X : ℕ => ((X : ℝ) / (v : ℝ)) ^ (1 / (d : ℝ))) atTop atTop :=
    (tendsto_rpow_atTop (one_div_pos.mpr hd_pos)).comp
      ((tendsto_natCast_atTop_atTop).atTop_div_const hv_pos)
  have hcomp := (copCount_asymp hθ h hh v hv).comp_tendsto hY_atTop
  -- Relate the composed asymptotic formula to the target formula in X
  have hlogY : (fun X : ℕ => 𝒜        (((X : ℝ) / (v : ℝ)) ^ (1 / (d : ℝ)))) ~[atTop]
      (fun X : ℕ => (1 / (d : ℝ)) * 𝒜        (X : ℝ)) := by
    rw [Asymptotics.isEquivalent_iff_tendsto_one
      (by filter_upwards [eventually_gt_atTop 1] with X hX
          have hlog : 0 < 𝒜        (X : ℝ) := 𝒞            (by exact_mod_cast hX)
          exact (mul_pos (one_div_pos.mpr hd_pos) hlog).ne')]
    have ht : Tendsto (fun X : ℕ => 1 - 𝒜        (v : ℝ) / 𝒜        (X : ℝ)) atTop (nhds 1) := by
      simpa using tendsto_const_nhds.sub (tendsto_const_nhds.div_atTop
        (𝓐.comp                      tendsto_natCast_atTop_atTop))
    refine ht.congr' ?_
    filter_upwards [eventually_gt_atTop 1] with X hX
    have hX_pos : (0 : ℝ) < (X : ℝ) := by exact_mod_cast (by omega : 0 < X)
    have hlogX : 0 < 𝒜        (X : ℝ) := 𝒞            (by exact_mod_cast hX)
    simp only [Pi.div_apply]
    rw [𝓭             (div_pos hX_pos hv_pos), 𝔓            hX_pos.ne' hv_pos.ne']
    field_simp [hd_pos.ne', hlogX.ne']
  have hloglogY : (fun X : ℕ => 𝒜        (𝒜        (((X : ℝ) / (v : ℝ)) ^ (1 / (d : ℝ))))) ~[atTop]
      (fun X : ℕ => 𝒜        (𝒜        (X : ℝ))) := by
    have hll_nat : Tendsto (fun X : ℕ => 𝒜        (𝒜        (X : ℝ))) atTop atTop :=
      tendsto_log_log_atTop.comp tendsto_natCast_atTop_atTop
    rw [Asymptotics.isEquivalent_iff_tendsto_one
      (by filter_upwards [hll_nat.eventually_gt_atTop 0] with X hX; exact hX.ne')]
    have hratio : Tendsto (fun X : ℕ =>
        𝒜        (𝒜        (((X : ℝ) / (v : ℝ)) ^ (1 / (d : ℝ))) / 𝒜        (X : ℝ))) atTop
        (nhds (𝒜        (1 / (d : ℝ)))) := by
      have h1 : Tendsto (fun X : ℕ => 𝒜        (((X : ℝ) / (v : ℝ)) ^ (1 / (d : ℝ))) / 𝒜        (X : ℝ))
          atTop (nhds (1 / (d : ℝ))) := by
        have h2 := (Asymptotics.isEquivalent_iff_tendsto_one
          (by filter_upwards [eventually_gt_atTop 1] with X hX
              exact (mul_pos (one_div_pos.mpr hd_pos) (𝒞            (by exact_mod_cast hX))).ne')).mp hlogY
        have h3 := h2.const_mul (1 / (d : ℝ))
        simp only [mul_one] at h3
        refine h3.congr' ?_
        filter_upwards [eventually_gt_atTop 1] with X hX
        simp only [Pi.div_apply]
        have hX1 : (1 : ℝ) < (X : ℝ) := by exact_mod_cast hX
        field_simp [hd_pos.ne', (𝒞            hX1).ne']
      exact (Ŏ                     (one_div_pos.mpr hd_pos).ne').tendsto.comp h1
    have hdiv0 : Tendsto (fun X : ℕ =>
        1 + 𝒜        (𝒜        (((X : ℝ) / (v : ℝ)) ^ (1 / (d : ℝ))) / 𝒜        (X : ℝ)) /
          𝒜        (𝒜        (X : ℝ))) atTop (nhds 1) := by
      simpa using tendsto_const_nhds.add (hratio.div_atTop hll_nat)
    refine hdiv0.congr' ?_
    filter_upwards [eventually_gt_atTop (v + 2), hll_nat.eventually_gt_atTop 0] with X hX hll
    have hX_pos : (0 : ℝ) < (X : ℝ) := by exact_mod_cast (by omega : 0 < X)
    have hXv_gt1 : 1 < (X : ℝ) / (v : ℝ) := by
      rw [one_lt_div hv_pos]; exact_mod_cast (by omega : v < X)
    have hlogY_pos : 0 < 𝒜        (((X : ℝ) / (v : ℝ)) ^ (1 / (d : ℝ))) := by
      rw [𝓭             (by linarith)]
      exact mul_pos (one_div_pos.mpr hd_pos) (𝒞            hXv_gt1)
    have hlogX_pos : 0 < 𝒜        (X : ℝ) := 𝒞            (by exact_mod_cast (by omega : 1 < X))
    simp only [Pi.div_apply]
    rw [𝔓            hlogY_pos.ne' hlogX_pos.ne']
    field_simp [hll.ne']
    ring
  have hY_eq : ∀ X : ℕ, ((X : ℝ) / (v : ℝ)) ^ (1 / (d : ℝ)) =
      (v : ℝ) ^ (-(1 / (d : ℝ))) * (X : ℝ) ^ (1 / (d : ℝ)) := by
    intro X
    rw [𝕄             (𝒳               X) hv_pos.le, 𝔈             hv_pos.le, div_eq_mul_inv, mul_comm]
  have hrhs_eq : (fun X : ℕ => (1 / ((h - 1).factorial : ℝ)) * (((X : ℝ) / (v : ℝ)) ^ (1 / (d : ℝ))) *
      (𝒜        (𝒜        (((X : ℝ) / (v : ℝ)) ^ (1 / (d : ℝ))))) ^ (h - 1) /
      𝒜        (((X : ℝ) / (v : ℝ)) ^ (1 / (d : ℝ)))) ~[atTop]
      (fun X : ℕ => (d : ℝ) / ((h - 1).factorial : ℝ) * (v : ℝ) ^ (-(1 / (d : ℝ))) *
        (X : ℝ) ^ (1 / (d : ℝ)) * (𝒜        (𝒜        (X : ℝ))) ^ (h - 1) / 𝒜        (X : ℝ)) := by
    have hnum : (fun X : ℕ => (1 / ((h - 1).factorial : ℝ)) * (((X : ℝ) / (v : ℝ)) ^ (1 / (d : ℝ))) *
        (𝒜        (𝒜        (((X : ℝ) / (v : ℝ)) ^ (1 / (d : ℝ))))) ^ (h - 1)) ~[atTop]
        (fun X : ℕ => (1 / ((h - 1).factorial : ℝ)) * (((X : ℝ) / (v : ℝ)) ^ (1 / (d : ℝ))) *
          (𝒜        (𝒜        (X : ℝ))) ^ (h - 1)) :=
      (IsEquivalent.refl).mul (hloglogY.pow (h - 1))
    have hq := hnum.div hlogY
    refine hq.trans (𝔇                                ?_)
    filter_upwards [eventually_gt_atTop 1] with X hX
    have hlogX : 𝒜        (X : ℝ) ≠ 0 := (𝒞            (by exact_mod_cast hX)).ne'
    have hfac : ((h - 1).factorial : ℝ) ≠ 0 := by exact_mod_cast (𝓆                 (h - 1)).ne'
    simp only [Pi.div_apply]
    rw [hY_eq X]
    field_simp [hd_pos.ne', hlogX, hfac]
  exact hcomp.trans hrhs_eq

private lemma sigCount_range2_le {rest : List ℕ} {d h V X : ℕ} {Ch : ℝ}
    (hd : 1 ≤ d) (hCh : 0 < Ch)
    (hpi_le : ∀ Y : ℝ, 2 ≤ Y → piK h Y ≤ Ch * Y * (max 1 (𝒜        (𝒜        Y))) ^ (h - 1) / 𝒜        Y)
    (hsum0 : Summable (restTerm rest (1 / (d : ℝ))))
    (hX2d : (2 : ℝ) ^ (2 * d) ≤ (X : ℝ))
    (hll_gt1 : 1 < 𝒜        (𝒜        (X : ℝ))) :
    let M := ⌊(X : ℝ) ^ ((1 : ℝ) / 2)⌋₊
    let W := (X : ℝ) ^ (1 / (d : ℝ)) * (𝒜        (𝒜        (X : ℝ))) ^ (h - 1) / 𝒜        (X : ℝ)
    ∑ v ∈ (Ioc V M).filter (fun v => signature v = rest),
        copCount h v (((X : ℝ) / (v : ℝ)) ^ (1 / (d : ℝ))) ≤
      2 * (d : ℝ) * Ch * ((∑' v : ℕ, restTerm rest (1 / (d : ℝ)) v) -
        ∑ v ∈ Icc 1 V, restTerm rest (1 / (d : ℝ)) v) * W := by
  intro M W
  have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd
  have hX_ge2 : (2 : ℝ) ≤ (X : ℝ) := by
    have : (2 : ℝ) ^ 1 ≤ (2 : ℝ) ^ (2 * d) := pow_le_pow_right₀ (by norm_num) (by omega)
    linarith [show (2 : ℝ) ^ 1 = 2 by norm_num]
  have hX_pos : (0 : ℝ) < (X : ℝ) := by linarith
  have hlogX_pos : 0 < 𝒜        (X : ℝ) := 𝒞            (by linarith)
  have hll_pos : 0 < 𝒜        (𝒜        (X : ℝ)) := by linarith
  have hW_pos : 0 < W := div_pos (mul_pos (𝒲                    hX_pos _) (pow_pos hll_pos _)) hlogX_pos
  set S_2 := (Ioc V M).filter (fun v => signature v = rest)
  have hterm2 : ∀ v ∈ S_2,
      copCount h v (((X : ℝ) / (v : ℝ)) ^ (1 / (d : ℝ))) ≤
        2 * (d : ℝ) * Ch * (v : ℝ) ^ (-(1 / (d : ℝ))) * W := by
    intro v hv
    have hv_ioc := (mem_filter.mp hv).1
    have hv_gtV : V < v := (mem_Ioc.mp hv_ioc).1
    have hv_leM : v ≤ M := (mem_Ioc.mp hv_ioc).2
    have hv_pos : (0 : ℝ) < (v : ℝ) := by exact_mod_cast (by omega : 0 < v)
    have hv_le_sqrt : (v : ℝ) ≤ (X : ℝ) ^ ((1 : ℝ) / 2) :=
      le_trans (by exact_mod_cast hv_leM) (𝔗            (𝒯                hX_pos.le _))
    have hXv_ge : (X : ℝ) ^ ((1 : ℝ) / 2) ≤ (X : ℝ) / (v : ℝ) := by
      rw [le_div_iff₀ hv_pos]
      have hsq : (X : ℝ) ^ ((1 : ℝ) / 2) * (X : ℝ) ^ ((1 : ℝ) / 2) = (X : ℝ) := by
        rw [← 𝕃             hX_pos]; norm_num
      nlinarith [𝒲                    hX_pos ((1 : ℝ) / 2)]
    set Y := ((X : ℝ) / (v : ℝ)) ^ (1 / (d : ℝ))
    have hY_ge_rpow : (X : ℝ) ^ (1 / (2 * (d : ℝ))) ≤ Y := by
      have h1 := 𝓣                 (𝒯                hX_pos.le _) hXv_ge (show 0 ≤ 1 / (d : ℝ) by positivity)
      rw [← 𝓛             hX_pos.le] at h1
      convert h1 using 2; ring
    have hY_ge2 : 2 ≤ Y := by
      have h1 : (2 : ℝ) = ((2 : ℝ) ^ (2 * d)) ^ (1 / (2 * (d : ℝ))) := by
        rw [← 𝓠                , ← 𝓛             (by norm_num)]
        have : ((2 * d : ℕ) : ℝ) * (1 / (2 * (d : ℝ))) = 1 := by push_cast; field_simp [hd_pos.ne']
        rw [this, 𝓹            ]
      have h2 := 𝓣                 (by positivity) hX2d (show 0 ≤ 1 / (2 * (d : ℝ)) by positivity)
      linarith
    have hY_leX : Y ≤ (X : ℝ) := by
      have hXv_leX : (X : ℝ) / (v : ℝ) ≤ (X : ℝ) :=
        div_le_self hX_pos.le (by exact_mod_cast (by omega : 1 ≤ v))
      have h1 : Y ≤ (X : ℝ) ^ (1 / (d : ℝ)) :=
        𝓣                 (by positivity) hXv_leX (show 0 ≤ 1 / (d : ℝ) by positivity)
      have h2 : (X : ℝ) ^ (1 / (d : ℝ)) ≤ (X : ℝ) ^ (1 : ℝ) :=
        𝓲                                (by linarith : (1 : ℝ) ≤ (X : ℝ))
          (div_le_one_of_le₀ (by exact_mod_cast hd) hd_pos.le)
      rw [𝓹            ] at h2
      exact le_trans h1 h2
    have hlogY_ge : (1 / (2 * (d : ℝ))) * 𝒜        (X : ℝ) ≤ 𝒜        Y := by
      have h1 := 𝒶               (𝒲                    hX_pos _) hY_ge_rpow
      rwa [𝓭             hX_pos] at h1
    have hlogY_pos : 0 < 𝒜        Y := 𝒞            (by linarith)
    have hmax_le : max 1 (𝒜        (𝒜        Y)) ≤ 𝒜        (𝒜        (X : ℝ)) := by
      refine max_le hll_gt1.le ?_
      exact 𝒶               hlogY_pos (𝒶               (by linarith) hY_leX)
    have hY_eq : Y = (v : ℝ) ^ (-(1 / (d : ℝ))) * (X : ℝ) ^ (1 / (d : ℝ)) := by
      dsimp only [Y]
      rw [𝕄             hX_pos.le hv_pos.le, 𝔈             hv_pos.le, div_eq_mul_inv, mul_comm]
    calc
      copCount h v Y ≤ piK h Y := copCount_le_piK h v Y
      _ ≤ Ch * Y * (max 1 (𝒜        (𝒜        Y))) ^ (h - 1) / 𝒜        Y := hpi_le Y hY_ge2
      _ ≤ Ch * Y * (𝒜        (𝒜        (X : ℝ))) ^ (h - 1) / ((1 / (2 * (d : ℝ))) * 𝒜        (X : ℝ)) := by
        refine div_le_div₀ (by positivity) ?_ (mul_pos (by positivity) hlogX_pos) hlogY_ge
        refine mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hmax_le _) (by positivity)
      _ = 2 * (d : ℝ) * Ch * (v : ℝ) ^ (-(1 / (d : ℝ))) * W := by
        rw [hY_eq]; simp only [W]; field_simp [hd_pos.ne', hlogX_pos.ne']
  have hsum_S2_le : ∑ v ∈ S_2, (v : ℝ) ^ (-(1 / (d : ℝ))) ≤
      (∑' v : ℕ, restTerm rest (1 / (d : ℝ)) v) - ∑ v ∈ Icc 1 V, restTerm rest (1 / (d : ℝ)) v := by
    have hdisj_Icc : Disjoint (Icc 1 V) S_2 := by
      rw [𝒸                   ]; intro v hv1 hv2
      simp only [S_2, mem_filter, mem_Icc, mem_Ioc] at hv1 hv2; omega
    have htot := hsum0.sum_le_tsum (Icc 1 V ∪ S_2) (fun v _ => restTerm_nonneg _ _ v)
    rw [𝓴                hdisj_Icc] at htot
    have hS2_eq : ∑ v ∈ S_2, restTerm rest (1 / (d : ℝ)) v = ∑ v ∈ S_2, (v : ℝ) ^ (-(1 / (d : ℝ))) := by
      refine 𝒢                rfl fun v hv => ?_
      have h1 := mem_filter.mp hv
      have hv0 : v ≠ 0 := by have := (mem_Ioc.mp h1.1).1; omega
      simp [restTerm, hv0, h1.2]
    rw [hS2_eq] at htot
    linarith
  calc
    ∑ v ∈ S_2, copCount h v (((X : ℝ) / (v : ℝ)) ^ (1 / (d : ℝ)))
        ≤ ∑ v ∈ S_2, 2 * (d : ℝ) * Ch * (v : ℝ) ^ (-(1 / (d : ℝ))) * W := 𝒩                 hterm2
    _ = 2 * (d : ℝ) * Ch * (∑ v ∈ S_2, (v : ℝ) ^ (-(1 / (d : ℝ)))) * W := by
      rw [𝒾             , 𝔙             ]
    _ ≤ 2 * (d : ℝ) * Ch * ((∑' v : ℕ, restTerm rest (1 / (d : ℝ)) v) -
        ∑ v ∈ Icc 1 V, restTerm rest (1 / (d : ℝ)) v) * W := by
      refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hsum_S2_le (by positivity)) hW_pos.le

private lemma sigCount_range3_le {rest : List ℕ} {d h X : ℕ} {η s1 : ℝ}
    (hη_pos : 0 < η) (hs1_eq : s1 = 1 / (d : ℝ) - η)
    (hsum1 : Summable (restTerm rest s1))
    (hX_ge2 : 2 ≤ X) (hll_gt1 : 1 < 𝒜        (𝒜        (X : ℝ))) :
    let M := ⌊(X : ℝ) ^ ((1 : ℝ) / 2)⌋₊
    let W := (X : ℝ) ^ (1 / (d : ℝ)) * (𝒜        (𝒜        (X : ℝ))) ^ (h - 1) / 𝒜        (X : ℝ)
    ∑ v ∈ (Ioc M X).filter (fun v => signature v = rest),
        copCount h v (((X : ℝ) / (v : ℝ)) ^ (1 / (d : ℝ))) ≤
      ((∑' v : ℕ, restTerm rest s1 v) * 𝒜        (X : ℝ) / ((X : ℝ) ^ (η / 2))) * W := by
  intro M W
  have hX_pos : (0 : ℝ) < (X : ℝ) := by exact_mod_cast (by omega : 0 < X)
  have hlogX_pos : 0 < 𝒜        (X : ℝ) := 𝒞            (by exact_mod_cast (by omega : 1 < X))
  have hll_pow_ge1 : (1 : ℝ) ≤ (𝒜        (𝒜        (X : ℝ))) ^ (h - 1) := one_le_pow₀ hll_gt1.le
  set S_3 := (Ioc M X).filter (fun v => signature v = rest)
  set C_s1 := ∑' v : ℕ, restTerm rest s1 v
  have hCs1_nn : 0 ≤ C_s1 := tsum_nonneg (fun v => restTerm_nonneg rest s1 v)
  have hterm3 : ∀ v ∈ S_3,
      copCount h v (((X : ℝ) / (v : ℝ)) ^ (1 / (d : ℝ))) ≤
        (X : ℝ) ^ (1 / (d : ℝ)) * (X : ℝ) ^ (-(η / 2)) * restTerm rest s1 v := by
    intro v hv
    have h1 := mem_filter.mp hv
    have hv_gtM : M < v := (mem_Ioc.mp h1.1).1
    have hv_ne : v ≠ 0 := by omega
    have hv_pos : (0 : ℝ) < (v : ℝ) := by exact_mod_cast (by omega : 0 < v)
    have hv_gt_sqrt : (X : ℝ) ^ ((1 : ℝ) / 2) < (v : ℝ) := Nat.lt_of_floor_lt hv_gtM
    have hv_pow_le : (v : ℝ) ^ (-η) ≤ (X : ℝ) ^ (-(η / 2)) := by
      have h2 := 𝔶                           (𝒲                    hX_pos ((1 : ℝ) / 2))
        hv_gt_sqrt.le (neg_nonpos.mpr hη_pos.le)
      rw [← 𝓛             hX_pos.le] at h2
      have hexp : ((1 : ℝ) / 2) * (-η) = -(η / 2) := by ring
      rwa [hexp] at h2
    have hv_split : (v : ℝ) ^ (-(1 / (d : ℝ))) = (v : ℝ) ^ (-η) * (v : ℝ) ^ (-s1) := by
      rw [← 𝕃             hv_pos]
      congr 1; rw [hs1_eq]; ring
    have hY_nn : 0 ≤ ((X : ℝ) / (v : ℝ)) ^ (1 / (d : ℝ)) := 𝒯                (by positivity) _
    calc
      copCount h v (((X : ℝ) / (v : ℝ)) ^ (1 / (d : ℝ)))
          ≤ piK h (((X : ℝ) / (v : ℝ)) ^ (1 / (d : ℝ))) := copCount_le_piK h v _
      _ ≤ ((X : ℝ) / (v : ℝ)) ^ (1 / (d : ℝ)) := piK_le_self h _ hY_nn
      _ = (X : ℝ) ^ (1 / (d : ℝ)) * (v : ℝ) ^ (-(1 / (d : ℝ))) := by
        rw [𝕄             hX_pos.le hv_pos.le, 𝔈             hv_pos.le, div_eq_mul_inv]
      _ = (X : ℝ) ^ (1 / (d : ℝ)) * ((v : ℝ) ^ (-η) * (v : ℝ) ^ (-s1)) := by rw [hv_split]
      _ ≤ (X : ℝ) ^ (1 / (d : ℝ)) * ((X : ℝ) ^ (-(η / 2)) * (v : ℝ) ^ (-s1)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hv_pow_le (𝒯                hv_pos.le _))
          (𝒯                hX_pos.le _)
      _ = (X : ℝ) ^ (1 / (d : ℝ)) * (X : ℝ) ^ (-(η / 2)) * restTerm rest s1 v := by
        simp [restTerm, hv_ne, h1.2, mul_assoc]
  have hsum_S3 : ∑ v ∈ S_3, restTerm rest s1 v ≤ C_s1 :=
    hsum1.sum_le_tsum S_3 (fun v _ => restTerm_nonneg _ _ v)
  have h3a : ∑ v ∈ S_3, copCount h v (((X : ℝ) / (v : ℝ)) ^ (1 / (d : ℝ))) ≤
      (X : ℝ) ^ (1 / (d : ℝ)) * (X : ℝ) ^ (-(η / 2)) * C_s1 := by
    calc
      ∑ v ∈ S_3, copCount h v (((X : ℝ) / (v : ℝ)) ^ (1 / (d : ℝ)))
          ≤ ∑ v ∈ S_3, (X : ℝ) ^ (1 / (d : ℝ)) * (X : ℝ) ^ (-(η / 2)) * restTerm rest s1 v :=
        𝒩                 hterm3
      _ = (X : ℝ) ^ (1 / (d : ℝ)) * (X : ℝ) ^ (-(η / 2)) * ∑ v ∈ S_3, restTerm rest s1 v := by
        rw [← 𝒾             ]
      _ ≤ (X : ℝ) ^ (1 / (d : ℝ)) * (X : ℝ) ^ (-(η / 2)) * C_s1 :=
        mul_le_mul_of_nonneg_left hsum_S3 (mul_nonneg (𝒯                hX_pos.le _) (𝒯                hX_pos.le _))
  have h3b : (X : ℝ) ^ (1 / (d : ℝ)) * (X : ℝ) ^ (-(η / 2)) * C_s1 =
      (C_s1 * 𝒜        (X : ℝ) / ((X : ℝ) ^ (η / 2))) * ((X : ℝ) ^ (1 / (d : ℝ)) / 𝒜        (X : ℝ)) := by
    rw [𝔈             hX_pos.le]
    field_simp [hlogX_pos.ne', (𝒲                    hX_pos (η / 2)).ne']
  have h3c : (X : ℝ) ^ (1 / (d : ℝ)) / 𝒜        (X : ℝ) ≤ W := by
    refine div_le_div_of_nonneg_right ?_ hlogX_pos.le
    exact le_mul_of_one_le_right (𝒯                hX_pos.le _) hll_pow_ge1
  have h3d : 0 ≤ C_s1 * 𝒜        (X : ℝ) / ((X : ℝ) ^ (η / 2)) :=
    div_nonneg (mul_nonneg hCs1_nn hlogX_pos.le) (𝒯                hX_pos.le _)
  calc
    ∑ v ∈ S_3, copCount h v (((X : ℝ) / (v : ℝ)) ^ (1 / (d : ℝ)))
        ≤ (C_s1 * 𝒜        (X : ℝ) / ((X : ℝ) ^ (η / 2))) * ((X : ℝ) ^ (1 / (d : ℝ)) / 𝒜        (X : ℝ)) := by
      linarith
    _ ≤ (C_s1 * 𝒜        (X : ℝ) / ((X : ℝ) ^ (η / 2))) * W :=
      mul_le_mul_of_nonneg_left h3c h3d

private lemma sigCount_nonempty_asymp (hθ : Chebyshev.theta ~[atTop] id)
    {a : List ℕ} (ha_ne : a ≠ []) (hsorted : a.Pairwise (· ≤ ·)) (hpos : ∀ e ∈ a, 1 ≤ e) :
    sigCount a ~[atTop] term a := by
  set d := a.headD 1
  set h := a.count d
  set rest := a.filter (· != d)
  have hd_mem : d ∈ a := by cases a with | nil => exact absurd rfl ha_ne | cons x xs => simp [d]
  have hd_ge1 : 1 ≤ d := hpos d hd_mem
  have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd_ge1
  have hh_ge1 : 1 ≤ h := ŕ.mpr                  hd_mem
  have hfac_pos : (0 : ℝ) < ((h - 1).factorial : ℝ) := by exact_mod_cast 𝓆                 (h - 1)
  have hrest_sorted : rest.Pairwise (· ≤ ·) := hsorted.filter _
  have hrest_pos : ∀ e ∈ rest, 1 ≤ e := fun e he => hpos e (œ                      he)
  have hd_le_all : ∀ e ∈ a, d ≤ e := by
    cases a with
    | nil => exact absurd rfl ha_ne
    | cons x xs =>
      intro e he
      simp only [d, 𝕸              ]
      rcases 𝕼.mp             he with rfl | hxs
      · exact le_rfl
      · exact (𝕩.mp                  hsorted).1 e hxs
  have hrest_ge : ∀ e ∈ rest, d + 1 ≤ e := by
    intro e he
    have h1 := 𝔵.mp               he
    have hle := hd_le_all e h1.1
    have hne : e ≠ d := by simpa using h1.2
    omega
  set coeff := ∑' v : ℕ, restTerm rest (1 / (d : ℝ)) v
  have hα0 : 1 < ((d + 1 : ℕ) : ℝ) * (1 / (d : ℝ)) := by
    rw [𝔁           , 𝓌           ]
    have : ((d : ℝ) + 1) * (1 / (d : ℝ)) = 1 + 1 / (d : ℝ) := by field_simp [hd_pos.ne']
    rw [this]; linarith [one_div_pos.mpr hd_pos]
  have hsum0 : Summable (restTerm rest (1 / (d : ℝ))) :=
    summable_restTerm hrest_ge (one_div_pos.mpr hd_pos) hα0
  have hcoeff_pos : 0 < coeff := tsum_restTerm_pos hrest_sorted hrest_pos hrest_ge hd_ge1
  -- Shifted exponent s1 = 1/d - η for the large-v tail
  set η : ℝ := 1 / (2 * (d : ℝ) * ((d : ℝ) + 1))
  have hη_pos : 0 < η := by positivity
  set s1 : ℝ := 1 / (d : ℝ) - η
  have hs1_pos : 0 < s1 := by
    have h1 : 1 / (d : ℝ) - 1 / (2 * (d : ℝ) * ((d : ℝ) + 1)) =
        (2 * (d : ℝ) + 1) / (2 * (d : ℝ) * ((d : ℝ) + 1)) := by field_simp [hd_pos.ne']; ring
    rw [show s1 = (2 * (d : ℝ) + 1) / (2 * (d : ℝ) * ((d : ℝ) + 1)) from h1]
    positivity
  have hα1 : 1 < ((d + 1 : ℕ) : ℝ) * s1 := by
    have h1 : ((d + 1 : ℕ) : ℝ) * s1 = 1 + 1 / (2 * (d : ℝ)) := by
      rw [𝔁           , 𝓌           ]
      dsimp only [s1, η]
      field_simp [hd_pos.ne']; ring
    rw [h1]; linarith [show (0 : ℝ) < 1 / (2 * (d : ℝ)) by positivity]
  have hsum1 : Summable (restTerm rest s1) := summable_restTerm hrest_ge hs1_pos hα1
  set C_s1 := ∑' v : ℕ, restTerm rest s1 v
  have hCs1_nn : 0 ≤ C_s1 := tsum_nonneg (fun v => restTerm_nonneg rest s1 v)
  obtain ⟨Ch, hCh, hpi_le⟩ := piK_le h hh_ge1
  -- Growth gauge W(X)
  let W : ℕ → ℝ := fun X => (X : ℝ) ^ (1 / (d : ℝ)) * (𝒜        (𝒜        (X : ℝ))) ^ (h - 1) / 𝒜        (X : ℝ)
  have hterm_eq : ∀ X : ℕ, term a X = (d : ℝ) / ((h - 1).factorial : ℝ) * coeff * W X := by
    intro X
    unfold term
    rw [if_neg ha_ne]
    simp only [d, h, rest, coeff, restTerm, W]
    ring
  have hll_nat : Tendsto (fun X : ℕ => 𝒜        (𝒜        (X : ℝ))) atTop atTop :=
    tendsto_log_log_atTop.comp tendsto_natCast_atTop_atTop
  have hterm_pos : ∀ᶠ X : ℕ in atTop, 0 < term a X := by
    filter_upwards [eventually_gt_atTop 2, hll_nat.eventually_gt_atTop 0] with X hX hll
    rw [hterm_eq X]
    have hW : 0 < W X := div_pos
      (mul_pos (𝒲                    (by exact_mod_cast (by omega : 0 < X)) _) (pow_pos hll _))
      (𝒞            (by exact_mod_cast (by omega : 1 < X)))
    exact mul_pos (mul_pos (div_pos hd_pos hfac_pos) hcoeff_pos) hW
  rw [Asymptotics.isEquivalent_iff_tendsto_one (hterm_pos.mono fun _ h => h.ne')]
  rw [Metric.tendsto_atTop]
  intro ε hε
  set K := (d : ℝ) / ((h - 1).factorial : ℝ)
  have hK_pos : 0 < K := div_pos hd_pos hfac_pos
  -- Choose V so tail ∑_{v > V} restTerm rest (1/d) v is tiny
  set target_tail := (ε / 4) * (K * coeff) / (K + 2 * (d : ℝ) * Ch)
  have htarget_pos : 0 < target_tail := by positivity
  have htail_lim : Tendsto (fun V : ℕ => ∑ v ∈ 𝒴            (V + 1), restTerm rest (1 / (d : ℝ)) v)
      atTop (nhds coeff) :=
    (hsum0.hasSum.tendsto_sum_nat).comp (tendsto_add_atTop_nat 1)
  obtain ⟨V0, hV0⟩ := (Metric.tendsto_atTop.mp htail_lim) target_tail htarget_pos
  set V := max 1 V0
  have hV_ge1 : 1 ≤ V := le_max_left _ _
  have hpart_le_coeff : ∑ v ∈ Icc 1 V, restTerm rest (1 / (d : ℝ)) v ≤ coeff :=
    hsum0.sum_le_tsum (Icc 1 V) (fun v _ => restTerm_nonneg _ _ v)
  have hpart_eq_range : ∑ v ∈ Icc 1 V, restTerm rest (1 / (d : ℝ)) v =
      ∑ v ∈ 𝒴            (V + 1), restTerm rest (1 / (d : ℝ)) v := by
    have hr : 𝒴            (V + 1) = insert 0 (Icc 1 V) := by
      ext k; simp only [𝕬               , mem_insert, mem_Icc]; omega
    rw [hr, sum_insert (by simp)]
    simp [restTerm]
  have htail_small : coeff - ∑ v ∈ Icc 1 V, restTerm rest (1 / (d : ℝ)) v < target_tail := by
    have hdV := hV0 V (le_max_right _ _)
    rw [𝓃           , ← hpart_eq_range, abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hpart_le_coeff)] at hdV
    exact hdV
  -- For each v ∈ (Icc 1 V).filter (signature · = rest), copCount h v Y_v(X) ~ K * v^(-1/d) * W X
  set F_V := (Icc 1 V).filter (fun v => signature v = rest)
  have hper_v : ∀ v ∈ F_V, ∀ᶠ X : ℕ in atTop,
      |copCount h v (((X : ℝ) / (v : ℝ)) ^ (1 / (d : ℝ))) - K * ((v : ℝ) ^ (-(1 / (d : ℝ)))) * W X| ≤
        (ε / 4) * (K * ((v : ℝ) ^ (-(1 / (d : ℝ)))) * W X) := by
    intro v hv
    have hv1 : 1 ≤ v := (mem_Icc.mp (mem_filter.mp hv).1).1
    have hc := copCount_comp_asymp hθ hd_ge1 hh_ge1 hv1
    have hc_t := (Asymptotics.isEquivalent_iff_tendsto_one (by
      filter_upwards [eventually_gt_atTop 2, hll_nat.eventually_gt_atTop 0] with X hX hll
      have hX_pos : (0 : ℝ) < (X : ℝ) := by exact_mod_cast (by omega : 0 < X)
      have hv_pos : (0 : ℝ) < (v : ℝ) := by exact_mod_cast hv1
      exact (div_pos (mul_pos (mul_pos (mul_pos (div_pos hd_pos hfac_pos)
        (𝒲                    hv_pos _)) (𝒲                    hX_pos _)) (pow_pos hll _))
        (𝒞            (by exact_mod_cast (by omega : 1 < X)))).ne')).mp hc
    obtain ⟨X_v, hX_v⟩ := (Metric.tendsto_atTop.mp hc_t) (ε / 4) (by linarith)
    filter_upwards [eventually_ge_atTop (max X_v 3), hll_nat.eventually_gt_atTop 0] with X hX hll
    have hX_pos : (0 : ℝ) < (X : ℝ) := by exact_mod_cast (by omega : 0 < X)
    have hv_pos : (0 : ℝ) < (v : ℝ) := by exact_mod_cast hv1
    have hW_pos : 0 < W X := div_pos (mul_pos (𝒲                    hX_pos _) (pow_pos hll _))
      (𝒞            (by exact_mod_cast (by omega : 1 < X)))
    have hT_pos : 0 < K * (v : ℝ) ^ (-(1 / (d : ℝ))) * W X :=
      mul_pos (mul_pos hK_pos (𝒲                    hv_pos _)) hW_pos
    have hdist := hX_v X (le_trans (le_max_left _ _) hX)
    rw [𝓃           ] at hdist
    simp only [Pi.div_apply] at hdist
    have hrew : (d : ℝ) / ((h - 1).factorial : ℝ) * (v : ℝ) ^ (-(1 / (d : ℝ))) *
        (X : ℝ) ^ (1 / (d : ℝ)) * (𝒜        (𝒜        (X : ℝ))) ^ (h - 1) / 𝒜        (X : ℝ) =
        K * (v : ℝ) ^ (-(1 / (d : ℝ))) * W X := by
      simp only [K, W]; ring
    rw [hrew] at hdist
    have hdiv : copCount h v (((X : ℝ) / (v : ℝ)) ^ (1 / (d : ℝ))) / (K * (v : ℝ) ^ (-(1 / (d : ℝ))) * W X) - 1 =
        (copCount h v (((X : ℝ) / (v : ℝ)) ^ (1 / (d : ℝ))) - K * (v : ℝ) ^ (-(1 / (d : ℝ))) * W X) /
          (K * (v : ℝ) ^ (-(1 / (d : ℝ))) * W X) := by
      field_simp [hT_pos.ne']
    rw [hdiv, abs_div, abs_of_pos hT_pos] at hdist
    exact ((div_lt_iff₀ hT_pos).mp hdist).le
  have hall_v : ∀ᶠ X : ℕ in atTop, ∀ v ∈ F_V,
      |copCount h v (((X : ℝ) / (v : ℝ)) ^ (1 / (d : ℝ))) - K * ((v : ℝ) ^ (-(1 / (d : ℝ)))) * W X| ≤
        (ε / 4) * (K * ((v : ℝ) ^ (-(1 / (d : ℝ)))) * W X) :=
    F_V.eventually_all.mpr hper_v
  -- Range 3 decay: C_s1 * log X / X^(η/2) → 0
  have hrange3_lim : Tendsto (fun X : ℕ => C_s1 * 𝒜        (X : ℝ) / ((X : ℝ) ^ (η / 2))) atTop (nhds 0) := by
    have h1 := ((isLittleO_log_rpow_atTop (half_pos hη_pos)).tendsto_div_nhds_zero).comp tendsto_natCast_atTop_atTop
    have h2 := h1.const_mul C_s1
    simp only [mul_zero] at h2
    refine h2.congr fun X => by simp [mul_div_assoc]
  have hrange3_ev : ∀ᶠ X : ℕ in atTop,
      C_s1 * 𝒜        (X : ℝ) / ((X : ℝ) ^ (η / 2)) < (ε / 4) * (K * coeff) := by
    obtain ⟨X3, hX3⟩ := (Metric.tendsto_atTop.mp hrange3_lim) ((ε / 4) * (K * coeff)) (by positivity)
    filter_upwards [eventually_ge_atTop (max X3 2)] with X hX
    have h3 := hX3 X (le_trans (le_max_left _ _) hX)
    have hlog_nn : 0 ≤ 𝒜        (X : ℝ) := 𝓎               (by exact_mod_cast (by omega : 1 ≤ X))
    rw [𝓃           , sub_zero, abs_of_nonneg (div_nonneg (mul_nonneg hCs1_nn hlog_nn)
      (𝒯                (𝒳               X) _))] at h3
    exact h3
  -- Combine all eventually conditions
  have hev_all : ∀ᶠ X : ℕ in atTop,
      V * V + 1 ≤ X ∧ (2 : ℝ) ^ (2 * d) ≤ (X : ℝ) ∧ 1 < 𝒜        (𝒜        (X : ℝ)) ∧
      (∀ v ∈ F_V, |copCount h v (((X : ℝ) / (v : ℝ)) ^ (1 / (d : ℝ))) - K * ((v : ℝ) ^ (-(1 / (d : ℝ)))) * W X| ≤
        (ε / 4) * (K * ((v : ℝ) ^ (-(1 / (d : ℝ)))) * W X)) ∧
      C_s1 * 𝒜        (X : ℝ) / ((X : ℝ) ^ (η / 2)) < (ε / 4) * (K * coeff) := by
    filter_upwards [eventually_ge_atTop (V * V + 1),
      eventually_ge_atTop (⌈(2 : ℝ) ^ (2 * d)⌉₊ + 1),
      hll_nat.eventually_gt_atTop 1, hall_v, hrange3_ev] with X h1 h2 h3 h4 h5
    exact ⟨h1, le_trans (𝖉           _) (by exact_mod_cast (by omega : ⌈(2 : ℝ) ^ (2 * d)⌉₊ ≤ X)), h3, h4, h5⟩
  obtain ⟨X0, hX0⟩ := eventually_atTop.mp hev_all
  refine ⟨X0, fun X hX => ?_⟩
  obtain ⟨hXV, hX2d, hll_gt1, hv_close, hr3⟩ := hX0 X hX
  have hX_pos : (0 : ℝ) < (X : ℝ) := by exact_mod_cast (by omega : 0 < X)
  have hX_ge2 : (2 : ℝ) ≤ (X : ℝ) := by
    have h1 : (2 : ℝ) ≤ (2 : ℝ) ^ (2 * d) := by
      have : (2 : ℝ) ^ 1 ≤ (2 : ℝ) ^ (2 * d) := pow_le_pow_right₀ (by norm_num) (by omega)
      simpa using this
    linarith
  have hlogX_pos : 0 < 𝒜        (X : ℝ) := 𝒞            (by linarith)
  have hll_pos : 0 < 𝒜        (𝒜        (X : ℝ)) := by linarith
  have hll_pow_ge1 : (1 : ℝ) ≤ (𝒜        (𝒜        (X : ℝ))) ^ (h - 1) := one_le_pow₀ hll_gt1.le
  have hW_pos : 0 < W X := div_pos (mul_pos (𝒲                    hX_pos _) (by linarith)) hlogX_pos
  have hterm_X : term a X = K * coeff * W X := hterm_eq X
  have hterm_X_pos : 0 < K * coeff * W X := mul_pos (mul_pos hK_pos hcoeff_pos) hW_pos
  -- Split the sum over (Icc 1 X).filter (signature · = rest) into 3 disjoint ranges
  set M := ⌊(X : ℝ) ^ ((1 : ℝ) / 2)⌋₊
  have hV_le_M : V ≤ M := by
    rw [𝓅                (𝒯                hX_pos.le _)]
    have h1 : ((V : ℝ) ^ 2) ≤ (X : ℝ) := by
      have : V * V ≤ X := by omega
      have hcast : ((V * V : ℕ) : ℝ) ≤ (X : ℝ) := by exact_mod_cast this
      simpa [sq] using hcast
    have h2 := 𝓣                 (sq_nonneg (V : ℝ)) h1 (show (0 : ℝ) ≤ 1 / 2 by norm_num)
    rw [← 𝓠                , ← 𝓛             (𝒳               V)] at h2
    simpa using h2
  have hM_le_X : M ≤ X := by
    have h1 : (X : ℝ) ^ ((1 : ℝ) / 2) ≤ (X : ℝ) := by
      have := 𝓲                                (by linarith : (1 : ℝ) ≤ (X : ℝ)) (by norm_num : (1 : ℝ) / 2 ≤ 1)
      simpa using this
    exact Nat.floor_le_of_le (by exact_mod_cast h1)
  set S_all := (Icc 1 X).filter (fun v => signature v = rest)
  set S_2 := (Ioc V M).filter (fun v => signature v = rest)
  set S_3 := (Ioc M X).filter (fun v => signature v = rest)
  have hdisj12 : Disjoint F_V S_2 := by
    rw [𝒸                   ]; intro v hv1 hv2
    simp only [F_V, S_2, mem_filter, mem_Icc, mem_Ioc] at hv1 hv2; omega
  have hdisj123 : Disjoint (F_V ∪ S_2) S_3 := by
    rw [𝒸                   ]; intro v hv1 hv2
    simp only [F_V, S_2, S_3, mem_union, mem_filter, mem_Icc, mem_Ioc] at hv1 hv2; omega
  have hS_union : S_all = (F_V ∪ S_2) ∪ S_3 := by
    ext v
    simp only [S_all, F_V, S_2, S_3, mem_union, mem_filter, mem_Icc, mem_Ioc]
    by_cases hsig : signature v = rest
    · simp only [hsig, and_true]; omega
    · simp [hsig]
  let f_v : ℕ → ℝ := fun v => copCount h v (((X : ℝ) / (v : ℝ)) ^ (1 / (d : ℝ)))
  have hsig_split : sigCount a X = (∑ v ∈ F_V, f_v v) + (∑ v ∈ S_2, f_v v) + (∑ v ∈ S_3, f_v v) := by
    rw [sigCount_eq_sum_copCount ha_ne hsorted hpos X]
    change ∑ v ∈ S_all, f_v v = _
    rw [hS_union, 𝓴                hdisj123, 𝓴                hdisj12]
  -- Bound 1: Range 1 error
  have hsum_FV_rest : ∑ v ∈ F_V, (v : ℝ) ^ (-(1 / (d : ℝ))) = ∑ v ∈ Icc 1 V, restTerm rest (1 / (d : ℝ)) v := by
    unfold restTerm
    rw [𝔄                ]
    refine 𝒢                rfl fun v hv => ?_
    have hv0 : v ≠ 0 := by have := (mem_Icc.mp hv).1; omega
    simp [hv0]
  have hR1 : |∑ v ∈ F_V, f_v v - K * (∑ v ∈ Icc 1 V, restTerm rest (1 / (d : ℝ)) v) * W X| ≤
      (ε / 4) * (K * coeff * W X) := by
    have hrew : ∑ v ∈ F_V, f_v v - K * (∑ v ∈ Icc 1 V, restTerm rest (1 / (d : ℝ)) v) * W X =
        ∑ v ∈ F_V, (f_v v - K * (v : ℝ) ^ (-(1 / (d : ℝ))) * W X) := by
      rw [← hsum_FV_rest, 𝒻                     ]
      congr 1
      rw [𝒾             , 𝔙             ]
    rw [hrew]
    calc
      |∑ v ∈ F_V, (f_v v - K * (v : ℝ) ^ (-(1 / (d : ℝ))) * W X)|
          ≤ ∑ v ∈ F_V, |f_v v - K * (v : ℝ) ^ (-(1 / (d : ℝ))) * W X| :=
        𝓪                         _ _
      _ ≤ ∑ v ∈ F_V, (ε / 4) * (K * (v : ℝ) ^ (-(1 / (d : ℝ))) * W X) :=
        𝒩                 fun v hv => hv_close v hv
      _ = (ε / 4) * (K * (∑ v ∈ Icc 1 V, restTerm rest (1 / (d : ℝ)) v) * W X) := by
        rw [← hsum_FV_rest, 𝒾             , 𝔙             , 𝒾             ]
      _ ≤ (ε / 4) * (K * coeff * W X) := by
        refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left hpart_le_coeff hK_pos.le) hW_pos.le) (by linarith)
  -- Bound 2: Range 2
  have hR2_nn : 0 ≤ ∑ v ∈ S_2, f_v v := 𝒿                 fun v _ => by unfold f_v copCount; positivity
  have hR2 : ∑ v ∈ S_2, f_v v ≤ 2 * (d : ℝ) * Ch * (coeff - ∑ v ∈ Icc 1 V, restTerm rest (1 / (d : ℝ)) v) * W X :=
    sigCount_range2_le hd_ge1 hCh hpi_le hsum0 hX2d hll_gt1
  -- Bound 3: Range 3
  have hR3_nn : 0 ≤ ∑ v ∈ S_3, f_v v := 𝒿                 fun v _ => by unfold f_v copCount; positivity
  have hR3 : ∑ v ∈ S_3, f_v v ≤ (ε / 4) * (K * coeff * W X) := by
    have h3 := sigCount_range3_le (rest := rest) (d := d) (h := h) (X := X)
      hη_pos rfl hsum1 (by exact_mod_cast hX_ge2) hll_gt1
    have h4 : (C_s1 * 𝒜        (X : ℝ) / ((X : ℝ) ^ (η / 2))) * W X ≤ ((ε / 4) * (K * coeff)) * W X :=
      mul_le_mul_of_nonneg_right hr3.le hW_pos.le
    linarith
  -- Combine Bounds 1, 2, 3
  have htail_comb : (K + 2 * (d : ℝ) * Ch) * (coeff - ∑ v ∈ Icc 1 V, restTerm rest (1 / (d : ℝ)) v) * W X ≤
      (ε / 4) * (K * coeff * W X) := by
    have hden_pos : 0 < K + 2 * (d : ℝ) * Ch := by positivity
    have h1 : (K + 2 * (d : ℝ) * Ch) * (coeff - ∑ v ∈ Icc 1 V, restTerm rest (1 / (d : ℝ)) v) ≤
        (ε / 4) * (K * coeff) := by
      have hmul := mul_le_mul_of_nonneg_left htail_small.le hden_pos.le
      have hsimp : (K + 2 * (d : ℝ) * Ch) * target_tail = (ε / 4) * (K * coeff) :=
        mul_div_cancel₀ _ hden_pos.ne'
      linarith
    have h2 := mul_le_mul_of_nonneg_right h1 hW_pos.le
    linarith
  have htotal : |sigCount a X - K * coeff * W X| ≤ (3 / 4) * ε * (K * coeff * W X) := by
    rw [hsig_split]
    have hrew : (∑ v ∈ F_V, f_v v) + (∑ v ∈ S_2, f_v v) + (∑ v ∈ S_3, f_v v) - K * coeff * W X =
        ((∑ v ∈ F_V, f_v v) - K * (∑ v ∈ Icc 1 V, restTerm rest (1 / (d : ℝ)) v) * W X) +
        ((∑ v ∈ S_2, f_v v) - K * (coeff - ∑ v ∈ Icc 1 V, restTerm rest (1 / (d : ℝ)) v) * W X) +
        (∑ v ∈ S_3, f_v v) := by ring
    rw [hrew]
    have h1 := abs_add_le
      (((∑ v ∈ F_V, f_v v) - K * (∑ v ∈ Icc 1 V, restTerm rest (1 / (d : ℝ)) v) * W X) +
        ((∑ v ∈ S_2, f_v v) - K * (coeff - ∑ v ∈ Icc 1 V, restTerm rest (1 / (d : ℝ)) v) * W X))
      (∑ v ∈ S_3, f_v v)
    have h2 := abs_add_le
      ((∑ v ∈ F_V, f_v v) - K * (∑ v ∈ Icc 1 V, restTerm rest (1 / (d : ℝ)) v) * W X)
      ((∑ v ∈ S_2, f_v v) - K * (coeff - ∑ v ∈ Icc 1 V, restTerm rest (1 / (d : ℝ)) v) * W X)
    have h3 : |(∑ v ∈ S_2, f_v v) - K * (coeff - ∑ v ∈ Icc 1 V, restTerm rest (1 / (d : ℝ)) v) * W X| ≤
        (K + 2 * (d : ℝ) * Ch) * (coeff - ∑ v ∈ Icc 1 V, restTerm rest (1 / (d : ℝ)) v) * W X := by
      have hdiff_nn : 0 ≤ coeff - ∑ v ∈ Icc 1 V, restTerm rest (1 / (d : ℝ)) v := sub_nonneg.mpr hpart_le_coeff
      have hK_nn : 0 ≤ K * (coeff - ∑ v ∈ Icc 1 V, restTerm rest (1 / (d : ℝ)) v) * W X := by positivity
      have hCh_nn : 0 ≤ 2 * (d : ℝ) * Ch * (coeff - ∑ v ∈ Icc 1 V, restTerm rest (1 / (d : ℝ)) v) * W X := by positivity
      rw [abs_le]
      constructor <;> linarith
    rw [abs_of_nonneg hR3_nn] at h1
    linarith
  rw [𝓃           ]
  simp only [Pi.div_apply]
  rw [hterm_X]
  have hdiv : sigCount a X / (K * coeff * W X) - 1 = (sigCount a X - K * coeff * W X) / (K * coeff * W X) := by
    field_simp [hterm_X_pos.ne']
  rw [hdiv, abs_div, abs_of_pos hterm_X_pos, div_lt_iff₀ hterm_X_pos]
  nlinarith

private lemma isEquivalent_finset_sum_of_nonneg {ι : Type*} (s : Finset ι)
    (f g : ι → ℕ → ℝ)
    (heq : ∀ i ∈ s, f i ~[atTop] g i)
    (hnn : ∀ i ∈ s, ∀ᶠ X : ℕ in atTop, 0 ≤ g i X) :
    (fun X : ℕ => ∑ i ∈ s, f i X) ~[atTop] (fun X : ℕ => ∑ i ∈ s, g i X) := by
  rw [Asymptotics.IsEquivalent, Asymptotics.isLittleO_iff]
  intro c hc
  have hper : ∀ i ∈ s, ∀ᶠ X : ℕ in atTop, ‖f i X - g i X‖ ≤ c * ‖g i X‖ := fun i hi =>
    Asymptotics.isLittleO_iff.mp (heq i hi) hc
  filter_upwards [s.eventually_all.mpr hper, s.eventually_all.mpr hnn] with X h1 h2
  simp only [Pi.sub_apply, 𝓫               ] at h1 ⊢
  have hsum_nn : 0 ≤ ∑ i ∈ s, g i X := 𝒿                 h2
  rw [abs_of_nonneg hsum_nn, ← 𝒻                     , 𝒾             ]
  calc
    |∑ i ∈ s, (f i X - g i X)| ≤ ∑ i ∈ s, |f i X - g i X| := 𝓪                         _ _
    _ ≤ ∑ i ∈ s, c * g i X := 𝒩                 fun i hi => by
      have := h1 i hi
      rwa [abs_of_nonneg (h2 i hi)] at this

private lemma term_eventually_nonneg {a : List ℕ} (hsorted : a.Pairwise (· ≤ ·))
    (hpos : ∀ e ∈ a, 1 ≤ e) : ∀ᶠ X : ℕ in atTop, 0 ≤ term a X := by
  by_cases ha : a = []
  · subst ha
    exact Eventually.of_forall fun X => by simp [term]
  · filter_upwards [eventually_gt_atTop 2, (tendsto_log_log_atTop.comp tendsto_natCast_atTop_atTop).eventually_gt_atTop 0]
      with X hX hll
    unfold term
    rw [if_neg ha]
    have hcoeff_nn : 0 ≤ ∑' v : ℕ, if v ≠ 0 ∧ signature v = a.filter (· != a.headD 1)
        then (v : ℝ) ^ (-(1 / (a.headD 1 : ℝ))) else 0 :=
      tsum_nonneg fun v => by split_ifs <;> [exact 𝒯                (𝒳               v) _; exact le_rfl]
    have hlog_pos : 0 < 𝒜        (X : ℝ) := 𝒞            (by exact_mod_cast (by omega : 1 < X))
    exact div_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (div_nonneg (𝒳               _) (𝒳               _))
      hcoeff_nn) (𝒯                (𝒳               X) _)) (pow_nonneg hll.le _)) hlog_pos.le

theorem main_of_theta (hθ : Chebyshev.theta ~[atTop] id) : OMA.S_mo_294407.Counting := by
  intro G _ _
  have hrew : groupCount G = fun X : ℕ => ∑ a ∈ candidates G, sigCount a X :=
    funext (groupCount_eq_sum_sigCount G)
  rw [hrew]
  refine isEquivalent_finset_sum_of_nonneg (candidates G) sigCount term ?_ ?_
  · intro a ha
    obtain ⟨hsorted, hpos⟩ := valid_signature_of_mem_candidates G ha
    by_cases hnil : a = []
    · subst hnil; exact sigCount_nil_asymp
    · exact sigCount_nonempty_asymp hθ hnil hsorted hpos
  · intro a ha
    obtain ⟨hsorted, hpos⟩ := valid_signature_of_mem_candidates G ha
    exact term_eventually_nonneg hsorted hpos

end SignatureCounting

end OMA.P_mo_294407_R1_H2


end

section

open OMA.S_mo_294407
open OMA.P_mo_294407_R1_H2
namespace SignedFactorBoxes
/-- The image of the zero vertex recovers every sign, and single-coordinate tests
recover the permutation. This includes the zero-dimensional box. -/
theorem box_coordinates_unique {d : ℕ} (e : Equiv.Perm (Fin d → Bool))
    {π σ : Equiv.Perm (Fin d)} {s t : Fin d → Bool}
    (hπ : ∀ x i, e x (π i) = 𝔟        (x i) (s (π i)))
    (hσ : ∀ x i, e x (σ i) = 𝔟        (x i) (t (σ i))) : π = σ ∧ s = t := by
  have hs : s = t := by
    funext j
    have hp := hπ (fun _ => false) (π.symm j)
    have hq := hσ (fun _ => false) (σ.symm j)
    simpa using (by simpa using hp : e (fun _ => false) j = s j).symm.trans
      (by simpa using hq : e (fun _ => false) j = t j)
  subst t
  refine ⟨?_, rfl⟩
  apply Equiv.ext
  intro i
  let k := σ.symm (π i)
  have hk : σ k = π i := σ.apply_symm_apply _
  have hp := hπ (fun j => decide (j = i)) i
  have hq := hσ (fun j => decide (j = i)) k
  rw [hk] at hq
  have he : k = i := by
    by_contra hn
    simp [hn] at hq
    simp at hp
    have eqs := hp.symm.trans hq
    cases h : s (π i) <;> simp [h] at eqs
  simpa [he] using hk.symm

theorem canonical_coordinates {d : ℕ} (w : Fin d → ℕ) (hw : ∀ i, 0 < w i)
    (e : Equiv.Perm (Fin d → Bool)) (h : ∀ x y, sqDist w (e x) (e y) = sqDist w x y) :
    ∃! P : Equiv.Perm (Fin d) × (Fin d → Bool),
      (∀ i, w (P.1 i) = w i) ∧ ∀ x i, e x (P.1 i) = 𝔟        (x i) (P.2 (P.1 i)) := by
  obtain ⟨π, t, hp, ht⟩ := (geometry_proof w hw e).mp h
  refine ⟨(π,t), ⟨hp,ht⟩, ?_⟩
  rintro ⟨σ,s⟩ ⟨_,hs⟩
  exact Prod.ext (box_coordinates_unique e hs ht).1 (box_coordinates_unique e hs ht).2

theorem OMAroot : Geometry ∧ Counting := by
  refine ⟨?_, main_of_theta chebyshev_asymptotic⟩
  intro d w hw e
  refine ⟨?_, (geometry_proof w hw e).mpr⟩
  intro h
  obtain ⟨⟨π,t⟩, ⟨hp,ht⟩, _⟩ := canonical_coordinates w hw e h
  exact ⟨π,t,hp,ht⟩
end SignedFactorBoxes

theorem OMA.solution : type_of% @OMA.S_mo_294407.main := SignedFactorBoxes.OMAroot
end
