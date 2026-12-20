import OMAReductions.R_Erdos67_erdos_67_variants_complex_R1_H2_R1_H1_R1_H3_R1
import Mathlib
open ArithmeticFunction renaming prodPrimeFactors_apply → 𝒸,IsMultiplicative → 𝓖,natCoe_apply → 𝓜,pdiv_apply → 𝓥,id_apply → 𝓫,sum_eq_iff_sum_smul_moebius_eq_on → 𝕽,sum_eq_iff_sum_mul_moebius_eq_on → 𝕾,prodPrimeFactors → 𝕿,pmul_apply → 𝖀,cardDistinctFactors_apply → 𝖁,cardDistinctFactors → 𝖂,LSeriesSummable_vonMangoldt → 𝖃
open Complex renaming exp → 𝒽,cpow_def_of_ne_zero → 𝓚,norm_exp → 𝓻,exp_add → 𝔃,exp_nat_mul → 𝕒,conj_ofReal → 𝕓,ofReal_sum → 𝕘,ofReal_mul → 𝕙,ofReal_log → 𝕚,normSq → 𝕷,re → Ě,ofReal_natCast → ě,ofReal_inj → Ĝ,norm_ofNat → ĝ,norm_natCast_cpow_of_pos → Ğ,norm_mul → ğ,norm_div → Ġ,normSq_eq_norm_sq → ġ,mul_conj → Ģ,ext_iff → ģ,exp_sub → Ĥ,exp_int_mul_two_pi_mul_I → ĥ,exp_eq_one_iff → Ħ,exp_conj → ħ,cpow_add → Ĩ,conj_I → ĩ
open Filter renaming eventually_atTop → 𝔀,Tendsto → 𝕻,atTop → š
open Finset renaming mem_filter → 𝒞,Icc → 𝒢,range → 𝒦,mem_Icc → 𝒩,sum_congr → 𝒪,sum_le_sum_of_subset_of_nonneg → 𝒬,Ioc → 𝒯,sum_le_sum → 𝒰,mul_sum → 𝒷,Ico → 𝒻,sum_const → 𝒾,mem_range → 𝒿,sum_nonneg → 𝓀,sum_filter → 𝓃,mem_coe → 𝓆,mem_Ioc → 𝓈,card_le_card → 𝓊,sum_comm → 𝓐,prod_congr → 𝓑,mem_product → 𝓓,mem_powerset → 𝓠,filter_congr → 𝓣,mem_univ → 𝓦,sum_product → 𝓧,mem_Ico → 𝓬,sum_sub_distrib → 𝓭,mem_erase → 𝓰,card_le_card_of_injOn → 𝓵,prod_le_prod → 𝓷,sum_image → 𝓽,mem_image → 𝓾,prod_div_distrib → 𝓿,sum_add_distrib → 𝔄,sum_erase_add → 𝔎,filter_filter → 𝔏,card_filter_add_card_filter_not → 𝔐,Ico_disjoint_Ico_consecutive → 𝔖,sum_nonneg' → 𝔘,sum_mul_sum → 𝔙,prod_const → 𝔞,sum_empty → 𝔣,sum_boole → 𝔤,disjoint_filter_filter → 𝔦,card_union_of_disjoint → 𝔧,card_insert_of_notMem → 𝔨,filter_subset_filter → 𝔪,sum_range_by_parts → 𝔯,filter → 𝔰,mem_of_mem_filter → 𝔱,singleton_union → 𝔶,dvd_prod_of_mem → 𝔷,sum_range_succ → 𝕀,sum_range_sub' → 𝕁,sum_singleton → 𝕎,range_add_one → 𝕏,mem_singleton → 𝕐,sum_ite_eq' → 𝕞,prod_nonneg → 𝕟,mem_biUnion → 𝕠,sum_insert → 𝕥,range_zero → 𝕦,mem_insert → 𝕧,range_one → 𝕯,prod_pow → 𝕵,card_bij → 𝕶,sum_mul → 𝕺,le_sup → 𝖉,univ → 𝖑,univ_product_univ → ĭ,sum_union → Į,sum_range_sub → į,sum_range_add → İ,sum_product' → ı,sum_neg_distrib → Ĳ,sum_nbij' → ĳ,sum_ite_eq → Ĵ,sum_filter_add_sum_filter_not → ĵ,sum_eq_zero → Ķ,sum_div → ķ,sum_comp → ĸ,sum_comm' → Ĺ,sum_biUnion → ĺ,sum_Ioc_consecutive → Ļ,sum_Ico_eq_sum_range → ļ,sum_Icc_succ_top → Ľ,range_eq_Ico → ľ,prod_singleton → Ŀ,prod_primes_dvd → ŀ,prod_pos → Ł,prod_dvd_prod_of_subset → ł,prod_add → Ń,pow_card_le_prod → ń,nonempty_iff_ne_empty → Ņ,mul_prod_erase → ņ,mem_union → Ň,mem_image_of_mem → ň,image_subset_iff → ŉ,filter_union → Ŋ,filter_true_of_mem → ŋ,filter_subset → Ō,filter_product → ō,filter_insert → Ŏ,coe_filter → ŏ,coe_Icc → Ő,card_singleton → ő,card_range → Œ,card_product → œ,card_powerset → Ŕ,card_filter_le → ŕ,card_filter → Ŗ,card_eq_sum_ones → ŗ,card_eq_sum_card_fiberwise → Ř,card_biUnion_le → ř,card → Ś,abs_sum_le_sum_abs → ś,Nonempty → Ŝ,Ioc_disjoint_Ioc → ŝ,Ico_union_Ico_eq_Ico → Ş,Ico_subset_Ico → ş,Icc_eq_empty → Š
open Function renaming support → 𝒵,uncurry → 𝔜,comp_apply → 𝔾,support_subset_iff → ď,support_mul → Đ,support_comp_eq → đ,mem_support → Ē,iterate_succ → ē,iterate_one → Ĕ,HasFiniteSupport → ĕ
open MeasureTheory renaming integral_integral_swap → 𝖜,integral_indicator → 𝖝,integral_eq_zero_of_ae → 𝖞,integral_deriv_smul_comp_Ioi → 𝖟,integral_Ici_eq_integral_Ioi → Ā
open Nat renaming Coprime → 𝒥,totient → 𝒲,Prime → 𝒳,prime_of_mem_primeFactors → 𝒴,prod_primeFactors_of_squarefree → 𝒶,gcd_dvd_left → 𝒹,mul_div_cancel' → 𝓁,sqrt → 𝓅,gcd_dvd_right → 𝓉,cast_nonneg → 𝓋,le_of_dvd → 𝓌,div_mul_cancel → 𝓎,prime_dvd_prime_iff_eq → 𝓏,cast_one → 𝓗,pos_of_ne_zero → 𝓘,eq_zero_or_pos → 𝓙,dvd_of_mem_primeFactors → 𝓛,modEq_zero_iff_dvd → 𝓯,floor → 𝓱,mem_divisors → 𝓲,divisors_filter_dvd_of_dvd → 𝓳,div_le_div_right → 𝓶,pos_iff_ne_zero → 𝓸,le_floor → 𝓹,one_le_two_pow → 𝓺,ceil_le → 𝓼,floor_le → 𝔇,card_Icc → 𝔈,squarefree_mul_iff → 𝔉,totient_pos → 𝔊,div_le_self → 𝔍,ceil → 𝔑,zero_le → 𝔒,pow_le_pow_right → 𝔓,lt_floor_add_one → 𝔔,succ_eq_add_one → 𝔚,squarefree_iff_prime_squarefree → 𝔟,le_floor_iff → 𝔩,div_pos → 𝔫,sum_divisorsAntidiagonal' → 𝔬,div_add_mod → 𝔭,sum_divisorsAntidiagonal → 𝔮,mod_lt → 𝔲,prod_primeFactors_dvd → 𝔵,lt_pow_succ_log_self → 𝔹,pos_of_mem_divisors → 𝕌,ne_of_lt → 𝕔,cast_sum → 𝕕,cast_add → 𝕖,one_le_iff_ne_zero → 𝕗,primeFactors_mono → 𝕛,dvd_gcd → 𝕢,mem_primeFactors → 𝕤,pow_log_le_self → 𝕬,gcd_eq_zero_iff → 𝕭,ceil_lt_add_one → 𝕮,floor_le_floor → 𝕲,div_dvd_of_dvd → 𝕳,coprime_of_dvd → 𝕴,dvd_mul_right → 𝕹,primeFactors → 𝖆,mod_eq_of_lt → 𝖇,gcd_mul_left → 𝖈,totient_one → 𝖊,mul_ne_zero → 𝖋,lt_succ_iff → 𝖌,lcm_dvd_iff → 𝖍,cast_div_le → 𝖎,mul_le_mul → 𝖐,prime_two → 𝖕,mod_modEq → 𝖖,zero_mod → 𝖘,sqrt_le' → 𝖙,floor_lt → 𝖚,mul_pos → Ą,le_sqrt → ą,dvd_one → Ć,cast → Č
open Nat.Coprime renaming coprime_dvd_left → 𝓒,primeFactors_mul → ć,mul_left → Ĉ,mul_dvd_of_dvd_of_dvd → ĉ,gcd_eq_one → Ċ,disjoint_primeFactors → ċ
open Nat.Prime renaming dvd_mul → 𝕍,prime → 𝕝,ne_zero → č,coprime_iff_not_dvd → Ď
open Real renaming log → 𝒜,sqrt → 𝒱,log_le_log → 𝓇,norm_eq_abs → 𝓍,log_pow → 𝓔,log_nonneg → 𝓪,log_pos → 𝓮,exp → 𝓴,sqrt_nonneg → 𝔂,tendsto_log_atTop → 𝔅,hasDerivAt_log → 𝔗,log_two_lt_d9 → 𝔛,log_mul → 𝔡,sqrt_eq_rpow → 𝔢,rpow_le_rpow_of_exponent_le → 𝔥,rpow_mul → 𝔴,log_natCast_nonneg → 𝔸,sq_sqrt → 𝕃,le_sqrt → 𝕄,exp_log → 𝕆,tendsto_exp_atTop → 𝕊,mul_self_sqrt → 𝕨,log_two_gt_d9 → 𝕩,fourier_deriv → 𝕪,exp_one_lt_d9 → 𝕫,rpow_natCast → 𝕰,exp_monotone → 𝕱,one_le_sqrt → 𝕸,log_lt_log → 𝖅,log_div → 𝖒,exp_pos → 𝖓,dist_eq → 𝖔
open Set renaming EqOn → 𝓩,indicator → 𝔁,InjOn → 𝕂,mem_Icc → 𝕡,mem_setOf_eq → 𝖄,mem_Iic → Ă,mem_Ici → ă
open ZMod renaming natCast_eq_zero_iff → 𝓨,natCast_rightInverse → 𝔳,val_cast_of_lt → 𝕣


-- Derived from the merged proof of Erdos67.erdos_67.variants.complex.R1.H2.R1.H1.R1.H3.

-- Step Erdos67.erdos_67.variants.complex.R1.H2.R1.H1.R1.H3: its statement is word for word that of Erdos67.erdos_67.R1.H1.R1.H3,
-- whose merged proof (proofs/Erdos67.erdos_67.R1.H1.R1.H3.lean) is reused here unchanged except for the import and the target.

/-!
# Step H3 of the reduction `Erdos67.erdos_67.R1.H1.R1`

For `0 < δ ≤ 1/4` and `P_H` the primes in `[δH/2, δH]`:
* `1/(4 log H) ≤ ∑_{p ∈ P_H} 1/p ≤ 2/log H` (from the prime number theorem `θ(x) ~ x`),
* `∑_{k < H} |∑_{p ∈ P_H} p⁻¹ e(-kp/H)|⁴ ≪_δ (log H)⁻⁴`: by orthogonality the left side is
  `H` times the weighted number of solutions of `p₁ + p₂ = p₃ + p₄`, and the additive energy of the
  primes up to `x` is `≪ x³/(log x)⁴` by the Selberg sieve bound for prime pairs `(n, n + h)`
  together with `∑_{h ≤ x} (h/φ(h))⁴ ≪ x`.

ATTRIBUTION.
* The proof of `θ(x) ~ x` (sections PNTX_Base … PNTX_Conseq) is copied verbatim from the merged
  proof `proofs/Erdos971.erdos_971.variants.infinite_sequence.R1.H3.lean` of this repository, which
  ports it from the PrimeNumberTheoremAnd project
  (https://github.com/AlexKontorovich/PrimeNumberTheoremAnd , commit 55270df807) by Alex Kontorovich,
  Terence Tao and contributors, Apache License 2.0; adapted there from the merged Erdős 30 proof by
  @ldy985 and its extraction by @marcusbuffett.
* The Selberg sieve, the prime pair sieve and the coprime squarefree sum (namespace Erdos884) are
  copied verbatim from the merged proof `proofs/Erdos884.erdos_884_false_of_hardy_littlewood.lean`
  (adapted there from Jake Mallen, Jayyhk/erdos-lean, and from the Selberg sieve of
  Arend Mellendijk in PrimeNumberTheoremAnd, Apache License 2.0).
-/

section PNTX_Base

namespace Function

variable {α : Type*} [Zero α]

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
    𝕻              (fun x ↦ log x ^ b / x^a) š            (nhds 0) := by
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
  h4 : toFun ≤ 𝔁             (Set.Ioo (-2) (2)) 1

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
      · refine (norm_add_le _ _).trans ?_ ; apply add_le_add <;> simp only [ğ               ,
        ĝ                 , norm_real, norm_eq_abs] <;> gcongr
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
  simp [f.hf, l1, add_mul, 𝕪                  f.hf' l5 f.hf'', 𝕪                  f.hf l4 f.hf']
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
    𝔁             (Set.Icc b c) 1 ≤ Ψ ∧ Ψ ≤ 𝔁             (Set.Ioo a d) 1 ∧
    (𝒵                Ψ = Set.Ioo a d) := by
  have := exists_contMDiff_zero_iff_one_iff_of_isClosed (n := ⊤)
    (modelWithCornersSelf ℝ ℝ) (s := Set.Iic a ∪ Set.Ici d) (t := Set.Icc b c)
    (IsClosed.union isClosed_Iic isClosed_Ici) isClosed_Icc
    (by
      simp_rw [Set.disjoint_union_left, Set.disjoint_iff, Set.subset_def,
        Set.mem_inter_iff, Ă          , 𝕡          , Set.mem_empty_iff_false,
        and_imp, imp_false, not_le, ă          ]
      constructor <;> intros <;> linarith)
  obtain ⟨Ψ, hΨSmooth, hΨrange, hΨ0, hΨ1⟩ := this
  simp only [Set.mem_union, Ă          , ă          , 𝕡          ] at *
  use Ψ
  simp only [range_subset_iff, mem_Icc] at hΨrange
  refine ⟨ContMDiff.contDiff hΨSmooth, ?_, ?_, ?_, ?_⟩
  · apply HasCompactSupport.of_support_subset_isCompact (K := Set.Icc a d) isCompact_Icc
    simp only [ď                          , ne_eq, mem_Icc, ← hΨ0, not_or]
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
    simp only [Ē                   , ne_eq, mem_Ioo, ← hΨ0, not_or, not_le]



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
  simp_rw [ENNReal.tsum_coe_ne_top_iff_summable_coe, ← norm_toNNReal]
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
      have l1 : 0 < (n : ℝ) := by simpa using 𝓸.mpr                   hn
      have l2 : (x : ℂ) ≠ 0 := by simp [hx.ne.symm]
      have l3 : (n : ℂ) ≠ 0 := by simp [hn]
      rw [Real.rpow_def_of_pos l1, 𝓚                           l2, 𝓚                           l3]
      push_cast
      simp_rw [← Ĥ              ]
      congr 1
      rw [first_fourier_aux2a, 𝖒            l1.ne.symm hx.ne.symm]
      push_cast
      rw [𝕚                  hx.le]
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
    Integrable (𝔜                fun (u : ℝ) (a : ℝ) ↦ ((rexp (-u * (σ' - 1))) : ℂ) •
    (𝐞 (Multiplicative.ofAdd (-(a * (u / (2 * π))))) : ℂ) • ψ a) ν := by
  intro ν
  constructor
  · apply Measurable.aestronglyMeasurable
    -- `Multiplicative.ofAdd x` is definitionally `x`; unfold it by `change` since `fun_prop`
    -- does not see through it.
    change Measurable (𝔜                fun (u : ℝ) (a : ℝ) ↦ ((rexp (-u * (σ' - 1))) : ℂ) •
      (𝐞 (-(a * (u / (2 * π)))) : ℂ) • ψ a)
    simp only [neg_mul, ofReal_exp, ofReal_neg, ofReal_mul, ofReal_sub, ofReal_one, smul_eq_mul]
    fun_prop
  · let f1 : ℝ → ENNReal := fun a1 ↦ ‖cexp (-(↑a1 * (↑σ' - 1)))‖ₑ
    let f2 : ℝ → ENNReal := fun a2 ↦ ‖ψ a2‖ₑ
    suffices ∫⁻ (a : ℝ × ℝ), f1 a.1 * f2 a.2 ∂ν < ⊤ by
      simpa [hasFiniteIntegral_iff_enorm, enorm_eq_nnnorm, 𝔜               ]
    refine (lintegral_prod_mul ?_ ?_).trans_lt ?_ <;> try fun_prop
    exact ENNReal.mul_lt_top (second_fourier_integrable_aux1a hσ).2 hsupp.2

lemma second_fourier_integrable_aux2 (hσ : 1 < σ') :
    IntegrableOn (fun (u : ℝ) ↦ cexp ((1 - ↑σ' - ↑t * I) * ↑u)) (Ioi (-𝒜        x)) := by
  refine (integrable_norm_iff (Measurable.aestronglyMeasurable <| by fun_prop)).mp ?_
  suffices IntegrableOn (fun a ↦ rexp (-(σ' - 1) * a)) (Ioi (-x.log)) _ by simpa [𝓻               ]
  apply exp_neg_integrableOn_Ioi
  linarith

lemma second_fourier_aux (hx : 0 < x) :
    -(cexp (-((1 - ↑σ' - ↑t * I) * ↑(𝒜        x))) / (1 - ↑σ' - ↑t * I)) =
    ↑(x ^ (σ' - 1)) * (↑σ' + ↑t * I - 1)⁻¹ * ↑x ^ (↑t * I) := by
  calc
    _ = cexp (↑(𝒜        x) * ((↑σ' - 1) + ↑t * I)) * (↑σ' + ↑t * I - 1)⁻¹ := by
      rw [← div_neg]; ring_nf
    _ = (x ^ ((↑σ' - 1) + ↑t * I)) * (↑σ' + ↑t * I - 1)⁻¹ := by
      rw [𝓚                           (ofReal_ne_zero.mpr (ne_of_gt hx)), 𝕚                  hx.le]
    _ = (x ^ ((σ' : ℂ) - 1)) * (x ^ (↑t * I)) * (↑σ' + ↑t * I - 1)⁻¹ := by
      rw [Ĩ                _ _ (ofReal_ne_zero.mpr (ne_of_gt hx))]
    _ = _ := by rw [ofReal_cpow hx.le]; push_cast; ring

lemma second_fourier (hcont : Measurable ψ) (hsupp : Integrable ψ)
    {x σ' : ℝ} (hx : 0 < x) (hσ : 1 < σ') :
    ∫ u in Ici (-log x), 𝓴        (-u * (σ' - 1)) * 𝓕 (ψ : ℝ → ℂ) (u / (2 * π)) =
    (x^(σ' - 1) : ℝ) * ∫ t, (1 / (σ' + t * I - 1)) * ψ t * x^(t * I) ∂ volume := by

  conv in ↑(rexp _) * _ => { rw [Real.fourier_real_eq, ← smul_eq_mul, ← integral_smul] }
  rw [𝖜                                   ]
  swap
  · exact second_fourier_integrable_aux1 hcont hsupp hσ
  rw [← integral_const_mul]
  congr 1; ext t
  simp only [Circle.smul_def, Real.fourierChar_apply, smul_eq_mul]
  rw [fun (a b d : ℂ) ↦ show a * (b * (ψ t) * d) = (a * b * d) * ψ t by ring]
  simp_rw [← mul_assoc]
  rw [integral_mul_const]
  congr 1
  push_cast
  simp_rw [← 𝔃              ]
  have (u : ℝ) :
      -↑u * (↑σ' - 1) + 2 * ↑π * -(↑t * (↑u / (2 * ↑π))) * I = (1 - σ' - t * I) * u := calc
    _ = -↑u * (↑σ' - 1) + (2 * ↑π) / (2 * ↑π) * -(↑t * ↑u) * I := by ring
    _ = -↑u * (↑σ' - 1) + 1 * -(↑t * ↑u) * I := by rw [div_self (by norm_num)]
    _ = _ := by ring
  simp_rw [this]
  let c : ℂ := (1 - ↑σ' - ↑t * I)
  have : c ≠ 0 := by simp [ģ              , c, sub_ne_zero.mpr hσ.ne]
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
    apply 𝕻.div_const             
    suffices Tendsto (· * (1 - σ')) atTop atBot by simpa [𝓻               , mul_comm (1 - σ'), c]
    exact Tendsto.atTop_mul_const_of_neg (by linarith) fun ⦃s⦄ h ↦ h
  rw [integral_Ici_eq_integral_Ioi,
    integral_Ioi_of_hasDerivAt_of_tendsto' hderiv (second_fourier_integrable_aux2 hσ) hf]
  simpa [f, f'] using second_fourier_aux hx



lemma one_add_sq_pos (u : ℝ) : 0 < 1 + u ^ 2 := zero_lt_one.trans_le (by simpa using sq_nonneg u)

lemma decay_bounds_key (f : W21) (u : ℝ) : ‖𝓕 (f : ℝ → ℂ) u‖ ≤ ‖f‖ * (1 + u ^ 2)⁻¹ := by
  have l1 : 0 < 1 + u ^ 2 := one_add_sq_pos _
  have l2 : 1 + u ^ 2 = ‖(1 : ℂ) + u ^ 2‖ := by
    norm_cast ; simp only [𝓍               , abs_eq_self.2 l1.le]
  have l3 : ‖1 / ((4 : ℂ) * ↑π ^ 2)‖ ≤ (4 * π ^ 2)⁻¹ := by simp
  have key := fourierIntegral_self_add_deriv_deriv f u
  simp only [ē                     _ 1, Ĕ                   , 𝔾                  ] at key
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
        Ğ                                (𝓘                  h)]
  exact continuous_tsum l1 hf (fun n x => le_of_eq (l2 n x))

-- Here compact support is used but perhaps it is not necessary
lemma limiting_fourier_aux (hG' : 𝓩        G (fun s ↦ LSeries f s - A / (s - 1)) {s | 1 < s.re})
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
    intro h ; have := congr_arg Ě          h ; simp at this ; linarith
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

def cumsum [AddCommMonoid E] (u : ℕ → E) (n : ℕ) : E := ∑ i ∈ 𝒦            n, u i

def nabla [Sub E] (u : α → E) (n : α) : E := u (n + 1) - u n

/- `nnabla` is the backward difference `u n - u (n+1)`; kept alongside `nabla`
   for summation-by-parts identities that prefer that orientation. -/
def nnabla [Sub E] (u : α → E) (n : α) : E := u n - u (n + 1)

def shift (u : α → E) (n : α) : E := u (n + 1)

@[simp] lemma cumsum_zero [AddCommMonoid E] {u : ℕ → E} : cumsum u 0 = 0 := by simp [cumsum]

lemma cumsum_succ [AddCommMonoid E] {u : ℕ → E} (n : ℕ) :
    cumsum u (n + 1) = cumsum u n + u n := by
  simp [cumsum, 𝕀                    ]

@[simp] lemma nabla_cumsum [AddCommGroup E] {u : ℕ → E} : nabla (cumsum u) = u := by
  ext n ; simp [nabla, cumsum, 𝕏                   ]

lemma neg_cumsum [AddCommGroup E] {u : ℕ → E} : -(cumsum u) = cumsum (-u) :=
  funext (fun n => by simp [cumsum])

lemma cumsum_nonneg {u : ℕ → ℝ} (hu : 0 ≤ u) : 0 ≤ cumsum u :=
  fun _ => 𝓀                 (fun i _ => hu i)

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
  simp [cumsum, 𝕏                   , add_comm]

lemma summation_by_parts {E : Type*} [Ring E] {a A b : ℕ → E} (ha : a = nabla A) {n : ℕ} :
    cumsum (a * b) (n + 1) = A (n + 1) * b n - A 0 * b 0 -
    cumsum (shift A * fun i => (b (i + 1) - b i)) n := by
  have l1 : ∑ x ∈ 𝒦            (n + 1), A (x + 1) * b x = ∑ x ∈ 𝒦            n,
      A (x + 1) * b x + A (n + 1) * b n :=
    Finset.sum_shift_back
  have l2 : ∑ x ∈ 𝒦            (n + 1), A x * b x = A 0 * b 0 + ∑ x ∈ 𝒦            n,
      A (x + 1) * b (x + 1) :=
    Finset.sum_shift_front
  simp only [cumsum, ha, Pi.mul_apply, nabla, sub_mul, 𝓭                     , l1, l2, shift,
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
    ext n ; simp_rw [cumsum, add_comm _ N, İ                   ] ; ring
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
    exact mul_nonneg (by simpa [shift] using! 𝔘                  ha) (sub_nonneg.mpr hb)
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
    exact (summable_congr_ae this).mpr <| (Real.summable_nat_pow_inv.mpr one_lt_two).mul_right _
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
  simpa [abs_eq_self.mpr l2, abs_eq_self.mpr l3, 𝓔           ] using
    𝓇               (by linarith) l1

lemma isBigO_log_mul_add {a : ℝ} (ha : 0 < a) (b : ℝ) :
    𝒜        =O[atTop] (fun x => 𝒜        (a * x + b)) := by
  convert! (log_mul_add_isBigO_log (b := -b / a) (inv_pos.mpr ha)).comp_tendsto
    (tendsto_mul_add_atTop (b := b) ha) using 1
  ext x
  simp only [𝔾                  ]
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
    𝔗                   (by linarith [ht.1])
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
      (by simpa using! (isLittleO_mul_add_sq 1 0).isBigO.comp_tendsto 𝔅                     )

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
  𝔅.eventually                      (eventually_gt_atTop a)

/-- Should this be a gcongr lemma? -/
theorem norm_lt_norm_of_nonneg (x y : ℝ) (hx : 0 ≤ x) (hxy : x ≤ y) :
    ‖x‖ ≤ ‖y‖ := by
  simp_rw [𝓍               ]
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
      gcongr <;> simp [𝓪              , *]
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
  rw [𝓍               , abs_eq_self.mpr (l1 n)]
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
    have : x ≠ 0 := 𝕗.mp                      hx
    simp [this]
  · have : ∀ᶠ n : ℕ in atTop, x ≤ n := by simpa using eventually_ge_atTop ⌈x⌉₊
    filter_upwards [this] with n hn
    have e1 : 0 < (n : ℝ) := by linarith
    have e2 : 1 ≤ n / x := (one_le_div hx).mpr hn
    have e3 := Nat.le_succ n
    gcongr
    refine div_nonneg (𝓪               e2) (by norm_num [pi_nonneg])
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
    refine mul_le_mul ?_ (hC _) (norm_nonneg _) (div_nonneg (norm_nonneg _) (𝓋               _))
    by_cases h : n = 0 <;> simp only [nterm, h, ↓reduceIte, CharP.cast_eq_zero, div_zero, le_refl]
    have : 1 ≤ (n : ℝ) := by simpa using! 𝓸.mpr                   h
    refine div_le_div₀ (norm_nonneg _) le_rfl (by simpa [𝓸                  ]) ?_
    simpa using 𝔥                                this hσ'.le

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
        have := 𝕱                 this
        apply this.trans
        have l1 : σ' - 1 ≤ 1 := by linarith
        have : 0 ≤ 𝒜        x := 𝓪               hx
        have := mul_le_mul_of_nonneg_left l1 this
        refine (𝕱                 this).trans ?_
        have hxabs : |x| = x := abs_of_nonneg (zero_le_one.trans hx)
        calc
          𝓴        (𝒜        x * 1) = |x| := by
            simpa [mul_one, hxabs] using (𝕆            (zero_lt_one.trans_le hx))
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
    (hG' : 𝓩        G (fun s ↦ LSeries f s - A / (s - 1)) {s | 1 < s.re})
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
    rw [Real.fourier_real_eq_integral_exp_smul]
    congr 1; ext t
    rw [smul_eq_mul, mul_comm (f t)]
    congr 2
    push_cast
    field_simp
  refine (Real.zero_at_infty_fourier f).comp <| Tendsto.mono_right ?_ _root_.atBot_le_cocompact
  exact (tendsto_neg_atBot_iff.mpr tendsto_log_atTop).atBot_mul_const (inv_pos.mpr two_pi_pos)

lemma limiting_cor (ψ : CS 2 ℂ) (hf : ∀ (σ' : ℝ), 1 < σ' → Summable (nterm f σ')) (hcheby : cheby f)
    (hG : ContinuousOn G {s | 1 ≤ s.re})
    (hG' : 𝓩        G (fun s ↦ LSeries f s - A / (s - 1)) {s | 1 < s.re}) :
    Tendsto (fun x : ℝ ↦ ∑' n, f n / n * 𝓕 (ψ : ℝ → ℂ) (1 / (2 * π) * log (n / x)) -
      A * ∫ u in Set.Ici (-log x), 𝓕 (ψ : ℝ → ℂ) (u / (2 * π))) atTop (𝓝 0) := by

  apply limiting_cor_aux.congr'
  filter_upwards [eventually_ge_atTop 1] with x hx using
    limiting_fourier hcheby hG hG' hf ψ hx |>.symm





lemma smooth_urysohn (a b c d : ℝ) (h1 : a < b) (h3 : c < d) : ∃ Ψ : ℝ → ℝ,
    (ContDiff ℝ ∞ Ψ) ∧ (HasCompactSupport Ψ) ∧
      𝔁             (Set.Icc b c) 1 ≤ Ψ ∧ Ψ ≤ 𝔁             (Set.Ioo a d) 1 := by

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
  have l5 : HasDerivAt (fun t : ℝ => log t) t⁻¹ t := 𝔗                   ht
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
    zero_div, Real.log_zero, mul_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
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
    ∑ i ∈ 𝒦            n, f i * g i ≤ g (n - 1) * (C * n) + (C * (↑(n - 1 - 1) + 1) * g 0
      - C * (↑(n - 1 - 1) + 1) * g (n - 1) -
    ((n - 1 - 1) • (C * g 0) - ∑ x ∈ 𝒦            (n - 1 - 1), C * g (x + 1))) := by

  have l1 (n : ℕ) :
      (g n - g (n + 1)) * ∑ i ∈ 𝒦            (n + 1), f i ≤ (g n - g (n + 1)) * (C * (n + 1)) := by
    apply mul_le_mul le_rfl (by simpa using! hf' (n + 1)) (𝔘                  hf) ?_
    simp only [sub_nonneg] ; apply hg' ; simp
  have l2 (x : ℕ) : C * (↑(x + 1) + 1) - C * (↑x + 1) = C := by simp ; ring
  have l3 (n : ℕ) : 0 ≤ cumsum f n := 𝔘                  hf

  convert_to ∑ i ∈ 𝒦            n, (g i) • (f i) ≤ _
  · simp [mul_comm]
  rw [𝔯                        , sub_eq_add_neg, ← Ĳ                     ]
  simp_rw [← neg_smul, neg_sub, smul_eq_mul]
  apply _root_.add_le_add
  · exact mul_le_mul le_rfl (hf' n) (l3 n) (hg _)
  · apply 𝒰                 (fun n _ => l1 n) |>.trans
    convert_to! ∑ i ∈ 𝒦            (n - 1), (C * (↑i + 1)) • (g i - g (i + 1)) ≤ _
    · congr ; ext i ; simp ; ring
    rw [𝔯                        ]
    simp_rw [𝕁                    , l2, smul_sub, smul_eq_mul, 𝓭                     ,
      𝒾               , Œ                ]
    apply le_of_eq ; ring_nf

lemma sum_range_succ (a : ℕ → ℝ) (n : ℕ) :
    ∑ i ∈ 𝒦            n, a (i + 1) = (∑ i ∈ 𝒦            (n + 1), a i) - a 0 := by
  have := į                    a n
  rw [𝓭                     , sub_eq_iff_eq_add] at this
  rw [𝕀                    , this] ; ring

lemma cancel_aux' {C : ℝ} {f g : ℕ → ℝ} (hf : 0 ≤ f) (hg : 0 ≤ g)
    (hf' : ∀ n, cumsum f n ≤ C * n) (hg' : Antitone g) (n : ℕ) :
    ∑ i ∈ 𝒦            n, f i * g i ≤
        C * n * g (n - 1)
      + C * cumsum g (n - 1 - 1 + 1)
      - C * (↑(n - 1 - 1) + 1) * g (n - 1)
      := by
  have := cancel_aux hf hg hf' hg' n
  simp only [nsmul_eq_mul, ← 𝒷             , sum_range_succ] at this
  convert this using 1 ; unfold cumsum ; ring

lemma cancel_main' {C : ℝ} {f g : ℕ → ℝ} (hf : 0 ≤ f) (hf0 : f 0 = 0) (hg : 0 ≤ g)
    (hf' : ∀ n, cumsum f n ≤ C * n) (hg' : Antitone g) (n : ℕ) :
    cumsum (f * g) n ≤ C * cumsum g n := by
  match n with
  | 0 => simp [cumsum]
  | 1 => specialize hg 0 ; specialize hf' 1 ; simp only [cumsum, 𝕯               ,
    𝕎                   , hf0, 𝓗           , mul_one, Pi.zero_apply, Pi.mul_apply, zero_mul,
    ge_iff_le] at hf' hg ⊢ ; positivity
  | n + 2 => convert! cancel_aux' hf hg hf' hg' (n + 2) using 1 ; simp [cumsum_succ] ; ring

theorem sum_le_integral {x₀ : ℝ} {f : ℝ → ℝ} {n : ℕ} (hf : AntitoneOn f (Ioc x₀ (x₀ + n)))
    (hfi : IntegrableOn f (Icc x₀ (x₀ + n))) :
    (∑ i ∈ 𝒦            n, f (x₀ + ↑(i + 1))) ≤ ∫ x in x₀..x₀ + n, f x := by

  cases n with simp only [𝕖           , 𝓗           , CharP.cast_eq_zero, add_zero,
      lt_self_iff_false, not_false_eq_true,
    Ioc_eq_empty, 𝕦                , 𝕖           , 𝓗           , 𝔣               ,
    intervalIntegral.integral_same, le_refl] at hf ⊢
  | succ n =>
  have : 𝒦            (n + 1) = {0} ∪ 𝒻          1 (n + 1) := by
    ext i ; by_cases hi : i = 0 <;> simp [hi] ; omega
  simp only [this, 𝔶                     , 𝓬             , nonpos_iff_eq_zero, one_ne_zero,
    lt_add_iff_pos_left, add_pos_iff, zero_lt_one, or_true, and_true, not_false_eq_true,
    𝕥                , CharP.cast_eq_zero, zero_add, ge_iff_le]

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

  simp only [𝕖           , 𝓗           , intervalIntegral.integral_comp_add_left] at l3
  convert! _root_.add_le_add l1 l3

  have := @intervalIntegral.integral_comp_mul_add ℝ _ _ 1 (n + 1) 1 f one_ne_zero x₀
  rw [intervalIntegral.integral_add_adjacent_intervals]
  · exact l4
  · apply IntegrableOn.intervalIntegrable
    simp only [add_le_add_iff_left, le_add_iff_nonneg_left, 𝓋              , uIcc_of_le]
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

  have l3 (x) (hx : 0 < x) : HasDerivAt 𝒜        x⁻¹ x := by apply 𝔗                   (by linarith)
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

  apply Real.tsum_le_of_sum_range_le (fun n => by positivity) ; intro n
  convert_to! ∑ i ∈ 𝒦            n, ‖f i‖ * ggg i ≤ _
  · congr ; ext i
    by_cases hi : i = 0
    · simp [hi, hf0]
    · simp only [gg, hi, ↓reduceIte, ggg]
      field_simp

  apply cancel_main' (fun _ => norm_nonneg _) (by simp [hf0]) l1 hf l2 n |>.trans
  gcongr ; simp only [cumsum, gg_of_hh l0, one_div, mul_inv_rev, ggg]

  by_cases hn : n = 0
  · simp only [hn, 𝕦                , 𝔣               ] ; positivity
  replace hn : 0 < n := by omega
  have : 𝒦            n = {0} ∪ 𝒻          1 n := by
    ext i ; simp ; by_cases hi : i = 0 <;> simp [hi, hn] ; omega
  simp only [this, 𝔶                     , 𝓬             , nonpos_iff_eq_zero, one_ne_zero,
    false_and, not_false_eq_true, 𝕥                , ↓reduceIte, add_le_add_iff_left, ge_iff_le]
  convert_to! ∑ x_1 ∈ 𝒻          1 n, x⁻¹ * hh (π⁻¹ * 2⁻¹) (↑x_1 / x) ≤ _
  · apply 𝒪                rfl (fun i hi => ?_)
    simp at hi
    have : i ≠ 0 := by omega
    simp [this]
  simp_rw [ļ                          , add_comm 1]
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
    intro n ; refine 𝒰                 (fun i _ => ?_) |>.trans (hf n)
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
    simp only [W21.norm, mul_inv_rev, one_div, Ġ               , RCLike.norm_natCast]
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
    (hG' : 𝓩        G (fun s ↦ LSeries f s - A / (s - 1)) {s | 1 < s.re}) :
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
  simp only [dist_zero_right, 𝓍               , abs_eq_self.mpr W21.norm_nonneg] at hRψ key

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
    simp only [Real.fourier_eq', neg_mul, RCLike.inner_apply', conj_trivial, ofReal_neg,
      ofReal_mul, ofReal_ofNat, Pi.sub_apply, smul_eq_mul, mul_sub]
    apply integral_sub
    · apply ψ.hf.bdd_mul (c := 1) l1 ; simp [𝓻               ]
    · apply (Ψ R : W21) |>.hf |>.bdd_mul (c := 1) l1
      simp [𝓻               ]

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
    (hG' : 𝓩        G (fun s ↦ LSeries f s - A / (s - 1)) {s | 1 < s.re}) :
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
  Real.tendsto_exp_atBot <| comp_exp_support0 hplus

lemma comp_exp_support2 {Ψ : ℝ → ℂ} (hsupp : HasCompactSupport Ψ) :
    ∀ᶠ (x : ℝ) in atTop, (Ψ ∘ rexp) x = 0 := by
  simp only [hasCompactSupport_iff_eventuallyEq, coclosedCompact_eq_cocompact,
    cocompact_eq_atBot_atTop] at hsupp
  exact 𝕊                      hsupp.2

theorem comp_exp_support {Ψ : ℝ → ℂ} (hsupp : HasCompactSupport Ψ)
    (hplus : closure (𝒵                Ψ) ⊆ Ioi 0) : HasCompactSupport (Ψ ∘ rexp) := by
  simp only [hasCompactSupport_iff_eventuallyEq, coclosedCompact_eq_cocompact,
    cocompact_eq_atBot_atTop]
  exact ⟨comp_exp_support1 hplus, comp_exp_support2 hsupp⟩

lemma wiener_ikehara_smooth_aux (l0 : Continuous Ψ) (hsupp : HasCompactSupport Ψ)
    (hplus : closure (𝒵                Ψ) ⊆ Ioi 0) (x : ℝ) (hx : 0 < x) :
    ∫ (u : ℝ) in Ioi (-𝒜        x), ↑(rexp u) * Ψ (rexp u) = ∫ (y : ℝ) in Ioi (1 / x), Ψ y := by

  have l1 : ContinuousOn rexp (Ici (-𝒜        x)) := by fun_prop
  have l2 : Tendsto rexp atTop atTop := 𝕊                     
  have l3 t (_ : t ∈ Ioi (-log x)) : HasDerivWithinAt rexp (rexp t) (Ioi t) t :=
    (Real.hasDerivAt_exp t).hasDerivWithinAt
  have l4 : ContinuousOn Ψ (rexp '' Ioi (-𝒜        x)) := by fun_prop
  have l5 : IntegrableOn Ψ (rexp '' Ici (-𝒜        x)) volume :=
    (l0.integrable_of_hasCompactSupport hsupp).integrableOn
  have l6 : IntegrableOn (fun x ↦ rexp x • (Ψ ∘ rexp) x) (Ici (-𝒜        x)) volume := by
    refine (Continuous.integrable_of_hasCompactSupport (by fun_prop) ?_).integrableOn
    change HasCompactSupport (rexp • (Ψ ∘ rexp))
    exact (comp_exp_support hsupp hplus).smul_left
  have := 𝖟                                          l1 l2 l3 l4 l5 l6
  simpa [Real.exp_neg, 𝕆            hx] using this

theorem wiener_ikehara_smooth_sub (h1 : Integrable Ψ)
    (hplus : closure (𝒵                Ψ) ⊆ Ioi 0) :
    Tendsto (fun x ↦ (↑A * ∫ (y : ℝ) in Ioi x⁻¹, Ψ y) - ↑A * ∫ (y : ℝ) in Ioi 0, Ψ y)
      atTop (𝓝 0) := by

  obtain ⟨ε, hε, hh⟩ := Metric.eventually_nhds_iff.mp <| comp_exp_support0 hplus
  apply tendsto_nhds_of_eventually_eq ; filter_upwards [eventually_gt_atTop ε⁻¹] with x hxε

  have l1 : Integrable (indicator (Ioi x⁻¹) (fun x : ℝ => Ψ x)) := h1.indicator measurableSet_Ioi
  have l2 : Integrable (indicator (Ioi 0) (fun x : ℝ => Ψ x)) := h1.indicator measurableSet_Ioi

  simp_rw [← 𝖝                                measurableSet_Ioi, ← mul_sub, ← integral_sub l1 l2]
  simp only [mul_eq_zero, ofReal_eq_zero]
  right
  apply 𝖞                                   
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
    (hG' : 𝓩        G (fun s ↦ LSeries f s - A / (s - 1)) {s | 1 < s.re})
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
    rw [𝕆            hy]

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
    rw [Ā                                         ]
    exact wiener_ikehara_smooth_aux hsmooth.continuous hsupp hplus x hx

  have l4 : Tendsto (fun x => (↑A * ∫ (y : ℝ) in Ioi x⁻¹, Ψ y) - ↑A * ∫ (y : ℝ) in Ioi 0, Ψ y)
      atTop (𝓝 0) := by
    exact wiener_ikehara_smooth_sub (hsmooth.continuous.integrable_of_hasCompactSupport hsupp) hplus

  simpa [tsum_div_const] using (key.congr' <| EventuallyEq.sub l2 l3) |>.add l4



lemma wiener_ikehara_smooth' (hf : ∀ (σ' : ℝ), 1 < σ' → Summable (nterm f σ')) (hcheby : cheby f)
    (hG : ContinuousOn G {s | 1 ≤ s.re})
    (hG' : 𝓩        G (fun s ↦ LSeries f s - A / (s - 1)) {s | 1 < s.re})
    (hsmooth : ContDiff ℝ ∞ Ψ) (hsupp : HasCompactSupport Ψ)
    (hplus : closure (𝒵                Ψ) ⊆ Set.Ioi 0) :
    Tendsto (fun x : ℝ ↦ (∑' n, f n * Ψ (n / x)) / x) atTop (nhds (A * ∫ y in Set.Ioi 0, Ψ y)) :=
  tendsto_sub_nhds_zero_iff.mp <| wiener_ikehara_smooth hf hcheby hG hG' hsmooth hsupp hplus

local instance {E : Type*} : Coe (E → ℝ) (E → ℂ) := ⟨fun f n => f n⟩

lemma wiener_ikehara_smooth_real {f : ℕ → ℝ} {Ψ : ℝ → ℝ}
    (hf : ∀ (σ' : ℝ), 1 < σ' → Summable (nterm f σ'))
    (hcheby : cheby f) (hG : ContinuousOn G {s | 1 ≤ s.re})
    (hG' : 𝓩        G (fun s ↦ LSeries f s - A / (s - 1)) {s | 1 < s.re})
    (hsmooth : ContDiff ℝ ∞ Ψ) (hsupp : HasCompactSupport Ψ)
    (hplus : closure (𝒵                Ψ) ⊆ Set.Ioi 0) :
    Tendsto (fun x : ℝ ↦ (∑' n, f n * Ψ (n / x)) / x) atTop (nhds (A * ∫ y in Set.Ioi 0, Ψ y)) := by

  let Ψ' := ofReal ∘ Ψ
  have l1 : ContDiff ℝ ∞ Ψ' := contDiff_ofReal.comp hsmooth
  have l2 : HasCompactSupport Ψ' := hsupp.comp_left rfl
  have l3 : closure (𝒵                Ψ') ⊆ Ioi 0 := by rwa [đ                       ] ; simp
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
  unfold ĕ                        
  simp only [Đ                   ] ; apply Finite.inter_of_right ; rw [finite_iff_bddAbove]
  exact ⟨𝔑        (M * x), fun i hi => by simpa using Nat.ceil_mono ((div_le_iff₀ hx).mp (hM hi))⟩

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
  have l1 (i : ℕ) (hi : i ∉ 𝒦            ⌈b * x⌉₊) : f i * indicator (Ico a b) 1 (i / x) = 0 := by
    simp_all [le_div_iff₀ hx]
  have l2 (i : ℕ) (_ : i ∈ 𝒦            ⌈b * x⌉₊) : f i * indicator (Ico a b) 1 (i / x) ≤ |f i| := by
    rw [abs_eq_self.mpr (hpos _)]
    convert_to _ ≤ f i * 1
    · ring
    apply mul_le_mul_of_nonneg_left ?_ (hpos _)
    by_cases hi : (i / x) ∈ (Ico a b) <;> simp [hi]
  rw [tsum_eq_sum l1, div_le_iff₀ hx, mul_assoc, mul_assoc]
  apply 𝒰                 l2 |>.trans
  have := hcheby ⌈b * x⌉₊ ; simp only [norm_real, norm_eq_abs] at this ; apply this.trans
  have : 0 ≤ C := by have := hcheby 1 ; simp only [cumsum, 𝕯               , norm_real,
    𝕎                   , 𝓗           , mul_one] at this ; exact (abs_nonneg _).trans this
  refine mul_le_mul_of_nonneg_left ?_ this
  apply (𝕮                   (by positivity)).le.trans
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
  · simp only [𝖔           , dist_zero_right, 𝓍               ] at hx2 ⊢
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
  · simp only [𝖔           , dist_zero_right, norm_eq_abs] at hx2 ⊢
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
    (hG' : 𝓩        G (fun s ↦ LSeries f s - A / (s - 1)) {s | 1 < s.re}) (ha : 0 < a) (hb : a ≤ b) :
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
  rw [le_div_iff₀ hx, 𝓼          ]

lemma mem_Ico_iff_div (hx : 0 < x) : n ∈ 𝒻          ⌈a * x⌉₊ ⌈b * x⌉₊ ↔ n / x ∈ Ico a b := by
  rw [𝓬             , mem_Ico, ceil_mul_le_iff hx, lt_ceil_mul_iff hx]

lemma tsum_indicator {f : ℕ → ℝ} (hx : 0 < x) :
    ∑' n, f n * (indicator (Ico a b) 1 (n / x)) = ∑ n ∈ 𝒻          ⌈a * x⌉₊ ⌈b * x⌉₊, f n := by
  have l1 : ∀ n ∉ 𝒻          ⌈a * x⌉₊ ⌈b * x⌉₊, f n * indicator (Ico a b) 1 (↑n / x) = 0 := by
    simp [mem_Ico_iff_div hx] ; tauto
  rw [tsum_eq_sum l1] ; apply 𝒪                rfl ; simp only [mem_Ico_iff_div hx] ; intro n hn ; simp [hn]

lemma WienerIkeharaInterval_discrete {f : ℕ → ℝ} (hpos : 0 ≤ f) (hf : ∀ (σ' : ℝ), 1 < σ' → Summable (nterm f σ'))
    (hcheby : cheby f) (hG : ContinuousOn G {s | 1 ≤ s.re})
    (hG' : 𝓩        G (fun s ↦ LSeries f s - A / (s - 1)) {s | 1 < s.re}) (ha : 0 < a) (hb : a ≤ b) :
    Tendsto (fun x : ℝ ↦ (∑ n ∈ 𝒻          ⌈a * x⌉₊ ⌈b * x⌉₊, f n) / x) atTop (nhds (A * (b - a))) := by
  apply (WienerIkeharaInterval hpos hf hcheby hG hG' ha hb).congr'
  filter_upwards [eventually_gt_atTop 0] with x hx
  rw [tsum_indicator hx]

lemma WienerIkeharaInterval_discrete' {f : ℕ → ℝ} (hpos : 0 ≤ f) (hf : ∀ (σ' : ℝ), 1 < σ' → Summable (nterm f σ'))
    (hcheby : cheby f) (hG : ContinuousOn G {s | 1 ≤ s.re})
    (hG' : 𝓩        G (fun s ↦ LSeries f s - A / (s - 1)) {s | 1 < s.re}) (ha : 0 < a) (hb : a ≤ b) :
    Tendsto (fun N : ℕ ↦ (∑ n ∈ 𝒻          ⌈a * N⌉₊ ⌈b * N⌉₊, f n) / N) atTop (nhds (A * (b - a))) :=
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
    simp only [Nat.cast_pos, 𝓸                  ] ; rintro rfl ; simp [zero_lt_one.not_ge] at h2
  have l5 : 0 ≤ ε * ↑N := by positivity
  have l6 : ε * N ≤ δ / 2 * N := mul_le_mul h1.le le_rfl (by positivity) (by positivity)
  simp only [dist_zero_right, norm_div, RCLike.norm_natCast, div_lt_iff₀ l3, gt_iff_lt]
  convert (𝕮                   l5).trans_le (add_le_add l6 h2) using 1 ; ring

noncomputable def S (f : ℕ → 𝕜) (ε : ℝ) (N : ℕ) : 𝕜 := (∑ n ∈ 𝒻          ⌈ε * N⌉₊ N, f n) / N

lemma S_sub_S {f : ℕ → 𝕜} {ε : ℝ} {N : ℕ} (hε : ε ≤ 1) : S f 0 N - S f ε N = cumsum f ⌈ε * N⌉₊ / N := by
  have hceilN : ⌈ε * N⌉₊ ≤ N := by
    simp only [𝓼          ]
    exact mul_le_of_le_one_left N.cast_nonneg hε
  have r1 : 𝒦            N = 𝒦            ⌈ε * N⌉₊ ∪ 𝒻          ⌈ε * N⌉₊ N := by
    ext n
    simp only [𝒿               , Ň               , 𝓬             ]
    omega
  have r2 : Disjoint (𝒦            ⌈ε * N⌉₊) (𝒻          ⌈ε * N⌉₊ N) := by
    rw [ľ                  ] ; apply 𝔖                                  
  simp [S, r1, Į                r2, cumsum, add_div]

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
      norm_of_nonneg r2, Real.norm_natCast] at r1 ⊢
    apply div_le_div_of_nonneg_right r1 (by positivity)
  simpa [← S_sub_S h2.2] using! l2.trans_lt h1

theorem WienerIkeharaTheorem' {f : ℕ → ℝ} (hpos : 0 ≤ f)
    (hf : ∀ (σ' : ℝ), 1 < σ' → Summable (nterm f σ'))
    (hcheby : cheby f) (hG : ContinuousOn G {s | 1 ≤ s.re})
    (hG' : 𝓩        G (fun s ↦ LSeries f s - A / (s - 1)) {s | 1 < s.re}) :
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
    simp only [F, this, vonMangoldt.residueClass, 𝖊              , 𝓗           , inv_one, one_div, sub_left_inj]
    apply LSeries_congr
    intro n _
    simp only [ofReal_inj, indicator_apply_eq_self, mem_setOf_eq]
    exact fun hn ↦ absurd (Subsingleton.eq_one _) hn
  have l3 : ContinuousOn F {s | 1 ≤ s.re} := vonMangoldt.continuousOn_LFunctionResidueClassAux 1
  have l4 : cheby Λ := vonMangoldt_cheby
  have l5 (σ' : ℝ) (hσ' : 1 < σ') : Summable (nterm Λ σ') := by
    simpa only [← nterm_eq_norm_term] using (@𝖃                                              σ' hσ').norm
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
    rw [← 𝔎                    _ _ this, ← Nat.Iio_eq_range, Iic_erase]
    exact add_div _ _ _

  rw [this, ← add_zero 1]
  apply Tendsto.add WeakPNT
  convert squeeze_zero (f := fun N ↦ Λ N / N) (g := fun N ↦ log N / N) (t₀ := atTop) ?_ ?_ ?_
  · intro N
    exact div_nonneg vonMangoldt_nonneg (cast_nonneg N)
  · intro N
    exact div_le_div_of_nonneg_right vonMangoldt_le_log (cast_nonneg N)
  have := Real.tendsto_pow_log_div_pow_atTop 1 1 Real.zero_lt_one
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
        𝖄               ]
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
      linarith [𝔔                    b]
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

namespace Erdos884

/-- `Real.sqrt_le_self` does not exist in Mathlib (only `Nat.sqrt_le_self`).
Reconstructed here from `Real.sqrt_le_left : 0 ≤ y → (√x ≤ y ↔ x ≤ y ^ 2)`. -/
theorem _root_.Real.sqrt_le_self (x : ℝ) (hx : 1 ≤ x) : 𝒱         x ≤ x :=
  (Real.sqrt_le_left (by linarith)).2 (by nlinarith)

section

/- ### Vendored from PrimeNumberTheoremAnd/Mathlib/NumberTheory/Sieve/AuxResults.lean -/
/-
Copyright (c) 2023 Arend Mellendijk. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Arend Mellendijk

! This file was ported from Lean 3 source module aux_results
-/

noncomputable section

open scoped BigOperators ArithmeticFunction ArithmeticFunction.Moebius ArithmeticFunction.omega

open Nat ArithmeticFunction Finset


namespace ArithmeticFunction.IsMultiplicative
open _root_.ArithmeticFunction.IsMultiplicative

variable {R : Type*}

end ArithmeticFunction.IsMultiplicative

namespace Aux
theorem _root_.Aux.sum_over_dvd_ite {α : Type _} [Ring α] {P : ℕ} (hP : P ≠ 0) {n : ℕ} (hn : n ∣ P)
    {f : ℕ → α} : ∑ d ∈ n.divisors, f d = ∑ d ∈ P.divisors, if d ∣ n then f d else 0 :=
  by
  rw [←𝓃                , 𝓳                              hP hn]

theorem _root_.Aux.ite_sum_zero {p : Prop} [Decidable p] (s : Finset ℕ) (f : ℕ → ℝ) :
    (if p then (∑ x ∈ s, f x) else 0) = ∑ x ∈ s, if p then f x else 0 := by
  split_ifs <;> simp

theorem _root_.Aux.conv_lambda_sq_larger_sum (f : ℕ → ℕ → ℕ → ℝ) (n : ℕ) :
    (∑ d ∈ n.divisors,
        ∑ d1 ∈ d.divisors,
          ∑ d2 ∈ d.divisors, if d = Nat.lcm d1 d2 then f d1 d2 d else 0) =
      ∑ d ∈ n.divisors,
        ∑ d1 ∈ n.divisors,
          ∑ d2 ∈ n.divisors, if d = Nat.lcm d1 d2 then f d1 d2 d else 0 := by
  apply sum_congr rfl; intro d hd
  rw [mem_divisors] at hd
  simp_rw [←𝓳                              hd.2 hd.1, sum_filter, ←ite_and, ite_sum_zero,
    ←ite_and]
  congr with d1
  congr with d2
  congr
  rw [eq_iff_iff]
  refine ⟨fun ⟨_, _, h⟩ ↦ h, ?_⟩
  rintro rfl
  exact ⟨Nat.dvd_lcm_left d1 d2, Nat.dvd_lcm_right d1 d2, rfl⟩

theorem _root_.Aux.moebius_inv_dvd_lower_bound (l m : ℕ) (hm : Squarefree m) :
    (∑ d ∈ m.divisors, if l ∣ d then (μ d:ℤ) else 0) = if l = m then (μ l:ℤ) else 0 := by
  have hm_pos : 0 < m := 𝓘                  hm.ne_zero
  revert hm
  revert m
  apply (𝕽                                                   
    {n | Squarefree n} (fun _ _ => Squarefree.squarefree_of_dvd)).mpr
  intro m hm_pos hm
  rw [sum_divisorsAntidiagonal' (f:= fun x y => μ x • if l=y then μ l else 0)]--
  by_cases hl : l ∣ m
  · rw [if_pos hl, sum_eq_single l]
    · have hmul : m / l * l = m := 𝓎                  hl
      rw [if_pos rfl, smul_eq_mul, ←isMultiplicative_moebius.map_mul_of_coprime,
        hmul]

      apply coprime_of_squarefree_mul; rw [hmul]; exact hm
    · intro d _ hdl; rw [if_neg hdl.symm, smul_zero]
    · intro h; rw[mem_divisors] at h; exfalso; exact h ⟨hl, (𝕔            hm_pos).symm⟩
  · rw [if_neg hl, sum_eq_zero]; intro d hd
    rw [if_neg, smul_zero]
    by_contra h; rw [←h] at hd; exact hl (dvd_of_mem_divisors hd)


theorem _root_.Aux.moebius_inv_dvd_lower_bound' {P : ℕ} (hP : Squarefree P) (l m : ℕ) (hm : m ∣ P) :
    (∑ d ∈ P.divisors, if l ∣ d ∧ d ∣ m then μ d else 0) = if l = m then μ l else 0 := by
  rw [←Aux.moebius_inv_dvd_lower_bound _ _ (Squarefree.squarefree_of_dvd hm hP),
    Aux.sum_over_dvd_ite hP.ne_zero hm]
  simp_rw[ite_and, ←sum_filter, filter_comm]

theorem _root_.Aux.moebius_inv_dvd_lower_bound_real {P : ℕ} (hP : Squarefree P) (l m : ℕ) (hm : m ∣ P) :
    (∑ d ∈ P.divisors, if l ∣ d ∧ d ∣ m then (μ d : ℝ) else 0) =
      if l = m then (μ l : ℝ) else 0 := by
  norm_cast
  apply Aux.moebius_inv_dvd_lower_bound' hP l m hm

theorem _root_.Aux.multiplicative_zero_of_zero_dvd (f : ArithmeticFunction ℝ) (h_mult : IsMultiplicative f)
    {m n : ℕ} (h_sq : Squarefree n) (hmn : m ∣ n) (h_zero : f m = 0) : f n = 0 := by
  rcases hmn with ⟨k, rfl⟩
  simp only [MulZeroClass.zero_mul,
    h_mult.map_mul_of_coprime (coprime_of_squarefree_mul h_sq), h_zero]

theorem _root_.Aux.div_mult_of_dvd_squarefree (f : ArithmeticFunction ℝ) (h_mult : IsMultiplicative f)
    (l d : ℕ) (hdl : d ∣ l) (hl : Squarefree l) (hd : f d ≠ 0) : f l / f d = f (l / d) := by
  apply div_eq_of_eq_mul hd
  rw [← h_mult.right, 𝓎                  hdl]
  apply coprime_of_squarefree_mul
  convert hl
  exact 𝓎                  hdl

theorem _root_.Aux.inv_sub_antitoneOn_gt
    {R : Type*} [Field R] [LinearOrder R] [IsStrictOrderedRing R] (c : R) :
    AntitoneOn (fun x:R ↦ (x-c)⁻¹) (Set.Ioi c) := by
  refine antitoneOn_iff_forall_lt.mpr ?_
  intro a ha b hb hab
  rw [Set.mem_Ioi] at ha hb
  gcongr

theorem _root_.Aux.inv_sub_antitoneOn_Icc
    {R : Type*} [Field R] [LinearOrder R] [IsStrictOrderedRing R]
    (a b c : R) (ha : c < a) :
    AntitoneOn (fun x ↦ (x-c)⁻¹) (Set.Icc a b) := by
  by_cases hab : a ≤ b
  · exact Aux.inv_sub_antitoneOn_gt c |>.mono <| (Set.Icc_subset_Ioi_iff hab).mpr ha
  · simp [hab, Set.Subsingleton.antitoneOn]

theorem _root_.Aux.inv_antitoneOn_Icc {R : Type*} [Field R] [LinearOrder R] [IsStrictOrderedRing R]
    (a b : R) (ha : 0 < a) :
    AntitoneOn (fun x ↦ x⁻¹) (Set.Icc a b) := by
  convert Aux.inv_sub_antitoneOn_Icc a b 0 ha; ring

theorem _root_.Aux.log_add_one_le_sum_inv (n : ℕ) :
    𝒜        ↑(n+1) ≤ ∑ d ∈ 𝒢          1 n, (d:ℝ)⁻¹ := by
  calc _ = ∫ x in (1)..↑(n+1), x⁻¹ := ?_
       _ = ∫ x in (1:ℕ)..↑(n+1), x⁻¹ := ?_
       _ ≤ _ := ?_
  · rw[integral_inv (by simp[(show ¬ (1:ℝ) ≤ 0 by norm_num)] )]; congr; ring
  · congr; norm_num
  · apply AntitoneOn.integral_le_sum_Ico (by norm_num)
    apply Aux.inv_antitoneOn_Icc
    norm_num

theorem _root_.Aux.log_le_sum_inv (y : ℝ) (hy : 1 ≤ y) :
    𝒜        y ≤ ∑ d ∈ 𝒢          1 (⌊y⌋₊), (d:ℝ)⁻¹ := by
  calc _ ≤ 𝒜        ↑(𝓱         y + 1) := ?_
       _ ≤ _ := ?_
  · gcongr
    apply (le_ceil y).trans
    norm_cast
    exact ceil_le_floor_add_one y
  · apply Aux.log_add_one_le_sum_inv

-- Lemma 3.1 in Heath-Brown's notes
end Aux

/- ### Vendored from PrimeNumberTheoremAnd/Mathlib/NumberTheory/Sieve/Basic.lean -/
/-
Copyright (c) 2023 Arend Mellendijk. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Arend Mellendijk

! This file was ported from Lean 3 source module sieve
-/



noncomputable section

open scoped BigOperators ArithmeticFunction ArithmeticFunction.Moebius

open Finset Real Nat Aux BoundingSieve

namespace SelbergSieve
open _root_.SelbergSieve

variable (s : BoundingSieve)

-- S = ∑_{l|P, l≤√y} g(l)
-- Used in statement of the simple form of the selberg bound
def _root_.SelbergSieve.selbergTerms : ArithmeticFunction ℝ :=
  s.nu.pmul (.prodPrimeFactors fun p =>  1 / (1 - s.nu p))


theorem _root_.SelbergSieve.selbergTerms_apply (d : ℕ) :
    (SelbergSieve.selbergTerms s) d = s.nu d * ∏ p ∈ d.primeFactors, 1/(1 - s.nu p) := by
  unfold SelbergSieve.selbergTerms
  by_cases h : d=0
  · rw [h]; simp
  rw [𝖀                            , 𝒸                                         h]

section UpperBoundSieve

structure _root_.SelbergSieve.UpperBoundSieve where mk ::
  μPlus : ℕ → ℝ
  hμPlus : IsUpperMoebius μPlus

instance _root_.SelbergSieve.ubToμPlus : CoeFun UpperBoundSieve fun _ => ℕ → ℝ where coe ub := ub.μPlus

def _root_.SelbergSieve.IsLowerMoebius (μMinus : ℕ → ℝ) : Prop :=
  ∀ n : ℕ, ∑ d ∈ n.divisors, μMinus d ≤ (if n=1 then 1 else 0)

structure _root_.SelbergSieve.LowerBoundSieve where mk ::
  μMinus : ℕ → ℝ
  hμMinus : IsLowerMoebius μMinus

instance _root_.SelbergSieve.lbToμMinus : CoeFun LowerBoundSieve fun _ => ℕ → ℝ where coe lb := lb.μMinus

end UpperBoundSieve

section SieveLemmas

def _root_.SelbergSieve.delta (n : ℕ) : ℝ := if n=1 then 1 else 0


-- Unused ?
-- Facts about g
theorem _root_.SelbergSieve.selbergTerms_pos (l : ℕ) (hl : l ∣ s.prodPrimes) : 0 < (SelbergSieve.selbergTerms s) l := by
  rw [SelbergSieve.selbergTerms_apply]
  apply mul_pos
  · exact nu_pos_of_dvd_prodPrimes hl
  apply prod_pos
  intro p hp
  rw [one_div_pos]
  have hp_prime : p.Prime := prime_of_mem_primeFactors hp
  have hp_dvd : p ∣ s.prodPrimes := (𝓛                           hp).trans hl
  linarith only [s.nu_lt_one_of_prime p hp_prime hp_dvd]

theorem _root_.SelbergSieve.selbergTerms_mult : 𝓖                                   (SelbergSieve.selbergTerms s) := by
  unfold SelbergSieve.selbergTerms
  arith_mult

theorem _root_.SelbergSieve.one_div_selbergTerms_eq_conv_moebius_nu (l : ℕ) (hl : Squarefree l)
    (hnu_nonzero : s.nu l ≠ 0) : 1 / (SelbergSieve.selbergTerms s) l = ∑ d ∈ l.divisors, (μ <| l / d) * (s.nu d)⁻¹ :=
  by
  rw [SelbergSieve.selbergTerms_apply]
  simp only [one_div, prod_inv_distrib, mul_inv, inv_inv]
  rw [(s.nu_mult).prodPrimeFactors_one_sub_of_squarefree _ hl]
  rw [mul_sum]
  apply symm
  rw [← 𝔬                             fun d e : ℕ => ↑(μ d) * (s.nu e)⁻¹]
  rw [𝔮                            fun d e : ℕ => ↑(μ d) * (s.nu e)⁻¹]
  apply sum_congr rfl; intro d hd
  have hd_dvd : d ∣ l := dvd_of_mem_divisors hd
  rw [←Aux.div_mult_of_dvd_squarefree s.nu s.nu_mult l d (dvd_of_mem_divisors hd) hl, inv_div]
  · ring
  revert hnu_nonzero; contrapose!
  exact Aux.multiplicative_zero_of_zero_dvd s.nu s.nu_mult hl hd_dvd

theorem _root_.SelbergSieve.nu_eq_conv_one_div_selbergTerms (d : ℕ) (hdP : d ∣ s.prodPrimes) :
    (s.nu d)⁻¹ = ∑ l ∈ divisors s.prodPrimes, if l ∣ d then 1 / (SelbergSieve.selbergTerms s) l else 0 := by
  apply symm
  rw [←sum_filter, 𝓳                              prodPrimes_ne_zero hdP]
  have hd_pos : 0 < d := 𝓘                  <| ne_zero_of_dvd_ne_zero prodPrimes_ne_zero hdP
  revert hdP; revert d
  apply (𝕾                                                   _ (fun _ _ => Nat.dvd_trans)).mpr
  intro l _ hlP
  rw [sum_divisorsAntidiagonal' (f:=fun x y => (μ <| x) * (s.nu y)⁻¹) (n:=l)]
  apply symm
  exact one_div_selbergTerms_eq_conv_moebius_nu _ l
    (Squarefree.squarefree_of_dvd hlP s.prodPrimes_squarefree)
    (_root_.ne_of_gt <| nu_pos_of_dvd_prodPrimes hlP)

theorem _root_.SelbergSieve.conv_selbergTerms_eq_selbergTerms_mul_nu {d : ℕ} (hd : d ∣ s.prodPrimes) :
    (∑ l ∈ divisors s.prodPrimes, if l ∣ d then (SelbergSieve.selbergTerms s) l else 0) = (SelbergSieve.selbergTerms s) d * (s.nu d)⁻¹ := by
  calc
    (∑ l ∈ divisors s.prodPrimes, if l ∣ d then (SelbergSieve.selbergTerms s) l else 0) =
        ∑ l ∈ divisors s.prodPrimes, if l ∣ d then (SelbergSieve.selbergTerms s) (d / l) else 0 := by
      rw [← Aux.sum_over_dvd_ite prodPrimes_ne_zero hd,
        ← 𝔮                            fun x _ => (SelbergSieve.selbergTerms s) x,
        𝔬                             fun x _ => (SelbergSieve.selbergTerms s) x, Aux.sum_over_dvd_ite prodPrimes_ne_zero hd]
    _ = (SelbergSieve.selbergTerms s) d * ∑ l ∈ divisors s.prodPrimes, if l ∣ d then 1 / (SelbergSieve.selbergTerms s) l else 0 := by
      rw [mul_sum]; apply sum_congr rfl; intro l hl
      rw [mul_ite_zero]; apply if_ctx_congr Iff.rfl _ (fun _ => rfl); intro h
      rw [← Aux.div_mult_of_dvd_squarefree (SelbergSieve.selbergTerms s) (SelbergSieve.selbergTerms_mult s) d l h]
      · ring
      · apply Squarefree.squarefree_of_dvd hd s.prodPrimes_squarefree
      · apply _root_.ne_of_gt; rw [mem_divisors] at hl; apply SelbergSieve.selbergTerms_pos; exact hl.left
    _ = (SelbergSieve.selbergTerms s) d * (s.nu d)⁻¹ := by rw [← nu_eq_conv_one_div_selbergTerms s d hd]

theorem _root_.SelbergSieve.siftedSum_le_mainSum_errSum_of_UpperBoundSieve (μPlus : UpperBoundSieve) :
    siftedSum (s := s) ≤ s.totalMass * mainSum (s := s) μPlus + errSum (s := s) μPlus := by
  apply siftedSum_le_mainSum_errSum_of_upperMoebius _ μPlus.hμPlus

end SieveLemmas

-- Results about Lambda Squared Sieves
section LambdaSquared

def _root_.SelbergSieve.lambdaSquared (weights : ℕ → ℝ) : ℕ → ℝ := fun d =>
  ∑ d1 ∈ d.divisors, ∑ d2 ∈ d.divisors,
    if d = Nat.lcm d1 d2 then weights d1 * weights d2 else 0

private theorem _root_.SelbergSieve.lambdaSquared_eq_zero_of_support_wlog {w : ℕ → ℝ} {y : ℝ}
    (hw : ∀ (d : ℕ), ¬d ^ 2 ≤ y → w d = 0)
    {d : ℕ} (hd : ¬↑d ≤ y) (d1 : ℕ) (d2 : ℕ) (h : d = Nat.lcm d1 d2) (hle : d1 ≤ d2) :
    w d1 * w d2 = 0 := by
  rw [hw d2, mul_zero]
  by_contra hyp; apply hd
  apply le_trans _ hyp
  norm_cast
  calc _ ≤ (d1.lcm d2) := by rw [h]
      _ ≤ (d1*d2) := 𝔍               _ _
      _ ≤ _       := ?_
  · rw [sq]; gcongr

theorem _root_.SelbergSieve.lambdaSquared_eq_zero_of_support (w : ℕ → ℝ) (y : ℝ)
    (hw : ∀ d : ℕ, ¬d ^ 2 ≤ y → w d = 0) (d : ℕ) (hd : ¬d ≤ y) :
    SelbergSieve.lambdaSquared w d = 0 := by
  dsimp only [SelbergSieve.lambdaSquared]
  by_cases hy : 0 ≤ y
  swap
  · push Not at hd hy
    have : ∀ d' : ℕ, w d' = 0 := by
      intro d'; apply hw
      have : (0:ℝ) ≤ (d') ^ 2 := by norm_num
      linarith
    apply sum_eq_zero; intro d1 _
    apply sum_eq_zero; intro d2 _
    rw [this d1, this d2]
    simp only [mul_zero, ite_self]
  apply sum_eq_zero; intro d1 _
  apply sum_eq_zero; intro d2 _
  split_ifs with h
  swap
  · rfl
  rcases Nat.le_or_le d1 d2 with hle | hle
  · apply lambdaSquared_eq_zero_of_support_wlog hw hd d1 d2 h hle
  · rw [mul_comm]
    apply lambdaSquared_eq_zero_of_support_wlog hw hd d2 d1
      (Nat.lcm_comm d1 d2 ▸ h) hle

theorem _root_.SelbergSieve.upperMoebius_of_lambda_sq (weights : ℕ → ℝ) (hw : weights 1 = 1) :
    IsUpperMoebius <| SelbergSieve.lambdaSquared weights := by
  dsimp [IsUpperMoebius, SelbergSieve.lambdaSquared]
  intro n
  have h_sq :
    (∑ d ∈ n.divisors, ∑ d1 ∈ d.divisors, ∑ d2 ∈ d.divisors,
      if d = Nat.lcm d1 d2 then weights d1 * weights d2 else 0) =
      (∑ d ∈ n.divisors, weights d) ^ 2 := by
    rw [sq, mul_sum, Aux.conv_lambda_sq_larger_sum _ n, sum_comm]
    apply sum_congr rfl; intro d1 hd1
    rw [sum_mul, sum_comm]
    apply sum_congr rfl; intro d2 hd2
    rw [sum_ite_eq_of_mem']
    · ring
    rw [mem_divisors, 𝖍              ]
    exact ⟨⟨dvd_of_mem_divisors hd1, dvd_of_mem_divisors hd2⟩, (mem_divisors.mp hd1).2⟩
  rw [h_sq]
  split_ifs with hn
  · rw [hn]; simp [hw]
  · apply sq_nonneg

-- set_option quotPrecheck false
-- variable (s : Sieve)

-- local notation3 "ν" => Sieve.nu s
-- local notation3 "P" => Sieve.prodPrimes s
-- local notation3 "a" => Sieve.weights s
-- local notation3 "X" => Sieve.totalMass s
-- local notation3 "R" => Sieve.rem s
-- local notation3 "g" => Sieve.selbergTerms s

theorem _root_.SelbergSieve.lambdaSquared_mainSum_eq_quad_form (w : ℕ → ℝ) :
    mainSum (s := s) (SelbergSieve.lambdaSquared w) =
      ∑ d1 ∈ divisors s.prodPrimes, ∑ d2 ∈ divisors s.prodPrimes,
        s.nu d1 * w d1 * s.nu d2 * w d2 * (s.nu (d1.gcd d2))⁻¹ := by
  dsimp only [mainSum, SelbergSieve.lambdaSquared]
  trans (∑ d ∈ divisors s.prodPrimes, ∑ d1 ∈ divisors d, ∑ d2 ∈ divisors d,
          if d = d1.lcm d2 then w d1 * w d2 * s.nu d else 0)
  · rw [sum_congr rfl]; intro d _
    rw [sum_mul, sum_congr rfl]; intro d1 _
    rw [sum_mul, sum_congr rfl]; intro d2 _
    rw [ite_zero_mul]

  trans (∑ d ∈ divisors s.prodPrimes, ∑ d1 ∈ divisors s.prodPrimes, ∑ d2 ∈ divisors s.prodPrimes,
          if d = d1.lcm d2 then w d1 * w d2 * s.nu d else 0)
  · apply Aux.conv_lambda_sq_larger_sum
  rw [sum_comm, sum_congr rfl]; intro d1 hd1
  rw [sum_comm, sum_congr rfl]; intro d2 hd2
  have h : d1.lcm d2 ∣ s.prodPrimes :=
    𝖍.mpr               ⟨dvd_of_mem_divisors hd1, dvd_of_mem_divisors hd2⟩
  rw [sum_ite_eq_of_mem' (divisors s.prodPrimes) (d1.lcm d2) _ (mem_divisors.mpr ⟨h, prodPrimes_ne_zero⟩)]
  rw [s.nu_mult.map_lcm]
  · ring
  refine _root_.ne_of_gt (nu_pos_of_dvd_prodPrimes ?_)
  trans d1
  · exact 𝒹                d1 d2
  · exact dvd_of_mem_divisors hd1

theorem _root_.SelbergSieve.lambdaSquared_mainSum_eq_diag_quad_form (w : ℕ → ℝ) :
    mainSum (s := s) (SelbergSieve.lambdaSquared w) =
      ∑ l ∈ divisors s.prodPrimes,
        1 / (SelbergSieve.selbergTerms s) l * (∑ d ∈ divisors s.prodPrimes, if l ∣ d then s.nu d * w d else 0) ^ 2 :=
  by
  rw [SelbergSieve.lambdaSquared_mainSum_eq_quad_form s w]
  trans (∑ d1 ∈ divisors s.prodPrimes, ∑ d2 ∈ divisors s.prodPrimes, (∑ l ∈ divisors s.prodPrimes,
          if l ∣ d1.gcd d2 then 1 / (SelbergSieve.selbergTerms s) l * (s.nu d1 * w d1) * (s.nu d2 * w d2) else 0))
  · apply sum_congr rfl; intro d1 hd1; apply sum_congr rfl; intro d2 _
    have hgcd_dvd: d1.gcd d2 ∣ s.prodPrimes := Trans.trans (𝒹                d1 d2) (dvd_of_mem_divisors hd1)
    rw [SelbergSieve.nu_eq_conv_one_div_selbergTerms s _ hgcd_dvd, mul_sum]
    apply sum_congr rfl; intro l _
    rw [mul_ite_zero]; apply if_congr Iff.rfl _ rfl
    ring
  trans (∑ l ∈ divisors s.prodPrimes, ∑ d1 ∈ divisors s.prodPrimes, ∑ d2 ∈ divisors s.prodPrimes,
        if l ∣ Nat.gcd d1 d2 then 1 / SelbergSieve.selbergTerms s l * (s.nu d1 * w d1) * (s.nu d2 * w d2) else 0)
  · apply symm; rw [sum_comm, sum_congr rfl]; intro d1 _
    rw [sum_comm]
  apply sum_congr rfl; intro l _
  rw [sq, sum_mul, mul_sum, sum_congr rfl]; intro d1 _
  rw [mul_sum, mul_sum, sum_congr rfl]; intro d2 _
  rw [ite_zero_mul_ite_zero, mul_ite_zero]
  apply if_congr (Nat.dvd_gcd_iff) _ rfl;
  ring

end LambdaSquared

end SelbergSieve

/- ### Vendored from PrimeNumberTheoremAnd/Mathlib/NumberTheory/Sieve/Selberg.lean -/
/-
Copyright (c) 2023 Arend Mellendijk. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Arend Mellendijk

! This file was ported from Lean 3 source module selberg
-/



/-
# The Selberg Sieve

This file proves `selberg_bound_simple`, the main theorem of the Selberg.
-/


noncomputable section

open scoped BigOperators Classical SelbergSieve ArithmeticFunction.Moebius ArithmeticFunction.omega

open Finset Real Nat SelbergSieve.UpperBoundSieve ArithmeticFunction SelbergSieve BoundingSieve

namespace SelbergSieve

variable (s : SelbergSieve)

@[simp]
def _root_.SelbergSieve.selbergBoundingSum : ℝ :=
  ∑ l ∈ divisors s.prodPrimes, if l ^ 2 ≤ (SelbergSieve.level (self := s)) then (SelbergSieve.selbergTerms (SelbergSieve.toBoundingSieve (self := s))) l else 0


theorem _root_.SelbergSieve.selbergBoundingSum_pos :
    0 < (SelbergSieve.selbergBoundingSum s) := by
  dsimp only [SelbergSieve.selbergBoundingSum]
  rw [← sum_filter]
  apply sum_pos;
  · intro l hl
    rw [mem_filter, mem_divisors] at hl
    · apply SelbergSieve.selbergTerms_pos _ _ (hl.1.1)
  · simp_rw [Ŝ              , mem_filter]; use 1
    constructor
    · apply one_mem_divisors.mpr prodPrimes_ne_zero
    rw [cast_one, one_pow]
    exact s.one_le_level

theorem _root_.SelbergSieve.selbergBoundingSum_ne_zero : (SelbergSieve.selbergBoundingSum s) ≠ 0 := by
  apply _root_.ne_of_gt
  exact s.selbergBoundingSum_pos

theorem _root_.SelbergSieve.selbergBoundingSum_nonneg : 0 ≤ (SelbergSieve.selbergBoundingSum s) := _root_.le_of_lt s.selbergBoundingSum_pos

def _root_.SelbergSieve.selbergWeights : ℕ → ℝ := fun d =>
  if d ∣ s.prodPrimes then
    (s.nu d)⁻¹ * (SelbergSieve.selbergTerms (SelbergSieve.toBoundingSieve (self := s))) d * μ d * (SelbergSieve.selbergBoundingSum s)⁻¹ *
      ∑ m ∈ divisors s.prodPrimes, if (d * m) ^ 2 ≤ (SelbergSieve.level (self := s)) ∧ m.Coprime d then (SelbergSieve.selbergTerms (SelbergSieve.toBoundingSieve (self := s))) m else 0
  else 0

-- This notation traditionally uses λ, which is unavailable in lean

theorem _root_.SelbergSieve.selbergWeights_eq_zero_of_not_dvd {d : ℕ} (hd : ¬ d ∣ s.prodPrimes) :
    (SelbergSieve.selbergWeights s) d = 0 := by
  rw [SelbergSieve.selbergWeights, if_neg hd]

theorem _root_.SelbergSieve.selbergWeights_eq_zero (d : ℕ) (hd : ¬d ^ 2 ≤ (SelbergSieve.level (self := s))) :
    (SelbergSieve.selbergWeights s) d = 0 := by
  dsimp only [SelbergSieve.selbergWeights]
  split_ifs with h
  · rw [mul_eq_zero_of_right _]
    apply Ķ                 
    refine fun m hm => if_neg ?_
    intro hyp
    have : (d^2:ℝ) ≤ (d*m)^2 := by
      norm_cast;
      refine Nat.pow_le_pow_left ?h 2
      exact Nat.le_mul_of_pos_right _ (𝕌                       hm)
    linarith [hyp.1]
  · rfl

theorem _root_.SelbergSieve.selbergWeights_mul_mu_nonneg (d : ℕ) (hdP : d ∣ s.prodPrimes) :
    0 ≤ (SelbergSieve.selbergWeights s) d * μ d := by
  dsimp only [SelbergSieve.selbergWeights]
  rw [if_pos hdP, mul_assoc]
  trans ((μ d :ℝ)^2 * (s.nu d)⁻¹ * (SelbergSieve.selbergTerms (SelbergSieve.toBoundingSieve (self := s))) d * (SelbergSieve.selbergBoundingSum s)⁻¹ * ∑ m ∈ divisors s.prodPrimes,
          if (d * m) ^ 2 ≤ (SelbergSieve.level (self := s)) ∧ Coprime m d then (SelbergSieve.selbergTerms (SelbergSieve.toBoundingSieve (self := s))) m else 0)
  swap
  · apply le_of_eq; ring
  refine mul_nonneg (div_nonneg (mul_nonneg (mul_nonneg ?_ ?_) ?_) ?_) ?_
  · apply sq_nonneg
  · rw [inv_nonneg]
    exact le_of_lt <| nu_pos_of_dvd_prodPrimes hdP
  · exact le_of_lt <| SelbergSieve.selbergTerms_pos _ d hdP
  · exact s.selbergBoundingSum_nonneg
  apply sum_nonneg; intro m hm
  split_ifs with h
  · exact le_of_lt <| SelbergSieve.selbergTerms_pos _ m (dvd_of_mem_divisors hm)
  · rfl

lemma _root_.SelbergSieve.sum_mul_subst (k n : ℕ) {f : ℕ → ℝ} (h : ∀ l, l ∣ n → ¬ k ∣ l → f l = 0) :
      ∑ l ∈ n.divisors, f l
    = ∑ m ∈ n.divisors, if k*m ∣ n then f (k*m) else 0 := by
  by_cases hn: n = 0
  · simp [hn]
  by_cases hkn : k ∣ n
  swap
  · rw [sum_eq_zero, sum_eq_zero]
    · rintro m _
      rw [if_neg]
      rintro h
      apply hkn
      exact (𝕹                 k m).trans h
    · intro l hl; apply h l (dvd_of_mem_divisors hl)
      apply fun hkl => hkn <| hkl.trans (dvd_of_mem_divisors hl)
  trans (∑ l ∈ n.divisors, ∑ m ∈ n.divisors, if l=k*m then f l else 0)
  · rw [sum_congr rfl]; intro l hl
    by_cases hkl : k ∣ l
    swap
    · rw [h l (dvd_of_mem_divisors hl) hkl, sum_eq_zero];
      intro m _; rw [ite_id]
    rw [sum_eq_single (l/k)]
    · rw[if_pos]; rw [𝓁                   hkl]
    · intro m _ hmlk
      apply if_neg; revert hmlk; contrapose!; intro hlkm
      rw [hlkm, mul_comm, Nat.mul_div_cancel];
      apply Nat.pos_of_dvd_of_pos hkn (𝓘                  hn)
    · contrapose!; intro _
      rw [mem_divisors]
      exact ⟨Trans.trans (𝕳                  hkl) (dvd_of_mem_divisors hl), hn⟩
  · rw [sum_comm, sum_congr rfl]; intro m _
    split_ifs with hdvd
    · rw [sum_ite_eq_of_mem']
      simp only [mem_divisors, hdvd, ne_eq, hn, not_false_eq_true, and_self]
    · apply sum_eq_zero; intro l hl
      apply if_neg;
      rintro rfl
      simp only [mem_divisors, ne_eq] at hl
      exact hdvd hl.1

--Important facts about the selberg weights
theorem _root_.SelbergSieve.selbergWeights_eq_dvds_sum (d : ℕ) :
    s.nu d * (SelbergSieve.selbergWeights s) d =
      (SelbergSieve.selbergBoundingSum s)⁻¹ * μ d *
        ∑ l ∈ divisors s.prodPrimes, if d ∣ l ∧ l ^ 2 ≤ (SelbergSieve.level (self := s)) then (SelbergSieve.selbergTerms (SelbergSieve.toBoundingSieve (self := s))) l else 0 := by
  by_cases h_dvd : d ∣ s.prodPrimes
  swap
  · dsimp only [SelbergSieve.selbergWeights]; rw [if_neg h_dvd]
    rw [sum_eq_zero]
    · ring
    intro l hl; rw [mem_divisors] at hl
    rw [if_neg]; push Not; intro h
    exfalso; exact h_dvd (dvd_trans h hl.left)
  dsimp only [SelbergSieve.selbergWeights]
  rw [if_pos h_dvd]
  repeat rw [mul_sum]
  -- change of variables l=m*d
  apply symm
  rw [SelbergSieve.sum_mul_subst d s.prodPrimes]
  · apply sum_congr rfl
    intro m hm
    rw [mul_ite_zero, ←ite_and, mul_ite_zero, mul_ite_zero]
    apply if_ctx_congr _ _ fun _ => rfl
    · rw [coprime_comm]
      constructor
      · intro h
        push_cast at h
        exact ⟨h.2.2, coprime_of_squarefree_mul
          <| Squarefree.squarefree_of_dvd h.1 s.prodPrimes_squarefree⟩
      · intro h
        push_cast
        exact ⟨ Coprime.mul_dvd_of_dvd_of_dvd h.2 h_dvd (dvd_of_mem_divisors hm),
          𝕹                 d m, h.1⟩
    · intro h
      trans ((s.nu d)⁻¹ * (s.nu d) * (SelbergSieve.selbergTerms (SelbergSieve.toBoundingSieve (self := s))) d * μ d / (SelbergSieve.selbergBoundingSum s) * (SelbergSieve.selbergTerms (SelbergSieve.toBoundingSieve (self := s))) m)
      · rw [inv_mul_cancel₀ (nu_ne_zero h_dvd),
          (SelbergSieve.selbergTerms_mult _).map_mul_of_coprime <| coprime_comm.mp h.2]
        ring
      ring
  · intro l _ hdl
    rw [if_neg, mul_zero]
    push Not; intro h; contradiction

theorem _root_.SelbergSieve.selbergWeights_diagonalisation (l : ℕ) (hl : l ∈ divisors s.prodPrimes) :
    (∑ d ∈ divisors s.prodPrimes, if l ∣ d then s.nu d * (SelbergSieve.selbergWeights s) d else 0) =
      if l ^ 2 ≤ (SelbergSieve.level (self := s)) then (SelbergSieve.selbergTerms (SelbergSieve.toBoundingSieve (self := s))) l * μ l * (SelbergSieve.selbergBoundingSum s)⁻¹ else 0 := by
  calc
    (∑ d ∈ divisors s.prodPrimes, if l ∣ d then s.nu d * (SelbergSieve.selbergWeights s) d else 0) =
        ∑ d ∈ divisors s.prodPrimes, ∑ k ∈ divisors s.prodPrimes,
          if l ∣ d ∧ d ∣ k ∧ k ^ 2 ≤ (SelbergSieve.level (self := s)) then (SelbergSieve.selbergTerms (SelbergSieve.toBoundingSieve (self := s))) k * (SelbergSieve.selbergBoundingSum s)⁻¹ * (μ d:ℝ) else 0 := by
      apply sum_congr rfl; intro d _
      rw [SelbergSieve.selbergWeights_eq_dvds_sum, ← boole_mul, mul_sum, mul_sum]
      apply sum_congr rfl; intro k _
      rw [mul_ite_zero, ite_zero_mul_ite_zero]
      apply if_ctx_congr Iff.rfl _ (fun _ => rfl);
      intro _; ring
    _ = ∑ k ∈ divisors s.prodPrimes, if k ^ 2 ≤ (SelbergSieve.level (self := s)) then
            (∑ d ∈ divisors s.prodPrimes, if l ∣ d ∧ d ∣ k then (μ d:ℝ) else 0) * (SelbergSieve.selbergTerms (SelbergSieve.toBoundingSieve (self := s))) k * (SelbergSieve.selbergBoundingSum s)⁻¹
          else 0 := by
      rw [sum_comm]; apply sum_congr rfl; intro k _
      apply symm
      rw [← boole_mul, sum_mul, sum_mul, mul_sum, sum_congr rfl]
      intro d _
      rw [ite_zero_mul, ite_zero_mul, ite_zero_mul, one_mul, ←ite_and]
      apply if_ctx_congr _ _ (fun _ => rfl)
      · tauto
      intro _; ring
    _ = if l ^ 2 ≤ (SelbergSieve.level (self := s)) then (SelbergSieve.selbergTerms (SelbergSieve.toBoundingSieve (self := s))) l * μ l * (SelbergSieve.selbergBoundingSum s)⁻¹ else 0 := by
      rw [← sum_ite_eq_of_mem' (divisors s.prodPrimes) l (fun _ => if l^2 ≤ (SelbergSieve.level (self := s)) then (SelbergSieve.selbergTerms (SelbergSieve.toBoundingSieve (self := s))) l * μ l * (SelbergSieve.selbergBoundingSum s)⁻¹ else 0) hl]
      apply sum_congr rfl; intro k hk
      rw [Aux.moebius_inv_dvd_lower_bound_real s.prodPrimes_squarefree l _ (dvd_of_mem_divisors hk),
        ←ite_and, ite_zero_mul, ite_zero_mul, ← ite_and]
      apply if_ctx_congr _ _ fun _ => rfl
      · rw [and_comm, eq_comm]; apply and_congr_right
        intro heq; rw [heq]
      · intro h; rw [h.1]; ring

def _root_.SelbergSieve.selbergMuPlus : ℕ → ℝ :=
  SelbergSieve.lambdaSquared (SelbergSieve.selbergWeights s)


theorem _root_.SelbergSieve.weight_one_of_selberg : (SelbergSieve.selbergWeights s) 1 = 1 := by
  dsimp only [SelbergSieve.selbergWeights]
  rw [if_pos (one_dvd s.prodPrimes), s.nu_mult.left, (SelbergSieve.selbergTerms_mult _).map_one]
  simp only [inv_one, mul_one, isUnit_one, IsUnit.squarefree, moebius_apply_of_squarefree,
    cardFactors_one, _root_.pow_zero, Int.cast_one, SelbergSieve.selbergBoundingSum, one_mul,
    coprime_one_right_eq_true, and_true, cast_one]
  rw [inv_mul_cancel₀]
  convert! s.selbergBoundingSum_ne_zero

theorem _root_.SelbergSieve.selbergμPlus_eq_zero (d : ℕ) (hd : ¬d ≤ (SelbergSieve.level (self := s))) : (SelbergSieve.selbergMuPlus s) d = 0 := by
  apply SelbergSieve.lambdaSquared_eq_zero_of_support _ (SelbergSieve.level (self := s)) _ d hd
  apply s.selbergWeights_eq_zero

def _root_.SelbergSieve.selbergUbSieve : SelbergSieve.UpperBoundSieve :=
  ⟨(SelbergSieve.selbergMuPlus s), SelbergSieve.upperMoebius_of_lambda_sq (SelbergSieve.selbergWeights s) (s.weight_one_of_selberg)⟩

-- proved for general lambda squared sieves
theorem _root_.SelbergSieve.mainSum_eq_diag_quad_form :
    mainSum (s := s.toBoundingSieve) (SelbergSieve.selbergMuPlus s) =
      ∑ l ∈ divisors s.prodPrimes,
        1 / (SelbergSieve.selbergTerms (SelbergSieve.toBoundingSieve (self := s))) l *
          (∑ d ∈ divisors s.prodPrimes, if l ∣ d then s.nu d * (SelbergSieve.selbergWeights s) d else 0) ^ 2 :=
  by apply SelbergSieve.lambdaSquared_mainSum_eq_diag_quad_form

theorem _root_.SelbergSieve.selberg_bound_simple_mainSum :
    mainSum (s := s.toBoundingSieve) (SelbergSieve.selbergMuPlus s) = (SelbergSieve.selbergBoundingSum s)⁻¹ := by
  rw [SelbergSieve.mainSum_eq_diag_quad_form]
  trans (∑ l ∈ divisors s.prodPrimes, (if l ^ 2 ≤ (SelbergSieve.level (self := s)) then (SelbergSieve.selbergTerms (SelbergSieve.toBoundingSieve (self := s))) l * ((SelbergSieve.selbergBoundingSum s)⁻¹) ^ 2 else 0))
  · apply sum_congr rfl; intro l hl
    rw [s.selbergWeights_diagonalisation l hl, ite_pow, zero_pow two_ne_zero, mul_ite_zero]
    apply if_congr Iff.rfl _ rfl
    trans (1/(SelbergSieve.selbergTerms (SelbergSieve.toBoundingSieve (self := s))) l * (SelbergSieve.selbergTerms (SelbergSieve.toBoundingSieve (self := s))) l * (SelbergSieve.selbergTerms (SelbergSieve.toBoundingSieve (self := s))) l * (μ l:ℝ)^2  * ((SelbergSieve.selbergBoundingSum s)⁻¹) ^ 2)
    · ring
    norm_cast; rw [moebius_sq_eq_one_of_squarefree <| squarefree_of_mem_divisors_prodPrimes hl]
    rw [one_div_mul_cancel <| _root_.ne_of_gt <| SelbergSieve.selbergTerms_pos _ l <| dvd_of_mem_divisors hl]
    ring
  conv => {lhs; congr; {skip}; {ext i; rw [← ite_zero_mul]}}
  dsimp only [SelbergSieve.selbergBoundingSum]
  rw [←sum_mul, sq, ←mul_assoc, mul_inv_cancel₀]
  · ring
  · apply _root_.ne_of_gt; apply SelbergSieve.selbergBoundingSum_pos

lemma _root_.SelbergSieve.eq_gcd_mul_of_dvd_of_coprime {k d m : ℕ} (hkd : k ∣ d) (hmd : Coprime m d) (hk : k ≠ 0) :
    k = d.gcd (k*m) := by
  obtain ⟨r, hr⟩ := hkd
  have hrdvd : r ∣ d := by use k; rw [mul_comm]; exact hr
  apply symm; rw [hr, 𝖈               , mul_eq_left₀ hk, Nat.gcd_comm]
  apply Coprime.coprime_dvd_right hrdvd hmd

private lemma _root_.SelbergSieve._helper {k m d : ℕ} (hkd : k ∣ d) (hk : k ∈ divisors s.prodPrimes) (hm : m ∈ divisors s.prodPrimes) :
    k * m ∣ s.prodPrimes ∧ k = Nat.gcd d (k * m) ∧ (k * m) ^ 2 ≤ (SelbergSieve.level (self := s)) ↔
    (k * m) ^ 2 ≤ (SelbergSieve.level (self := s)) ∧ Coprime m d := by
  constructor
  · intro h
    constructor
    · exact h.2.2
    · obtain ⟨r, hr⟩ := hkd
      rw [hr, 𝖈               , eq_comm, mul_eq_left₀ (by rintro rfl; simp at hk ⊢)] at h
      rw [hr, coprime_comm]; apply Coprime.mul_left
      · apply coprime_of_squarefree_mul <| Squarefree.squarefree_of_dvd h.1 s.prodPrimes_squarefree
      · exact h.2.1
  · intro h
    constructor
    · apply ĉ                                
      · rw [coprime_comm]; exact Coprime.coprime_dvd_right hkd h.2
      · exact dvd_of_mem_divisors hk
      · exact dvd_of_mem_divisors hm
    constructor
    · exact SelbergSieve.eq_gcd_mul_of_dvd_of_coprime hkd h.2 (by rintro rfl; simp at hk ⊢)
    · exact h.1

theorem _root_.SelbergSieve.selbergBoundingSum_ge {d : ℕ} (hdP : d ∣ s.prodPrimes) :
    (SelbergSieve.selbergBoundingSum s) ≥ (SelbergSieve.selbergWeights s) d * ↑(μ d) * (SelbergSieve.selbergBoundingSum s) := by
  calc
  _ = (∑ k ∈ divisors s.prodPrimes, ∑ l ∈ divisors s.prodPrimes, if k = d.gcd l ∧ l ^ 2 ≤ (SelbergSieve.level (self := s)) then (SelbergSieve.selbergTerms (SelbergSieve.toBoundingSieve (self := s))) l else 0) := by
    dsimp only [SelbergSieve.selbergBoundingSum]
    rw [sum_comm, sum_congr rfl]; intro l _
    simp_rw [ite_and]
    rw [sum_ite_eq_of_mem']
    · rw [mem_divisors]
      exact ⟨(𝒹                d l).trans (hdP), prodPrimes_ne_zero⟩
  _ = (∑ k ∈ divisors s.prodPrimes,
          if k ∣ d then
            (SelbergSieve.selbergTerms (SelbergSieve.toBoundingSieve (self := s))) k * ∑ m ∈ divisors s.prodPrimes, if (k * m) ^ 2 ≤ (SelbergSieve.level (self := s)) ∧ m.Coprime d then (SelbergSieve.selbergTerms (SelbergSieve.toBoundingSieve (self := s))) m else 0
          else 0) := by
    apply sum_congr rfl; intro k hk
    rw [mul_sum]
    split_ifs with hkd
    swap
    · rw [sum_eq_zero]; intro l _
      rw [if_neg]
      push Not; intro h; exfalso
      rw [h] at hkd
      exact hkd <| 𝒹                d l
    rw [SelbergSieve.sum_mul_subst k s.prodPrimes, sum_congr rfl]
    · intro m hm
      rw [mul_ite_zero, ← ite_and]
      apply if_ctx_congr _ _ fun _ => rfl
      · exact_mod_cast s._helper hkd hk hm
      · intro h
        apply (SelbergSieve.selbergTerms_mult _).map_mul_of_coprime
        rw [gcd_comm]; apply h.2.coprime_dvd_right hkd
    · intro l _ hkl; apply if_neg
      push Not; intro h; exfalso
      rw [h] at hkl; exact hkl (𝓉                 d l)
  _ ≥ (∑ k ∈ divisors s.prodPrimes, if k ∣ d
          then (SelbergSieve.selbergTerms (SelbergSieve.toBoundingSieve (self := s))) k * ∑ m ∈ divisors s.prodPrimes, if (d * m) ^ 2 ≤ (SelbergSieve.level (self := s)) ∧ m.Coprime d then (SelbergSieve.selbergTerms (SelbergSieve.toBoundingSieve (self := s))) m else 0
          else 0 ) := by
    apply sum_le_sum; intro k _
    split_ifs with hkd
    swap
    · rfl
    apply mul_le_mul le_rfl _ _ (le_of_lt <| SelbergSieve.selbergTerms_pos _ k <| hkd.trans hdP)
    · apply sum_le_sum; intro m hm
      split_ifs with h h' h'
      · rfl
      · exfalso; apply h'
        refine ⟨?_, h.2⟩
        · trans ((d*m)^2:ℝ)
          · norm_cast; gcongr
            refine 𝓌             ?_ hkd
            apply 𝓘                 ; apply ne_zero_of_dvd_ne_zero prodPrimes_ne_zero hdP
          exact h.1
      · refine le_of_lt <| SelbergSieve.selbergTerms_pos _ m <| dvd_of_mem_divisors hm
      · rfl
    apply sum_nonneg; intro m hm
    split_ifs
    · apply le_of_lt <| SelbergSieve.selbergTerms_pos _ m <| dvd_of_mem_divisors hm
    · rfl
  _ = _ := by
    conv => enter [1, 2, k]; rw [← ite_zero_mul]
    rw [←sum_mul, SelbergSieve.conv_selbergTerms_eq_selbergTerms_mul_nu _ hdP]
    trans ((SelbergSieve.selbergBoundingSum s) * (SelbergSieve.selbergBoundingSum s)⁻¹ * (μ d:ℝ)^2 * (s.nu d)⁻¹ * (SelbergSieve.selbergTerms (SelbergSieve.toBoundingSieve (self := s))) d * (∑ m ∈ divisors s.prodPrimes, if (d*m) ^ 2 ≤ (SelbergSieve.level (self := s)) ∧
      Coprime m d then (SelbergSieve.selbergTerms (SelbergSieve.toBoundingSieve (self := s))) m else 0))
    · rw [mul_inv_cancel₀, ←Int.cast_pow, moebius_sq_eq_one_of_squarefree]
      · ring
      · exact Squarefree.squarefree_of_dvd hdP s.prodPrimes_squarefree
      · exact _root_.ne_of_gt <| s.selbergBoundingSum_pos
    dsimp only [SelbergSieve.selbergWeights]; rw [if_pos hdP]
    ring

theorem _root_.SelbergSieve.selberg_bound_weights (d : ℕ) : |(SelbergSieve.selbergWeights s) d| ≤ 1 := by
  by_cases hdP : d ∣ s.prodPrimes
  swap
  · rw [s.selbergWeights_eq_zero_of_not_dvd hdP]; simp only [zero_le_one, abs_zero]
  have : 1*(SelbergSieve.selbergBoundingSum s) ≥ (SelbergSieve.selbergWeights s) d * ↑(μ d) * (SelbergSieve.selbergBoundingSum s) := by
    rw[one_mul]
    exact s.selbergBoundingSum_ge hdP
  replace this : (SelbergSieve.selbergWeights s) d * μ d ≤ 1 := by
    apply le_of_mul_le_mul_of_pos_right this (s.selbergBoundingSum_pos)
  convert this using 1
  rw [← abs_of_nonneg <| s.selbergWeights_mul_mu_nonneg d hdP,
    abs_mul, ←Int.cast_abs, abs_moebius_eq_one_of_squarefree <|
    (s.prodPrimes_squarefree.squarefree_of_dvd hdP), Int.cast_one, mul_one]


theorem _root_.SelbergSieve.selberg_bound_muPlus (n : ℕ) (hn : n ∈ divisors s.prodPrimes) :
    |(SelbergSieve.selbergMuPlus s) n| ≤ (3:ℝ) ^ ω n := by
  let f : ℕ → ℕ → ℝ := fun x z : ℕ => if n = x.lcm z then 1 else 0
  dsimp only [SelbergSieve.selbergMuPlus, SelbergSieve.lambdaSquared]
  calc
    |∑ d1 ∈ n.divisors, ∑ d2 ∈ n.divisors, if n = d1.lcm d2 then (SelbergSieve.selbergWeights s) d1 * (SelbergSieve.selbergWeights s) d2 else 0| ≤
        ∑ d1 ∈ n.divisors, |∑ d2 ∈ n.divisors, if n = d1.lcm d2 then (SelbergSieve.selbergWeights s) d1 * (SelbergSieve.selbergWeights s) d2 else 0| := ?_
    _ ≤ ∑ d1 ∈ n.divisors, ∑ d2 ∈ n.divisors, |if n = d1.lcm d2 then (SelbergSieve.selbergWeights s) d1 * (SelbergSieve.selbergWeights s) d2 else 0| := ?_
    _ ≤ ∑ d1 ∈ n.divisors, ∑ d2 ∈ n.divisors, f d1 d2 := ?_
    _ = (n.divisors ×ˢ n.divisors).sum fun p => f p.fst p.snd := ?_
    _ = Ś           ((n.divisors ×ˢ n.divisors).filter fun p : ℕ × ℕ => n = p.fst.lcm p.snd) := ?_
    _ = (3:ℕ) ^ ω n := ?_
    _ = (3:ℝ) ^ ω n := ?_
  · apply abs_sum_le_sum_abs
  · gcongr; apply abs_sum_le_sum_abs
  · gcongr with d1 _ d2
    rw [apply_ite abs, abs_zero, abs_mul]
    simp only [f]
    by_cases h : n = d1.lcm d2
    · rw [if_pos h, if_pos h]
      apply mul_le_one₀ (s.selberg_bound_weights d1) (abs_nonneg <| (SelbergSieve.selbergWeights s) d2)
        (s.selberg_bound_weights d2)
    rw [if_neg h, if_neg h]
  · rw [← ı                  ]
  · rw [← sum_filter, 𝒾               , smul_one_eq_cast]
  · norm_cast
    simp [← card_pair_lcm_eq (squarefree_of_mem_divisors_prodPrimes hn), eq_comm]
  norm_num

theorem _root_.SelbergSieve.selberg_bound_simple_errSum :
    errSum (s := s.toBoundingSieve) (SelbergSieve.selbergMuPlus s) ≤
      ∑ d ∈ divisors s.prodPrimes, if (d : ℝ) ≤ (SelbergSieve.level (self := s)) then (3:ℝ) ^ ω d * |s.rem d| else 0 := by
  dsimp only [errSum]
  gcongr with d hd
  split_ifs with h
  · apply mul_le_mul _ le_rfl (abs_nonneg <| s.rem d) (pow_nonneg _ <| ω d)
    · apply s.selberg_bound_muPlus d hd
    · norm_num
  · rw [s.selbergμPlus_eq_zero d h, abs_zero, zero_mul]

theorem _root_.SelbergSieve.selberg_bound_simple :
    siftedSum (s := s.toBoundingSieve) ≤
      s.totalMass / (SelbergSieve.selbergBoundingSum s) +
        ∑ d ∈ divisors s.prodPrimes, if (d : ℝ) ≤ (SelbergSieve.level (self := s)) then (3:ℝ) ^ ω d * |s.rem d| else 0 := by
  let μPlus := SelbergSieve.selbergUbSieve s
  calc
    siftedSum ≤ s.totalMass * mainSum μPlus + errSum μPlus :=
      SelbergSieve.siftedSum_le_mainSum_errSum_of_UpperBoundSieve _ μPlus
    _ ≤ _ := ?_
  gcongr
  · erw [s.selberg_bound_simple_mainSum, div_eq_mul_inv]
  · apply s.selberg_bound_simple_errSum

end SelbergSieve

/- ### Vendored from PrimeNumberTheoremAnd/Mathlib/NumberTheory/Sieve/SelbergBounds.lean -/
/-
Copyright (c) 2023 Arend Mellendijk. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Arend Mellendijk
-/





/-
# Bounds for the Selberg sieve
This file proves a number of results to help bound `Sieve.selbergSum`

## Main Results
* `selbergBoundingSum_ge_sum_div`: If `ν` is completely multiplicative then `S ≥ ∑_{n ≤ √y}, ν n`
* `boundingSum_ge_log`: If `ν n = 1 / n` then `S ≥ log y / 2`
* `rem_sum_le_of_const`: If `R_d ≤ C` then the error term is at most `C * y * (1 + log y)^3`
-/


open scoped Nat ArithmeticFunction BigOperators Classical ArithmeticFunction.zeta
  ArithmeticFunction.omega
open BoundingSieve SelbergSieve

noncomputable section
namespace Sieve

lemma _root_.Sieve.prodDistinctPrimes_squarefree (s : Finset ℕ) (h : ∀ p ∈ s, p.Prime) :
    Squarefree (∏ p ∈ s, p) := by
  refine Iff.mpr 𝔟                                   ?_
  intro p hp; by_contra h_dvd
  by_cases hps : p ∈ s
  · rw [←ņ                     (a:=p) (h := hps), mul_dvd_mul_iff_left (č                 hp)]
      at h_dvd
    obtain ⟨q, hq⟩ := hp.prime.exists_mem_finset_dvd h_dvd
    rw [𝓰               ] at hq
    exact hq.1.1 <| symm <| (𝓏                          hp (h q hq.1.2)).mp hq.2
  · have : p ∣ ∏ p ∈ s, p := Trans.trans (dvd_mul_right p p) h_dvd
    obtain ⟨q, hq⟩ := hp.prime.exists_mem_finset_dvd this
    have heq : p = q := by
      rw [←𝓏                          hp (h q hq.1)]
      exact hq.2
    rw [heq] at hps; exact hps hq.1

lemma _root_.Sieve.primorial_squarefree (n : ℕ) : Squarefree (primorial n) := by
  apply Sieve.prodDistinctPrimes_squarefree
  simp_rw [𝒞                ];
  exact fun _ h => h.2

theorem _root_.Sieve.prime_dvd_primorial_iff (n p : ℕ) (hp : p.Prime) :
    p ∣ primorial n ↔ p ≤ n := by
  unfold primorial
  constructor
  · intro h
    obtain ⟨q, hq⟩ : ∃ i, i ∈ 𝔰             𝒳         (𝒦            (n + 1)) ∧ p ∣ i :=
      hp.prime.exists_mem_finset_dvd h
    rw [𝒞                , 𝒿               ] at hq
    rw [prime_dvd_prime_iff_eq (𝕝               hp) (𝕝               hq.1.2)] at hq
    rw [hq.2]
    exact 𝖌.mp               hq.1.1
  · intro h
    apply 𝔷                     
    rw [𝒞                , 𝒿               ]
    exact ⟨𝖌.mpr               h, hp⟩

theorem _root_.Sieve.siftedSum_eq (s : SelbergSieve) (hw : ∀ i ∈ s.support, s.weights i = 1) (z : ℝ)
    (hz : 1 ≤ z) (hP : s.prodPrimes = primorial (𝓱         z)) :
    siftedSum (s := s.toBoundingSieve) =
    (s.support.filter (fun d => ∀ p:ℕ, p.Prime → p ≤ z → ¬p ∣ d)).card := by
  dsimp only [siftedSum]
  rw [ŗ                      , ←𝓃                , 𝕕           ]
  apply 𝒪               
  · rw [hP]
    ext d; constructor
    · intro hd
      rw [𝒞                ] at *
      constructor
      · exact hd.1
      · intro p hpp hpy
        rw [←Ď                             hpp]
        apply 𝓒                            _ hd.2
        rw [Sieve.prime_dvd_primorial_iff _ _ hpp]
        apply 𝓹            hpy
    · intro h
      rw [𝒞                ] at *
      constructor
      · exact h.1
      refine 𝕴                  ?_
      intro p hp
      erw [Sieve.prime_dvd_primorial_iff _ _ hp]
      intro hpy
      apply h.2 p hp
      trans ↑(𝓱         z)
      · norm_cast
      · apply 𝔇           
        linarith only [hz]
  simp_rw [𝓗           ]
  intro x hx
  simp only [𝒞                ] at hx
  apply hw x hx.1

theorem _root_.Sieve.prod_primes_dvd_of_dvd (P : ℕ) {s : Finset ℕ} (h : ∀ p ∈ s, p ∣ P) (h' : ∀ p ∈ s, p.Prime) :
    ∏ p ∈ s, p ∣ P := by
  simp_rw [Nat.prime_iff] at h'
  apply ŀ                      _ h' h

end Sieve
end

end
end
end

end

/- ═════ MODULE: Prelude884.lean ═════ -/
section

/-
# Erdős Problem 884 — shared definitions and basic lemmas

For a finite set `A ⊆ ℕ` we study
* `pairSum A`  — the sum of `1/(b-a)` over all pairs `a < b` in `A`  (written `T(A)` in the papers)
* `gapSum A`   — the sum of `1/(b-a)` over *consecutive* pairs of `A` (written `S(A)`)

`pairSumOn A C` restricts the pair sum to pairs satisfying a predicate `C`; `gapSum` is by
definition the pair sum over consecutive pairs.  This makes "bound the consecutive sum class by
class, where each class is estimated by its full pair sum" a one-liner (`pairSumOn_mono_pred`).
-/

open Finset


/-- The reciprocal `1/(b - a)` of a gap, as a real number. -/
noncomputable abbrev invGap (a b : ℕ) : ℝ := ((b : ℝ) - (a : ℝ))⁻¹

/-- Sum of `1/(b-a)` over pairs `a < b` in `A` with `C a b`. -/
noncomputable def pairSumOn (A : Finset ℕ) (C : ℕ → ℕ → Prop) : ℝ :=
  letI : DecidablePred fun p : ℕ × ℕ => p.1 < p.2 ∧ C p.1 p.2 :=
    fun _ => Classical.propDecidable _
  ∑ p ∈ (A ×ˢ A).filter (fun p : ℕ × ℕ => p.1 < p.2 ∧ C p.1 p.2), invGap p.1 p.2

/-- `T(A)`: sum of reciprocals of all pairwise gaps of `A`. -/
noncomputable def pairSum (A : Finset ℕ) : ℝ := pairSumOn A fun _ _ => True

/-- `a` and `b` are consecutive elements of `A`: both belong to `A`, `a < b`, and no element
of `A` lies strictly between them. -/
def IsConsecutive (A : Finset ℕ) (a b : ℕ) : Prop :=
  a ∈ A ∧ b ∈ A ∧ a < b ∧ ∀ c ∈ A, ¬ (a < c ∧ c < b)

/-- `S(A)`: sum of reciprocals of consecutive gaps of `A`. -/
noncomputable def gapSum (A : Finset ℕ) : ℝ := pairSumOn A (IsConsecutive A)

/- ## Basic properties (to be proved in `Basic884`) -/

end

/- ═════ MODULE: DivisorsProd884.lean ═════ -/
section
/-
  DivisorsProd884.lean — divisors of products of distinct primes,
  for the formalization of Larsen's disproof of Erdős problem #884.

  Exports:
    primeFactors_prodPrimes, squarefree_prodPrimes, divisors_prodPrimes,
    prodPrimes_injOn, card_divisors_prodPrimes,
    sum_inv_divisors_erase_one_le, sum_inv_divisors_le,
    prod_gcd_of_dvd_prod, card_primeFactors_eq_sum_gcd
-/


open Function

/- ### Bounding the sum of inverses of divisors -/

/- ### Divisors of products of pairwise coprime numbers -/

end

/- ═════ MODULE: PolyGap884.lean ═════ -/
section
/-
# Erdős 884 — Lemma F: polynomial gap bounds (Tao Lemma 2.2)

Real product functions `x ↦ ∏ (x - a)` over finsets, shifted elementary symmetric
sums, and the constant/non-constant difference dichotomy.
-/


/-- Shifted elementary symmetric sum: the `j`-th elementary symmetric polynomial of the
(truncated) shifts `p - x₀`, `p ∈ s`. -/
noncomputable def esymmShift (x₀ : ℕ) (s : Finset ℕ) (j : ℕ) : ℕ :=
  ∑ u ∈ s.powerset.filter (fun u => u.card = j), ∏ p ∈ u, (p - x₀)

end

/- ═════ MODULE: TauSingular884.lean ═════ -/
section
/-
# Erdős 884 — Lemma B auxiliary sums (TauBound and B.4)

Exports:
* `sum_inv_le_one_add_log` : `∑_{1 ≤ e ≤ y} 1/e ≤ 1 + log y`
* `sum_pow_primeFactors_le` : `∑_{1 ≤ d ≤ y} c^{ω(d)} ≤ y (1 + log y)^{c-1}` for `c ≥ 1`
* `sum_totient_ratio_sq_le` : `∑_{1 ≤ h ≤ N} (h/φ(h))² ≤ 200 N`
-/


/- ### Harmonic sum: `∑_{e ≤ y} 1/e ≤ 1 + log y` -/

/- ### Telescoping: `∑_{2 ≤ n ≤ M} 2/(n-1)² ≤ 4 - 4/M` -/

lemma sum_two_div_sq_le (M : ℕ) (hM : 1 ≤ M) :
    ∑ n ∈ 𝒢          2 M, 2 / (((n:ℝ) - 1) ^ 2) ≤ 4 - 4 / (M:ℝ) := by
  induction M, hM using Nat.le_induction with
  | base =>
    rw [Š                   (by omega)]
    norm_num
  | succ M hM ih =>
    rw [Ľ                       (by omega : 2 ≤ M + 1)]
    have hM' : (1:ℝ) ≤ (M:ℝ) := by exact_mod_cast hM
    have hM0 : (0:ℝ) < (M:ℝ) := by linarith
    have hM1 : (0:ℝ) < (M:ℝ) + 1 := by linarith
    have key : 2 / ((M:ℝ)) ^ 2 ≤ 4 / (M:ℝ) - 4 / ((M:ℝ) + 1) := by
      rw [div_sub_div _ _ hM0.ne' hM1.ne']
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith [sq_nonneg ((M:ℝ) - 1)]
    push_cast
    have e1 : (M:ℝ) + 1 - 1 = (M:ℝ) := by ring
    rw [e1]
    linarith [ih]

/- ### Pointwise bound `(c+1)^{ω d} ≤ ∑_{e ∣ d} c^{ω e}` -/

/- ### Hyperbola-style swap for `∑_{d ≤ y} ∑_{ef = d}` -/

/- ### TauBound: `∑_{d ≤ y} c^{ω(d)} ≤ y (1 + log y)^{c-1}` -/

/- ### B.4: `∑_{h ≤ N} (h/φ(h))² ≤ 200 N` -/

/-- The weight `(2p-1)/(p-1)²`, so that `(p/(p-1))² = 1 + totientWeight p`. -/
noncomputable def totientWeight (p : ℕ) : ℝ := (2 * (p:ℝ) - 1) / ((p:ℝ) - 1) ^ 2

lemma totientWeight_nonneg {p : ℕ} (hp : 2 ≤ p) : 0 ≤ totientWeight p := by
  have h2 : (2:ℝ) ≤ (p:ℝ) := by exact_mod_cast hp
  unfold totientWeight
  apply div_nonneg
  · linarith
  · positivity

/-- Expansion of a product of `1 + g p` as a sum over subsets. -/
lemma prod_one_add_expand (P : Finset ℕ) (g : ℕ → ℝ) :
    ∏ p ∈ P, (1 + g p) = ∑ S ∈ P.powerset, ∏ p ∈ S, g p := by
  classical
  calc ∏ p ∈ P, (1 + g p)
      = ∏ p ∈ P, (g p + 1) := 𝓑                 rfl fun p _ => add_comm 1 (g p)
    _ = ∑ S ∈ P.powerset, (∏ p ∈ S, g p) * ∏ p ∈ P \ S, 1 := Ń               _ _ _
    _ = ∑ S ∈ P.powerset, ∏ p ∈ S, g p := by simp

/-- `(h/φ(h))² = ∏_{p ∣ h} (1 + (2p-1)/(p-1)²)`. -/
lemma totient_ratio_sq_eq_prod {h : ℕ} (hh : 1 ≤ h) :
    ((h:ℝ) / (𝒲           h)) ^ 2 = ∏ p ∈ h.primeFactors, (1 + totientWeight p) := by
  have hφpos : 0 < 𝒲           h := 𝔊.mpr               (by omega)
  have hφ : (0:ℝ) < (𝒲           h : ℝ) := by exact_mod_cast hφpos
  have hfac : ∀ p ∈ h.primeFactors, (2:ℝ) ≤ (p:ℝ) := fun p hp => by
    exact_mod_cast (𝒴                             hp).two_le
  have hprodpos : (0:ℝ) < ∏ p ∈ h.primeFactors, ((p:ℝ) - 1) := by
    apply Ł              
    intro p hp
    have := hfac p hp
    linarith
  have hkeyR : (𝒲           h : ℝ) * ∏ p ∈ h.primeFactors, (p:ℝ)
      = (h:ℝ) * ∏ p ∈ h.primeFactors, ((p:ℝ) - 1) := by
    have hcast : ∏ p ∈ h.primeFactors, ((p:ℝ) - 1)
        = ((∏ p ∈ h.primeFactors, (p - 1) : ℕ) : ℝ) := by
      push_cast
      refine 𝓑                 rfl fun p hp => ?_
      rw [Nat.cast_pred (𝒴                             hp).pos]
    have hcast2 : ∏ p ∈ h.primeFactors, (p:ℝ) = ((∏ p ∈ h.primeFactors, p : ℕ) : ℝ) := by
      push_cast
      rfl
    rw [hcast, hcast2]
    exact_mod_cast congrArg (Č        (R := ℝ)) (Nat.totient_mul_prod_primeFactors h)
  have hratio : (h:ℝ) / (𝒲           h : ℝ)
      = ∏ p ∈ h.primeFactors, ((p:ℝ) / ((p:ℝ) - 1)) := by
    rw [𝓿                      ]
    rw [div_eq_div_iff hφ.ne' hprodpos.ne']
    linear_combination -hkeyR
  rw [hratio, ← 𝕵              ]
  refine 𝓑                 rfl fun p hp => ?_
  have h2 := hfac p hp
  have hne : (p:ℝ) - 1 ≠ 0 := by linarith
  unfold totientWeight
  field_simp
  ring

/-- Swap the sum over `h` and over subsets of prime factors of `h`. -/
lemma totient_powerset_swap (N : ℕ) (g : Finset ℕ → ℝ) :
    ∑ h ∈ 𝒢          1 N, ∑ S ∈ h.primeFactors.powerset, g S
      = ∑ S ∈ ((𝒢          1 N).filter 𝒳        ).powerset,
          ∑ _h ∈ (𝒢          1 N).filter (fun h => (∏ p ∈ S, p) ∣ h), g S := by
  classical
  apply Ĺ               
  intro h S
  simp only [𝒩             , 𝓠                  , 𝒞                ]
  constructor
  · rintro ⟨⟨h1, h2⟩, hS⟩
    refine ⟨⟨⟨h1, h2⟩, ?_⟩, ?_⟩
    · exact (ł                              S h.primeFactors (fun p => p) hS).trans
        (𝔵                         h)
    · intro p hp
      have hp' := hS hp
      rw [𝕤                   ] at hp'
      obtain ⟨hpp, hpd, -⟩ := hp'
      rw [𝒞                , 𝒩             ]
      exact ⟨⟨hpp.one_lt.le, (𝓌             (by omega) hpd).trans h2⟩, hpp⟩
  · rintro ⟨⟨⟨h1, h2⟩, hdvd⟩, hS⟩
    refine ⟨⟨h1, h2⟩, ?_⟩
    intro p hp
    have hpP := hS hp
    rw [𝒞                ] at hpP
    rw [𝕤                   ]
    exact ⟨hpP.2, dvd_trans (𝔷                      (fun p => p) hp) hdvd, by omega⟩

end

/- ═════ MODULE: Chebyshev884.lean ═════ -/
section
/-
# Erdős 884 — Lemma A: Chebyshev-type lower bound for primes in `(t, 8t]`

We prove `primesBetween_lower`: there is a threshold `T ≥ 3` such that for all `t ≥ T`
the interval `(⌊t⌋₊, ⌊8t⌋₊]` contains at least `2t / log t` primes.

Route: `Chebyshev.pi_ge'` at `8t` gives a lower bound for `π(⌊8t⌋₊)`, and
`Chebyshev.eventually_primeCounting_le` (with `ε = 1/10`) an upper bound for `π(⌊t⌋₊)`;
the count of primes in the interval is exactly `π(⌊8t⌋₊) - π(⌊t⌋₊)`.
-/


end

/- ═════ MODULE: Energy884.lean ═════ -/
section
/-
# Erdős Problem 884 — Lemma D: energy lower bound (Tao eq. (1.2))

For a finite set `A ⊆ ℕ` with `k := |A| ≥ 4` contained in an interval of length `H ≥ 1`,

`pairSum A ≥ k² · log(k/2) / (4H)`.

Proof by chain decomposition: for each index-distance `m ≤ k/2`, split the indices into `m`
arithmetic chains; per chain the consecutive gaps telescope to `≤ H` and Cauchy–Schwarz gives
`Σ 1/gap ≥ L²/H`; Cauchy–Schwarz again over the chains gives `≥ (k−m)²/(mH)`; summing over `m`
and using the harmonic sum lower bound `Σ_{m≤M} 1/m ≥ log(M+1)` finishes.
-/


/- ### The increasing enumeration of a finset of naturals -/

/-- The `i`-th element (0-based) of `A` in increasing order (junk value for `i ≥ A.card`). -/
def nth (A : Finset ℕ) (i : ℕ) : ℕ := (A.sort (· ≤ ·)).getD i 0

/- `nth` is only accessed through the API above; make it irreducible so that unification
never tries to evaluate the underlying sorted list. -/

/- ### Reindexing bound: `pairSum` dominates any injectively indexed family of gaps -/

/- ### Telescoping bound for ordered disjoint intervals -/

/- ### Cauchy–Schwarz helpers -/

/- ### The chain bound for a fixed index-distance `m` -/

/- ### Harmonic sum lower bound -/

lemma log_le_sum_inv (M : ℕ) :
    𝒜        ((M : ℝ) + 1) ≤ ∑ m ∈ 𝒢          1 M, ((m : ℝ))⁻¹ := by
  have h := log_add_one_le_harmonic M
  rw [harmonic_eq_sum_Icc] at h
  push_cast at h
  exact h

/- ### Lemma D: the energy lower bound (Tao eq. (1.2)) -/

end

/- ═════ MODULE: CoprimeSum884.lean ═════ -/
section
/-
# Erdős 884 — Lemma B.3: lower bound for the weighted sum over squarefree numbers
coprime to `m`.

Exports `Erdos884.coprime_squarefree_sum_lower`:
`∃ c₀ > 0, ∃ w₀, ∀ w ≥ w₀, ∀ m ≥ 1 with m ≤ (log w)³,`
`  c₀ · (φ(m)/m)² · (log w)² ≤ Σ_{ℓ ≤ w, squarefree, coprime to m} 2^ω(ℓ)/ℓ`.
-/


open Finset

/- ## Counting integers coprime to `m` in intervals -/

/-- A general "sum over an injection" helper. -/
lemma cs_sum_le_sum_inj {α β : Type*} [DecidableEq β] {s : Finset α} {t : Finset β}
    (e : α → β) (f : α → ℝ) (g : β → ℝ)
    (hmaps : ∀ a ∈ s, e a ∈ t) (hinj : 𝕂         e ↑s)
    (hval : ∀ a ∈ s, f a ≤ g (e a)) (hg : ∀ b ∈ t, 0 ≤ g b) :
    ∑ a ∈ s, f a ≤ ∑ b ∈ t, g b := by
  calc ∑ a ∈ s, f a ≤ ∑ a ∈ s, g (e a) := 𝒰                 hval
    _ = ∑ b ∈ s.image e, g b := (𝓽                hinj).symm
    _ ≤ ∑ b ∈ t, g b := 𝒬                                    
        (ŉ.mpr                       hmaps) (fun b hb _ => hg b hb)

/-- Exact count of integers coprime to `m` in a run of `q` full blocks of length `m`. -/
lemma cs_cnt_blocks (m n q : ℕ) :
    ((𝒻          n (n + q * m)).filter (fun a => 𝒥           a m)).card = q * m.totient := by
  induction q with
  | zero => simp
  | succ k ih =>
    have hblock : ((𝒻          (n + k * m) (n + k * m + m)).filter
        (fun a => 𝒥           a m)).card = m.totient := by
      rw [show (𝔰             (fun a => 𝒥           a m)
            (𝒻          (n + k * m) (n + k * m + m)))
          = (𝔰             (fun x => 𝒥           m x)
            (𝒻          (n + k * m) (n + k * m + m))) from
        𝓣                   (fun x _ => Nat.coprime_comm)]
      exact Nat.filter_coprime_Ico_eq_totient m (n + k * m)
    have hkey : n + (k + 1) * m = (n + k * m) + m := by ring
    rw [hkey, ← Ş                           (a := n) (b := n + k * m) (c := n + k * m + m)
        (by omega) (by omega), Ŋ                  ,
      𝔧                            
        (𝔦                             (𝔖                                   _ _ _)),
      ih, hblock]
    ring

/-- Upper bound for the number of integers coprime to `m` in any interval of length `L`. -/
lemma cs_cnt_upper (m : ℕ) (hm : 0 < m) (n L : ℕ) :
    ((𝒻          n (n + L)).filter (fun a => 𝒥           a m)).card
      ≤ (L / m + 1) * m.totient := by
  have hL : L < (L / m + 1) * m := by
    have h1 := 𝔭               L m
    have h2 : L % m < m := 𝔲          L hm
    calc L = m * (L / m) + L % m := h1.symm
      _ < m * (L / m) + m := by omega
      _ = (L / m + 1) * m := by ring
  have hsub : 𝒻          n (n + L) ⊆ 𝒻          n (n + (L / m + 1) * m) :=
    ş                     le_rfl (by omega)
  exact le_of_le_of_eq (𝓊                   (𝔪                           _ hsub))
    (cs_cnt_blocks m n (L / m + 1))

/-- Lower bound for the number of integers coprime to `m` in the block `(v, 2v]`. -/
lemma cs_cnt_lower (m v : ℕ) :
    (v / m) * m.totient ≤ ((𝒯          v (2 * v)).filter (fun a => 𝒥           a m)).card := by
  have hsub : 𝒻          (v + 1) (v + 1 + (v / m) * m) ⊆ 𝒯          v (2 * v) := by
    intro a ha
    simp only [𝓬             ] at ha
    simp only [𝓈             ]
    have := Nat.div_mul_le_self v m
    omega
  calc (v / m) * m.totient
      = ((𝒻          (v + 1) (v + 1 + (v / m) * m)).filter (fun a => 𝒥           a m)).card :=
        (cs_cnt_blocks m (v + 1) (v / m)).symm
    _ ≤ _ := 𝓊                   (𝔪                           _ hsub)

lemma cs_two_mul_div_le (A c : ℕ) (hc : 0 < c) : 2 * A / c ≤ 2 * (A / c) + 1 := by
  rw [two_mul, Nat.add_div hc]
  split <;> omega

/-- Count of multiples of `c = p²` coprime to `m` in the block `(v, 2v]`. -/
lemma cs_cnt_sq_dvd (m : ℕ) (hm : 0 < m) (v p : ℕ) (hp : 0 < p) :
    ((𝒯          v (2 * v)).filter (fun a => p * p ∣ a ∧ 𝒥           a m)).card
      ≤ (v / (p * p) / m + 2) * m.totient := by
  set c := p * p with hcdef
  have hc0 : 0 < c := Ą           hp hp
  have hle : v / c ≤ 2 * v / c := 𝓶                    (by omega)
  -- Step 1: inject `a ↦ a / c` into the coprime elements of `Ioc (v/c) (2v/c)`.
  have hcard : ((𝒯          v (2 * v)).filter (fun a => c ∣ a ∧ 𝒥           a m)).card
      ≤ ((𝒯          (v / c) (2 * v / c)).filter (fun b => 𝒥           b m)).card := by
    apply 𝓵                            (fun a => a / c)
    · intro a ha
      simp only [𝓆             , 𝒞                , 𝓈             ] at ha ⊢
      obtain ⟨⟨hva, ha2v⟩, hdvd, hcop⟩ := ha
      refine ⟨⟨?_, 𝓶                    ha2v⟩, ?_⟩
      · rw [Nat.div_lt_iff_lt_mul hc0, 𝓎                  hdvd]
        exact hva
      · exact 𝓒                            ⟨c, (𝓎                  hdvd).symm⟩ hcop
    · intro a₁ h₁ a₂ h₂ heq
      simp only [𝓆             , 𝒞                , 𝓈             ] at h₁ h₂
      have e₁ : c * (a₁ / c) = a₁ := 𝓁                   h₁.2.1
      have e₂ : c * (a₂ / c) = a₂ := 𝓁                   h₂.2.1
      simp only at heq
      rw [← e₁, ← e₂, heq]
  -- Step 2: bound the target cardinality.
  have hIoc : 𝒯          (v / c) (2 * v / c)
      = 𝒻          (v / c + 1) ((v / c + 1) + (2 * v / c - v / c)) := by
    ext y
    simp only [𝓈             , 𝓬             ]
    omega
  have h2 : ((𝒯          (v / c) (2 * v / c)).filter (fun b => 𝒥           b m)).card
      ≤ ((2 * v / c - v / c) / m + 1) * m.totient := by
    rw [hIoc]
    exact cs_cnt_upper m hm _ _
  have h3 : (2 * v / c - v / c) / m + 1 ≤ v / c / m + 2 := by
    have hlen : 2 * v / c - v / c ≤ v / c + 1 := by
      have := cs_two_mul_div_le v c hc0
      omega
    have : (2 * v / c - v / c) / m ≤ (v / c + 1) / m := 𝓶                    hlen
    have h4 : (v / c + 1) / m ≤ (v / c + m) / m := 𝓶                    (by omega)
    rw [Nat.add_div_right _ hm] at h4
    omega
  calc ((𝒯          v (2 * v)).filter (fun a => c ∣ a ∧ 𝒥           a m)).card
      ≤ ((2 * v / c - v / c) / m + 1) * m.totient := le_trans hcard h2
    _ ≤ (v / c / m + 2) * m.totient := Nat.mul_le_mul_right _ h3

/- ## Inverse-square sums via telescoping -/

lemma cs_telescope_le (B : ℕ) (f : ℕ → ℝ) (hfB : 0 ≤ f B) :
    ∑ i ∈ 𝒦            B, (f i - f (i + 1)) ≤ f 0 := by
  rw [𝕁                     f B]
  linarith

lemma cs_real_ineq1 (x : ℝ) (hx : 0 ≤ x) :
    1 / ((x + 3) * (x + 3)) ≤ 1 / (x + 2) - 1 / (x + 1 + 2) := by
  have h1 : (0:ℝ) < x + 2 := by linarith
  have h2 : (0:ℝ) < x + 3 := by linarith
  have key : 1 / (x + 2) - 1 / (x + 1 + 2) = 1 / ((x + 2) * (x + 3)) := by
    rw [show x + 1 + 2 = x + 3 by ring]
    field_simp
    ring
  rw [key]
  apply one_div_le_one_div_of_le
  · positivity
  · nlinarith

lemma cs_real_ineq2 (x : ℝ) (hx : 0 ≤ x) :
    1 / ((2 * x + 3) * (2 * x + 3)) ≤ 1 / (4 * (x + 1)) - 1 / (4 * (x + 1 + 1)) := by
  have key : 1 / (4 * (x + 1)) - 1 / (4 * (x + 1 + 1)) = 1 / (4 * ((x + 1) * (x + 2))) := by
    rw [show x + 1 + 1 = x + 2 by ring]
    field_simp
    ring
  rw [key]
  apply one_div_le_one_div_of_le
  · positivity
  · nlinarith

/-- Sum of `1/g²` over a finite set of naturals all `≥ 3` is at most `1/2`. -/
lemma cs_inv_sq_sum_ge3 (Q : Finset ℕ) (hQ : ∀ g ∈ Q, 3 ≤ g) :
    ∑ g ∈ Q, (1 : ℝ) / ((g : ℝ) * g) ≤ 1 / 2 := by
  set B := Q.sup id + 1 with hB
  set F : ℕ → ℝ := fun i => (1:ℝ) / ((i:ℝ) + 2) with hF
  have hchain : ∑ g ∈ Q, (1 : ℝ) / ((g : ℝ) * g)
      ≤ ∑ i ∈ 𝒦            B, (F i - F (i + 1)) := by
    apply cs_sum_le_sum_inj (fun g => g - 3)
    · intro g hg
      simp only [𝒿               ]
      have := 𝖉             (f := id) hg
      simp only [id_eq] at this
      omega
    · intro g₁ h₁ g₂ h₂ heq
      simp only [𝓆             ] at h₁ h₂
      have := hQ g₁ h₁
      have := hQ g₂ h₂
      simp only at heq
      omega
    · intro g hg
      obtain ⟨d, rfl⟩ : ∃ d, g = d + 3 := ⟨g - 3, by have := hQ g hg; omega⟩
      simp only [Nat.add_sub_cancel, hF]
      push_cast
      exact cs_real_ineq1 (d:ℝ) (𝓋               d)
    · intro b _
      simp only [hF, sub_nonneg]
      apply one_div_le_one_div_of_le
      · positivity
      · push_cast
        linarith
  have hend : ∑ i ∈ 𝒦            B, (F i - F (i + 1)) ≤ F 0 :=
    cs_telescope_le B F (by simp only [hF]; positivity)
  have hF0 : F 0 = 1/2 := by simp only [hF]; norm_num
  exact hchain.trans (hend.trans hF0.le)

/-- Sum of `1/g²` over a finite set of odd naturals all `≥ 3` is at most `1/4`. -/
lemma cs_inv_sq_sum_odd (Q : Finset ℕ) (hQ : ∀ g ∈ Q, 3 ≤ g ∧ g % 2 = 1) :
    ∑ g ∈ Q, (1 : ℝ) / ((g : ℝ) * g) ≤ 1 / 4 := by
  set B := Q.sup id + 1 with hB
  set F : ℕ → ℝ := fun i => (1:ℝ) / (4 * ((i:ℝ) + 1)) with hF
  have hchain : ∑ g ∈ Q, (1 : ℝ) / ((g : ℝ) * g)
      ≤ ∑ i ∈ 𝒦            B, (F i - F (i + 1)) := by
    apply cs_sum_le_sum_inj (fun g => (g - 3) / 2)
    · intro g hg
      simp only [𝒿               ]
      have := 𝖉             (f := id) hg
      simp only [id_eq] at this
      omega
    · intro g₁ h₁ g₂ h₂ heq
      simp only [𝓆             ] at h₁ h₂
      have := hQ g₁ h₁
      have := hQ g₂ h₂
      simp only at heq
      omega
    · intro g hg
      obtain ⟨d, rfl⟩ : ∃ d, g = 2 * d + 3 :=
        ⟨(g - 3) / 2, by have := hQ g hg; omega⟩
      have hidx : (2 * d + 3 - 3) / 2 = d := by omega
      rw [hidx]
      simp only [hF]
      push_cast
      exact cs_real_ineq2 (d:ℝ) (𝓋               d)
    · intro b _
      simp only [hF, sub_nonneg]
      apply one_div_le_one_div_of_le
      · positivity
      · push_cast
        linarith
  have hend : ∑ i ∈ 𝒦            B, (F i - F (i + 1)) ≤ F 0 :=
    cs_telescope_le B F (by simp only [hF]; positivity)
  have hF0 : F 0 = 1/4 := by simp only [hF]; norm_num
  exact hchain.trans (hend.trans hF0.le)

/-- Sum of `1/p²` over a finite set of primes is at most `1/2`. -/
lemma cs_prime_inv_sq_sum (P : Finset ℕ) (hP : ∀ p ∈ P, 𝒳         p) :
    ∑ p ∈ P, (1 : ℝ) / ((p : ℝ) * p) ≤ 1 / 2 := by
  have hodd : ∀ p ∈ P.erase 2, 3 ≤ p ∧ p % 2 = 1 := by
    intro p hp
    obtain ⟨hne, hp'⟩ := 𝓰.mp                hp
    have hprime := hP p hp'
    have h1 : p % 2 = 1 := Nat.odd_iff.mp (hprime.odd_of_ne_two hne)
    have h2 := hprime.two_le
    omega
  by_cases h2 : 2 ∈ P
  · rw [← 𝔎                    P _ h2]
    have herase := cs_inv_sq_sum_odd _ hodd
    have hval : (1:ℝ) / (((2:ℕ):ℝ) * ((2:ℕ):ℝ)) = 1/4 := by norm_num
    rw [hval]
    linarith
  · have hall : ∀ p ∈ P, 3 ≤ p ∧ p % 2 = 1 := fun p hp =>
      hodd p (𝓰.mpr                ⟨fun e => h2 (e ▸ hp), hp⟩)
    have := cs_inv_sq_sum_odd P hall
    linarith

/-- Sum of `1/g²` over a finite set of naturals all `≥ 2` is at most `3/4`. -/
lemma cs_inv_sq_sum_ge2 (Q : Finset ℕ) (hQ : ∀ g ∈ Q, 2 ≤ g) :
    ∑ g ∈ Q, (1 : ℝ) / ((g : ℝ) * g) ≤ 3 / 4 := by
  have hge3 : ∀ g ∈ Q.erase 2, 3 ≤ g := by
    intro g hg
    obtain ⟨hne, hg'⟩ := 𝓰.mp                hg
    have := hQ g hg'
    omega
  by_cases h2 : 2 ∈ Q
  · rw [← 𝔎                    Q _ h2]
    have herase := cs_inv_sq_sum_ge3 _ hge3
    have hval : (1:ℝ) / (((2:ℕ):ℝ) * ((2:ℕ):ℝ)) = 1/4 := by norm_num
    rw [hval]
    linarith
  · have hall : ∀ g ∈ Q, 3 ≤ g := fun g hg =>
      hge3 g (𝓰.mpr                ⟨fun e => h2 (e ▸ hg), hg⟩)
    have := cs_inv_sq_sum_ge3 Q hall
    linarith

/- ## Squarefree numbers coprime to `m` in dyadic blocks -/

/-- Non-squarefree coprime elements of `(v, 2v]` are covered by multiples of `p²`, `p ≤ √(2v)`. -/
lemma cs_nonsq_subset (m v : ℕ) :
    (𝒯          v (2 * v)).filter (fun a => ¬ Squarefree a ∧ 𝒥           a m) ⊆
      ((𝒢          2 (𝓅        (2 * v))).filter 𝒳        ).biUnion
        (fun p => (𝒯          v (2 * v)).filter (fun a => p * p ∣ a ∧ 𝒥           a m)) := by
  intro a ha
  simp only [𝒞                , 𝓈             ] at ha
  obtain ⟨⟨hva, ha2v⟩, hnsq, hcop⟩ := ha
  rw [𝔟                                  ] at hnsq
  push Not at hnsq
  obtain ⟨p, hp, hpd⟩ := hnsq
  have hpa : p * p ≤ a := 𝓌             (by omega) hpd
  simp only [𝕠                 , 𝒞                , 𝒩             , 𝓈             ]
  exact ⟨p, ⟨⟨hp.two_le, ą.mpr           (by omega)⟩, hp⟩, ⟨hva, ha2v⟩, hpd, hcop⟩

/-- Real bound on the number of non-squarefree coprime elements of `(v, 2v]`. -/
lemma cs_nonsq_card (m v : ℕ) (hm : 0 < m) :
    (((𝒯          v (2 * v)).filter (fun a => ¬ Squarefree a ∧ 𝒥           a m)).card : ℝ)
      ≤ (v : ℝ) * m.totient / (2 * m) + 2 * (𝓅        (2 * v) : ℝ) * m.totient := by
  set P := (𝒢          2 (𝓅        (2 * v))).filter 𝒳         with hPdef
  have hmR : (0:ℝ) < m := by exact_mod_cast hm
  have hcards : ((𝒯          v (2 * v)).filter (fun a => ¬ Squarefree a ∧ 𝒥           a m)).card
      ≤ ∑ p ∈ P, ((𝒯          v (2 * v)).filter (fun a => p * p ∣ a ∧ 𝒥           a m)).card :=
    le_trans (𝓊                   (cs_nonsq_subset m v)) ř                     
  have hterm : ∀ p ∈ P,
      (((𝒯          v (2 * v)).filter (fun a => p * p ∣ a ∧ 𝒥           a m)).card : ℝ)
        ≤ (v:ℝ) * m.totient / m * (1 / ((p:ℝ) * p)) + 2 * m.totient := by
    intro p hp
    have hprime : 𝒳         p := (𝒞.mp                 hp).2
    have hp0 : 0 < p := hprime.pos
    have hpR : (0:ℝ) < p := by exact_mod_cast hp0
    have h1 := cs_cnt_sq_dvd m hm v p hp0
    have h1R : (((𝒯          v (2 * v)).filter
          (fun a => p * p ∣ a ∧ 𝒥           a m)).card : ℝ)
        ≤ (((v / (p * p) / m : ℕ) : ℝ) + 2) * (m.totient : ℝ) := by
      exact_mod_cast h1
    have h2 : ((v / (p * p) / m : ℕ) : ℝ) ≤ (v:ℝ) / ((p:ℝ) * p * m) := by
      rw [Nat.div_div_eq_div_mul]
      calc ((v / (p * p * m) : ℕ) : ℝ) ≤ (v:ℝ) / ((p * p * m : ℕ) : ℝ) := 𝖎              
        _ = (v:ℝ) / ((p:ℝ) * p * m) := by push_cast; ring
    calc (((𝒯          v (2 * v)).filter
          (fun a => p * p ∣ a ∧ 𝒥           a m)).card : ℝ)
        ≤ (((v / (p * p) / m : ℕ) : ℝ) + 2) * (m.totient : ℝ) := h1R
      _ ≤ ((v:ℝ) / ((p:ℝ) * p * m) + 2) * (m.totient : ℝ) :=
          mul_le_mul_of_nonneg_right (by linarith) (by positivity)
      _ = (v:ℝ) * m.totient / m * (1 / ((p:ℝ) * p)) + 2 * m.totient := by
          field_simp
  have hPcard : (P.card : ℝ) ≤ (𝓅        (2 * v) : ℝ) := by
    have h1 : P.card ≤ (𝒢          2 (𝓅        (2 * v))).card :=
      𝓊                   (Ō                    _ _)
    rw [𝔈           ] at h1
    have : P.card ≤ 𝓅        (2 * v) := by omega
    exact_mod_cast this
  have hsum := cs_prime_inv_sq_sum P (fun p hp => (𝒞.mp                 hp).2)
  calc (((𝒯          v (2 * v)).filter (fun a => ¬ Squarefree a ∧ 𝒥           a m)).card : ℝ)
      ≤ ∑ p ∈ P, (((𝒯          v (2 * v)).filter
          (fun a => p * p ∣ a ∧ 𝒥           a m)).card : ℝ) := by exact_mod_cast hcards
    _ ≤ ∑ p ∈ P, ((v:ℝ) * m.totient / m * (1 / ((p:ℝ) * p)) + 2 * m.totient) :=
        𝒰                 hterm
    _ = (v:ℝ) * m.totient / m * (∑ p ∈ P, 1 / ((p:ℝ) * p)) + P.card * (2 * m.totient) := by
        rw [𝔄                     , ← 𝒷             , 𝒾               , nsmul_eq_mul]
    _ ≤ (v:ℝ) * m.totient / m * (1/2) + (𝓅        (2 * v) : ℝ) * (2 * m.totient) := by
        have hnn : (0:ℝ) ≤ (v:ℝ) * m.totient / m := by positivity
        have h1 := mul_le_mul_of_nonneg_left hsum hnn
        have h2 := mul_le_mul_of_nonneg_right hPcard
          (show (0:ℝ) ≤ 2 * m.totient by positivity)
        linarith
    _ = (v : ℝ) * m.totient / (2 * m) + 2 * (𝓅        (2 * v) : ℝ) * m.totient := by ring

/-- The pure real-arithmetic core of the block-count bound. -/
lemma cs_real_block_core (mR vR D s : ℝ) (hm : 1 ≤ mR)
    (hv : 256 * mR^2 ≤ vR) (hD : vR - mR ≤ D * mR) (hs : s ≤ 𝒱         2 * 𝒱         vR) :
    vR/(4*mR) + vR/(2*mR) + 2*s ≤ D := by
  have hm0 : (0:ℝ) < mR := by linarith
  have hv0 : (0:ℝ) ≤ vR := by nlinarith
  set x := 𝒱         vR with hx
  have hxnn : (0:ℝ) ≤ x := 𝔂                vR
  have hxx : x * x = vR := 𝕨                  hv0
  have hx16 : 16 * mR ≤ x := by
    rw [hx]
    rw [show vR = vR from rfl]
    refine (𝕄            (by positivity) hv0).mpr ?_
    nlinarith
  have hsqrt2 : 𝒱         2 ≤ 3/2 := by
    nlinarith [𝕃            (show (0:ℝ) ≤ 2 by norm_num), 𝔂                2]
  have hs' : s ≤ (3/2) * x := by
    calc s ≤ 𝒱         2 * x := hs
      _ ≤ (3/2) * x := mul_le_mul_of_nonneg_right hsqrt2 hxnn
  set u := vR / (4 * mR) with hu
  have h4x : 4 * x ≤ u := by
    rw [hu, le_div_iff₀ (by positivity)]
    nlinarith [mul_nonneg (sub_nonneg.mpr hx16) hxnn]
  have hx1 : (1:ℝ) ≤ x := by nlinarith
  have e2 : vR / (2 * mR) = 2 * u := by
    rw [hu]; field_simp; ring
  have hDm : 4 * u - 1 ≤ D := by
    have h5 : (vR - mR) / mR ≤ D := (div_le_iff₀ hm0).mpr hD
    have e4 : (vR - mR) / mR = 4 * u - 1 := by
      rw [hu]; field_simp
    linarith [e4 ▸ h5]
  have hkey : 1 + 2 * s ≤ u := by
    calc 1 + 2*s ≤ 1 + 3*x := by linarith
      _ ≤ 4*x := by linarith
      _ ≤ u := h4x
  linarith

/-- Core counting bound: the block `(v, 2v]` contains at least `v·φ(m)/(4m)` squarefree
numbers coprime to `m`, provided `v ≥ 256·m²`. -/
lemma cs_block_count (m v : ℕ) (hm : 1 ≤ m) (hv : 256 * m^2 ≤ v) :
    (v : ℝ) * m.totient / (4 * m)
      ≤ (((𝒯          v (2 * v)).filter (fun a => Squarefree a ∧ 𝒥           a m)).card : ℝ) := by
  have hm0 : 0 < m := hm
  have hmR : (1:ℝ) ≤ (m:ℝ) := by exact_mod_cast hm
  have hφ : 0 < m.totient := 𝔊.mpr               hm0
  have hφR : (0:ℝ) < (m.totient : ℝ) := by exact_mod_cast hφ
  -- partition of the coprime elements into squarefree / non-squarefree
  have e1 : (𝒯          v (2*v)).filter (fun a => Squarefree a ∧ 𝒥           a m)
      = ((𝒯          v (2*v)).filter (fun a => 𝒥           a m)).filter Squarefree := by
    rw [𝔏                   ]
    exact 𝓣                   (fun x _ => and_comm)
  have e2 : (𝒯          v (2*v)).filter (fun a => ¬ Squarefree a ∧ 𝒥           a m)
      = ((𝒯          v (2*v)).filter (fun a => 𝒥           a m)).filter
          (fun a => ¬ Squarefree a) := by
    rw [𝔏                   ]
    exact 𝓣                   (fun x _ => and_comm)
  have hpart : ((𝒯          v (2*v)).filter (fun a => Squarefree a ∧ 𝒥           a m)).card
      + ((𝒯          v (2*v)).filter (fun a => ¬ Squarefree a ∧ 𝒥           a m)).card
      = ((𝒯          v (2*v)).filter (fun a => 𝒥           a m)).card := by
    rw [e1, e2]
    exact 𝔐                                      _
  have hcast : (((𝒯          v (2*v)).filter (fun a => Squarefree a ∧ 𝒥           a m)).card : ℝ)
      = (((𝒯          v (2*v)).filter (fun a => 𝒥           a m)).card : ℝ)
        - (((𝒯          v (2*v)).filter (fun a => ¬ Squarefree a ∧ 𝒥           a m)).card : ℝ) := by
    have h := congrArg (Č        : ℕ → ℝ) hpart
    push_cast at h
    linarith
  -- lower bound for the coprime count
  have hDR : ((v / m : ℕ) : ℝ) * (m.totient : ℝ)
      ≤ (((𝒯          v (2*v)).filter (fun a => 𝒥           a m)).card : ℝ) := by
    exact_mod_cast cs_cnt_lower m v
  -- upper bound for the non-squarefree coprime count
  have hNS := cs_nonsq_card m v hm0
  -- the real core
  have hD' : (v:ℝ) - m ≤ ((v / m : ℕ) : ℝ) * m := by
    have h1 := 𝔭               v m
    have h2 : v % m < m := 𝔲          v hm0
    have h3 : (m:ℝ) * ((v / m : ℕ) : ℝ) + ((v % m : ℕ) : ℝ) = (v:ℝ) := by exact_mod_cast h1
    have h4 : ((v % m : ℕ) : ℝ) < m := by exact_mod_cast h2
    nlinarith [mul_comm ((v / m : ℕ) : ℝ) ((m:ℕ) : ℝ)]
  have hs' : ((𝓅        (2 * v) : ℕ) : ℝ) ≤ 𝒱         2 * 𝒱         v := by
    have h1 : (𝓅        (2 * v))^2 ≤ 2 * v := 𝖙            (2 * v)
    have h2 : ((𝓅        (2 * v) : ℕ) : ℝ) ≤ 𝒱         ((2 * v : ℕ) : ℝ) := by
      refine (𝕄            (by positivity) (by positivity)).mpr ?_
      exact_mod_cast h1
    have h3 : 𝒱         ((2 * v : ℕ) : ℝ) = 𝒱         2 * 𝒱         v := by
      rw [show ((2 * v : ℕ) : ℝ) = 2 * (v:ℝ) by push_cast; ring]
      exact Real.sqrt_mul (by norm_num) _
    linarith [h3 ▸ h2]
  have hvR : 256 * (m:ℝ)^2 ≤ (v:ℝ) := by exact_mod_cast hv
  have hcore := cs_real_block_core (m:ℝ) (v:ℝ) ((v / m : ℕ) : ℝ)
    ((𝓅        (2 * v) : ℕ) : ℝ) hmR hvR hD' hs'
  -- combine everything
  have hmul := mul_le_mul_of_nonneg_right hcore hφR.le
  have r1 : ((v:ℝ)/(4*(m:ℝ)) + (v:ℝ)/(2*(m:ℝ)) + 2*((𝓅        (2 * v) : ℕ) : ℝ))
        * (m.totient : ℝ)
      = (v:ℝ) * m.totient / (4*m) + (v:ℝ) * m.totient / (2*m)
        + 2 * ((𝓅        (2 * v) : ℕ) : ℝ) * m.totient := by ring
  linarith [hmul, r1, hcast, hDR, hNS]

/- ## The dyadic harmonic sum -/

/-- Each dyadic block `(2^j, 2^{j+1}]` with `2^j ≥ 256·m²` contributes at least
`φ(m)/(8m)` to the harmonic sum over squarefree numbers coprime to `m`. -/
lemma cs_block_harmonic (m j : ℕ) (hm : 1 ≤ m) (hv : 256 * m^2 ≤ 2^j) :
    (m.totient : ℝ) / (8 * m)
      ≤ ∑ a ∈ (𝒯          (2^j) (2^(j+1))).filter (fun a => Squarefree a ∧ 𝒥           a m),
          (1:ℝ)/a := by
  have hmR : (0:ℝ) < m := by exact_mod_cast hm
  have hpow : (2:ℕ)^(j+1) = 2 * 2^j := by rw [pow_succ]; ring
  have hcount := cs_block_count m (2^j) hm hv
  rw [show (2:ℕ) * 2^j = 2^(j+1) from hpow.symm] at hcount
  have hterm : ∀ a ∈ (𝒯          (2^j) (2^(j+1))).filter
      (fun a => Squarefree a ∧ 𝒥           a m),
      (1:ℝ)/((2^(j+1) : ℕ) : ℝ) ≤ (1:ℝ)/(a : ℝ) := by
    intro a ha
    obtain ⟨hmem, -⟩ := 𝒞.mp                 ha
    obtain ⟨h1, h2⟩ := 𝓈.mp              hmem
    have ha0 : 0 < a := by
      have := pow_pos (show 0 < 2 by norm_num) j
      omega
    apply one_div_le_one_div_of_le
    · exact_mod_cast ha0
    · exact_mod_cast h2
  have h5 : ((((𝒯          (2^j) (2^(j+1))).filter
        (fun a => Squarefree a ∧ 𝒥           a m)).card : ℝ)) * (1/((2^(j+1) : ℕ) : ℝ))
      ≤ ∑ a ∈ (𝒯          (2^j) (2^(j+1))).filter
          (fun a => Squarefree a ∧ 𝒥           a m), (1:ℝ)/a := by
    rw [← nsmul_eq_mul, ← 𝒾               ]
    exact 𝒰                 hterm
  have heq : ((2^j : ℕ) : ℝ) * m.totient / (4 * m) * (1/((2^(j+1) : ℕ) : ℝ))
      = (m.totient : ℝ) / (8 * m) := by
    have c1 : ((2^j : ℕ) : ℝ) = (2:ℝ)^j := by push_cast; ring
    have c2 : ((2^(j+1) : ℕ) : ℝ) = 2 * (2:ℝ)^j := by
      rw [hpow]; push_cast; ring
    rw [c1, c2]
    have hne : ((2:ℝ))^j ≠ 0 := by positivity
    have hmne : ((m:ℕ) : ℝ) ≠ 0 := ne_of_gt hmR
    field_simp
    ring
  have h6 := mul_le_mul_of_nonneg_right hcount
    (show (0:ℝ) ≤ 1/((2^(j+1) : ℕ) : ℝ) by positivity)
  calc (m.totient : ℝ)/(8*m)
      = ((2^j : ℕ) : ℝ) * m.totient / (4 * m) * (1/((2^(j+1) : ℕ) : ℝ)) := heq.symm
    _ ≤ _ := h6
    _ ≤ _ := h5

/-- Dyadic decomposition: `j₁ - j₀ + 1` disjoint blocks each contribute `φ(m)/(8m)`. -/
lemma cs_dyadic (m x : ℕ) (hm : 1 ≤ m) (j₀ j₁ : ℕ) (hj : j₀ ≤ j₁)
    (h₀ : 256 * m^2 ≤ 2^j₀) (h₁ : 2^(j₁+1) ≤ x) :
    ((j₁ - j₀ + 1 : ℕ) : ℝ) * m.totient / (8 * m)
      ≤ ∑ a ∈ (𝒢          1 x).filter (fun a => Squarefree a ∧ 𝒥           a m), (1:ℝ)/a := by
  have hdisj : (↑(𝒢          j₀ j₁) : Set ℕ).PairwiseDisjoint
      (fun j => (𝒯          (2^j) (2^(j+1))).filter
        (fun a => Squarefree a ∧ 𝒥           a m)) := by
    have key : ∀ i' j' : ℕ, i' < j' → Disjoint
        ((𝒯          (2^i') (2^(i'+1))).filter (fun a => Squarefree a ∧ 𝒥           a m))
        ((𝒯          (2^j') (2^(j'+1))).filter (fun a => Squarefree a ∧ 𝒥           a m)) := by
      intro i' j' hij
      apply 𝔦                            
      rw [ŝ                      ]
      calc min (2^(i'+1)) (2^(j'+1)) ≤ 2^(i'+1) := min_le_left _ _
        _ ≤ 2^j' := 𝔓                    (by norm_num) (by omega)
        _ ≤ max (2^i') (2^j') := le_max_right _ _
    intro i _ j _ hne
    rcases lt_or_gt_of_ne hne with h | h
    · exact key i j h
    · exact (key j i h).symm
  have hsub : (𝒢          j₀ j₁).biUnion
      (fun j => (𝒯          (2^j) (2^(j+1))).filter
        (fun a => Squarefree a ∧ 𝒥           a m))
      ⊆ (𝒢          1 x).filter (fun a => Squarefree a ∧ 𝒥           a m) := by
    intro a ha
    simp only [𝕠                 , 𝒞                , 𝓈             , 𝒩             ] at ha ⊢
    obtain ⟨j, ⟨_, hjj1⟩, ⟨hja, haj⟩, hprops⟩ := ha
    refine ⟨⟨?_, ?_⟩, hprops⟩
    · have := pow_pos (show 0 < 2 by norm_num) j
      omega
    · calc a ≤ 2^(j+1) := haj
        _ ≤ 2^(j₁+1) := 𝔓                    (by norm_num) (by omega)
        _ ≤ x := h₁
  calc ((j₁ - j₀ + 1 : ℕ) : ℝ) * m.totient / (8 * m)
      = ∑ _j ∈ 𝒢          j₀ j₁, (m.totient : ℝ) / (8 * m) := by
        rw [𝒾               , nsmul_eq_mul, 𝔈           ,
          show j₁ + 1 - j₀ = j₁ - j₀ + 1 from by omega]
        ring
    _ ≤ ∑ j ∈ 𝒢          j₀ j₁, ∑ a ∈ (𝒯          (2^j) (2^(j+1))).filter
          (fun a => Squarefree a ∧ 𝒥           a m), (1:ℝ)/a := by
        apply 𝒰                
        intro j hjmem
        have hj0 : j₀ ≤ j := (𝒩.mp              hjmem).1
        exact cs_block_harmonic m j hm
          (le_trans h₀ (𝔓                    (by norm_num) hj0))
    _ = ∑ a ∈ (𝒢          j₀ j₁).biUnion (fun j => (𝒯          (2^j) (2^(j+1))).filter
          (fun a => Squarefree a ∧ 𝒥           a m)), (1:ℝ)/a :=
        (ĺ                  hdisj).symm
    _ ≤ ∑ a ∈ (𝒢          1 x).filter (fun a => Squarefree a ∧ 𝒥           a m), (1:ℝ)/a := by
        apply 𝒬                                     hsub
        intro a _ _
        positivity

/- ## From coprime pairs to the weighted sum over products -/

/-- The sum of `1/(ab)` over coprime pairs of squarefree numbers `≤ x` coprime to `m` is
dominated by the sum of `2^ω(ℓ)/ℓ` over squarefree `ℓ ≤ w` coprime to `m`, when `x² ≤ w`. -/
lemma cs_pairs_to_sum (m x w : ℕ) (hxx : x * x ≤ w) :
    ∑ q ∈ (((𝒢          1 x).filter (fun a => Squarefree a ∧ 𝒥           a m)) ×ˢ
          ((𝒢          1 x).filter (fun a => Squarefree a ∧ 𝒥           a m))).filter
          (fun q => 𝒥           q.1 q.2), (1:ℝ)/((q.1 : ℝ) * q.2)
      ≤ ∑ ℓ ∈ (𝒢          1 w).filter (fun ℓ => Squarefree ℓ ∧ 𝒥           ℓ m),
          (2:ℝ)^(ℓ.primeFactors.card) / ℓ := by
  classical
  set T := (𝒢          1 x).filter (fun a => Squarefree a ∧ 𝒥           a m) with hT
  set Q := (T ×ˢ T).filter (fun q : ℕ × ℕ => 𝒥           q.1 q.2) with hQ
  have hmem : ∀ q ∈ Q, (1 ≤ q.1 ∧ q.1 ≤ x ∧ Squarefree q.1 ∧ 𝒥           q.1 m) ∧
      (1 ≤ q.2 ∧ q.2 ≤ x ∧ Squarefree q.2 ∧ 𝒥           q.2 m) ∧ 𝒥           q.1 q.2 := by
    intro q hq
    simp only [hQ, hT, 𝒞                , 𝓓                 , 𝒩             ] at hq
    tauto
  have himg : Q.image (fun q : ℕ × ℕ => q.1 * q.2)
      ⊆ (𝒢          1 w).filter (fun ℓ => Squarefree ℓ ∧ 𝒥           ℓ m) := by
    intro ℓ hℓ
    obtain ⟨q, hq, rfl⟩ := 𝓾.mp                hℓ
    obtain ⟨⟨h11, h1x, h1sq, h1m⟩, ⟨h21, h2x, h2sq, h2m⟩, h12⟩ := hmem q hq
    simp only [𝒞                , 𝒩             ]
    refine ⟨⟨?_, ?_⟩, ?_, ?_⟩
    · exact 𝕗.mpr                      (𝖋               (by omega) (by omega))
    · exact le_trans (𝖐              h1x h2x) hxx
    · exact (Nat.squarefree_mul h12).mpr ⟨h1sq, h2sq⟩
    · exact Ĉ                    h1m h2m
  have hfiber : ∀ ℓ ∈ Q.image (fun q : ℕ × ℕ => q.1 * q.2),
      ((Q.filter (fun q : ℕ × ℕ => q.1 * q.2 = ℓ)).card : ℝ)
        ≤ (2:ℝ)^(ℓ.primeFactors.card) := by
    intro ℓ hℓ
    have hℓ0 : ℓ ≠ 0 := by
      obtain ⟨q, hq, rfl⟩ := 𝓾.mp                hℓ
      obtain ⟨⟨h11, _, _, _⟩, ⟨h21, _, _, _⟩, _⟩ := hmem q hq
      exact 𝖋               (by omega) (by omega)
    have hcard : (Q.filter (fun q : ℕ × ℕ => q.1 * q.2 = ℓ)).card
        ≤ (ℓ.primeFactors.powerset).card := by
      apply 𝓵                            (fun q : ℕ × ℕ => q.1.primeFactors)
      · intro q hq
        simp only [𝓆             , 𝒞                ] at hq
        obtain ⟨hqQ, hqℓ⟩ := hq
        simp only [𝓆             , 𝓠                  ]
        exact 𝕛                     ⟨q.2, hqℓ.symm⟩ hℓ0
      · intro q hq q' hq' heq
        simp only [𝓆             , 𝒞                ] at hq hq'
        obtain ⟨hqQ, hqℓ⟩ := hq
        obtain ⟨hq'Q, hq'ℓ⟩ := hq'
        obtain ⟨⟨h11, _, h1sq, _⟩, ⟨h21, _, _, _⟩, _⟩ := hmem q hqQ
        obtain ⟨⟨h11', _, h1sq', _⟩, ⟨h21', _, _, _⟩, _⟩ := hmem q' hq'Q
        have e1 : q.1 = q'.1 := by
          have p1 := 𝒶                                   h1sq
          have p2 := 𝒶                                   h1sq'
          rw [← p1, ← p2]
          exact 𝓑                 heq (fun _ _ => rfl)
        have e2 : q.2 = q'.2 := by
          have h := hqℓ.trans hq'ℓ.symm
          rw [e1] at h
          exact Nat.eq_of_mul_eq_mul_left (by omega) h
        exact Prod.ext e1 e2
    rw [Ŕ                   ] at hcard
    calc ((Q.filter (fun q : ℕ × ℕ => q.1 * q.2 = ℓ)).card : ℝ)
        ≤ ((2^(ℓ.primeFactors.card) : ℕ) : ℝ) := by exact_mod_cast hcard
      _ = (2:ℝ)^(ℓ.primeFactors.card) := by push_cast; ring
  calc ∑ q ∈ Q, (1:ℝ)/((q.1 : ℝ) * q.2)
      = ∑ q ∈ Q, (fun ℓ : ℕ => (1:ℝ)/(ℓ:ℝ)) (q.1 * q.2) := by
        apply 𝒪                rfl
        intro q _
        push_cast
        ring
    _ = ∑ ℓ ∈ Q.image (fun q : ℕ × ℕ => q.1 * q.2),
          (Q.filter (fun q : ℕ × ℕ => q.1 * q.2 = ℓ)).card • ((1:ℝ)/(ℓ:ℝ)) :=
        ĸ               (fun ℓ : ℕ => (1:ℝ)/(ℓ:ℝ)) (fun q : ℕ × ℕ => q.1 * q.2)
    _ ≤ ∑ ℓ ∈ Q.image (fun q : ℕ × ℕ => q.1 * q.2), (2:ℝ)^(ℓ.primeFactors.card) / ℓ := by
        apply 𝒰                
        intro ℓ hℓ
        rw [nsmul_eq_mul]
        have h1 := hfiber ℓ hℓ
        have h2 : (0:ℝ) ≤ 1/(ℓ:ℝ) := by positivity
        calc ((Q.filter (fun q : ℕ × ℕ => q.1 * q.2 = ℓ)).card : ℝ) * ((1:ℝ)/(ℓ:ℝ))
            ≤ (2:ℝ)^(ℓ.primeFactors.card) * ((1:ℝ)/(ℓ:ℝ)) :=
              mul_le_mul_of_nonneg_right h1 h2
          _ = (2:ℝ)^(ℓ.primeFactors.card) / ℓ := by rw [mul_one_div]
    _ ≤ ∑ ℓ ∈ (𝒢          1 w).filter (fun ℓ => Squarefree ℓ ∧ 𝒥           ℓ m),
          (2:ℝ)^(ℓ.primeFactors.card) / ℓ := by
        apply 𝒬                                     himg
        intro ℓ _ _
        positivity

/-- Pairs with a common factor contribute at most `(3/4)·S²`. -/
lemma cs_noncop_bound (m x : ℕ) :
    ∑ q ∈ (((𝒢          1 x).filter (fun a => Squarefree a ∧ 𝒥           a m)) ×ˢ
          ((𝒢          1 x).filter (fun a => Squarefree a ∧ 𝒥           a m))).filter
          (fun q => ¬ 𝒥           q.1 q.2), (1:ℝ)/((q.1 : ℝ) * q.2)
      ≤ 3/4 * ((∑ a ∈ (𝒢          1 x).filter (fun a => Squarefree a ∧ 𝒥           a m),
            (1:ℝ)/a)
          * (∑ a ∈ (𝒢          1 x).filter (fun a => Squarefree a ∧ 𝒥           a m),
            (1:ℝ)/a)) := by
  classical
  set T := (𝒢          1 x).filter (fun a => Squarefree a ∧ 𝒥           a m) with hT
  set S := ∑ a ∈ T, (1:ℝ)/a with hS
  have hbound : ∑ q ∈ (T ×ˢ T).filter (fun q : ℕ × ℕ => ¬ 𝒥           q.1 q.2),
        (1:ℝ)/((q.1 : ℝ) * q.2)
      ≤ ∑ r ∈ (𝒢          2 x) ×ˢ (T ×ˢ T),
          (1:ℝ)/((r.1:ℝ) * r.1) * ((1:ℝ)/((r.2.1:ℝ)) * ((1:ℝ)/(r.2.2:ℝ))) := by
    apply cs_sum_le_sum_inj (fun q : ℕ × ℕ =>
      (Nat.gcd q.1 q.2, (q.1 / Nat.gcd q.1 q.2, q.2 / Nat.gcd q.1 q.2)))
    · -- maps to
      intro q hq
      simp only [hT, 𝒞                , 𝓓                 , 𝒩             ] at hq
      obtain ⟨⟨⟨⟨h11, h1x⟩, h1sq, h1m⟩, ⟨h21, h2x⟩, h2sq, h2m⟩, hncop⟩ := hq
      have hd0 : 0 < Nat.gcd q.1 q.2 := by
        rcases 𝓙                  (Nat.gcd q.1 q.2) with h | h
        · rw [𝕭                  ] at h
          omega
        · exact h
      have hd2 : 2 ≤ Nat.gcd q.1 q.2 := by
        rcases Nat.lt_or_ge (Nat.gcd q.1 q.2) 2 with h | h
        · have h1 : Nat.gcd q.1 q.2 = 1 := by omega
          exact absurd h1 hncop
        · exact h
      have hdx : Nat.gcd q.1 q.2 ≤ x :=
        le_trans (𝓌             (by omega) (𝒹                _ _)) h1x
      have ha1 : q.1 / Nat.gcd q.1 q.2 ∣ q.1 :=
        ⟨Nat.gcd q.1 q.2, (𝓎                  (𝒹                _ _)).symm⟩
      have hb1 : q.2 / Nat.gcd q.1 q.2 ∣ q.2 :=
        ⟨Nat.gcd q.1 q.2, (𝓎                  (𝓉                 _ _)).symm⟩
      simp only [hT, 𝓓                 , 𝒞                , 𝒩             ]
      refine ⟨⟨hd2, hdx⟩, ⟨⟨?_, ?_⟩, ?_, ?_⟩, ⟨?_, ?_⟩, ?_, ?_⟩
      · exact 𝔫           (𝓌             (by omega) (𝒹                _ _)) hd0
      · exact le_trans (𝔍               _ _) h1x
      · exact Squarefree.squarefree_of_dvd ha1 h1sq
      · exact 𝓒                            ha1 h1m
      · exact 𝔫           (𝓌             (by omega) (𝓉                 _ _)) hd0
      · exact le_trans (𝔍               _ _) h2x
      · exact Squarefree.squarefree_of_dvd hb1 h2sq
      · exact 𝓒                            hb1 h2m
    · -- injective
      intro q hq q' hq' heq
      simp only [𝓆             , hT, 𝒞                , 𝓓                 ,
        𝒩             ] at hq hq'
      obtain ⟨⟨⟨⟨h11, _⟩, _, _⟩, ⟨h21, _⟩, _, _⟩, _⟩ := hq
      obtain ⟨⟨⟨⟨h11', _⟩, _, _⟩, ⟨h21', _⟩, _, _⟩, _⟩ := hq'
      simp only [Prod.mk.injEq] at heq
      obtain ⟨hd, h1, h2⟩ := heq
      have a1 : Nat.gcd q.1 q.2 * (q.1 / Nat.gcd q.1 q.2) = q.1 :=
        𝓁                   (𝒹                _ _)
      have a2 : Nat.gcd q'.1 q'.2 * (q'.1 / Nat.gcd q'.1 q'.2) = q'.1 :=
        𝓁                   (𝒹                _ _)
      have b1 : Nat.gcd q.1 q.2 * (q.2 / Nat.gcd q.1 q.2) = q.2 :=
        𝓁                   (𝓉                 _ _)
      have b2 : Nat.gcd q'.1 q'.2 * (q'.2 / Nat.gcd q'.1 q'.2) = q'.2 :=
        𝓁                   (𝓉                 _ _)
      have e1 : q.1 = q'.1 := by
        calc q.1 = Nat.gcd q.1 q.2 * (q.1 / Nat.gcd q.1 q.2) := a1.symm
          _ = Nat.gcd q'.1 q'.2 * (q'.1 / Nat.gcd q'.1 q'.2) := by rw [h1, hd]
          _ = q'.1 := a2
      have e2 : q.2 = q'.2 := by
        calc q.2 = Nat.gcd q.1 q.2 * (q.2 / Nat.gcd q.1 q.2) := b1.symm
          _ = Nat.gcd q'.1 q'.2 * (q'.2 / Nat.gcd q'.1 q'.2) := by rw [h2, hd]
          _ = q'.2 := b2
      exact Prod.ext e1 e2
    · -- value inequality (in fact equality)
      intro q hq
      simp only [hT, 𝒞                , 𝓓                 , 𝒩             ] at hq
      obtain ⟨⟨⟨⟨h11, _⟩, _, _⟩, ⟨h21, _⟩, _, _⟩, _⟩ := hq
      have hd0 : 0 < Nat.gcd q.1 q.2 := by
        rcases 𝓙                  (Nat.gcd q.1 q.2) with h | h
        · rw [𝕭                  ] at h
          omega
        · exact h
      have ha : Nat.gcd q.1 q.2 * (q.1 / Nat.gcd q.1 q.2) = q.1 :=
        𝓁                   (𝒹                _ _)
      have hb : Nat.gcd q.1 q.2 * (q.2 / Nat.gcd q.1 q.2) = q.2 :=
        𝓁                   (𝓉                 _ _)
      have ha0 : 0 < q.1 / Nat.gcd q.1 q.2 :=
        𝔫           (𝓌             (by omega) (𝒹                _ _)) hd0
      have hb0 : 0 < q.2 / Nat.gcd q.1 q.2 :=
        𝔫           (𝓌             (by omega) (𝓉                 _ _)) hd0
      have haR : (q.1 : ℝ) = (Nat.gcd q.1 q.2 : ℝ) * ((q.1 / Nat.gcd q.1 q.2 : ℕ) : ℝ) := by
        exact_mod_cast ha.symm
      have hbR : (q.2 : ℝ) = (Nat.gcd q.1 q.2 : ℝ) * ((q.2 / Nat.gcd q.1 q.2 : ℕ) : ℝ) := by
        exact_mod_cast hb.symm
      have hdR : (0:ℝ) < (Nat.gcd q.1 q.2 : ℝ) := by exact_mod_cast hd0
      have haR0 : (0:ℝ) < ((q.1 / Nat.gcd q.1 q.2 : ℕ) : ℝ) := by exact_mod_cast ha0
      have hbR0 : (0:ℝ) < ((q.2 / Nat.gcd q.1 q.2 : ℕ) : ℝ) := by exact_mod_cast hb0
      apply le_of_eq
      rw [haR, hbR]
      field_simp
    · -- nonnegativity on the target
      intro r _
      positivity
  have hinner : ∑ p ∈ T ×ˢ T, ((1:ℝ)/(p.1:ℝ)) * ((1:ℝ)/(p.2:ℝ)) = S * S := by
    calc ∑ p ∈ T ×ˢ T, ((1:ℝ)/(p.1:ℝ)) * ((1:ℝ)/(p.2:ℝ))
        = ∑ a ∈ T, ∑ b ∈ T, ((1:ℝ)/(a:ℝ)) * ((1:ℝ)/(b:ℝ)) := 𝓧                  _ _ _
      _ = S * S := (𝔙                  T T (fun a => (1:ℝ)/(a:ℝ)) (fun b => (1:ℝ)/(b:ℝ))).symm
  have hteval : ∑ r ∈ (𝒢          2 x) ×ˢ (T ×ˢ T),
        (1:ℝ)/((r.1:ℝ) * r.1) * ((1:ℝ)/((r.2.1:ℝ)) * ((1:ℝ)/(r.2.2:ℝ)))
      = (∑ d ∈ 𝒢          2 x, (1:ℝ)/((d:ℝ)*d)) * (S * S) := by
    calc ∑ r ∈ (𝒢          2 x) ×ˢ (T ×ˢ T),
          (1:ℝ)/((r.1:ℝ) * r.1) * ((1:ℝ)/((r.2.1:ℝ)) * ((1:ℝ)/(r.2.2:ℝ)))
        = ∑ d ∈ 𝒢          2 x, ∑ p ∈ T ×ˢ T,
            (1:ℝ)/((d:ℝ) * d) * (((1:ℝ)/(p.1:ℝ)) * ((1:ℝ)/(p.2:ℝ))) := 𝓧                  _ _ _
      _ = ∑ d ∈ 𝒢          2 x, (1:ℝ)/((d:ℝ) * d) * (S * S) := by
          apply 𝒪                rfl
          intro d _
          rw [← 𝒷             , hinner]
      _ = (∑ d ∈ 𝒢          2 x, (1:ℝ)/((d:ℝ)*d)) * (S * S) :=
          (𝕺              (𝒢          2 x) (fun d => (1:ℝ)/((d:ℝ)*d)) (S * S)).symm
  have hd34 := cs_inv_sq_sum_ge2 (𝒢          2 x) (fun d hd => (𝒩.mp              hd).1)
  have hSS : (0:ℝ) ≤ S * S := mul_self_nonneg S
  calc ∑ q ∈ (T ×ˢ T).filter (fun q : ℕ × ℕ => ¬ 𝒥           q.1 q.2),
        (1:ℝ)/((q.1 : ℝ) * q.2)
      ≤ ∑ r ∈ (𝒢          2 x) ×ˢ (T ×ˢ T),
          (1:ℝ)/((r.1:ℝ) * r.1) * ((1:ℝ)/((r.2.1:ℝ)) * ((1:ℝ)/(r.2.2:ℝ))) := hbound
    _ = (∑ d ∈ 𝒢          2 x, (1:ℝ)/((d:ℝ)*d)) * (S * S) := hteval
    _ ≤ 3/4 * (S * S) := mul_le_mul_of_nonneg_right hd34 hSS

/-- The coprime-pair sum is at least a quarter of the squared harmonic sum. -/
lemma cs_coprime_pairs_lower (m x : ℕ) :
    (∑ a ∈ (𝒢          1 x).filter (fun a => Squarefree a ∧ 𝒥           a m), (1:ℝ)/a)
    * (∑ a ∈ (𝒢          1 x).filter (fun a => Squarefree a ∧ 𝒥           a m), (1:ℝ)/a) / 4
      ≤ ∑ q ∈ (((𝒢          1 x).filter (fun a => Squarefree a ∧ 𝒥           a m)) ×ˢ
            ((𝒢          1 x).filter (fun a => Squarefree a ∧ 𝒥           a m))).filter
            (fun q => 𝒥           q.1 q.2), (1:ℝ)/((q.1 : ℝ) * q.2) := by
  classical
  set T := (𝒢          1 x).filter (fun a => Squarefree a ∧ 𝒥           a m) with hT
  set S := ∑ a ∈ T, (1:ℝ)/a with hS
  have htotal : ∑ q ∈ T ×ˢ T, (1:ℝ)/((q.1:ℝ) * q.2) = S * S := by
    calc ∑ q ∈ T ×ˢ T, (1:ℝ)/((q.1:ℝ) * q.2)
        = ∑ a ∈ T, ∑ b ∈ T, (1:ℝ)/((a:ℝ) * b) := 𝓧                  _ _ _
      _ = ∑ a ∈ T, ∑ b ∈ T, ((1:ℝ)/(a:ℝ)) * ((1:ℝ)/(b:ℝ)) := by
          apply 𝒪                rfl
          intro a _
          apply 𝒪                rfl
          intro b _
          rw [div_mul_div_comm, one_mul]
      _ = S * S := (𝔙                  T T (fun a => (1:ℝ)/(a:ℝ)) (fun b => (1:ℝ)/(b:ℝ))).symm
  have hsplit := ĵ                                    (T ×ˢ T)
    (fun q : ℕ × ℕ => 𝒥           q.1 q.2) (fun q : ℕ × ℕ => (1:ℝ)/((q.1:ℝ) * q.2))
  have hnon := cs_noncop_bound m x
  rw [← hT, ← hS] at hnon
  linarith [hsplit, htotal, hnon]

/- ## Choice of dyadic parameters -/

/-- `log y ≤ 2√y - 2` for positive `y`. -/
lemma cs_log_le_two_sqrt (y : ℝ) (hy : 0 < y) : 𝒜        y ≤ 2 * 𝒱         y - 2 := by
  have h1 : 𝒜        (𝒱         y) ≤ 𝒱         y - 1 :=
    Real.log_le_sub_one_of_pos (Real.sqrt_pos.mpr hy)
  have h2 : 𝒜        (𝒱         y) = 𝒜        y / 2 := Real.log_sqrt hy.le
  linarith

/-- For `w ≥ 2^15000` and `1 ≤ m ≤ (log w)³` there is a long run of dyadic blocks
between `256·m²` and `√w`. -/
lemma cs_params (w m : ℕ) (hw : 2^15000 ≤ w) (hm : 1 ≤ m)
    (hmw : (m:ℝ) ≤ (𝒜        w)^3) :
    ∃ j₀ j₁ : ℕ, j₀ ≤ j₁ ∧ 256 * m^2 ≤ 2^j₀ ∧ 2^(j₁+1) ≤ 𝓅        w ∧
      𝒜        w / 8 ≤ ((j₁ - j₀ + 1 : ℕ) : ℝ) := by
  set x := 𝓅        w with hxdef
  set a := Nat.log 2 (256 * m^2) with hadef
  set b := Nat.log 2 x with hbdef
  set L := 𝒜        w with hLdef
  have hw1 : 1 ≤ w := le_trans 𝓺                  hw
  have hwR : (1:ℝ) ≤ (w:ℝ) := by exact_mod_cast hw1
  have hwR0 : (0:ℝ) < (w:ℝ) := by linarith
  have hx1 : 1 ≤ x := by
    rw [hxdef]
    exact ą.mpr           (by omega)
  have hxR0 : (0:ℝ) < (x:ℝ) := by exact_mod_cast hx1
  have hmR1 : (1:ℝ) ≤ (m:ℝ) := by exact_mod_cast hm
  have hlog2pos : (0:ℝ) < 𝒜        2 := by linarith [𝕩                 ]
  have h256 : 0 < 256 * m^2 := Ą           (by norm_num) (pow_pos hm 2)
  -- `L` is large
  have hL : 10397 ≤ L := by
    have h1 : ((2:ℝ))^(15000:ℕ) ≤ (w:ℝ) := by exact_mod_cast hw
    have h2 : 𝒜        ((2:ℝ)^(15000:ℕ)) ≤ L := 𝓇               (by positivity) h1
    rw [𝓔           ] at h2
    push_cast at h2
    linarith [𝕩                 ]
  have hL0 : (0:ℝ) < L := by linarith
  -- `log x > L/2 - log 2`
  have hXlow : L/2 - 𝒜        2 < 𝒜        x := by
    have h1 := Nat.lt_succ_sqrt w
    simp only [𝔚                  ] at h1
    rw [← hxdef] at h1
    have hxx : w < 4*(x*x) := by
      calc w < (x+1)*(x+1) := h1
        _ ≤ (2*x)*(2*x) := 𝖐              (by omega) (by omega)
        _ = 4*(x*x) := by ring
    have hcast : (w:ℝ) < 4*((x:ℝ)*(x:ℝ)) := by exact_mod_cast hxx
    have hxne : (x:ℝ) ≠ 0 := ne_of_gt hxR0
    have h3 : L < 𝒜        (4*((x:ℝ)*(x:ℝ))) := 𝖅               hwR0 hcast
    rw [𝔡            (by norm_num) (mul_ne_zero hxne hxne), 𝔡            hxne hxne] at h3
    have h4 : 𝒜        4 = 2 * 𝒜        2 := by
      rw [show (4:ℝ) = 2^(2:ℕ) by norm_num, 𝓔           ]
      push_cast
      ring
    linarith
  -- upper bound on `a·log 2`
  have haR : (a:ℝ) * 𝒜        2 ≤ 8 * 𝒜        2 + 6 * 𝒜        L := by
    have h1 : (2:ℕ)^(Nat.log 2 (256 * m^2)) ≤ 256 * m^2 := 𝕬                   2 h256.ne'
    rw [← hadef] at h1
    have h2 : ((2:ℝ))^a ≤ ((256 * m^2 : ℕ):ℝ) := by exact_mod_cast h1
    have h3 : 𝒜        ((2:ℝ)^a) ≤ 𝒜        ((256*m^2 : ℕ):ℝ) :=
      𝓇               (by positivity) h2
    rw [𝓔           ] at h3
    have hmne : (m:ℝ) ≠ 0 := by linarith
    have h4 : 𝒜        ((256*m^2 : ℕ):ℝ) = 8*𝒜        2 + 2*𝒜        m := by
      have hc : ((256*m^2 : ℕ):ℝ) = 256 * (m:ℝ)^2 := by push_cast; ring
      rw [hc, 𝔡            (by norm_num) (pow_ne_zero 2 hmne), 𝓔           ,
        show (256:ℝ) = 2^(8:ℕ) by norm_num, 𝓔           ]
      push_cast
      ring
    have h5 : 𝒜        (m:ℝ) ≤ 3 * 𝒜        L := by
      have h6 : 𝒜        (m:ℝ) ≤ 𝒜        (L^(3:ℕ)) :=
        𝓇               (by linarith) hmw
      rwa [𝓔           , show ((3:ℕ):ℝ) = 3 by norm_num] at h6
    linarith
  -- lower bound on `b·log 2`
  have hbR : 𝒜        x < (b:ℝ) * 𝒜        2 + 𝒜        2 := by
    have h1 := 𝔹                        (show (1:ℕ) < 2 by norm_num) x
    simp only [𝔚                  ] at h1
    rw [← hbdef] at h1
    have h2 : (x:ℝ) < (2:ℝ)^(b+1) := by exact_mod_cast h1
    have h3 : 𝒜        x < 𝒜        ((2:ℝ)^(b+1)) := 𝖅               hxR0 h2
    rw [𝓔           ] at h3
    push_cast at h3
    linarith
  -- `√L` bounds
  have hsq : 𝒱         L * 𝒱         L = L := 𝕨                  hL0.le
  have hsq101 : (101:ℝ) ≤ 𝒱         L := by
    refine (𝕄            (by norm_num) hL0.le).mpr ?_
    norm_num
    linarith
  have hsqL : 𝒱         L ≤ L / 101 := by
    rw [le_div_iff₀ (by norm_num)]
    nlinarith [hsq, hsq101, 𝔂                L]
  have hlogL : 𝒜        L ≤ 2 * 𝒱         L - 2 := cs_log_le_two_sqrt L hL0
  have hLlog2 : L * 𝒜        2 ≤ 0.6931471808 * L := by
    have := mul_le_mul_of_nonneg_left (le_of_lt 𝔛                 ) hL0.le
    linarith
  -- `b - a` is large
  have hba : (a:ℝ) + 3 < (b:ℝ) := by
    by_contra hcon
    push Not at hcon
    have h1 : (b:ℝ) * 𝒜        2 ≤ ((a:ℝ) + 3) * 𝒜        2 :=
      mul_le_mul_of_nonneg_right hcon hlog2pos.le
    have h2 : ((a:ℝ)+3) * 𝒜        2 = (a:ℝ)*𝒜        2 + 3*𝒜        2 := by ring
    linarith [𝔛                 ]
  have hban : a + 3 < b := by exact_mod_cast hba
  -- the block count is large
  have hcnt : L/8 + 1 ≤ (b:ℝ) - a := by
    by_contra hcon
    push Not at hcon
    have h1 : ((b:ℝ) - a) * 𝒜        2 ≤ (L/8 + 1) * 𝒜        2 :=
      mul_le_mul_of_nonneg_right (le_of_lt hcon) hlog2pos.le
    have h2 : ((b:ℝ) - a) * 𝒜        2 = (b:ℝ)*𝒜        2 - (a:ℝ)*𝒜        2 := by ring
    have h3 : (L/8 + 1) * 𝒜        2 = L*𝒜        2/8 + 𝒜        2 := by ring
    linarith [𝔛                 ]
  refine ⟨a + 1, b - 1, by omega, ?_, ?_, ?_⟩
  · have h1 := 𝔹                        (show (1:ℕ) < 2 by norm_num) (256*m^2)
    simp only [𝔚                  ] at h1
    rw [← hadef] at h1
    exact h1.le
  · rw [show b - 1 + 1 = b from by omega, hbdef]
    exact 𝕬                   2 (by omega)
  · rw [show (b - 1) - (a + 1) + 1 = b - a - 1 from by omega]
    have hc : ((b - a - 1 : ℕ):ℝ) = (b:ℝ) - a - 1 := by
      rw [show b - a - 1 = b - (a + 1) from by omega,
        Nat.cast_sub (by omega : a + 1 ≤ b)]
      push_cast
      ring
    rw [hc]
    linarith

/- ## The exported theorem -/

/-- **Lemma B.3** (blueprint): for all large `w` and all `1 ≤ m ≤ (log w)³`,
`Σ_{ℓ ≤ w, squarefree, coprime to m} 2^ω(ℓ)/ℓ ≥ c₀·(φ(m)/m)²·(log w)²`. -/
theorem coprime_squarefree_sum_lower :
    ∃ c₀ : ℝ, 0 < c₀ ∧ ∃ w₀ : ℕ, ∀ w : ℕ, w₀ ≤ w → ∀ m : ℕ, 1 ≤ m → (m : ℝ) ≤ (𝒜        w)^3 →
      c₀ * ((𝒲           m : ℝ)/m)^2 * (𝒜        w)^2
        ≤ ∑ ℓ ∈ (𝒢          1 w).filter (fun ℓ => Squarefree ℓ ∧ ℓ.Coprime m),
            (2:ℝ)^(ℓ.primeFactors.card) / ℓ := by
  refine ⟨1/16384, by norm_num, 2^15000, ?_⟩
  intro w hw m hm hmw
  obtain ⟨j₀, j₁, hj, h0, h1, hcount⟩ := cs_params w m hw hm hmw
  have hxx : 𝓅        w * 𝓅        w ≤ w := by
    have := 𝖙            w
    rwa [pow_two] at this
  have hS := cs_dyadic m (𝓅        w) hm j₀ j₁ hj h0 h1
  have hpair := cs_coprime_pairs_lower m (𝓅        w)
  have hsum := cs_pairs_to_sum m (𝓅        w) w hxx
  set S := ∑ a ∈ (𝒢          1 (𝓅        w)).filter
      (fun a => Squarefree a ∧ 𝒥           a m), (1:ℝ)/a with hSdef
  set L := 𝒜        w with hLdef
  set φ := (m.totient : ℝ) with hφdef
  set M := (m : ℝ) with hMdef
  have hM1 : (1:ℝ) ≤ M := by
    rw [hMdef]
    exact_mod_cast hm
  have hM0 : (0:ℝ) < M := by linarith
  have hMne : M ≠ 0 := ne_of_gt hM0
  have hφ0 : (0:ℝ) < φ := by
    rw [hφdef]
    exact_mod_cast 𝔊.mpr               hm
  have hL0 : (0:ℝ) ≤ L := by
    rw [hLdef]
    apply 𝓪              
    have hw1 : 1 ≤ w := le_trans 𝓺                  hw
    exact_mod_cast hw1
  have hS0 : (0:ℝ) ≤ S := by
    rw [hSdef]
    exact 𝓀                 (fun a _ => by positivity)
  have hφM : (0:ℝ) ≤ φ/(8*M) := div_nonneg hφ0.le (by linarith)
  -- S is large
  have hc1 : L/8 * (φ/(8*M)) ≤ ((j₁ - j₀ + 1 : ℕ):ℝ) * (φ/(8*M)) :=
    mul_le_mul_of_nonneg_right hcount hφM
  have he : ((j₁ - j₀ + 1 : ℕ):ℝ) * (φ/(8*M)) = ((j₁ - j₀ + 1 : ℕ):ℝ) * φ/(8*M) := by
    ring
  have hSlow : L/8 * (φ/(8*M)) ≤ S := by linarith [hS, hc1, he]
  have hSlow0 : (0:ℝ) ≤ L/8 * (φ/(8*M)) :=
    mul_nonneg (div_nonneg hL0 (by norm_num)) hφM
  have hsq := mul_self_le_mul_self hSlow0 hSlow
  have heq : 1/16384 * (φ/M)^2 * L^2
      = (L/8 * (φ/(8*M))) * (L/8 * (φ/(8*M))) / 4 := by
    field_simp
    ring
  calc 1/16384 * (φ/M)^2 * L^2
      = (L/8 * (φ/(8*M))) * (L/8 * (φ/(8*M))) / 4 := heq
    _ ≤ S * S / 4 := by linarith [hsq]
    _ ≤ _ := hpair
    _ ≤ _ := hsum


end

/- ═════ MODULE: PairSieveCore884.lean ═════ -/
section
/-
# Erdős 884 — the pair sieve (Lemma B, bullets 1–5)

A Selberg sieve detecting prime pairs `(n, n+h)`: we sieve the values `n(n+h)` for
`n ∈ [1, M]` by the primes up to `z`.  The density is `ν(d) = ρ_h(d)/d` where `ρ_h` is
multiplicative with `ρ_h(p) = 1` if `p ∣ 2h` and `2` otherwise (the number of roots of
`X(X+h) mod p` for even `h`; using `2h` instead of `h` makes `ν(2) = 1/2 < 1`
unconditionally, and agrees with the root count whenever `h` is even).
-/


open Finset ArithmeticFunction
open scoped ArithmeticFunction.omega

/-- `ρ_h`: the multiplicative function with `ρ_h(p) = 1` if `p ∣ 2h` and `2` otherwise. -/
noncomputable def rhoFun (h : ℕ) : ArithmeticFunction ℝ :=
  𝕿                                   (fun p => if p ∣ 2 * h then (1 : ℝ) else 2)

lemma rhoFun_apply_prime {p : ℕ} (hp : p.Prime) (h : ℕ) :
    rhoFun h p = if p ∣ 2 * h then (1 : ℝ) else 2 := by
  rw [rhoFun, 𝒸                                         hp.ne_zero, hp.primeFactors,
    Ŀ                    ]

/-- The density function of the pair sieve: `ν(d) = ρ_h(d)/d`. -/
noncomputable def pairNu (h : ℕ) : ArithmeticFunction ℝ := (rhoFun h).pdiv .id

lemma pairNu_apply (h d : ℕ) : pairNu h d = rhoFun h d / d := by
  simp [pairNu, 𝓥                            , 𝓜                              ,
    𝓫                          ]

/-- The Selberg sieve detecting prime pairs `(n, n+h)`, `n ∈ [1,M]`, sieving by primes
`≤ z`.  Support: the values `n(n+h)`; weights `1`; total mass `M`; level `z`. -/
noncomputable def pairSieve (M h : ℕ) (z : ℝ) (hz : 1 ≤ z) : SelbergSieve where
  support := (𝒢          1 M).image (fun n => n * (n + h))
  prodPrimes := primorial ⌊z⌋₊
  prodPrimes_squarefree := Sieve.primorial_squarefree _
  weights := fun _ => 1
  weights_nonneg := fun _ => zero_le_one
  totalMass := (M : ℝ)
  nu := pairNu h
  nu_mult := by unfold pairNu rhoFun; arith_mult
  nu_pos_of_prime := fun p hp _ => by
    simp only [pairNu, 𝓥                            , rhoFun_apply_prime hp,
      𝓜                              , 𝓫                          ]
    have hp0 : (0:ℝ) < p := by exact_mod_cast hp.pos
    split_ifs <;> positivity
  nu_lt_one_of_prime := fun p hp _ => by
    simp only [pairNu, 𝓥                            , rhoFun_apply_prime hp,
      𝓜                              , 𝓫                          ]
    have hp0 : (0:ℝ) < p := by exact_mod_cast hp.pos
    rw [div_lt_one hp0]
    split_ifs with hdvd
    · exact_mod_cast hp.one_lt
    · have hp2 : p ≠ 2 := fun h2 => hdvd (h2 ▸ ⟨h, rfl⟩)
      have h3 : 3 ≤ p := by have := hp.two_le; omega
      exact_mod_cast (by omega : 2 < p)
  level := z
  one_le_level := hz

@[simp] lemma pairSieve_prodPrimes (M h : ℕ) (z : ℝ) (hz : 1 ≤ z) :
    (pairSieve M h z hz).prodPrimes = primorial ⌊z⌋₊ := rfl

@[simp] lemma pairSieve_level (M h : ℕ) (z : ℝ) (hz : 1 ≤ z) :
    (pairSieve M h z hz).level = z := rfl

@[simp] lemma pairSieve_nu (M h : ℕ) (z : ℝ) (hz : 1 ≤ z) :
    (pairSieve M h z hz).nu = pairNu h := rfl

@[simp] lemma pairSieve_totalMass (M h : ℕ) (z : ℝ) (hz : 1 ≤ z) :
    (pairSieve M h z hz).totalMass = (M : ℝ) := rfl

/- ## Counting the roots of `X(X+h)` modulo `d` -/

/-- The number of residues `r < d` with `d ∣ r(r+h)`. -/
def nroots (h d : ℕ) : ℕ := ((𝒦            d).filter (fun r => d ∣ r * (r + h))).card

lemma nroots_zero (h : ℕ) : nroots h 0 = 0 := by simp [nroots]

lemma nroots_one (h : ℕ) : nroots h 1 = 1 := by simp [nroots]

/-- Divisibility of `n(n+h)` by `d` only depends on `n mod d`. -/
lemma dvd_shift_iff_mod (d h n : ℕ) : d ∣ n * (n + h) ↔ d ∣ (n % d) * (n % d + h) := by
  have h1 : (n % d) * (n % d + h) ≡ n * (n + h) [MOD d] :=
    (𝖖             n d).mul ((𝖖             n d).add_right h)
  constructor
  · intro hdvd
    exact 𝓯.mp                      (h1.trans (𝓯.mpr                      hdvd))
  · intro hdvd
    exact 𝓯.mp                      (h1.symm.trans (𝓯.mpr                      hdvd))

/-- The root count as the size of the zero set of `x(x+h)` in `ZMod d`. -/
lemma nroots_eq_card_zmod (h d : ℕ) [NeZero d] :
    nroots h d =
      (𝖑.filter           (fun x : ZMod d => x * (x + (h : ZMod d)) = 0)).card := by
  unfold nroots
  apply 𝕶               (fun (r : ℕ) _ => (r : ZMod d))
  · intro r hr
    simp only [𝒞                , 𝒿               ] at hr
    simp only [𝒞                , 𝓦              , true_and]
    have hc : ((r * (r + h) : ℕ) : ZMod d) = 0 := (𝓨                        _ _).mpr hr.2
    push_cast at hc
    exact hc
  · intro r₁ hr₁ r₂ hr₂ heq
    simp only [𝒞                , 𝒿               ] at hr₁ hr₂
    have := congrArg ZMod.val heq
    rwa [𝕣                   hr₁.1, 𝕣                   hr₂.1] at this
  · intro x hx
    simp only [𝒞                , 𝓦              , true_and] at hx
    have hval : x.val ∈ (𝒦            d).filter (fun r => d ∣ r * (r + h)) := by
      simp only [𝒞                , 𝒿               ]
      refine ⟨ZMod.val_lt x, (𝓨                        _ _).mp ?_⟩
      push_cast
      rw [𝔳                         x]
      exact hx
    exact ⟨x.val, hval, 𝔳                         x⟩

/-- CRT: the root count is multiplicative. -/
lemma nroots_mul (h : ℕ) {m n : ℕ} (hcop : 𝒥           m n) :
    nroots h (m * n) = nroots h m * nroots h n := by
  rcases 𝓙                  m with rfl | hm
  · have hn1 : n = 1 := by simpa using hcop
    subst hn1; simp [nroots_zero, nroots_one]
  rcases 𝓙                  n with rfl | hn
  · have hm1 : m = 1 := by simpa using hcop
    subst hm1; simp [nroots_zero, nroots_one]
  haveI : NeZero m := ⟨hm.ne'⟩
  haveI : NeZero n := ⟨hn.ne'⟩
  haveI : NeZero (m * n) := ⟨by positivity⟩
  rw [nroots_eq_card_zmod, nroots_eq_card_zmod, nroots_eq_card_zmod,
    ← œ                  , ← ō                    , ĭ                       ]
  have crt := ZMod.chineseRemainder hcop
  have hiff : ∀ x : ZMod (m * n),
      (x * (x + (h : ZMod (m * n))) = 0) ↔
        ((crt x).1 * ((crt x).1 + (h : ZMod m)) = 0 ∧
          (crt x).2 * ((crt x).2 + (h : ZMod n)) = 0) := by
    intro x
    rw [← EmbeddingLike.map_eq_zero_iff (f := crt), map_mul, map_add, map_natCast,
      Prod.ext_iff]
    simp [Prod.fst_mul, Prod.fst_add, Prod.snd_mul, Prod.snd_add]
  apply 𝕶               (fun x _ => crt x)
  · intro x hxmem
    simp only [𝒞                , 𝓦              , true_and] at hxmem ⊢
    exact (hiff x).mp hxmem
  · intro x₁ _ x₂ _ heq
    exact crt.injective heq
  · intro y hy
    simp only [𝒞                , 𝓦              , true_and] at hy
    refine ⟨crt.symm y, ?_, crt.apply_symm_apply y⟩
    simp only [𝒞                , 𝓦              , true_and]
    rw [hiff (crt.symm y), crt.apply_symm_apply y]
    exact hy

/-- Root count at a prime: `1` root if `p ∣ 2h`, else `2` (`h` even). -/
lemma nroots_prime {p : ℕ} (hp : p.Prime) {h : ℕ} (heven : 2 ∣ h) :
    nroots h p = if p ∣ 2 * h then 1 else 2 := by
  haveI : NeZero p := ⟨hp.ne_zero⟩
  haveI : Fact p.Prime := ⟨hp⟩
  rw [nroots_eq_card_zmod]
  have hset : (𝖑.filter           (fun x : ZMod p => x * (x + (h : ZMod p)) = 0))
      = {0, -(h : ZMod p)} := by
    ext x
    simp only [𝒞                , 𝓦              , true_and, 𝕧                ,
      𝕐                   ]
    constructor
    · intro hx
      rcases mul_eq_zero.mp hx with h0 | h1
      · exact Or.inl h0
      · exact Or.inr (eq_neg_of_add_eq_zero_left h1)
    · rintro (rfl | rfl)
      · simp
      · simp
  rw [hset]
  by_cases hph : p ∣ h
  · have h0 : (h : ZMod p) = 0 := (𝓨                        _ _).mpr hph
    rw [if_pos (hph.mul_left 2), h0, neg_zero]
    simp
  · have h0 : (h : ZMod p) ≠ 0 := fun hc => hph ((𝓨                        _ _).mp hc)
    have hnodvd : ¬ p ∣ 2 * h := by
      intro hc
      rcases (𝕍                 hp).mp hc with h2 | hh
      · have hp2 : p = 2 := (𝓏                          hp 𝖕            ).mp h2
        exact hph (hp2 ▸ heven)
      · exact hph hh
    rw [if_neg hnodvd]
    have hne : (0 : ZMod p) ∉ ({-(h : ZMod p)} : Finset (ZMod p)) := by
      simp only [𝕐                   ]
      intro hc
      exact h0 (neg_eq_zero.mp hc.symm)
    rw [𝔨                            hne, ő                    ]

/- ## `ρ_h` equals the root count on squarefree numbers (for even `h`) -/

/-- The root count as an arithmetic function. -/
def nrootsA (h : ℕ) : ArithmeticFunction ℕ := ⟨nroots h, nroots_zero h⟩

@[simp] lemma nrootsA_apply (h d : ℕ) : nrootsA h d = nroots h d := rfl

lemma nrootsA_isMultiplicative (h : ℕ) : (nrootsA h).IsMultiplicative := by
  constructor
  · exact nroots_one h
  · intro m n hcop
    exact nroots_mul h hcop

lemma nroots_eq_prod_primeFactors (h : ℕ) {d : ℕ} (hd : Squarefree d) :
    nroots h d = ∏ p ∈ d.primeFactors, nroots h p := by
  have hmap := (nrootsA_isMultiplicative h).map_prod_of_subset_primeFactors d
    d.primeFactors Finset.Subset.rfl
  simp only [nrootsA_apply] at hmap
  conv_lhs => rw [← 𝒶                                   hd]
  exact hmap

lemma rhoFun_eq_nroots {h : ℕ} (heven : 2 ∣ h) {d : ℕ} (hd : Squarefree d) :
    rhoFun h d = (nroots h d : ℝ) := by
  rw [rhoFun, 𝒸                                         hd.ne_zero,
    nroots_eq_prod_primeFactors h hd]
  push_cast
  apply 𝓑                 rfl
  intro p hp
  rw [nroots_prime (𝒴                             hp) heven]
  split_ifs <;> norm_num

lemma rhoFun_le_two_pow (h : ℕ) {d : ℕ} (hd : d ≠ 0) :
    rhoFun h d ≤ 2 ^ d.primeFactors.card := by
  rw [rhoFun, 𝒸                                         hd]
  calc ∏ p ∈ d.primeFactors, (if p ∣ 2 * h then (1:ℝ) else 2)
      ≤ ∏ p ∈ d.primeFactors, (2:ℝ) := by
        apply 𝓷                  
        · intro p _; split_ifs <;> norm_num
        · intro p _; split_ifs <;> norm_num
    _ = 2 ^ d.primeFactors.card := by rw [𝔞                ]

/- ## Counting a residue class in `[1, M]` -/

lemma range_succ_eq_insert_Icc (M : ℕ) :
    𝒦            (M + 1) = insert 0 (𝒢          1 M) := by
  ext n
  simp only [𝒿               , 𝕧                , 𝒩             ]
  omega

/-- The number of `n ∈ [1, M]` in a fixed residue class mod `d` is within `1`
of `M/d`. -/
lemma card_Icc_filter_mod (M : ℕ) {d r : ℕ} (hd : 0 < d) (hr : r < d) :
    |(((𝒢          1 M).filter (fun n => n % d = r)).card : ℝ) - M / d| ≤ 1 := by
  have hcount : ((𝒦            (M + 1)).filter (fun n => n % d = r)).card
      = (M + 1) / d + if r < (M + 1) % d then 1 else 0 := by
    have h1 : (𝒦            (M + 1)).filter (fun n => n % d = r)
        = (𝒦            (M + 1)).filter (fun x => x ≡ r [MOD d]) := by
      apply 𝓣                  
      intro n _
      simp [Nat.ModEq, 𝖇                hr]
    rw [h1, ← Nat.count_eq_card_filter_range, Nat.count_modEq_card _ hd r,
      𝖇                hr]
  have hsplit : ((𝒦            (M + 1)).filter (fun n => n % d = r)).card
      = ((𝒢          1 M).filter (fun n => n % d = r)).card
        + if r = 0 then 1 else 0 := by
    rw [range_succ_eq_insert_Icc, Ŏ                   ]
    by_cases hr0 : r = 0
    · rw [if_pos (show (0:ℕ) % d = r by rw [𝖘           , hr0]), if_pos hr0,
        𝔨                            (by simp)]
    · rw [if_neg (show ¬ (0:ℕ) % d = r by
        rw [𝖘           ]; exact fun hc => hr0 hc.symm), if_neg hr0, add_zero]
  have hkey : ((𝒢          1 M).filter (fun n => n % d = r)).card
        + (if r = 0 then 1 else 0)
      = (M + 1) / d + if r < (M + 1) % d then 1 else 0 := by
    rw [← hsplit, hcount]
  have hdm : d * ((M + 1) / d) + (M + 1) % d = M + 1 := 𝔭               (M + 1) d
  have hsd : (M + 1) % d < d := 𝔲          _ hd
  set c := ((𝒢          1 M).filter (fun n => n % d = r)).card with hcdef
  set a := (M + 1) / d with hadef
  set s := (M + 1) % d with hsdef
  have hdR : (0:ℝ) < d := by exact_mod_cast hd
  have hdmR : (d:ℝ) * a + s = M + 1 := by exact_mod_cast hdm
  have hsdR : (s:ℝ) + 1 ≤ d := by exact_mod_cast hsd
  have hs0 : (0:ℝ) ≤ s := by positivity
  have hub : (M:ℝ) / d ≤ c + 1 := by
    rw [div_le_iff₀ hdR]
    rcases eq_or_ne r 0 with hr0 | hr0
    · rw [if_pos hr0] at hkey
      by_cases hε : r < s
      · rw [if_pos hε] at hkey
        have hca : (c:ℝ) = a := by exact_mod_cast (by omega : c = a)
        rw [hca]; nlinarith
      · rw [if_neg hε] at hkey
        have hs0' : s = 0 := by omega
        have hca : (c:ℝ) + 1 = a := by exact_mod_cast hkey
        have : (s:ℝ) = 0 := by exact_mod_cast hs0'
        nlinarith
    · rw [if_neg hr0] at hkey
      by_cases hε : r < s
      · rw [if_pos hε] at hkey
        have hca : (c:ℝ) = a + 1 := by exact_mod_cast hkey
        rw [hca]; nlinarith
      · rw [if_neg hε] at hkey
        have hca : (c:ℝ) = a := by exact_mod_cast (by omega : c = a)
        rw [hca]; nlinarith
  have hlb : (c:ℝ) - 1 ≤ M / d := by
    rw [le_div_iff₀ hdR]
    rcases eq_or_ne r 0 with hr0 | hr0
    · rw [if_pos hr0] at hkey
      by_cases hε : r < s
      · rw [if_pos hε] at hkey
        have hs1 : (1:ℝ) ≤ s := by exact_mod_cast (by omega : 1 ≤ s)
        have hca : (c:ℝ) = a := by exact_mod_cast (by omega : c = a)
        rw [hca]; nlinarith
      · rw [if_neg hε] at hkey
        have hca : (c:ℝ) + 1 = a := by exact_mod_cast hkey
        nlinarith
    · rw [if_neg hr0] at hkey
      by_cases hε : r < s
      · rw [if_pos hε] at hkey
        have hs1 : (1:ℝ) ≤ s := by exact_mod_cast (by omega : 1 ≤ s)
        have hca : (c:ℝ) = a + 1 := by exact_mod_cast hkey
        rw [hca]; nlinarith
      · rw [if_neg hε] at hkey
        have hca : (c:ℝ) = a := by exact_mod_cast (by omega : c = a)
        rw [hca]; nlinarith
  rw [abs_le]
  constructor <;> linarith

/- ## The multiplicity sum and remainder of the pair sieve -/

@[simp] lemma pairSieve_support (M h : ℕ) (z : ℝ) (hz : 1 ≤ z) :
    (pairSieve M h z hz).support = (𝒢          1 M).image (fun n => n * (n + h)) := rfl

@[simp] lemma pairSieve_weights (M h : ℕ) (z : ℝ) (hz : 1 ≤ z) :
    (pairSieve M h z hz).weights = fun _ => 1 := rfl

lemma mul_shift_injOn (h M : ℕ) :
    𝕂         (fun n => n * (n + h)) ((𝒢          1 M : Finset ℕ) : Set ℕ) := by
  intro a ha b hb heq
  simp only [Ő             , 𝕡          ] at ha hb
  dsimp only at heq
  rcases Nat.lt_trichotomy a b with hab | hab | hab
  · exact absurd heq
      (𝕔            (mul_lt_mul'' hab (by omega) (𝔒           _) (𝔒           _)))
  · exact hab
  · exact absurd heq.symm
      (𝕔            (mul_lt_mul'' hab (by omega) (𝔒           _) (𝔒           _)))

lemma pairSieve_multSum (M h : ℕ) (z : ℝ) (hz : 1 ≤ z) (d : ℕ) :
    BoundingSieve.multSum (s := (pairSieve M h z hz).toBoundingSieve) d
      = (((𝒢          1 M).filter (fun n => d ∣ n * (n + h))).card : ℝ) := by
  unfold BoundingSieve.multSum
  simp only [pairSieve_support, pairSieve_weights]
  rw [𝓽                (mul_shift_injOn h M)]
  simp only [𝔤               ]

/-- The key remainder estimate: for squarefree `d` and even `h`,
`|multSum d − ν(d)·M| ≤ 2^ω(d)`. -/
lemma pairSieve_abs_rem_le (M h : ℕ) (z : ℝ) (hz : 1 ≤ z) (heven : 2 ∣ h)
    {d : ℕ} (hd : Squarefree d) :
    |BoundingSieve.rem (s := (pairSieve M h z hz).toBoundingSieve) d|
      ≤ 2 ^ d.primeFactors.card := by
  have hd0 : 0 < d := 𝓘                  hd.ne_zero
  have hmaps : Set.MapsTo (fun n => n % d)
      (((𝒢          1 M).filter (fun n => d ∣ n * (n + h)) : Finset ℕ) : Set ℕ)
      (((𝒦            d).filter (fun r => d ∣ r * (r + h)) : Finset ℕ) : Set ℕ) := by
    intro n hn
    rw [𝓆             , 𝒞                ] at hn
    rw [𝓆             , 𝒞                , 𝒿               ]
    exact ⟨𝔲          n hd0, (dvd_shift_iff_mod d h n).mp hn.2⟩
  have hdecomp := Ř                                 hmaps
  have hfib : ∀ r ∈ (𝒦            d).filter (fun r => d ∣ r * (r + h)),
      (((𝒢          1 M).filter (fun n => d ∣ n * (n + h))).filter
          (fun n => n % d = r))
        = (𝒢          1 M).filter (fun n => n % d = r) := by
    intro r hr
    rw [𝒞                , 𝒿               ] at hr
    rw [𝔏                   ]
    apply 𝓣                  
    intro n _
    constructor
    · exact fun hx => hx.2
    · intro hx
      exact ⟨(dvd_shift_iff_mod d h n).mpr (by rw [hx]; exact hr.2), hx⟩
  have hdecomp' : (((𝒢          1 M).filter (fun n => d ∣ n * (n + h))).card : ℝ)
      = ∑ r ∈ (𝒦            d).filter (fun r => d ∣ r * (r + h)),
          (((𝒢          1 M).filter (fun n => n % d = r)).card : ℝ) := by
    rw [hdecomp, 𝕕           ]
    apply 𝒪                rfl
    intro r hr
    rw [hfib r hr]
  have hnu : pairNu h d * (M : ℝ)
      = ∑ _r ∈ (𝒦            d).filter (fun r => d ∣ r * (r + h)), (M : ℝ) / d := by
    rw [𝒾               , nsmul_eq_mul, pairNu_apply, rhoFun_eq_nroots heven hd]
    have hcard : (((𝒦            d).filter (fun r => d ∣ r * (r + h))).card : ℝ)
        = (nroots h d : ℝ) := rfl
    rw [hcard]
    ring
  unfold BoundingSieve.rem
  rw [pairSieve_multSum, pairSieve_nu, pairSieve_totalMass]
  calc |(((𝒢          1 M).filter (fun n => d ∣ n * (n + h))).card : ℝ)
        - pairNu h d * (M : ℝ)|
      = |∑ r ∈ (𝒦            d).filter (fun r => d ∣ r * (r + h)),
          ((((𝒢          1 M).filter (fun n => n % d = r)).card : ℝ) - (M : ℝ) / d)| := by
        rw [hdecomp', hnu, 𝓭                     ]
    _ ≤ ∑ r ∈ (𝒦            d).filter (fun r => d ∣ r * (r + h)),
          |(((𝒢          1 M).filter (fun n => n % d = r)).card : ℝ) - (M : ℝ) / d| :=
        ś                         _ _
    _ ≤ ∑ _r ∈ (𝒦            d).filter (fun r => d ∣ r * (r + h)), (1 : ℝ) := by
        apply 𝒰                
        intro r hr
        rw [𝒞                , 𝒿               ] at hr
        exact card_Icc_filter_mod M hd0 hr.1
    _ = (nroots h d : ℝ) := by
        rw [𝒾               , nsmul_eq_mul, mul_one]
        rfl
    _ = rhoFun h d := (rhoFun_eq_nroots heven hd).symm
    _ ≤ 2 ^ d.primeFactors.card := rhoFun_le_two_pow h hd.ne_zero

/- ## The error sum bound -/

lemma omega_eq_card_primeFactors (d : ℕ) :
    𝖂                                      d = d.primeFactors.card := by
  rw [𝖁                                           , ← List.card_toFinset]
  rfl

/- ## Prime pairs land in the sifted set -/

open scoped Classical in
lemma pairs_card_le_siftedSum_add (M h : ℕ) (z : ℝ) (hz : 1 ≤ z) (hh : 0 < h)
    (_hM : 1 ≤ M) :
    (((𝒢          1 M).filter (fun n => 𝒳         n ∧ 𝒳         (n + h))).card : ℝ)
      ≤ BoundingSieve.siftedSum (s := (pairSieve M h z hz).toBoundingSieve) + (z + 1) := by
  have hsift := Sieve.siftedSum_eq (pairSieve M h z hz) (fun _ _ => rfl) z hz rfl
  set A := (𝒢          1 M).filter (fun n => 𝒳         n ∧ 𝒳         (n + h)) with hA
  have hsplit : A.card = (A.filter (fun n : ℕ => (n:ℝ) ≤ z)).card
      + (A.filter (fun n : ℕ => ¬ ((n:ℝ) ≤ z))).card :=
    (𝔐                                      (fun n : ℕ => (n:ℝ) ≤ z)).symm
  have h1 : (A.filter (fun n : ℕ => (n:ℝ) ≤ z)).card ≤ ⌊z⌋₊ := by
    have hsub : A.filter (fun n : ℕ => (n:ℝ) ≤ z) ⊆ 𝒢          1 ⌊z⌋₊ := by
      intro n hn
      rw [𝒞                , hA, 𝒞                , 𝒩             ] at hn
      rw [𝒩             ]
      exact ⟨hn.1.1.1, 𝓹            hn.2⟩
    calc (A.filter (fun n : ℕ => (n:ℝ) ≤ z)).card ≤ (𝒢          1 ⌊z⌋₊).card :=
          𝓊                   hsub
      _ = ⌊z⌋₊ := by rw [𝔈           ]; omega
  have h2 : (A.filter (fun n : ℕ => ¬ ((n:ℝ) ≤ z))).card
      ≤ (((pairSieve M h z hz).support).filter
          (fun d => ∀ p : ℕ, p.Prime → (p:ℝ) ≤ z → ¬ p ∣ d)).card := by
    apply 𝓵                            (fun n => n * (n + h))
    · intro n hn
      have hn' : n ∈ A.filter (fun n : ℕ => ¬ ((n:ℝ) ≤ z)) := hn
      rw [𝒞                , hA, 𝒞                , 𝒩             ] at hn'
      obtain ⟨⟨⟨hn1, hnM⟩, hp, hq⟩, hzn⟩ := hn'
      have hgoal : n * (n + h) ∈ ((pairSieve M h z hz).support).filter
          (fun d => ∀ p : ℕ, p.Prime → (p:ℝ) ≤ z → ¬ p ∣ d) := by
        rw [𝒞                ]
        constructor
        · rw [pairSieve_support]
          exact ň                       _ (𝒩.mpr              ⟨hn1, hnM⟩)
        · intro p hpp hpz hpdvd
          rcases (𝕍                 hpp).mp hpdvd with hd | hd
          · rcases (𝓏                          hpp hp).mp hd with rfl
            exact hzn hpz
          · have hpn : p = n + h := (𝓏                          hpp hq).mp hd
            apply hzn
            have hle : ((n + h : ℕ) : ℝ) ≤ z := by rw [← hpn]; exact hpz
            push_cast at hle
            have hh0 : (0:ℝ) ≤ h := by positivity
            linarith
      exact hgoal
    · apply (mul_shift_injOn h M).mono
      intro n hn
      have hn' : n ∈ A.filter (fun n : ℕ => ¬ ((n:ℝ) ≤ z)) := hn
      have hnA : n ∈ A := 𝔱                        _ hn'
      rw [hA] at hnA
      exact 𝓆.mpr              (𝔱                        _ hnA)
  rw [hsift]
  have hfloor : ((⌊z⌋₊ : ℕ) : ℝ) ≤ z := 𝔇            (by linarith)
  have h1R : ((A.filter (fun n : ℕ => (n:ℝ) ≤ z)).card : ℝ) ≤ z :=
    le_trans (by exact_mod_cast h1) hfloor
  have h2R : ((A.filter (fun n : ℕ => ¬ ((n:ℝ) ≤ z))).card : ℝ)
      ≤ ((((pairSieve M h z hz).support).filter
          (fun d => ∀ p : ℕ, p.Prime → (p:ℝ) ≤ z → ¬ p ∣ d)).card : ℝ) := by
    exact_mod_cast h2
  have hAR : (A.card : ℝ) = ((A.filter (fun n : ℕ => (n:ℝ) ≤ z)).card : ℝ)
      + ((A.filter (fun n : ℕ => ¬ ((n:ℝ) ≤ z))).card : ℝ) := by
    exact_mod_cast hsplit
  rw [hAR]
  linarith

/- ## The main sieve bound for prime pairs -/

theorem pairSieve_pairs_le (M h : ℕ) (z : ℝ) (hz : 1 ≤ z) (heven : 2 ∣ h) (hh : 0 < h)
    (hM : 1 ≤ M) :
    (((𝒢          1 M).filter (fun n => 𝒳         n ∧ 𝒳         (n+h))).card : ℝ)
      ≤ (M : ℝ) / (pairSieve M h z hz).selbergBoundingSum
        + ∑ d ∈ 𝒢          1 ⌊z⌋₊, (6:ℝ)^(d.primeFactors.card) + (z + 1) := by
  have hpairs := pairs_card_le_siftedSum_add M h z hz hh hM
  refine hpairs.trans ?_
  have hb := SelbergSieve.selberg_bound_simple (pairSieve M h z hz)
  simp only [pairSieve_totalMass, pairSieve_prodPrimes, pairSieve_level] at hb
  refine ((add_le_add_iff_right (z + 1)).mpr hb).trans ?_
  refine (add_le_add_iff_right (z + 1)).mpr ?_
  refine (add_le_add_iff_left _).mpr ?_
  -- error sum ≤ ∑_{d ≤ ⌊z⌋} 6^ω(d)
  refine le_trans (𝒰                
    (g := fun d : ℕ => if (d:ℝ) ≤ z then (6:ℝ) ^ d.primeFactors.card else 0) ?_) ?_
  · intro d hd
    have hsq : Squarefree d :=
      (Sieve.primorial_squarefree _).squarefree_of_dvd (Nat.dvd_of_mem_divisors hd)
    change (if (d : ℝ) ≤ z then
      (3 : ℝ) ^ (ω d) * |(pairSieve M h z hz).toBoundingSieve.rem d| else 0) ≤
      (if (d : ℝ) ≤ z then (6 : ℝ) ^ d.primeFactors.card else 0)
    by_cases hdz : (d : ℝ) ≤ z
    · rw [if_pos hdz, if_pos hdz]
      calc (3:ℝ) ^ (ω d)
            * |BoundingSieve.rem (s := (pairSieve M h z hz).toBoundingSieve) d|
          ≤ (3:ℝ) ^ (ω d) * 2 ^ d.primeFactors.card := by
            apply mul_le_mul_of_nonneg_left (pairSieve_abs_rem_le M h z hz heven hsq)
            positivity
        _ = (6:ℝ) ^ d.primeFactors.card := by
            rw [omega_eq_card_primeFactors, ← mul_pow]
            norm_num
    · simp [hdz]
  · rw [← 𝓃                ]
    apply 𝒬                                    
    · intro d hd
      rw [𝒞                ] at hd
      rw [𝒩             ]
      exact ⟨𝕌                       hd.1, 𝓹            hd.2⟩
    · intro d _ _
      positivity

/- ## Lower bound for the Selberg bounding sum -/

theorem pairSieve_boundingSum_ge (M h : ℕ) (z : ℝ) (hz : 1 ≤ z) (_heven : 2 ∣ h)
    (_hh : 0 < h) :
    ∑ ℓ ∈ (𝒢          1 ⌊𝒱         z⌋₊).filter
        (fun ℓ => Squarefree ℓ ∧ ℓ.Coprime (2*h)),
        (2:ℝ)^(ℓ.primeFactors.card) / ℓ
      ≤ (pairSieve M h z hz).selbergBoundingSum := by
  have hz0 : (0:ℝ) ≤ z := by linarith
  -- every ℓ in the index set is a divisor of the primorial with ℓ² ≤ z
  have hmem : ∀ ℓ ∈ (𝒢          1 ⌊𝒱         z⌋₊).filter
      (fun ℓ => Squarefree ℓ ∧ ℓ.Coprime (2*h)),
      ℓ ∈ (primorial ⌊z⌋₊).divisors.filter (fun l : ℕ => (l:ℝ)^2 ≤ z) := by
    intro ℓ hℓ
    rw [𝒞                , 𝒩             ] at hℓ
    obtain ⟨⟨hℓ1, hℓsqrt⟩, hℓsq, hℓcop⟩ := hℓ
    have hℓR : (ℓ:ℝ) ≤ 𝒱         z :=
      le_trans (Nat.cast_le.mpr hℓsqrt) (𝔇            (𝔂                z))
    have hsq : ((ℓ:ℝ))^2 ≤ z := by
      calc ((ℓ:ℝ))^2 ≤ (𝒱         z)^2 := by gcongr
        _ = z := 𝕃            hz0
    have hdvd : ℓ ∣ primorial ⌊z⌋₊ := by
      rw [← 𝒶                                   hℓsq]
      apply Sieve.prod_primes_dvd_of_dvd
      · intro p hp
        rw [Sieve.prime_dvd_primorial_iff _ _ (𝒴                             hp)]
        have hpl : p ≤ ℓ := 𝓌             (by omega) (𝓛                           hp)
        have hsz : 𝒱         z ≤ z := Real.sqrt_le_self z hz
        exact le_trans hpl (le_trans hℓsqrt (Nat.floor_mono hsz))
      · intro p hp
        exact 𝒴                             hp
    rw [𝒞                , 𝓲               ]
    exact ⟨⟨hdvd, (Sieve.primorial_squarefree _).ne_zero⟩, hsq⟩
  -- termwise: 2^ω(ℓ)/ℓ = ν(ℓ) ≤ g(ℓ)
  have hterm : ∀ ℓ ∈ (𝒢          1 ⌊𝒱         z⌋₊).filter
      (fun ℓ => Squarefree ℓ ∧ ℓ.Coprime (2*h)),
      (2:ℝ)^(ℓ.primeFactors.card) / ℓ
        ≤ SelbergSieve.selbergTerms (pairSieve M h z hz).toBoundingSieve ℓ := by
    intro ℓ hℓ
    have hℓdvd : ℓ ∣ primorial ⌊z⌋₊ := by
      have hm := hmem ℓ hℓ
      rw [𝒞                , 𝓲               ] at hm
      exact hm.1.1
    rw [𝒞                , 𝒩             ] at hℓ
    obtain ⟨⟨hℓ1, _⟩, hℓsq, hℓcop⟩ := hℓ
    have hnu_eq : pairNu h ℓ = (2:ℝ)^(ℓ.primeFactors.card) / ℓ := by
      rw [pairNu_apply, rhoFun, 𝒸                                         hℓsq.ne_zero]
      congr 1
      calc (∏ p ∈ ℓ.primeFactors, if p ∣ 2*h then (1:ℝ) else 2)
          = ∏ _p ∈ ℓ.primeFactors, (2:ℝ) := by
            apply 𝓑                 rfl
            intro p hp
            rw [if_neg]
            intro hpdvd
            have hpp := 𝒴                             hp
            have hone : p ∣ 1 :=
              hℓcop ▸ 𝕢           (𝓛                           hp) hpdvd
            exact hpp.ne_one (Ć.mp           hone)
        _ = (2:ℝ) ^ ℓ.primeFactors.card := by rw [𝔞                ]
    rw [SelbergSieve.selbergTerms_apply, pairSieve_nu, ← hnu_eq]
    have hν : 0 ≤ pairNu h ℓ := by rw [hnu_eq]; positivity
    have hfac : ∀ p ∈ ℓ.primeFactors, (1:ℝ) ≤ 1 / (1 - pairNu h p) := by
      intro p hp
      have hpp := 𝒴                             hp
      have hpP : p ∣ primorial ⌊z⌋₊ := (𝓛                           hp).trans hℓdvd
      have h1 : 0 < pairNu h p := by
        have hpos := BoundingSieve.nu_pos_of_dvd_prodPrimes
          (s := (pairSieve M h z hz).toBoundingSieve) (d := p) hpP
        simpa [pairSieve_nu] using hpos
      have h2 : pairNu h p < 1 := by
        have hlt := (pairSieve M h z hz).nu_lt_one_of_prime p hpp hpP
        simpa [pairSieve_nu] using hlt
      have hpos : 0 < 1 - pairNu h p := by linarith
      rw [le_div_iff₀ hpos, one_mul]
      linarith
    have hprod : (1:ℝ) ≤ ∏ p ∈ ℓ.primeFactors, 1 / (1 - pairNu h p) := by
      have hle : ∏ _p ∈ ℓ.primeFactors, (1:ℝ)
          ≤ ∏ p ∈ ℓ.primeFactors, 1 / (1 - pairNu h p) := by
        apply 𝓷                  
        · intro p _
          norm_num
        · intro p hp
          exact hfac p hp
      simpa using hle
    linarith [mul_le_mul_of_nonneg_left hprod hν]
  calc ∑ ℓ ∈ (𝒢          1 ⌊𝒱         z⌋₊).filter
        (fun ℓ => Squarefree ℓ ∧ ℓ.Coprime (2*h)),
        (2:ℝ)^(ℓ.primeFactors.card) / ℓ
      ≤ ∑ ℓ ∈ (𝒢          1 ⌊𝒱         z⌋₊).filter
          (fun ℓ => Squarefree ℓ ∧ ℓ.Coprime (2*h)),
          SelbergSieve.selbergTerms (pairSieve M h z hz).toBoundingSieve ℓ :=
        𝒰                 hterm
    _ ≤ ∑ l ∈ (primorial ⌊z⌋₊).divisors.filter (fun l : ℕ => (l:ℝ)^2 ≤ z),
          SelbergSieve.selbergTerms (pairSieve M h z hz).toBoundingSieve l := by
        apply 𝒬                                     (fun ℓ hℓ => hmem ℓ hℓ)
        intro l hl _
        apply le_of_lt
        apply SelbergSieve.selbergTerms_pos
        rw [𝒞                , 𝓲               ] at hl
        exact hl.1.1
    _ = (pairSieve M h z hz).selbergBoundingSum := by
        rw [𝓃                ]
        simp only [SelbergSieve.selbergBoundingSum, pairSieve_prodPrimes, pairSieve_level]
        apply 𝒪                rfl
        intro l _
        by_cases hl : (l : ℝ) ^ 2 ≤ z <;> simp [hl]


end

end Erdos884

namespace OMA67H3

open Finset Real Filter Asymptotics
open scoped Chebyshev

/-! ## Part 1. Reciprocal prime sums over `[Y/2, Y]` from `θ(x) ~ x` -/

lemma theta_near (ε : ℝ) (hε : 0 < ε) :
    ∃ Y₀ : ℝ, 1 ≤ Y₀ ∧ ∀ Y : ℝ, Y₀ ≤ Y → |θ Y - Y| ≤ ε * Y := by
  have h := chebyshev_asymptotic.isLittleO.bound hε
  obtain ⟨Y₁, hY₁⟩ := 𝔀.mp                       h
  refine ⟨max Y₁ 1, le_max_right _ _, fun Y hY => ?_⟩
  have h1 := hY₁ Y (le_trans (le_max_left _ _) hY)
  have hY0 : 0 ≤ Y := le_trans zero_le_one (le_trans (le_max_right Y₁ 1) hY)
  simpa [𝓍               , abs_of_nonneg hY0] using h1

lemma theta_sub (a b : ℝ) (h : ⌊a⌋₊ ≤ ⌊b⌋₊) :
    θ b - θ a = ∑ i ∈ 𝒯          ⌊a⌋₊ ⌊b⌋₊, if i.Prime then 𝒜        i else 0 := by
  simp only [Chebyshev.theta, 𝓃                ]
  rw [← Ļ                          _ (𝔒           _) h]
  ring

lemma recip_bounds : ∃ Y₀ : ℝ, 4 ≤ Y₀ ∧ ∀ Y : ℝ, Y₀ ≤ Y →
    (35 / 100 : ℝ) / 𝒜        Y ≤
        ∑ p ∈ (𝒢          (𝔑        (Y / 2)) (𝓱         Y)).filter 𝒳        , (1 : ℝ) / (p : ℝ) ∧
      ∑ p ∈ (𝒢          (𝔑        (Y / 2)) (𝓱         Y)).filter 𝒳        , (1 : ℝ) / (p : ℝ) ≤
        (14 / 10 : ℝ) / 𝒜        (Y / 2) := by
  obtain ⟨Y₁, hY₁1, hY₁⟩ := theta_near (1 / 20) (by norm_num)
  refine ⟨2 * Y₁ + 40, by linarith, fun Y hY => ?_⟩
  set P := (𝒢          (𝔑        (Y / 2)) (𝓱         Y)).filter 𝒳         with hP
  have hY0 : 0 ≤ Y := by linarith
  have hmem : ∀ p ∈ P, p.Prime ∧ Y / 2 ≤ (p : ℝ) ∧ (p : ℝ) ≤ Y := by
    intro p hp
    rw [hP, 𝒞                , 𝒩             ] at hp
    exact ⟨hp.2, 𝓼.mp           hp.1.1, (𝔩                hY0).mp hp.1.2⟩
  have hθY := hY₁ Y (by linarith)
  have hθY2 := hY₁ (Y / 2) (by linarith)
  have hθY21 := hY₁ (Y / 2 - 1) (by linarith)
  set S := ∑ p ∈ P, 𝒜        p with hS
  have hfl1 : ⌊Y / 2⌋₊ ≤ ⌊Y⌋₊ := 𝕲                  (by linarith)
  have hfl2 : ⌊Y / 2 - 1⌋₊ ≤ ⌊Y⌋₊ := 𝕲                  (by linarith)
  have hSlow : θ Y - θ (Y / 2) ≤ S := by
    rw [theta_sub _ _ hfl1, ← 𝓃                ]
    apply 𝒬                                    
    · intro i hi
      rw [𝒞                , 𝓈             ] at hi
      rw [hP, 𝒞                , 𝒩             ]
      refine ⟨⟨?_, hi.1.2⟩, hi.2⟩
      have : Y / 2 < (i : ℝ) := (𝖚            (by linarith)).mp hi.1.1
      exact 𝓼.mpr           this.le
    · intro i _ _
      exact 𝔸                       i
  have hSup : S ≤ θ Y - θ (Y / 2 - 1) := by
    rw [theta_sub _ _ hfl2, ← 𝓃                ]
    apply 𝒬                                    
    · intro i hi
      obtain ⟨hpr, hlo, hhi⟩ := hmem i hi
      rw [𝒞                , 𝓈             ]
      refine ⟨⟨?_, 𝓹            hhi⟩, hpr⟩
      exact (𝖚            (by linarith)).mpr (by linarith)
    · intro i _ _
      exact 𝔸                       i
  have hlogY : 0 < 𝒜        Y := 𝓮            (by linarith)
  have hL : 0 < 𝒜        (Y / 2) := 𝓮            (by linarith)
  have hYpos : 0 < Y := by linarith
  constructor
  · have hterm : ∀ p ∈ P, 𝒜        p / (Y * 𝒜        Y) ≤ (1 : ℝ) / p := by
      intro p hp
      obtain ⟨hpr, hlo, hhi⟩ := hmem p hp
      have hp1 : (1 : ℝ) < p := by exact_mod_cast hpr.one_lt
      have hlp : 𝒜        p ≤ 𝒜        Y := 𝓇               (by linarith) hhi
      have hlp0 : 0 ≤ 𝒜        p := 𝓪               hp1.le
      rw [div_le_div_iff₀ (by positivity) (by linarith)]
      nlinarith [mul_le_mul_of_nonneg_left hhi hlp0, mul_le_mul_of_nonneg_left hlp hY0]
    have hsum : S / (Y * 𝒜        Y) ≤ ∑ p ∈ P, (1 : ℝ) / p := by
      rw [hS, ķ             ]
      exact 𝒰                 hterm
    have hS' : (17 / 40) * Y ≤ S := by
      have h1 := (abs_le.mp hθY).1
      have h2 := (abs_le.mp hθY2).2
      linarith
    calc (35 / 100 : ℝ) / 𝒜        Y ≤ ((17 / 40) * Y) / (Y * 𝒜        Y) := by
          rw [div_le_div_iff₀ hlogY (by positivity)]
          nlinarith [mul_pos hYpos hlogY]
      _ ≤ S / (Y * 𝒜        Y) := div_le_div_of_nonneg_right hS' (by positivity)
      _ ≤ _ := hsum
  · have hterm : ∀ p ∈ P, (1 : ℝ) / p ≤ 2 / (Y * 𝒜        (Y / 2)) * 𝒜        p := by
      intro p hp
      obtain ⟨hpr, hlo, hhi⟩ := hmem p hp
      have hp0 : (0 : ℝ) < p := by linarith
      have hlp : 𝒜        (Y / 2) ≤ 𝒜        p := 𝓇               (by linarith) hlo
      have e : (2 : ℝ) / (Y * 𝒜        (Y / 2)) * 𝒜        p =
          (2 / Y) * (𝒜        p / 𝒜        (Y / 2)) := by
        field_simp
      rw [e]
      calc (1 : ℝ) / p ≤ 2 / Y := by
            rw [div_le_div_iff₀ hp0 hYpos]
            linarith
        _ = 2 / Y * 1 := (mul_one _).symm
        _ ≤ 2 / Y * (𝒜        p / 𝒜        (Y / 2)) :=
            mul_le_mul_of_nonneg_left ((one_le_div hL).mpr hlp) (by positivity)
    have hS' : S ≤ (23 / 40) * Y + 1 := by
      have h1 := (abs_le.mp hθY).2
      have h2 := (abs_le.mp hθY21).1
      linarith
    calc ∑ p ∈ P, (1 : ℝ) / p ≤ ∑ p ∈ P, 2 / (Y * 𝒜        (Y / 2)) * 𝒜        p :=
          𝒰                 hterm
      _ = 2 / (Y * 𝒜        (Y / 2)) * S := by rw [hS, 𝒷             ]
      _ ≤ 2 / (Y * 𝒜        (Y / 2)) * ((23 / 40) * Y + 1) :=
          mul_le_mul_of_nonneg_left hS' (by positivity)
      _ ≤ (14 / 10 : ℝ) / 𝒜        (Y / 2) := by
          rw [div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) hL]
          nlinarith [mul_pos hYpos hL]

/-! ## Part 2. Orthogonality -/

lemma geom_exp (H : ℕ) (hH : 0 < H) (m : ℤ) (hm : |m| < H) :
    ∑ k ∈ 𝒦            H,
        𝒽           (-2 * Real.pi * Complex.I * ((k : ℂ) * (m : ℂ) / (H : ℂ))) =
      if m = 0 then (H : ℂ) else 0 := by
  have hH' : (H : ℂ) ≠ 0 := by exact_mod_cast hH.ne'
  set ζ := 𝒽           (-2 * Real.pi * Complex.I * ((m : ℂ) / (H : ℂ))) with hζ
  have hpow : ∀ k : ℕ,
      𝒽           (-2 * Real.pi * Complex.I * ((k : ℂ) * (m : ℂ) / (H : ℂ))) = ζ ^ k := by
    intro k
    rw [hζ, ← 𝕒                  ]
    congr 1
    ring
  simp_rw [hpow]
  split_ifs with h0
  · subst h0
    simp [hζ]
  · have hζ1 : ζ ≠ 1 := by
      intro h1
      rw [hζ, Ħ                     ] at h1
      obtain ⟨n, hn⟩ := h1
      have hpi : (2 * (Real.pi : ℂ) * Complex.I) ≠ 0 := by
        simp [Real.pi_ne_zero, Complex.I_ne_zero]
      have h2 : (m : ℂ) / H = -(n : ℂ) := by
        apply mul_left_cancel₀ hpi
        linear_combination -hn
      rw [div_eq_iff hH'] at h2
      have h3 : m = -n * H := by exact_mod_cast h2
      have hn0 : n ≠ 0 := by
        rintro rfl
        simp at h3
        exact h0 h3
      have h4 : |m| = |n| * H := by
        rw [h3, abs_mul, abs_neg, abs_of_nonneg (Int.natCast_nonneg H)]
      have h5 : 1 ≤ |n| := Int.one_le_abs hn0
      have h6 : (0 : ℤ) < H := by exact_mod_cast hH
      nlinarith
    have hζH : ζ ^ H = 1 := by
      rw [hζ, ← 𝕒                  ]
      have e : (H : ℂ) * (-2 * Real.pi * Complex.I * ((m : ℂ) / (H : ℂ))) =
          ((-m : ℤ) : ℂ) * (2 * Real.pi * Complex.I) := by
        push_cast
        field_simp
      rw [e, ĥ                               ]
    rw [geom_sum_eq hζ1, hζH, sub_self, zero_div]

lemma conj_exp_neg (H k p : ℕ) :
    (starRingEnd ℂ) (𝒽           (-2 * Real.pi * Complex.I * ((k : ℂ) * (p : ℂ) / (H : ℂ)))) =
      𝒽           (2 * Real.pi * Complex.I * ((k : ℂ) * (p : ℂ) / (H : ℂ))) := by
  rw [← ħ               ]
  congr 1
  simp only [map_mul, map_neg, map_div₀, map_natCast, map_ofNat, 𝕓                  ,
    ĩ             ]
  ring

lemma sum_comm5 {f : ℕ → ℕ → ℕ → ℕ → ℕ → ℂ} (K P : Finset ℕ) :
    ∑ k ∈ K, ∑ a ∈ P, ∑ b ∈ P, ∑ c ∈ P, ∑ d ∈ P, f k a b c d =
      ∑ a ∈ P, ∑ b ∈ P, ∑ c ∈ P, ∑ d ∈ P, ∑ k ∈ K, f k a b c d := by
  rw [𝓐              ]
  refine 𝒪                rfl (fun a _ => ?_)
  rw [𝓐              ]
  refine 𝒪                rfl (fun b _ => ?_)
  rw [𝓐              ]
  refine 𝒪                rfl (fun c _ => ?_)
  rw [𝓐              ]

lemma norm_pow_four (z : ℂ) :
    ((‖z‖ ^ 4 : ℝ) : ℂ) = z * z * (starRingEnd ℂ) z * (starRingEnd ℂ) z := by
  have h : (‖z‖ ^ 2 : ℝ) = 𝕷              z := (ġ                         z).symm
  calc ((‖z‖ ^ 4 : ℝ) : ℂ) = (((‖z‖ ^ 2 : ℝ)) : ℂ) ^ 2 := by push_cast; ring
    _ = ((𝕷              z : ℝ) : ℂ) ^ 2 := by rw [h]
    _ = (z * (starRingEnd ℂ) z) ^ 2 := by rw [Ģ               ]
    _ = _ := by ring

lemma fourier_identity (H : ℕ) (hH : 0 < H) (P : Finset ℕ) (hP : ∀ p ∈ P, 4 * p ≤ H)
    (a : ℕ → ℝ) :
    ∑ k ∈ 𝒦            H,
        ‖∑ p ∈ P, ((a p : ℝ) : ℂ) *
          𝒽           (-2 * Real.pi * Complex.I * ((k : ℂ) * (p : ℂ) / (H : ℂ)))‖ ^ 4 =
      (H : ℝ) * ∑ p₁ ∈ P, ∑ p₂ ∈ P, ∑ p₃ ∈ P, ∑ p₄ ∈ P,
        if p₁ + p₂ = p₃ + p₄ then a p₁ * a p₂ * a p₃ * a p₄ else 0 := by
  rw [← Ĝ                 , 𝕘                 ]
  simp_rw [norm_pow_four]
  -- expand each fourth power
  have hexp : ∀ k : ℕ,
      (∑ p ∈ P, ((a p : ℝ) : ℂ) *
          𝒽           (-2 * Real.pi * Complex.I * ((k : ℂ) * (p : ℂ) / (H : ℂ)))) *
        (∑ p ∈ P, ((a p : ℝ) : ℂ) *
          𝒽           (-2 * Real.pi * Complex.I * ((k : ℂ) * (p : ℂ) / (H : ℂ)))) *
        (starRingEnd ℂ) (∑ p ∈ P, ((a p : ℝ) : ℂ) *
          𝒽           (-2 * Real.pi * Complex.I * ((k : ℂ) * (p : ℂ) / (H : ℂ)))) *
        (starRingEnd ℂ) (∑ p ∈ P, ((a p : ℝ) : ℂ) *
          𝒽           (-2 * Real.pi * Complex.I * ((k : ℂ) * (p : ℂ) / (H : ℂ)))) =
      ∑ p₁ ∈ P, ∑ p₂ ∈ P, ∑ p₃ ∈ P, ∑ p₄ ∈ P,
        ((a p₁ * a p₂ * a p₃ * a p₄ : ℝ) : ℂ) *
          𝒽           (-2 * Real.pi * Complex.I *
            ((k : ℂ) * ((((p₃ + p₄ : ℕ) : ℤ) - ((p₁ + p₂ : ℕ) : ℤ) : ℤ) : ℂ) / (H : ℂ))) := by
    intro k
    simp only [map_sum, map_mul, 𝕓                  , conj_exp_neg, 𝕺             ,
      𝒷             ]
    refine 𝒪                rfl (fun p₁ _ => 𝒪                rfl (fun p₂ _ =>
      𝒪                rfl (fun p₃ _ => 𝒪                rfl (fun p₄ _ => ?_))))
    have e : 𝒽           (-2 * Real.pi * Complex.I *
            ((k : ℂ) * ((((p₃ + p₄ : ℕ) : ℤ) - ((p₁ + p₂ : ℕ) : ℤ) : ℤ) : ℂ) / (H : ℂ))) =
        𝒽           (-2 * Real.pi * Complex.I * ((k : ℂ) * (p₃ : ℂ) / (H : ℂ))) *
        𝒽           (-2 * Real.pi * Complex.I * ((k : ℂ) * (p₄ : ℂ) / (H : ℂ))) *
        𝒽           (2 * Real.pi * Complex.I * ((k : ℂ) * (p₁ : ℂ) / (H : ℂ))) *
        𝒽           (2 * Real.pi * Complex.I * ((k : ℂ) * (p₂ : ℂ) / (H : ℂ))) := by
      rw [← 𝔃              , ← 𝔃              , ← 𝔃              ]
      congr 1
      push_cast
      ring
    rw [e]
    simp only [𝕙                 ]
    ring
  simp_rw [hexp]
  refine (sum_comm5 (𝒦            H) P).trans ?_
  simp only [𝕙                 , ě                     , 𝕘                 ]
  rw [𝒷             ]
  refine 𝒪                rfl (fun p₁ h₁ => ?_)
  rw [𝒷             ]
  refine 𝒪                rfl (fun p₂ h₂ => ?_)
  rw [𝒷             ]
  refine 𝒪                rfl (fun p₃ h₃ => ?_)
  rw [𝒷             ]
  refine 𝒪                rfl (fun p₄ h₄ => ?_)
  have b₁ := hP _ h₁
  have b₂ := hP _ h₂
  have b₃ := hP _ h₃
  have b₄ := hP _ h₄
  have hm : |(((p₃ + p₄ : ℕ) : ℤ) - ((p₁ + p₂ : ℕ) : ℤ) : ℤ)| < H := by
    rw [abs_lt]
    constructor <;> push_cast <;> omega
  rw [← 𝒷             , geom_exp H hH _ hm]
  by_cases h : p₁ + p₂ = p₃ + p₄
  · have h' : (((p₃ + p₄ : ℕ) : ℤ) - ((p₁ + p₂ : ℕ) : ℤ) : ℤ) = 0 := by rw [h]; ring
    rw [if_pos h', if_pos h]
    push_cast
    ring
  · have h' : (((p₃ + p₄ : ℕ) : ℤ) - ((p₁ + p₂ : ℕ) : ℤ) : ℤ) ≠ 0 := by
      intro h''
      apply h
      have : ((p₁ + p₂ : ℕ) : ℤ) = ((p₃ + p₄ : ℕ) : ℤ) := by linarith
      exact_mod_cast this
    rw [if_neg h', if_neg h]
    simp

/-! ## Part 3. Additive energy of the primes -/

/-- The primes in `[1, x]`. -/
def Q (x : ℕ) : Finset ℕ := (𝒢          1 x).filter 𝒳        

/-- The additive energy of the primes up to `x`. -/
noncomputable def energy (x : ℕ) : ℝ :=
  ∑ a ∈ Q x, ∑ b ∈ Q x, ∑ c ∈ Q x, ∑ d ∈ Q x, if a + b = c + d then (1 : ℝ) else 0

/-- The number of `d ∈ Q x` with `d + h ∈ Q x`. -/
def R (x h : ℕ) : ℕ := ((Q x).filter (fun d => d + h ∈ Q x)).card

/-- The number of `n ≤ x` with `n` and `n + h` prime. -/
def D (x h : ℕ) : ℕ := ((𝒢          1 x).filter (fun n => 𝒳         n ∧ 𝒳         (n + h))).card

lemma inner_of_le (x a c : ℕ) (hac : a ≤ c) :
    (∑ b ∈ Q x, ∑ d ∈ Q x, if a + b = c + d then (1 : ℝ) else 0) = R x (c - a) := by
  rw [𝓐              ]
  have h1 : ∀ d, (∑ b ∈ Q x, if a + b = c + d then (1 : ℝ) else 0) =
      if d + (c - a) ∈ Q x then 1 else 0 := by
    intro d
    have e : ∀ b, (a + b = c + d) ↔ (b = d + (c - a)) := by intro b; omega
    simp_rw [e]
    rw [𝕞                 ]
  simp_rw [h1]
  rw [𝔤               ]
  rfl

lemma inner_of_ge (x a c : ℕ) (hca : c ≤ a) :
    (∑ b ∈ Q x, ∑ d ∈ Q x, if a + b = c + d then (1 : ℝ) else 0) = R x (a - c) := by
  have h1 : ∀ b, (∑ d ∈ Q x, if a + b = c + d then (1 : ℝ) else 0) =
      if b + (a - c) ∈ Q x then 1 else 0 := by
    intro b
    have e : ∀ d, (a + b = c + d) ↔ (d = b + (a - c)) := by intro d; omega
    simp_rw [e]
    rw [𝕞                 ]
  simp_rw [h1]
  rw [𝔤               ]
  rfl

lemma R_zero (x : ℕ) : R x 0 = (Q x).card := by
  unfold R
  congr 1
  apply ŋ                        
  intro d hd
  simpa using hd

lemma pair_sum (x : ℕ) :
    ∑ a ∈ Q x, ∑ c ∈ Q x, (if a < c then (R x (c - a) : ℝ) else 0) =
      ∑ h ∈ 𝒢          1 x, (R x h : ℝ) ^ 2 := by
  have hQ : ∀ c ∈ Q x, 1 ≤ c ∧ c ≤ x := by
    intro c hc
    unfold Q at hc
    rw [𝒞                , 𝒩             ] at hc
    exact hc.1
  have step : ∀ a ∈ Q x, ∑ c ∈ Q x, (if a < c then (R x (c - a) : ℝ) else 0) =
      ∑ h ∈ 𝒢          1 x, (if a + h ∈ Q x then (R x h : ℝ) else 0) := by
    intro a _
    rw [← 𝓃                , ← 𝓃                ]
    apply ĳ                (fun c => c - a) (fun h => a + h)
    · intro c hc
      simp only [𝒞                ] at hc ⊢
      obtain ⟨hcQ, hac⟩ := hc
      have := hQ c hcQ
      refine ⟨𝒩.mpr              ⟨by omega, by omega⟩, ?_⟩
      have e : a + (c - a) = c := by omega
      rw [e]
      exact hcQ
    · intro h hh
      simp only [𝒞                , 𝒩             ] at hh ⊢
      exact ⟨hh.2, by omega⟩
    · intro c hc
      simp only [𝒞                ] at hc
      omega
    · intro h hh
      omega
    · intro c _
      rfl
  rw [𝒪                rfl step, 𝓐              ]
  refine 𝒪                rfl (fun h _ => ?_)
  rw [← 𝓃                , 𝒾               , nsmul_eq_mul]
  unfold R
  ring

lemma energy_eq (x : ℕ) :
    energy x = ((Q x).card : ℝ) ^ 2 + 2 * ∑ h ∈ 𝒢          1 x, (R x h : ℝ) ^ 2 := by
  unfold energy
  have hswap : ∀ a ∈ Q x, (∑ b ∈ Q x, ∑ c ∈ Q x, ∑ d ∈ Q x,
      if a + b = c + d then (1 : ℝ) else 0) =
      ∑ c ∈ Q x, ((if a = c then ((Q x).card : ℝ) else 0) +
        (if a < c then (R x (c - a) : ℝ) else 0) + (if c < a then (R x (a - c) : ℝ) else 0)) := by
    intro a _
    rw [𝓐              ]
    refine 𝒪                rfl (fun c _ => ?_)
    rcases lt_trichotomy a c with h | h | h
    · rw [inner_of_le x a c h.le, if_neg h.ne, if_pos h, if_neg (by omega)]
      ring
    · subst h
      rw [inner_of_le x a a le_rfl, Nat.sub_self, R_zero]
      simp
    · rw [inner_of_ge x a c h.le, if_neg (by omega), if_neg (by omega), if_pos h]
      ring
  rw [𝒪                rfl hswap]
  simp only [𝔄                     ]
  have h1 : ∑ a ∈ Q x, ∑ c ∈ Q x, (if a = c then ((Q x).card : ℝ) else 0) =
      ((Q x).card : ℝ) ^ 2 := by
    rw [𝒪                rfl (fun a ha => by rw [Ĵ                , if_pos ha])]
    rw [𝒾               , nsmul_eq_mul]
    ring
  have h3 : ∑ a ∈ Q x, ∑ c ∈ Q x, (if c < a then (R x (a - c) : ℝ) else 0) =
      ∑ h ∈ 𝒢          1 x, (R x h : ℝ) ^ 2 := by
    rw [𝓐              ]
    exact pair_sum x
  rw [h1, pair_sum x, h3]
  ring

lemma R_le_D (x h : ℕ) : R x h ≤ D x h := by
  unfold R D
  apply 𝓊                  
  intro d hd
  unfold Q at hd
  simp only [𝒞                , 𝒩             ] at hd ⊢
  exact ⟨hd.1.1, hd.1.2, hd.2.2⟩

lemma D_odd (x h : ℕ) (hh : ¬ 2 ∣ h) : D x h ≤ 1 := by
  unfold D
  have hsub : (𝒢          1 x).filter (fun n => 𝒳         n ∧ 𝒳         (n + h)) ⊆ {2} := by
    intro n hn
    simp only [𝒞                ] at hn
    obtain ⟨_, hp, hq⟩ := hn
    have h2 := hp.two_le
    rcases hp.eq_two_or_odd with h' | h'
    · simp [h']
    · rcases hq.eq_two_or_odd with h'' | h''
      · omega
      · omega
  calc _ ≤ ({2} : Finset ℕ).card := 𝓊                   hsub
    _ = 1 := rfl

lemma sum_six_pow_le (N : ℕ) :
    ∑ d ∈ 𝒢          1 N, (6 : ℝ) ^ (d.primeFactors.card) ≤ (N : ℝ) ^ 4 := by
  calc ∑ d ∈ 𝒢          1 N, (6 : ℝ) ^ (d.primeFactors.card)
      ≤ ∑ _d ∈ 𝒢          1 N, (N : ℝ) ^ 3 := by
        apply 𝒰                
        intro d hd
        rw [𝒩             ] at hd
        have h2 : 2 ^ d.primeFactors.card ≤ d :=
          (ń                       _ _ _
            (fun p hp => (𝒴                             hp).two_le)).trans
            (𝓌             (by omega) (𝔵                         d))
        have h2' : (2 : ℝ) ^ d.primeFactors.card ≤ (d : ℝ) := by exact_mod_cast h2
        have hdN : (d : ℝ) ≤ N := by exact_mod_cast hd.2
        calc (6 : ℝ) ^ d.primeFactors.card ≤ (8 : ℝ) ^ d.primeFactors.card :=
              pow_le_pow_left₀ (by norm_num) (by norm_num) _
          _ = ((2 : ℝ) ^ d.primeFactors.card) ^ 3 := by
              rw [← pow_mul, mul_comm, pow_mul]
              norm_num
          _ ≤ (d : ℝ) ^ 3 := pow_le_pow_left₀ (by positivity) h2' 3
          _ ≤ (N : ℝ) ^ 3 := pow_le_pow_left₀ (by positivity) hdN 3
    _ = (N : ℝ) ^ 4 := by
        rw [𝒾               , 𝔈           , nsmul_eq_mul]
        push_cast
        ring

/-- `f ℓ = 2^{ω(ℓ)}/ℓ`. -/
noncomputable def fω (ℓ : ℕ) : ℝ := (2 : ℝ) ^ (ℓ.primeFactors.card) / ℓ

lemma fω_nonneg (ℓ : ℕ) : 0 ≤ fω ℓ := by unfold fω; positivity

lemma fω_mul {k l : ℕ} (hkl : 𝒥           k l) : fω (k * l) = fω k * fω l := by
  unfold fω
  rw [ć                            hkl,
    𝔧                             (ċ                                 hkl), pow_add]
  push_cast
  rw [mul_div_mul_comm]

lemma fω_squarefree {k : ℕ} (hk : Squarefree k) :
    fω k = ∏ p ∈ k.primeFactors, (2 : ℝ) / p := by
  unfold fω
  rw [𝓿                      , 𝔞                ]
  congr 1
  conv_lhs => rw [← 𝒶                                   hk]
  push_cast
  rfl

lemma sum_sqfree_divisors_le (m : ℕ) (hm : m ≠ 0) :
    ∑ k ∈ m.divisors.filter Squarefree, fω k ≤ ∏ p ∈ m.primeFactors, (1 + (2 : ℝ) / p) := by
  rw [Erdos884.prod_one_add_expand]
  have hinj : 𝕂         𝖆                ↑(m.divisors.filter Squarefree) := by
    intro k hk l hl hkl
    simp only [ŏ                , 𝖄               ] at hk hl
    rw [← 𝒶                                   hk.2, ← 𝒶                                   hl.2,
      hkl]
  calc ∑ k ∈ m.divisors.filter Squarefree, fω k
      = ∑ k ∈ m.divisors.filter Squarefree, ∏ p ∈ k.primeFactors, (2 : ℝ) / p := by
        refine 𝒪                rfl (fun k hk => ?_)
        rw [𝒞                ] at hk
        exact fω_squarefree hk.2
    _ = ∑ S ∈ (m.divisors.filter Squarefree).image 𝖆               ,
          ∏ p ∈ S, (2 : ℝ) / p :=
        (𝓽                (f := fun S : Finset ℕ => ∏ p ∈ S, (2 : ℝ) / (p : ℝ)) hinj).symm
    _ ≤ ∑ S ∈ m.primeFactors.powerset, ∏ p ∈ S, (2 : ℝ) / p := by
        apply 𝒬                                    
        · intro S hS
          rw [𝓾               ] at hS
          obtain ⟨k, hk, rfl⟩ := hS
          rw [𝒞                , 𝓲               ] at hk
          rw [𝓠                  ]
          exact 𝕛                     hk.1.1 hm
        · intro S _ _
          apply 𝕟                 
          intro p _
          positivity

/-- Removing the condition `(ℓ, m) = 1` costs at most `(m/φ(m))²`. -/
lemma F_one_le (w m : ℕ) (hm : 1 ≤ m) :
    ∑ ℓ ∈ (𝒢          1 w).filter (fun ℓ => Squarefree ℓ ∧ ℓ.Coprime 1), fω ℓ ≤
      ((m : ℝ) / (𝒲           m)) ^ 2 *
        ∑ ℓ ∈ (𝒢          1 w).filter (fun ℓ => Squarefree ℓ ∧ ℓ.Coprime m), fω ℓ := by
  set S1 := (𝒢          1 w).filter (fun ℓ => Squarefree ℓ ∧ ℓ.Coprime 1) with hS1
  set Sm := (𝒢          1 w).filter (fun ℓ => Squarefree ℓ ∧ ℓ.Coprime m) with hSm
  set Dm := m.divisors.filter Squarefree with hDm
  let φ : ℕ → ℕ × ℕ := fun n => (Nat.gcd n m, n / Nat.gcd n m)
  have hfacts : ∀ n ∈ S1, Nat.gcd n m * (n / Nat.gcd n m) = n ∧
      𝒥           (Nat.gcd n m) (n / Nat.gcd n m) ∧ φ n ∈ Dm ×ˢ Sm := by
    intro n hn
    rw [hS1, 𝒞                , 𝒩             ] at hn
    obtain ⟨⟨hn1, hnw⟩, hsq, _⟩ := hn
    have hmul : Nat.gcd n m * (n / Nat.gcd n m) = n := 𝓁                   (𝒹                n m)
    have hsq' : Squarefree (Nat.gcd n m * (n / Nat.gcd n m)) := by rw [hmul]; exact hsq
    have hcop : 𝒥           (Nat.gcd n m) (n / Nat.gcd n m) :=
      (𝔉.mp                      hsq').1
    have hl_pos : 0 < n / Nat.gcd n m := by
      rcases 𝓙                  (n / Nat.gcd n m) with h0 | h0
      · rw [h0, mul_zero] at hmul; omega
      · exact h0
    refine ⟨hmul, hcop, ?_⟩
    rw [𝓓                 ]
    refine ⟨?_, ?_⟩
    · rw [hDm, 𝒞                , 𝓲               ]
      exact ⟨⟨𝓉                 n m, by omega⟩, (𝔉.mp                      hsq').2.1⟩
    · rw [hSm, 𝒞                , 𝒩             ]
      refine ⟨⟨hl_pos, (𝔍               n _).trans hnw⟩, (𝔉.mp                      hsq').2.2, ?_⟩
      apply 𝕴                 
      intro p hp hpl hpm
      have hpn : p ∣ n := hpl.trans (𝕳                  (𝒹                n m))
      have hpg : p ∣ Nat.gcd n m := 𝕢           hpn hpm
      have h1 : p ∣ Nat.gcd (Nat.gcd n m) (n / Nat.gcd n m) := 𝕢           hpg hpl
      rw [Ċ                      hcop, Ć          ] at h1
      exact hp.one_lt.ne' h1
  have hinj : 𝕂         φ ↑S1 := by
    intro n hn n' hn' h
    have e1 := (hfacts n hn).1
    have e2 := (hfacts n' hn').1
    simp only [φ, Prod.mk.injEq] at h
    calc n = Nat.gcd n m * (n / Nat.gcd n m) := e1.symm
      _ = Nat.gcd n' m * (n' / Nat.gcd n' m) := by rw [h.2, h.1]
      _ = n' := e2
  calc ∑ ℓ ∈ S1, fω ℓ = ∑ n ∈ S1, fω (φ n).1 * fω (φ n).2 := by
        refine 𝒪                rfl (fun n hn => ?_)
        obtain ⟨hmul, hcop, _⟩ := hfacts n hn
        conv_lhs => rw [← hmul]
        exact fω_mul hcop
    _ = ∑ y ∈ S1.image φ, fω y.1 * fω y.2 :=
        (𝓽                (f := fun y : ℕ × ℕ => fω y.1 * fω y.2) hinj).symm
    _ ≤ ∑ y ∈ Dm ×ˢ Sm, fω y.1 * fω y.2 := by
        apply 𝒬                                    
        · intro y hy
          rw [𝓾               ] at hy
          obtain ⟨n, hn, rfl⟩ := hy
          exact (hfacts n hn).2.2
        · intro y _ _
          exact mul_nonneg (fω_nonneg _) (fω_nonneg _)
    _ = (∑ k ∈ Dm, fω k) * ∑ l ∈ Sm, fω l := by
        rw [𝓧                 , 𝔙                 ]
    _ ≤ ((m : ℝ) / (𝒲           m)) ^ 2 * ∑ l ∈ Sm, fω l := by
        apply mul_le_mul_of_nonneg_right _ (𝓀                 (fun l _ => fω_nonneg l))
        calc ∑ k ∈ Dm, fω k ≤ ∏ p ∈ m.primeFactors, (1 + (2 : ℝ) / p) :=
              sum_sqfree_divisors_le m (by omega)
          _ ≤ ∏ p ∈ m.primeFactors, (1 + Erdos884.totientWeight p) := by
              apply 𝓷                  
              · intro p hp
                have : (0 : ℝ) ≤ 2 / p := by positivity
                linarith
              · intro p hp
                have hp2 : (2 : ℝ) ≤ p := by
                  exact_mod_cast (𝒴                             hp).two_le
                have hp1 : (0 : ℝ) < (p : ℝ) - 1 := by linarith
                unfold Erdos884.totientWeight
                rw [add_le_add_iff_left, div_le_div_iff₀ (by linarith) (by positivity)]
                nlinarith
          _ = ((m : ℝ) / (𝒲           m)) ^ 2 := (Erdos884.totient_ratio_sq_eq_prod hm).symm

/-! ### The fourth moment of `h/φ(h)` -/

/-- `(p/(p-1))⁴ = 1 + w4 p`. -/
noncomputable def w4 (p : ℕ) : ℝ := Erdos884.totientWeight p * (2 + Erdos884.totientWeight p)

lemma totientWeight_le_three {p : ℕ} (hp : 2 ≤ p) : Erdos884.totientWeight p ≤ 3 := by
  have h2 : (2 : ℝ) ≤ p := by exact_mod_cast hp
  unfold Erdos884.totientWeight
  rw [div_le_iff₀ (by nlinarith)]
  nlinarith

lemma sum_totient_ratio_four_le (N : ℕ) :
    ∑ h ∈ 𝒢          1 N, ((h : ℝ) / (𝒲           h)) ^ 4 ≤ 10 ^ 9 * N := by
  classical
  rcases 𝓙                  N with rfl | hN
  · simp
  have hN0 : (0 : ℝ) ≤ (N : ℝ) := 𝓋               N
  set P := (𝒢          1 N).filter 𝒳         with hPdef
  have hPprime : ∀ p ∈ P, 𝒳         p := fun p hp => (𝒞.mp                 hp).2
  have hw4 : ∀ p ∈ P, 0 ≤ w4 p := fun p hp => by
    have := Erdos884.totientWeight_nonneg (hPprime p hp).two_le
    unfold w4; positivity
  have hSprime : ∀ S ∈ P.powerset, ∀ p ∈ S, 𝒳         p := fun S hS p hp =>
    hPprime p (𝓠.mp                   hS hp)
  have hwtS : ∀ S ∈ P.powerset, 0 ≤ ∏ p ∈ S, w4 p := fun S hS =>
    𝕟                  fun p hp => hw4 p (𝓠.mp                   hS hp)
  have hexp : ∑ p ∈ P, w4 p / (p : ℝ) ≤ 20 := by
    have hstep : ∀ p ∈ P, w4 p / (p : ℝ) ≤ 5 * (2 / (((p : ℝ) - 1) ^ 2)) := by
      intro p hp
      have h2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast (hPprime p hp).two_le
      have hp1 : (0 : ℝ) < (p : ℝ) - 1 := by linarith
      have hp0 : (0 : ℝ) < (p : ℝ) := by linarith
      have ht0 := Erdos884.totientWeight_nonneg (hPprime p hp).two_le
      have ht3 := totientWeight_le_three (hPprime p hp).two_le
      have htw : Erdos884.totientWeight p / (p : ℝ) ≤ 2 / (((p : ℝ) - 1) ^ 2) := by
        unfold Erdos884.totientWeight
        rw [div_div, div_le_div_iff₀ (mul_pos (pow_pos hp1 2) hp0) (pow_pos hp1 2)]
        nlinarith [sq_nonneg ((p : ℝ) - 1)]
      calc w4 p / (p : ℝ) = (2 + Erdos884.totientWeight p) *
            (Erdos884.totientWeight p / (p : ℝ)) := by unfold w4; ring
        _ ≤ 5 * (Erdos884.totientWeight p / (p : ℝ)) :=
            mul_le_mul_of_nonneg_right (by linarith) (by positivity)
        _ ≤ 5 * (2 / (((p : ℝ) - 1) ^ 2)) := mul_le_mul_of_nonneg_left htw (by norm_num)
    calc ∑ p ∈ P, w4 p / (p : ℝ)
        ≤ ∑ p ∈ P, 5 * (2 / (((p : ℝ) - 1) ^ 2)) := 𝒰                 hstep
      _ = 5 * ∑ p ∈ P, 2 / (((p : ℝ) - 1) ^ 2) := by rw [𝒷             ]
      _ ≤ 5 * ∑ n ∈ 𝒢          2 N, 2 / (((n : ℝ) - 1) ^ 2) := by
          apply mul_le_mul_of_nonneg_left _ (by norm_num)
          apply 𝒬                                    
          · intro p hp
            rw [𝒩             ]
            exact ⟨(hPprime p hp).two_le, (𝒩.mp              (𝒞.mp                 hp).1).2⟩
          · intro n _ _
            positivity
      _ ≤ 5 * (4 - 4 / (N : ℝ)) :=
          mul_le_mul_of_nonneg_left (Erdos884.sum_two_div_sq_le N hN) (by norm_num)
      _ ≤ 20 := by
          have : (0 : ℝ) ≤ 4 / (N : ℝ) := by positivity
          linarith
  have hratio4 : ∀ h ∈ 𝒢          1 N, ((h : ℝ) / (𝒲           h)) ^ 4 =
      ∏ p ∈ h.primeFactors, (1 + w4 p) := by
    intro h hh
    have e := Erdos884.totient_ratio_sq_eq_prod (𝒩.mp              hh).1
    calc ((h : ℝ) / (𝒲           h)) ^ 4 = (((h : ℝ) / (𝒲           h)) ^ 2) ^ 2 := by ring
      _ = (∏ p ∈ h.primeFactors, (1 + Erdos884.totientWeight p)) ^ 2 := by rw [e]
      _ = ∏ p ∈ h.primeFactors, (1 + w4 p) := by
          rw [← 𝕵              ]
          refine 𝓑                 rfl (fun p _ => ?_)
          unfold w4
          ring
  have hstep1 : ∑ h ∈ 𝒢          1 N, ((h : ℝ) / (𝒲           h)) ^ 4
      = ∑ S ∈ P.powerset, ∑ h ∈ (𝒢          1 N).filter (fun h => (∏ p ∈ S, p) ∣ h),
          ∏ p ∈ S, w4 p := by
    rw [← Erdos884.totient_powerset_swap N (fun S => ∏ p ∈ S, w4 p)]
    refine 𝒪                rfl fun h hh => ?_
    rw [hratio4 h hh, Erdos884.prod_one_add_expand]
  have hcount : ∀ S ∈ P.powerset,
      ∑ h ∈ (𝒢          1 N).filter (fun h => (∏ p ∈ S, p) ∣ h), ∏ p ∈ S, w4 p
        = ((N / ∏ p ∈ S, p : ℕ) : ℝ) * ∏ p ∈ S, w4 p := by
    intro S _
    rw [𝒾               ]
    rw [show 𝒢          1 N = 𝒯          0 N from rfl, Nat.Ioc_filter_dvd_card_eq_div]
    rw [nsmul_eq_mul]
  rw [hstep1, 𝒪                rfl hcount]
  calc ∑ S ∈ P.powerset, ((N / ∏ p ∈ S, p : ℕ) : ℝ) * ∏ p ∈ S, w4 p
      ≤ ∑ S ∈ P.powerset, (N : ℝ) * ∏ p ∈ S, (w4 p / (p : ℝ)) := by
        apply 𝒰                
        intro S hS
        have h1 : ((N / ∏ p ∈ S, p : ℕ) : ℝ) ≤ (N : ℝ) / ((∏ p ∈ S, p : ℕ) : ℝ) :=
          𝖎              
        calc ((N / ∏ p ∈ S, p : ℕ) : ℝ) * ∏ p ∈ S, w4 p
            ≤ (N : ℝ) / ((∏ p ∈ S, p : ℕ) : ℝ) * ∏ p ∈ S, w4 p :=
              mul_le_mul_of_nonneg_right h1 (hwtS S hS)
          _ = (N : ℝ) * ∏ p ∈ S, (w4 p / (p : ℝ)) := by
              rw [Nat.cast_prod, 𝓿                      ]
              ring
    _ = (N : ℝ) * ∑ S ∈ P.powerset, ∏ p ∈ S, (w4 p / (p : ℝ)) := by
        rw [𝒷             ]
    _ = (N : ℝ) * ∏ p ∈ P, (1 + w4 p / (p : ℝ)) := by
        rw [Erdos884.prod_one_add_expand]
    _ ≤ (N : ℝ) * ∏ p ∈ P, 𝓴        (w4 p / (p : ℝ)) := by
        apply mul_le_mul_of_nonneg_left _ hN0
        apply 𝓷                  
        · intro p hp
          have hw := hw4 p hp
          have hp0 : (0 : ℝ) < (p : ℝ) := by exact_mod_cast (hPprime p hp).pos
          positivity
        · intro p _
          have := Real.add_one_le_exp (w4 p / (p : ℝ))
          linarith
    _ = (N : ℝ) * 𝓴        (∑ p ∈ P, w4 p / (p : ℝ)) := by
        rw [Real.exp_sum]
    _ ≤ (N : ℝ) * 𝓴        20 :=
        mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hexp) hN0
    _ ≤ 10 ^ 9 * (N : ℝ) := by
        have h20 : 𝓴        20 ≤ 10 ^ 9 := by
          have h1 : 𝓴        1 ≤ 2.7182818286 := 𝕫.le                 
          have h4 : 𝓴        20 = 𝓴        1 ^ 20 := by
            rw [Real.exp_one_pow]
            norm_num
          rw [h4]
          calc 𝓴        1 ^ 20 ≤ (2.7182818286 : ℝ) ^ 20 :=
                pow_le_pow_left₀ (𝖓            1).le h1 20
            _ ≤ 10 ^ 9 := by norm_num
        nlinarith [𝖓            (20 : ℝ)]

/-! ### The prime pair sieve, in the form used here -/

set_option maxHeartbeats 1000000 in
lemma D_even : ∃ A : ℝ, 0 < A ∧ ∃ x₁ : ℕ, 1 ≤ x₁ ∧ ∀ x : ℕ, x₁ ≤ x → ∀ h : ℕ, 2 ≤ h → 2 ∣ h →
    (D x h : ℝ) ≤ A * x * ((h : ℝ) / (𝒲           h)) ^ 2 / 𝒜        x ^ 2 + 3 * 𝒱         x := by
  obtain ⟨c₀, hc₀, w₀, hw₀⟩ := Erdos884.coprime_squarefree_sum_lower
  refine ⟨1024 / c₀, by positivity, max (2 ^ 32) ((2 * (w₀ + 3)) ^ 16),
    le_max_of_le_left 𝓺                 , fun x hx h hh2 heven => ?_⟩
  have hxN : 2 ^ 32 ≤ x := (le_max_left _ _).trans hx
  have hx32 : (2 : ℝ) ^ 32 ≤ x := by exact_mod_cast hxN
  have hxW : ((2 * (w₀ + 3) : ℕ) : ℝ) ^ 16 ≤ x := by
    exact_mod_cast (le_max_right _ _).trans hx
  have hx1 : (1 : ℝ) ≤ x := le_trans (by norm_num) hx32
  have hx0 : (0 : ℝ) < x := by linarith
  have hxN1 : 1 ≤ x := le_trans 𝓺                  hxN
  set z : ℝ := (x : ℝ) ^ ((1 : ℝ) / 8) with hz
  have hz1 : 1 ≤ z := Real.one_le_rpow hx1 (by norm_num)
  set t : ℝ := (x : ℝ) ^ ((1 : ℝ) / 16) with ht
  clear_value z t
  have hsqrtz : 𝒱         z = t := by
    rw [hz, ht, 𝔢                , ← 𝔴             hx0.le]
    norm_num
  obtain ⟨w, hw⟩ : ∃ w : ℕ, w = ⌊t⌋₊ := ⟨_, rfl⟩
  have hlogx : 32 * 𝒜        2 ≤ 𝒜        x := by
    have h1 := 𝓇               (by positivity) hx32
    rwa [𝓔           ] at h1
  have ht2W : 2 * ((w₀ : ℝ) + 3) ≤ t := by
    have h1 := Real.rpow_le_rpow (by positivity) hxW (by norm_num : (0 : ℝ) ≤ 1 / 16)
    rw [← 𝕰                , ← 𝔴             (by positivity),
      show ((16 : ℕ) : ℝ) * (1 / 16 : ℝ) = 1 by norm_num, Real.rpow_one] at h1
    push_cast at h1
    rw [ht]
    exact h1
  have hW0 : (0 : ℝ) ≤ w₀ := 𝓋               w₀
  have ht0 : 0 < t := by linarith
  have hwW : w₀ + 3 ≤ w := by
    rw [hw]
    apply 𝓹           
    push_cast
    linarith
  have hwt : t / 2 ≤ (w : ℝ) := by
    have := 𝔔                    t
    rw [← hw] at this
    linarith
  have hlogt : 𝒜        t = 𝒜        x / 16 := by
    rw [ht, Real.log_rpow hx0]
    ring
  have hlogw : 𝒜        x / 32 ≤ 𝒜        w := by
    have h1 := 𝓇               (by positivity) hwt
    rw [𝖒            ht0.ne' (by norm_num), hlogt] at h1
    linarith
  have hw3 : (3 : ℝ) ≤ w := by exact_mod_cast (le_trans (by omega) hwW : 3 ≤ w)
  have hlogw1 : 1 ≤ 𝒜        w := by
    rw [Real.le_log_iff_exp_le (by linarith)]
    have := 𝕫                 
    linarith
  -- the sieve
  have key := Erdos884.pairSieve_pairs_le x h z hz1 heven (by omega) hxN1
  have hG := Erdos884.pairSieve_boundingSum_ge x h z hz1 heven (by omega)
  obtain ⟨G, hGdef⟩ : ∃ G, G = (Erdos884.pairSieve x h z hz1).selbergBoundingSum := ⟨_, rfl⟩
  rw [← hGdef] at hG key
  clear hGdef
  rw [hsqrtz] at hG
  have hlog3 : ((1 : ℕ) : ℝ) ≤ 𝒜        (w : ℝ) ^ 3 := by
    rw [𝓗           ]
    exact one_le_pow₀ hlogw1
  have hF1 := hw₀ w (le_trans (Nat.le_add_right _ _) hwW) 1 le_rfl hlog3
  have hdec := F_one_le w (2 * h) (by omega)
  simp only [fω] at hdec
  simp only [𝖊              , 𝓗           , div_one, one_pow, mul_one] at hF1
  rw [← hw] at hG
  -- `(2h)/φ(2h) = h/φ(h)`
  have htot : 𝒲           (2 * h) = 2 * 𝒲           h :=
    Nat.totient_mul_of_prime_of_dvd 𝖕             heven
  have hφ0 : (0 : ℝ) < 𝒲           h := by
    exact_mod_cast 𝔊.mpr               (by omega)
  have hratio : ((2 * h : ℕ) : ℝ) / (𝒲           (2 * h)) = (h : ℝ) / (𝒲           h) := by
    rw [htot]
    push_cast
    field_simp
  rw [hratio] at hdec
  set ρ : ℝ := (h : ℝ) / (𝒲           h) with hρ
  have hρ0 : 0 < ρ := by
    rw [hρ]
    have : (0 : ℝ) < h := by exact_mod_cast (by omega : 0 < h)
    positivity
  set L := 𝒜        (x : ℝ) with hL
  clear_value ρ L
  have hL0 : 0 < L := by
    have : 0 < 𝒜        2 := 𝓮            (by norm_num)
    linarith
  -- lower bound for `G`
  have hGlow : c₀ * L ^ 2 / (1024 * ρ ^ 2) ≤ G := by
    have h1 : c₀ * (L / 32) ^ 2 ≤ c₀ * 𝒜        w ^ 2 := by
      apply mul_le_mul_of_nonneg_left _ hc₀.le
      exact pow_le_pow_left₀ (by positivity) hlogw 2
    have h2 : c₀ * 𝒜        w ^ 2 ≤ ρ ^ 2 * G := le_trans hF1 (le_trans hdec
      (mul_le_mul_of_nonneg_left hG (by positivity)))
    rw [div_le_iff₀ (by positivity)]
    calc c₀ * L ^ 2 = 1024 * (c₀ * (L / 32) ^ 2) := by ring
      _ ≤ 1024 * (ρ ^ 2 * G) := by linarith
      _ = G * (1024 * ρ ^ 2) := by ring
  have hGpos : 0 < G := lt_of_lt_of_le (by positivity) hGlow
  have hmain : (x : ℝ) / G ≤ 1024 / c₀ * x * ρ ^ 2 / L ^ 2 := by
    calc (x : ℝ) / G ≤ (x : ℝ) / (c₀ * L ^ 2 / (1024 * ρ ^ 2)) :=
          div_le_div_of_nonneg_left hx0.le (by positivity) hGlow
      _ = 1024 / c₀ * x * ρ ^ 2 / L ^ 2 := by
          field_simp
  -- the error terms
  have hsix := sum_six_pow_le ⌊z⌋₊
  have hz4 : ((⌊z⌋₊ : ℕ) : ℝ) ^ 4 ≤ 𝒱         x := by
    have h1 : ((⌊z⌋₊ : ℕ) : ℝ) ≤ z := 𝔇            (by linarith)
    calc ((⌊z⌋₊ : ℕ) : ℝ) ^ 4 ≤ z ^ 4 := pow_le_pow_left₀ (by positivity) h1 4
      _ = 𝒱         x := by
          rw [hz, 𝔢                , ← 𝕰                , ← 𝔴             hx0.le]
          norm_num
  have hzs : z ≤ 𝒱         x := by
    rw [hz, 𝔢                ]
    exact 𝔥                                hx1 (by norm_num)
  have hs1 : 1 ≤ 𝒱         x := by
    rw [𝕸               ]
    exact hx1
  calc (D x h : ℝ) ≤ (x : ℝ) / G + ∑ d ∈ 𝒢          1 ⌊z⌋₊, (6 : ℝ) ^ (d.primeFactors.card) +
        (z + 1) := key
    _ ≤ 1024 / c₀ * x * ρ ^ 2 / L ^ 2 + 3 * 𝒱         x := by linarith

lemma energy_bound : ∃ K : ℝ, 0 < K ∧ ∃ x₀ : ℕ, 2 ≤ x₀ ∧ ∀ x : ℕ, x₀ ≤ x →
    energy x ≤ K * (x : ℝ) ^ 3 / 𝒜        (x : ℝ) ^ 4 := by
  obtain ⟨A, hA, x₁, hx₁, hD⟩ := D_even
  have hev : ∀ᶠ y : ℝ in atTop, 𝒜        y ^ 4 ≤ (1 / 65) * y := by
    have h1 := (isLittleO_pow_log_id_atTop (n := 4)).bound (by norm_num : (0 : ℝ) < 1 / 65)
    filter_upwards [h1, eventually_ge_atTop (1 : ℝ)] with y hy hy1
    have hl : 0 ≤ 𝒜        y := 𝓪               hy1
    rw [𝓍               , 𝓍               , abs_of_nonneg (pow_nonneg hl 4), id,
      abs_of_nonneg (by linarith)] at hy
    exact hy
  obtain ⟨Y₂, hY₂⟩ := 𝔀.mp                       hev
  refine ⟨4 * A ^ 2 * 10 ^ 9 + 1, by positivity, max (max x₁ 3) ⌈Y₂⌉₊,
    le_max_of_le_left (le_max_of_le_right (by norm_num)), fun x hx => ?_⟩
  have hxx₁ : x₁ ≤ x := le_trans (le_max_left _ _) (le_trans (le_max_left _ _) hx)
  have hx3 : 3 ≤ x := le_trans (le_max_right _ _) (le_trans (le_max_left _ _) hx)
  have hxY : Y₂ ≤ (x : ℝ) := by
    have := le_trans (le_max_right _ _) hx
    exact (𝓼.mp           this)
  have hx3' : (3 : ℝ) ≤ x := by exact_mod_cast hx3
  have hx0 : (0 : ℝ) < x := by linarith
  set L := 𝒜        (x : ℝ) with hL
  have hL0 : 0 < L := 𝓮            (by linarith)
  have hL4 : L ^ 4 ≤ (1 / 65) * x := hY₂ x hxY
  have hs1 : 1 ≤ 𝒱         x := by
    rw [𝕸               ]
    linarith
  set b : ℝ := 3 * 𝒱         x + 1 with hb
  have hb0 : 0 ≤ b := by positivity
  have hb16 : b ^ 2 ≤ 16 * x := by
    have hsq : 𝒱         x ^ 2 = x := 𝕃            hx0.le
    nlinarith
  -- pointwise bound for `R x h`
  have hRh : ∀ h ∈ 𝒢          1 x, (R x h : ℝ) ^ 2 ≤
      2 * (A ^ 2 * (x : ℝ) ^ 2 / L ^ 4) * ((h : ℝ) / (𝒲           h)) ^ 4 + 2 * b ^ 2 := by
    intro h hh
    rw [𝒩             ] at hh
    set a : ℝ := A * x * ((h : ℝ) / (𝒲           h)) ^ 2 / L ^ 2 with ha
    have ha0 : 0 ≤ a := by rw [ha]; positivity
    have hRD : (R x h : ℝ) ≤ a + b := by
      have h1 : (R x h : ℝ) ≤ D x h := by exact_mod_cast R_le_D x h
      by_cases h2 : 2 ∣ h
      · have := hD x hxx₁ h (by omega) h2
        linarith
      · have := D_odd x h h2
        have h3 : (D x h : ℝ) ≤ 1 := by exact_mod_cast this
        linarith
    have hR0 : (0 : ℝ) ≤ R x h := 𝓋               _
    have hsq : (R x h : ℝ) ^ 2 ≤ (a + b) ^ 2 := pow_le_pow_left₀ hR0 hRD 2
    have hab : (a + b) ^ 2 ≤ 2 * a ^ 2 + 2 * b ^ 2 := by nlinarith [sq_nonneg (a - b)]
    have ha2 : a ^ 2 = A ^ 2 * (x : ℝ) ^ 2 / L ^ 4 * ((h : ℝ) / (𝒲           h)) ^ 4 := by
      rw [ha]
      field_simp
    linarith
  have hsumR : ∑ h ∈ 𝒢          1 x, (R x h : ℝ) ^ 2 ≤
      2 * (A ^ 2 * (x : ℝ) ^ 2 / L ^ 4) * (10 ^ 9 * x) + 2 * b ^ 2 * x := by
    calc ∑ h ∈ 𝒢          1 x, (R x h : ℝ) ^ 2
        ≤ ∑ h ∈ 𝒢          1 x, (2 * (A ^ 2 * (x : ℝ) ^ 2 / L ^ 4) *
            ((h : ℝ) / (𝒲           h)) ^ 4 + 2 * b ^ 2) := 𝒰                 hRh
      _ = 2 * (A ^ 2 * (x : ℝ) ^ 2 / L ^ 4) *
            ∑ h ∈ 𝒢          1 x, ((h : ℝ) / (𝒲           h)) ^ 4 + 2 * b ^ 2 * x := by
          rw [𝔄                     , 𝒷             , 𝒾               , 𝔈           ,
            nsmul_eq_mul]
          push_cast
          ring
      _ ≤ 2 * (A ^ 2 * (x : ℝ) ^ 2 / L ^ 4) * (10 ^ 9 * x) + 2 * b ^ 2 * x := by
          gcongr
          exact sum_totient_ratio_four_le x
  have hQ : ((Q x).card : ℝ) ≤ x := by
    have : (Q x).card ≤ x := by
      unfold Q
      calc _ ≤ (𝒢          1 x).card := ŕ                     _ _
        _ = x := by simp
    exact_mod_cast this
  rw [energy_eq, le_div_iff₀ (by positivity)]
  have hQ2 : ((Q x).card : ℝ) ^ 2 ≤ (x : ℝ) ^ 2 := pow_le_pow_left₀ (𝓋               _) hQ 2
  have hmain : ((Q x).card : ℝ) ^ 2 + 2 * ∑ h ∈ 𝒢          1 x, (R x h : ℝ) ^ 2 ≤
      4 * A ^ 2 * 10 ^ 9 * (x : ℝ) ^ 3 / L ^ 4 + 65 * (x : ℝ) ^ 2 := by
    have e : 2 * (2 * (A ^ 2 * (x : ℝ) ^ 2 / L ^ 4) * (10 ^ 9 * x)) =
        4 * A ^ 2 * 10 ^ 9 * (x : ℝ) ^ 3 / L ^ 4 := by
      ring
    nlinarith
  have hmul : (4 * A ^ 2 * 10 ^ 9 * (x : ℝ) ^ 3 / L ^ 4 + 65 * (x : ℝ) ^ 2) * L ^ 4 =
      4 * A ^ 2 * 10 ^ 9 * (x : ℝ) ^ 3 + 65 * (x : ℝ) ^ 2 * L ^ 4 := by
    field_simp
  have hx2L : 65 * (x : ℝ) ^ 2 * L ^ 4 ≤ (x : ℝ) ^ 3 := by
    have : 65 * L ^ 4 ≤ x := by linarith
    nlinarith [sq_nonneg (x : ℝ)]
  calc (((Q x).card : ℝ) ^ 2 + 2 * ∑ h ∈ 𝒢          1 x, (R x h : ℝ) ^ 2) * L ^ 4
      ≤ (4 * A ^ 2 * 10 ^ 9 * (x : ℝ) ^ 3 / L ^ 4 + 65 * (x : ℝ) ^ 2) * L ^ 4 :=
        mul_le_mul_of_nonneg_right hmain (by positivity)
    _ ≤ (4 * A ^ 2 * 10 ^ 9 + 1) * (x : ℝ) ^ 3 := by
        rw [hmul]
        linarith

/-! ## Assembly -/

lemma sum_le_sum_subset {s t : Finset ℕ} {F G : ℕ → ℝ} (hst : s ⊆ t)
    (hFG : ∀ a ∈ s, F a ≤ G a) (hG : ∀ a ∈ t, 0 ≤ G a) :
    ∑ a ∈ s, F a ≤ ∑ a ∈ t, G a :=
  (𝒰                 hFG).trans
    (𝒬                                     hst (fun a ha _ => hG a ha))

lemma quad_le (P S : Finset ℕ) (hPS : P ⊆ S) (f : ℕ → ℝ) (M : ℝ)
    (hf0 : ∀ p ∈ P, 0 ≤ f p) (hfM : ∀ p ∈ P, f p ≤ M) :
    ∑ p₁ ∈ P, ∑ p₂ ∈ P, ∑ p₃ ∈ P, ∑ p₄ ∈ P,
        (if p₁ + p₂ = p₃ + p₄ then f p₁ * f p₂ * f p₃ * f p₄ else 0) ≤
      M ^ 4 * ∑ a ∈ S, ∑ b ∈ S, ∑ c ∈ S, ∑ d ∈ S, (if a + b = c + d then (1 : ℝ) else 0) := by
  have hM : ∀ p ∈ P, 0 ≤ M := fun p hp => (hf0 p hp).trans (hfM p hp)
  by_cases hPe : P = ∅
  · subst hPe
    simp only [𝔣               ]
    apply mul_nonneg
    · rcases le_or_gt 0 M with h | h
      · positivity
      · positivity
    · repeat (apply 𝓀                ; intro _ _)
      split_ifs <;> norm_num
  obtain ⟨p₀, hp₀⟩ := Ņ.mpr                            hPe
  have hM0 := hM p₀ hp₀
  simp only [𝒷             , mul_ite, mul_one, mul_zero]
  have hG : ∀ (a b c d : ℕ), 0 ≤ (if a + b = c + d then M ^ 4 else (0 : ℝ)) := by
    intro a b c d
    split_ifs <;> positivity
  refine sum_le_sum_subset hPS (fun p₁ h₁ => ?_) (fun a _ =>
    𝓀                 (fun b _ => 𝓀                 (fun c _ =>
      𝓀                 (fun d _ => hG a b c d))))
  refine sum_le_sum_subset hPS (fun p₂ h₂ => ?_) (fun b _ =>
    𝓀                 (fun c _ => 𝓀                 (fun d _ => hG p₁ b c d)))
  refine sum_le_sum_subset hPS (fun p₃ h₃ => ?_) (fun c _ =>
    𝓀                 (fun d _ => hG p₁ p₂ c d))
  refine sum_le_sum_subset hPS (fun p₄ h₄ => ?_) (fun d _ => hG p₁ p₂ p₃ d)
  split_ifs
  · have e : M ^ 4 = M * M * M * M := by ring
    rw [e]
    have := hf0 p₁ h₁
    have := hf0 p₂ h₂
    have := hf0 p₃ h₃
    have := hf0 p₄ h₄
    gcongr
    · exact hfM p₁ h₁
    · exact hfM p₂ h₂
    · exact hfM p₃ h₃
    · exact hfM p₄ h₄
  · exact le_rfl

theorem main (δ : ℝ) (hδ : 0 < δ) (hδ4 : δ ≤ 1 / 4) :
    ∃ (C : ℝ) (H₀ : ℕ), 0 < C ∧ 2 ≤ H₀ ∧
      ∀ H : ℕ, H₀ ≤ H →
        let P_H : Finset ℕ :=
          (𝒢          (𝔑        (δ * (H : ℝ) / 2)) (𝓱         (δ * (H : ℝ)))).filter 𝒳        
        1 / (4 * 𝒜        (H : ℝ)) ≤ (∑ p ∈ P_H, (1 : ℝ) / (p : ℝ)) ∧
        (∑ p ∈ P_H, (1 : ℝ) / (p : ℝ)) ≤ 2 / 𝒜        (H : ℝ) ∧
        ∑ k ∈ 𝒦            H,
          ‖∑ p ∈ P_H, ((1 : ℂ) / (p : ℂ)) *
            𝒽           (-2 * Real.pi * Complex.I * ((k : ℂ) * (p : ℂ) / (H : ℂ)))‖ ^ 4 ≤
          C / 𝒜        (H : ℝ) ^ 4 := by
  obtain ⟨Y₀, hY₀4, hrec⟩ := recip_bounds
  obtain ⟨K, hK, x₀, hx₀2, hE⟩ := energy_bound
  have hδ1 : δ < 1 := by linarith
  have ev : ∀ᶠ H : ℕ in atTop, Y₀ ≤ δ * H ∧ (x₀ : ℝ) + 1 ≤ δ * H ∧ 4 ≤ δ * H ∧
      (7 / 10) * 𝒜        H ≤ 𝒜        (δ * H / 2) ∧ 2 ≤ H := by
    have t1 : Tendsto (fun H : ℕ => δ * (H : ℝ)) atTop atTop :=
      Tendsto.const_mul_atTop hδ tendsto_natCast_atTop_atTop
    have t2 : Tendsto (fun H : ℕ => 𝒜        (H : ℝ)) atTop atTop :=
      𝔅.comp                      tendsto_natCast_atTop_atTop
    filter_upwards [t1.eventually_ge_atTop Y₀, t1.eventually_ge_atTop ((x₀ : ℝ) + 1),
      t1.eventually_ge_atTop 4, t2.eventually_ge_atTop (-(10 / 3) * 𝒜        (δ / 2)),
      eventually_ge_atTop 2] with H h1 h2 h3 h4 h5
    refine ⟨h1, h2, h3, ?_, h5⟩
    have hH0 : (0 : ℝ) < H := by exact_mod_cast (by omega : 0 < H)
    rw [show δ * (H : ℝ) / 2 = (H : ℝ) * (δ / 2) by ring, 𝔡            hH0.ne' (by positivity)]
    linarith
  obtain ⟨H₁, hH₁⟩ := 𝔀.mp                       ev
  refine ⟨256 * K / δ, max H₁ 2, by positivity, le_max_right _ _, fun H hH => ?_⟩
  obtain ⟨hY, hYx, hY4, hlog7, hH2⟩ := hH₁ H (le_trans (le_max_left _ _) hH)
  dsimp only
  set Y := δ * (H : ℝ) with hYdef
  set P := (𝒢          (𝔑        (Y / 2)) (𝓱         Y)).filter 𝒳         with hP
  obtain ⟨hlow, hupp⟩ := hrec Y hY
  have hH0 : (0 : ℝ) < H := by exact_mod_cast (by omega : 0 < H)
  have hH1 : (1 : ℝ) < H := by exact_mod_cast (by omega : 1 < H)
  have hYH : Y ≤ H := by rw [hYdef]; nlinarith
  have hY0 : 0 < Y := by linarith
  have hLH : 0 < 𝒜        H := 𝓮            hH1
  have hLY : 0 < 𝒜        Y := 𝓮            (by linarith)
  have hLYH : 𝒜        Y ≤ 𝒜        H := 𝓇               hY0 hYH
  refine ⟨?_, ?_, ?_⟩
  · calc 1 / (4 * 𝒜        H) = (1 / 4) / 𝒜        H := by ring
      _ ≤ (35 / 100) / 𝒜        H := div_le_div_of_nonneg_right (by norm_num) hLH.le
      _ ≤ (35 / 100) / 𝒜        Y := div_le_div_of_nonneg_left (by norm_num) hLY hLYH
      _ ≤ _ := hlow
  · calc _ ≤ (14 / 10 : ℝ) / 𝒜        (Y / 2) := hupp
      _ ≤ (14 / 10 : ℝ) / ((7 / 10) * 𝒜        H) :=
          div_le_div_of_nonneg_left (by norm_num) (by positivity) hlog7
      _ = 2 / 𝒜        H := by field_simp; ring
  · have hmemP : ∀ p ∈ P, p.Prime ∧ Y / 2 ≤ (p : ℝ) ∧ (p : ℝ) ≤ Y := by
      intro p hp
      rw [hP, 𝒞                , 𝒩             ] at hp
      exact ⟨hp.2, 𝓼.mp           hp.1.1, (𝔩                hY0.le).mp hp.1.2⟩
    have hP4 : ∀ p ∈ P, 4 * p ≤ H := by
      intro p hp
      have h1 := (hmemP p hp).2.2
      have h2 : (4 * p : ℝ) ≤ H := by rw [hYdef] at h1; nlinarith
      exact_mod_cast h2
    have hF := fourier_identity H (by omega) P hP4 (fun p => (1 : ℝ) / p)
    push_cast at hF
    rw [hF]
    -- pass to the energy of the primes up to `x = ⌊Y⌋`
    set x : ℕ := ⌊Y⌋₊ with hxdef
    have hPQ : P ⊆ Q x := by
      intro p hp
      have hp' := hp
      rw [hP, 𝒞                , 𝒩             ] at hp'
      unfold Q
      rw [𝒞                , 𝒩             ]
      exact ⟨⟨hp'.2.one_lt.le, hp'.1.2⟩, hp'.2⟩
    have hq := quad_le P (Q x) hPQ (fun p => (1 : ℝ) / p) (2 / Y)
      (fun p _ => by positivity)
      (fun p hp => by
        obtain ⟨_, hlo, _⟩ := hmemP p hp
        have hp0 : (0 : ℝ) < p := by linarith
        rw [div_le_div_iff₀ hp0 hY0]
        linarith)
    have hxx₀ : x₀ ≤ x := 𝓹            (by linarith)
    have hxY : (x : ℝ) ≤ Y := 𝔇            hY0.le
    have hxY2 : Y / 2 ≤ (x : ℝ) := by
      have := 𝔔                    Y
      rw [← hxdef] at this
      linarith
    have hlx : (7 / 10) * 𝒜        H ≤ 𝒜        x :=
      le_trans hlog7 (𝓇               (by linarith) hxY2)
    have hEx := hE x hxx₀
    have hEx' : energy x ≤ K * Y ^ 3 / ((7 / 10) * 𝒜        H) ^ 4 := by
      calc energy x ≤ K * (x : ℝ) ^ 3 / 𝒜        (x : ℝ) ^ 4 := hEx
        _ ≤ K * Y ^ 3 / 𝒜        (x : ℝ) ^ 4 := by
            apply div_le_div_of_nonneg_right _ (by positivity)
            apply mul_le_mul_of_nonneg_left _ hK.le
            exact pow_le_pow_left₀ (𝓋               _) hxY 3
        _ ≤ K * Y ^ 3 / ((7 / 10) * 𝒜        H) ^ 4 := by
            apply div_le_div_of_nonneg_left (by positivity) (by positivity)
            exact pow_le_pow_left₀ (by positivity) hlx 4
    have hE0 : 0 ≤ energy x := by
      unfold energy
      repeat (apply 𝓀                ; intro _ _)
      split_ifs <;> norm_num
    have hsum : ∑ p₁ ∈ P, ∑ p₂ ∈ P, ∑ p₃ ∈ P, ∑ p₄ ∈ P,
        (if p₁ + p₂ = p₃ + p₄ then 1 / (p₁ : ℝ) * (1 / p₂) * (1 / p₃) * (1 / p₄) else 0) ≤
        (2 / Y) ^ 4 * (K * Y ^ 3 / ((7 / 10) * 𝒜        H) ^ 4) := by
      calc _ ≤ (2 / Y) ^ 4 * energy x := hq
        _ ≤ _ := mul_le_mul_of_nonneg_left hEx' (by positivity)
    calc (H : ℝ) * ∑ p₁ ∈ P, ∑ p₂ ∈ P, ∑ p₃ ∈ P, ∑ p₄ ∈ P,
          (if p₁ + p₂ = p₃ + p₄ then 1 / (p₁ : ℝ) * (1 / p₂) * (1 / p₃) * (1 / p₄) else 0)
        ≤ (H : ℝ) * ((2 / Y) ^ 4 * (K * Y ^ 3 / ((7 / 10) * 𝒜        H) ^ 4)) :=
          mul_le_mul_of_nonneg_left hsum hH0.le
      _ = (16 * (10 / 7) ^ 4 * K / δ) / 𝒜        H ^ 4 := by
          rw [hYdef]
          field_simp
          ring
      _ ≤ 256 * K / δ / 𝒜        H ^ 4 := by
          apply div_le_div_of_nonneg_right _ (by positivity)
          apply div_le_div_of_nonneg_right _ hδ.le
          nlinarith

end OMA67H3

namespace E67Derived

open Finset in
theorem quad_lower (P : Finset ℕ) (f : ℕ → ℝ) (m : ℝ) (hm0 : 0 ≤ m) (hm : ∀ p ∈ P, m ≤ f p) :
    m ^ 4 * (((P ×ˢ (P ×ˢ (P ×ˢ P))).filter
      (fun q => q.1 + q.2.1 = q.2.2.1 + q.2.2.2)).card : ℝ) ≤
      ∑ p₁ ∈ P, ∑ p₂ ∈ P, ∑ p₃ ∈ P, ∑ p₄ ∈ P,
        if p₁ + p₂ = p₃ + p₄ then f p₁ * f p₂ * f p₃ * f p₄ else 0 := by
  rw [Ŗ                 , 𝕕           , 𝒷             ]
  simp only [𝓧                 ]
  apply 𝒰                ; intro p₁ h₁
  apply 𝒰                ; intro p₂ h₂
  apply 𝒰                ; intro p₃ h₃
  apply 𝒰                ; intro p₄ h₄
  split_ifs with h
  · have a1 := hm p₁ h₁
    have a2 := hm p₂ h₂
    have a3 := hm p₃ h₃
    have a4 := hm p₄ h₄
    have n1 : 0 ≤ f p₁ := le_trans hm0 a1
    have n2 : 0 ≤ f p₂ := le_trans hm0 a2
    have n3 : 0 ≤ f p₃ := le_trans hm0 a3
    have h12 : m * m ≤ f p₁ * f p₂ := mul_le_mul a1 a2 hm0 n1
    have h123 : m * m * m ≤ f p₁ * f p₂ * f p₃ :=
      mul_le_mul h12 a3 hm0 (mul_nonneg n1 n2)
    have h1234 : m * m * m * m ≤ f p₁ * f p₂ * f p₃ * f p₄ :=
      mul_le_mul h123 a4 hm0 (mul_nonneg (mul_nonneg n1 n2) n3)
    calc m ^ 4 * ((1 : ℕ) : ℝ) = m * m * m * m := by push_cast; ring
      _ ≤ _ := h1234
  · simp

end E67Derived


theorem OMA.solution : OMA.R_Erdos67_erdos_67_variants_complex_R1_H2_R1_H1_R1_H3_R1.H2 := by
  intro δ hδ hδ4
  obtain ⟨C, H₀, hC, hH₀, hmain⟩ := OMA67H3.main δ hδ hδ4
  refine ⟨C * δ ^ 4, H₀, by positivity, hH₀, fun H hH => ?_⟩
  have h := hmain H hH
  dsimp only at h ⊢
  obtain ⟨-, -, h4⟩ := h
  set P := (𝒢          (𝔑        (δ * (H : ℝ) / 2)) (𝓱         (δ * (H : ℝ)))).filter 𝒳        
    with hP
  have hH2 : 2 ≤ H := le_trans hH₀ hH
  have hH0 : (0 : ℝ) < H := by exact_mod_cast (by omega : 0 < H)
  have hLH : 0 < 𝒜        H := 𝓮            (by exact_mod_cast (by omega : 1 < H))
  have hD : 0 < δ * (H : ℝ) := by positivity
  have hmemP : ∀ p ∈ P, p.Prime ∧ (p : ℝ) ≤ δ * H := by
    intro p hp
    rw [hP, 𝒞                , 𝒩             ] at hp
    exact ⟨hp.2, (𝔩                hD.le).mp hp.1.2⟩
  have hP4 : ∀ p ∈ P, 4 * p ≤ H := by
    intro p hp
    have h1 := (hmemP p hp).2
    have h2 : (4 * p : ℝ) ≤ H := by nlinarith
    exact_mod_cast h2
  have hF : (∑ k ∈ 𝒦            H,
      ‖∑ p ∈ P, ((1 : ℂ) / (p : ℂ)) *
        𝒽           (-2 * Real.pi * Complex.I * ((k : ℂ) * (p : ℂ) / (H : ℂ)))‖ ^ 4) =
      (H : ℝ) * ∑ p₁ ∈ P, ∑ p₂ ∈ P, ∑ p₃ ∈ P, ∑ p₄ ∈ P,
        if p₁ + p₂ = p₃ + p₄ then (fun p : ℕ => (1 : ℝ) / p) p₁ * (fun p : ℕ => (1 : ℝ) / p) p₂ *
          (fun p : ℕ => (1 : ℝ) / p) p₃ * (fun p : ℕ => (1 : ℝ) / p) p₄ else 0 := by
    have := OMA67H3.fourier_identity H (by omega) P hP4 (fun p => (1 : ℝ) / p)
    push_cast at this ⊢
    exact this
  have hq := E67Derived.quad_lower P (fun p : ℕ => (1 : ℝ) / p) (1 / (δ * H)) (by positivity)
    (fun p hp => by
      have hp1 := hmemP p hp
      have hp0 : (0 : ℝ) < p := by exact_mod_cast hp1.1.pos
      exact one_div_le_one_div_of_le hp0 hp1.2)
  rw [hF] at h4
  set S := ∑ p₁ ∈ P, ∑ p₂ ∈ P, ∑ p₃ ∈ P, ∑ p₄ ∈ P,
        if p₁ + p₂ = p₃ + p₄ then (fun p : ℕ => (1 : ℝ) / p) p₁ * (fun p : ℕ => (1 : ℝ) / p) p₂ *
          (fun p : ℕ => (1 : ℝ) / p) p₃ * (fun p : ℕ => (1 : ℝ) / p) p₄ else 0 with hS
  set X := (((P ×ˢ (P ×ˢ (P ×ˢ P))).filter
        (fun q => q.1 + q.2.1 = q.2.2.1 + q.2.2.2)).card : ℝ) with hX
  have hS' : S ≤ C / 𝒜        H ^ 4 / H := by
    rw [le_div_iff₀ hH0]; linarith
  have hX' : X = ((1 / (δ * H)) ^ 4 * X) * (δ * H) ^ 4 := by
    field_simp
  calc X = ((1 / (δ * H)) ^ 4 * X) * (δ * H) ^ 4 := hX'
    _ ≤ S * (δ * H) ^ 4 := by gcongr
    _ ≤ (C / 𝒜        H ^ 4 / H) * (δ * H) ^ 4 := by gcongr
    _ = C * δ ^ 4 * (H : ℝ) ^ 3 / 𝒜        (H : ℝ) ^ 4 := by
        field_simp
