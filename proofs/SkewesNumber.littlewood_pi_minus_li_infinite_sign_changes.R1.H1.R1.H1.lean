import OMAReductions.R_SkewesNumber_littlewood_pi_minus_li_infinite_sign_changes_R1_H1_R1
import Mathlib
open ArithmeticFunction renaming vonMangoldt → 𝒯,vonMangoldt_nonneg → 𝓶,vonMangoldt_apply_prime → 𝖎
open Complex renaming I → 𝒜,exp → 𝒝,norm_real → 𝒡,continuous_ofReal → 𝒣,norm_cpow_eq_rpow_re_of_pos → 𝒤,continuousAt_ofReal_cpow_const → 𝒧,Gamma → 𝒨,abs_re_le_norm → 𝒪,ofReal_ne_zero → 𝒭,norm_exp_ofReal_mul_I → 𝒵,ofReal_natCast → 𝒶,norm_exp → 𝒸,exp_add → 𝒹,hasSum_taylorSeries_of_entire → 𝒿,re → 𝓃,sub_re → 𝓄,conj_ofReal → 𝓇,ofReal_mul → 𝓋,log → 𝓌,ofRealCLM → 𝓐,continuous_conj → 𝓒,ofReal_exp → 𝓓,exp_ne_zero → 𝓖,norm_natCast → 𝓙,ofReal_re → 𝓜,conj_conj → 𝓠,ofReal_zero → 𝓥,ofReal_log → 𝓩,ofReal_cpow → 𝓬,norm_I → 𝓭,conj_I → 𝓮,continuous_re → 𝓺,re_ofNat → 𝔂,im → 𝔊,ext → 𝔋,exp_zero → 𝔖,cpow_add → 𝔗,exp_sub → 𝔙,exp_nat_mul → 𝔚,reCLM → 𝔨,exp_conj → 𝔪,re_sum → 𝔶,hasSum_taylorSeries_on_ball → 𝔿,re_le_norm → 𝕁,re_add_im → 𝕄,ofReal_im → 𝕅,exp_mul_I → 𝕆,GammaIntegral_convergent → 𝕇,cpow_one → 𝕊,differentiableAt_Gamma → 𝕌,arg → 𝕏,exp_log → 𝕓,normSq_eq_norm_sq → 𝕞,I_sq → 𝕡,continuous_exp → 𝕢,normSq_apply → 𝕪,ofReal_sin → 𝕲,ofReal_neg → 𝕳,ofReal_cos → 𝕴,zero_cpow → 𝕷,real_smul → 𝕸,cpow_zero → 𝕹,cpow_neg → 𝕼,zero_re → 𝖂,exp_sum → 𝖃,exp_neg → 𝖄,conj_im → 𝖅,conjCLE → 𝖆,add_re → 𝖊,taylorSeries_eq_of_entire → Ā,sub_im → ā,slitPlane → Ă,re_tsum → ă,re_ofReal_mul → Ą,reCLM_apply → ą,one_cpow → Ć,ofReal_tsum → ć,ofReal_sum → Ĉ,ofReal_pow → ĉ,ofReal_one → Ċ,ofReal_ofNat → ċ,ofReal_inv → Č,ofReal_injective → č,ofReal_div → Ď,ofRealCLM_apply → ď,norm_log_one_add_half_le_self → Đ,mul_re → đ,mul_im → Ē,mul_cpow_ofReal_nonneg → ē,log_re → Ĕ,log_im → ĕ,exp_ofReal_mul_I_re → Ė,exp_ofReal_mul_I_im → ė,exp_int_mul_two_pi_mul_I → Ę,cpow_def_of_ne_zero → ę,cpow_conj → Ě,conj_re → ě,conjCLE_apply → Ĝ,arg_ofReal_of_nonneg → ĝ,add_conj → Ğ,abs_im_le_norm → ğ,abs_arg_le_pi → Ġ,I_re → ġ,I_ne_zero → Ģ,I_im → ģ,Gamma_nat_eq_factorial → Ĥ,Gamma_eq_integral → ĥ,Gamma_conj → Ħ
open ENNReal renaming ofReal → 𝓗,ofReal_tsum_of_nonneg → 𝓵,toReal_ofReal → 𝓹,ofReal_lt_top → 𝕧,continuous_ofReal → 𝖟
open Filter renaming eventually_of_mem → 𝒩,eventually_atTop → 𝓰,not_eventually → 𝔲,Tendsto → 𝖍,not_frequently → ĺ,eventually_ge_atTop → Ļ,atTop → ļ
open Filter.Eventually renaming of_forall → 𝒱
open Finset renaming range → 𝒦,mem_filter → 𝒻,sum_le_sum → 𝓂,Ico → 𝓅,sum_congr → 𝓈,mem_range → 𝓎,sum_range_succ → 𝓏,prod_le_prod → 𝓡,mem_insert_of_mem → 𝓢,sum_le_sum_of_subset_of_nonneg → 𝓣,Ioc → 𝓷,sum_nonneg → 𝓻,mul_sum → 𝓿,disjoint_left → 𝔀,analyticAt_fun_prod → 𝔁,mem_biUnion → 𝔍,sum_Ico_succ_top → 𝔏,prod_ne_zero_iff → 𝔐,sum_mul → 𝔞,sum_div → 𝔟,mem_Ico → 𝔡,sum_eq_zero → 𝔢,sum_sub_distrib → 𝔭,sum_neg_distrib → 𝔮,mem_insert_self → 𝔯,sum_eq_single → 𝔸,sum_filter_add_sum_filter_not → 𝔾,sum_biUnion → 𝕂,prod_insert → 𝕃,mem_image → 𝕑,Icc → 𝕗,mem_coe → 𝕚,mem_Ioc → 𝕛,le_sup' → 𝕜,prod_pow_eq_pow_sum → 𝕝,mem_union_right → 𝕦,mem_union_left → 𝕩,filter_subset → 𝕭,induction_on → 𝕱,sum_ite_eq' → 𝕶,sum_insert → 𝕺,prod_congr → 𝕻,sum_union → 𝖀,sum_empty → 𝖁,sum_range_eq_add_Ico → ħ,sum_image → Ĩ,sum_const → ĩ,sum_add_distrib → Ī,prod_range_succ → ī,prod_range_eq_mul_Ico → Ĭ,prod_range_add → ĭ,prod_nonneg → Į,prod_empty → į,mem_union → İ,mem_image_of_mem → ı,mem_Icc → Ĳ,lt_inf'_iff → ĳ,inf'_le → Ĵ,exists_mem_notMem_of_card_lt_card → ĵ,card_range → Ķ,card_le_card_of_injOn → ķ,card_eq_sum_ones → ĸ,Ico_self → Ĺ
open Function renaming update_of_ne → 𝓪,update → 𝔈,comp_def → 𝔑,uncurry → 𝔓,comp_apply → 𝔷,onFun → 𝖞
open Nat renaming cast_nonneg → 𝒳,cast_analyticOrderNatAt → 𝓉,ceil_lt_add_one → 𝓴,le_ceil → 𝓸,factorial_pos → 𝔕,lt_floor_add_one → 𝔜,floor_le → 𝔣,cast_zero → 𝔬,succ_pos → 𝔳,cofinite_eq_atTop → 𝔺,measurable_floor → 𝕀,sub_add_cancel → 𝕉,primeCounting → 𝕒,le_succ → 𝕖,ceil_pos → 𝕮,cast_one → 𝕯,add_sub_cancel' → 𝕿,succ_injective → 𝖇,factorial_succ → 𝖈,cast_injective → 𝖉,mem_primesLE → 𝖏,le_add_right → 𝖐,floor_eq_iff → 𝖑,factorial_le → 𝖒,cast_ne_zero → 𝖓,le_floor → 𝖘,cast_sum → 𝖙,Prime → 𝖚,cast → 𝖝
open Real renaming log → 𝒞,exp → 𝒠,norm_of_nonneg → 𝒢,sqrt → 𝒥,norm_eq_abs → 𝒬,exp_pos → 𝒰,cos → 𝒲,rpow_nonneg → 𝒴,exp_le_exp → 𝒷,log_nonneg → 𝒺,rpow_le_rpow_of_exponent_le → 𝒼,pi_pos → 𝒾,log_le_log → 𝓍,exp_add → 𝓑,log_pos → 𝓔,sin → 𝓘,sqrt_nonneg → 𝓚,add_one_le_exp → 𝓧,rpow_add → 𝓨,measurable_log → 𝓱,exp_le_one_iff → 𝓲,continuous_exp → 𝓳,continuousOn_log → 𝓽,sqrt_eq_rpow → 𝓾,rpow_def_of_pos → 𝔃,log_exp → 𝔆,pi_gt_three → 𝔇,rpow_le_one_of_one_le_of_nonpos → 𝔉,rpow_one → 𝔌,exp_log → 𝔒,exp_nat_mul → 𝔘,cos_neg → 𝔝,log_two_gt_d9 → 𝔤,exp_one_lt_d9 → 𝔥,summable_nat_rpow_inv → 𝔦,log_le_sub_one_of_pos → 𝔧,rpow_natCast → 𝔩,rpow_neg → 𝔫,exp_sum → 𝔰,Gamma_eq_integral → 𝔱,volume_Ioc → 𝔴,cos_le_one → 𝔵,Gamma → 𝕈,sin_neg → 𝕍,dist_eq → 𝕎,sqrt_le_sqrt → 𝕐,pow_div_factorial_le_exp → 𝕕,log_lt_log → 𝕘,exp_lt_exp → 𝕙,rpow_le_rpow_of_nonpos → 𝕟,sqrt_pos → 𝕣,rpow_mul → 𝕤,cos_zero → 𝕥,log_natCast_nonneg → 𝕨,log_pow → 𝕫,strictAntiOn_cos → 𝕰,log_le_rpow_div → 𝕵,sqrt_mul_self → 𝕽,mul_self_sqrt → 𝕾,log_sqrt → 𝖕,log_mul → 𝖖,le_sqrt → 𝖗,volume_Icc → ľ,tendsto_integral_exp_smul_cocompact → Ŀ,summable_nat_rpow → ŀ,sqrt_sq → Ł,sqrt_one → ł,sqrt_le_iff → Ń,sq_sqrt → ń,sin_zero → Ņ,sin_sq_add_cos_sq → ņ,rpow_two → Ň,rpow_neg_one → ň
open Set renaming mem_Ioi → 𝒽,mem_univ → 𝓁,Ioi_subset_Ioi → 𝓆,uIcc_of_le → 𝓊,Ioc_subset_Icc_self → 𝓛,Ioc_subset_Ioi_self → 𝓦,mem_iUnion → 𝓫,Ioc_union_Ioi_eq_Ioi → 𝓯,indicator → 𝓼,uIcc → 𝔄,Ioc_disjoint_Ioi → 𝔅,univ → 𝔎,uIoc_of_le → 𝔔,indicator_of_mem → 𝔛,mem_singleton_iff → 𝔹,indicator_of_notMem → 𝕬,mem_ofPred_eq → 𝖌,domRestrict → 𝖔,EqOn → 𝖜
open Set.Finite renaming mem_toFinset → 𝕔,of_finite_image → 𝖛


/-!
# Proof of `SkewesNumber.littlewood_pi_minus_li_infinite_sign_changes.R2.H1`

Proves that for every `B : ℝ` and `X : ℝ`, there exists `x ≥ max 2 X` such that
`Real.logIntegral x + B * (Real.sqrt x / Real.log x) < ∑ k ∈ Finset.Ioc 0 ⌊x⌋₊, vonMangoldt k / Real.log k`.

Combined with `R2.H2`, this closes Littlewood's 1914 theorem on infinitely many sign changes
of `π(x) - li(x)`.

Proof architecture (adapted from merged `proofs/ChebyshevBias.littlewood_mod_four_sign_changes.R1.H2.lean`
from `L(s, χ₄)` to `zetaReg s = (s - 1) * ζ(s)` and `xiZeta s = s * (s - 1) * Λ₀(s) + 1`):
- Part A (`landau_zero_free_upper`): Landau one-sided singularity argument forces `zetaReg s ≠ 0` on `Re s > 1/2`.
- Part B1 (`critical_line_zero_count_param`): Parameterized critical-line zero count via Jensen + `xiZeta` functional equation.
- Part B2 (`sum_inv_sq_zeros_bounded`): Uniform bound on `∑ m(γ) / (1/4 + γ^2)`.
- Part C (`fejer_explicit_formula_upper`): Flipped-sign Fejer explicit formula via `M(s) = zetaReg(s) * exp(E_full(s))`.
- Part D (`OMA.solution`): Compact-group recurrence (`mapClusterPt_one_atTop_pow`) yields contradiction.
-/

namespace SkewesH1Proof

open Complex Filter MeasureTheory Set Topology ArithmeticFunction Finset Real
open scoped BigOperators Nat

/- ### Section 1: Regularized zeta `(s - 1) * ζ(s)` and real-axis nonvanishing -/

noncomputable def zetaReg (s : ℂ) : ℂ := 𝔈 (fun z : ℂ => (z - 1) * riemannZeta z) 1 1 s

lemma zetaReg_one : zetaReg 1 = 1 := by
  simp [zetaReg]

lemma zetaReg_of_ne_one {s : ℂ} (hs : s ≠ 1) : zetaReg s = (s - 1) * riemannZeta s := by
  simp [zetaReg, hs]

lemma zetaReg_differentiable : Differentiable ℂ zetaReg := by
  intro s
  rcases ne_or_eq s 1 with hs | rfl
  · have h1 : DifferentiableAt ℂ (fun z : ℂ => (z - 1) * riemannZeta z) s :=
      (differentiableAt_id.sub_const 1).mul (differentiableAt_riemannZeta hs)
    refine h1.congr_of_eventuallyEq ?_
    filter_upwards [isOpen_ne.mem_nhds hs] with z hz
    exact zetaReg_of_ne_one hz
  · refine (analyticAt_of_differentiable_on_punctured_nhds_of_continuousAt ?_ ?_).differentiableAt
    · filter_upwards [self_mem_nhdsWithin] with z hz
      have hz' : z ≠ 1 := hz
      have h1 : DifferentiableAt ℂ (fun w : ℂ => (w - 1) * riemannZeta w) z :=
        (differentiableAt_id.sub_const 1).mul (differentiableAt_riemannZeta hz')
      exact h1.congr_of_eventuallyEq (𝒩 (isOpen_ne.mem_nhds hz')
        fun w hw => zetaReg_of_ne_one hw)
    · change ContinuousAt (𝔈 (fun z : ℂ => (z - 1) * riemannZeta z) 1 1) 1
      rw [continuousAt_update_same]
      exact riemannZeta_residue_one

lemma zetaReg_ne_zero_of_one_le_re {s : ℂ} (hs : 1 ≤ s.re) : zetaReg s ≠ 0 := by
  rcases eq_or_ne s 1 with rfl | hne
  · simp [zetaReg]
  · rw [zetaReg_of_ne_one hne]
    exact mul_ne_zero (sub_ne_zero.mpr hne) (riemannZeta_ne_zero_of_one_le_re hs)

noncomputable def etaTerm (k : ℕ) (s : ℂ) : ℂ :=
  ((2 * k + 1 : ℕ) : ℂ) ^ (-s) - ((2 * k + 2 : ℕ) : ℂ) ^ (-s)

lemma etaTerm_eq_integral (k : ℕ) (s : ℂ) :
    etaTerm k s = s * ∫ t in ((2 * k + 1 : ℕ) : ℝ)..((2 * k + 2 : ℕ) : ℝ), (t : ℂ) ^ (-(s + 1)) := by
  have ha : (0 : ℝ) < ((2 * k + 1 : ℕ) : ℝ) := by positivity
  have hab : ((2 * k + 1 : ℕ) : ℝ) ≤ ((2 * k + 2 : ℕ) : ℝ) := by exact_mod_cast (by omega : 2 * k + 1 ≤ 2 * k + 2)
  have hderiv : ∀ t ∈ 𝔄 ((2 * k + 1 : ℕ) : ℝ) ((2 * k + 2 : ℕ) : ℝ),
      HasDerivAt (fun u : ℝ => -((u : ℂ) ^ (-s))) (s * (t : ℂ) ^ (-(s + 1))) t := by
    intro t ht
    rw [𝓊 hab] at ht
    have htpos : 0 < t := lt_of_lt_of_le ha ht.1
    have h2 : HasDerivAt (fun u : ℝ => (u : ℂ) ^ (-s)) ((-s) * (t : ℂ) ^ (-s - 1) * 1) t :=
      ((hasDerivAt_id (t : ℂ)).cpow_const (Or.inl (by simp [htpos]))).comp_ofReal
    have h3 := h2.neg
    refine h3.congr_deriv ?_
    have hexp : -s - 1 = -(s + 1) := by ring
    rw [hexp]; ring
  have hcont : ContinuousOn (fun t : ℝ => s * (t : ℂ) ^ (-(s + 1)))
      (𝔄 ((2 * k + 1 : ℕ) : ℝ) ((2 * k + 2 : ℕ) : ℝ)) := by
    rw [𝓊 hab]
    refine continuousOn_const.mul fun t ht => ?_
    exact (𝒧 t _ (Or.inr (lt_of_lt_of_le ha ht.1).ne')).continuousWithinAt
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hcont.intervalIntegrable
  rw [intervalIntegral.integral_const_mul] at hftc
  rw [hftc]; unfold etaTerm; simp only [𝒶]; ring

lemma norm_etaTerm_le (k : ℕ) {s : ℂ} (hs : 0 < s.re) :
    ‖etaTerm k s‖ ≤ ‖s‖ * ((2 * k + 1 : ℕ) : ℝ) ^ (-(s.re + 1)) := by
  rw [etaTerm_eq_integral, norm_mul]
  have ha : (0 : ℝ) < ((2 * k + 1 : ℕ) : ℝ) := by positivity
  have hab : ((2 * k + 1 : ℕ) : ℝ) ≤ ((2 * k + 2 : ℕ) : ℝ) := by exact_mod_cast (by omega : 2 * k + 1 ≤ 2 * k + 2)
  have hlen : |((2 * k + 2 : ℕ) : ℝ) - ((2 * k + 1 : ℕ) : ℝ)| = 1 := by
    have : ((2 * k + 2 : ℕ) : ℝ) - ((2 * k + 1 : ℕ) : ℝ) = 1 := by push_cast; ring
    rw [this, abs_one]
  refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg s)
  have hbd := intervalIntegral.norm_integral_le_of_norm_le_const (C := ((2 * k + 1 : ℕ) : ℝ) ^ (-(s.re + 1)))
    (a := ((2 * k + 1 : ℕ) : ℝ)) (b := ((2 * k + 2 : ℕ) : ℝ))
    (f := fun t : ℝ => (t : ℂ) ^ (-(s + 1))) fun t ht => by
      rw [𝔔 hab] at ht
      have htpos : 0 < t := lt_trans ha ht.1
      rw [𝒤 htpos, neg_re, add_re, one_re]
      exact 𝕟 ha ht.1.le (by linarith)
  rw [hlen, mul_one] at hbd
  exact hbd

lemma summable_etaTerm_bound {δ : ℝ} (hδ : 0 < δ) :
    Summable (fun k : ℕ => ((2 * k + 1 : ℕ) : ℝ) ^ (-(δ + 1))) := by
  have h1 : Summable (fun n : ℕ => ((n : ℝ) ^ (-(δ + 1)))) := by
    have := 𝔦.mpr (show 1 < δ + 1 by linarith)
    refine this.congr fun n => ?_
    rw [𝔫 (𝒳 n)]
  exact h1.comp_injective (fun a b h => by omega)

lemma etaSum_differentiableOn :
    DifferentiableOn ℂ (fun s : ℂ => ∑' k : ℕ, etaTerm k s) {s : ℂ | 0 < s.re} := by
  intro s₀ hs₀
  have hre0 : 0 < s₀.re := hs₀
  set δ := s₀.re / 2 with hδ_def
  have hδ : 0 < δ := by positivity
  let U : Set ℂ := Metric.ball s₀ δ
  have hU_open : IsOpen U := Metric.isOpen_ball
  have hU_mem : s₀ ∈ U := Metric.mem_ball_self hδ
  have hM : Summable (fun k : ℕ => (‖s₀‖ + δ) * ((2 * k + 1 : ℕ) : ℝ) ^ (-(δ + 1))) :=
    (summable_etaTerm_bound hδ).mul_left (‖s₀‖ + δ)
  have hdiff_k : ∀ k : ℕ, DifferentiableOn ℂ (etaTerm k) U := by
    intro k z _
    have h1 : 0 < (((2 * k + 1 : ℕ) : ℂ)).re := by simp; positivity
    have h2 : 0 < (((2 * k + 2 : ℕ) : ℂ)).re := by simp; positivity
    exact (((differentiableAt_const _).cpow differentiableAt_id.neg (Or.inl h1)).sub
      ((differentiableAt_const _).cpow differentiableAt_id.neg (Or.inl h2))).differentiableWithinAt
  have hbd : ∀ k : ℕ, ∀ z ∈ U, ‖etaTerm k z‖ ≤ (‖s₀‖ + δ) * ((2 * k + 1 : ℕ) : ℝ) ^ (-(δ + 1)) := by
    intro k z hz
    have hdist : ‖z - s₀‖ < δ := by simpa [U, Metric.mem_ball, dist_eq_norm] using hz
    have hzre : δ < z.re := by
      have h1 := 𝒪 (z - s₀)
      simp only [𝓄] at h1
      have hlt := (abs_lt.mp (lt_of_le_of_lt h1 hdist)).1
      linarith [hδ_def]
    have hznorm : ‖z‖ ≤ ‖s₀‖ + δ := by
      calc ‖z‖ = ‖(z - s₀) + s₀‖ := by ring_nf
        _ ≤ ‖z - s₀‖ + ‖s₀‖ := norm_add_le _ _
        _ ≤ ‖s₀‖ + δ := by linarith
    have hpow : ((2 * k + 1 : ℕ) : ℝ) ^ (-(z.re + 1)) ≤ ((2 * k + 1 : ℕ) : ℝ) ^ (-(δ + 1)) := 𝒼 (by exact_mod_cast (by omega : 1 ≤ 2 * k + 1)) (by linarith)
    exact (norm_etaTerm_le k (lt_trans hδ hzre)).trans
      (mul_le_mul hznorm hpow (𝒴 (by positivity) _) (by positivity))
  have hhol : DifferentiableOn ℂ (fun s : ℂ => ∑' k : ℕ, etaTerm k s) U :=
    differentiableOn_tsum_of_summable_norm hM hdiff_k hU_open hbd
  exact (hhol.differentiableAt (hU_open.mem_nhds hU_mem)).differentiableWithinAt

lemma eta_eq_tsum_of_one_lt_re {s : ℂ} (hs : 1 < s.re) :
    (1 - (2 : ℂ) ^ (1 - s)) * riemannZeta s = ∑' k : ℕ, etaTerm k s := by
  have hζ : riemannZeta s = ∑' n : ℕ, (n : ℂ) ^ (-s) := by
    rw [zeta_eq_tsum_one_div_nat_cpow hs]
    refine tsum_congr fun n => ?_
    rw [one_div, 𝕼]
  have hsum_all : Summable (fun n : ℕ => (n : ℂ) ^ (-s)) := by
    have h1 : Summable (fun n : ℕ => ((n : ℝ) ^ (-s.re))) := by
      simpa [𝔫 (𝒳 _)] using 𝔦.mpr hs
    refine Summable.of_norm_bounded h1 fun n => ?_
    rcases n with _ | n
    · rw [𝔬, 𝔬, 𝕷 (by intro h; have := congrArg 𝓃 h; simp at this; linarith),
        norm_zero]; exact 𝒴 (le_refl 0) _
    · rw [← 𝒶, 𝒤 (by positivity), neg_re]
  have hsum_odd : Summable (fun k : ℕ => ((2 * k + 1 : ℕ) : ℂ) ^ (-s)) :=
    hsum_all.comp_injective (fun a b h => by omega)
  have hsum_even : Summable (fun k : ℕ => ((2 * k + 2 : ℕ) : ℂ) ^ (-s)) :=
    hsum_all.comp_injective (fun a b h => by omega)
  have h0 : ((0 : ℕ) : ℂ) ^ (-s) = 0 := by
    rw [𝔬]
    exact 𝕷 (by intro h; have := congrArg 𝓃 h; simp at this; linarith)
  have hsplit : ∑' n : ℕ, (n : ℂ) ^ (-s) =
      (∑' k : ℕ, ((2 * k + 1 : ℕ) : ℂ) ^ (-s)) + (∑' k : ℕ, ((2 * k + 2 : ℕ) : ℂ) ^ (-s)) := by
    rw [hsum_all.tsum_eq_zero_add, h0, zero_add]
    have hshift : Summable (fun n : ℕ => ((n + 1 : ℕ) : ℂ) ^ (-s)) :=
      hsum_all.comp_injective 𝖇
    have heven_odd := tsum_even_add_odd
      (f := fun n : ℕ => ((n + 1 : ℕ) : ℂ) ^ (-s))
      (hshift.comp_injective (fun a b h => by omega))
      (hshift.comp_injective (fun a b h => by omega))
    rw [← heven_odd]
  have heven_eq : ∑' k : ℕ, ((2 * k + 2 : ℕ) : ℂ) ^ (-s) =
      (2 : ℂ) ^ (-s) * ∑' n : ℕ, (n : ℂ) ^ (-s) := by
    rw [hsum_all.tsum_eq_zero_add, h0, zero_add, ← tsum_mul_left]
    refine tsum_congr fun k => ?_
    have h2 : ((2 * k + 2 : ℕ) : ℂ) = ((2 : ℝ) : ℂ) * (((k + 1 : ℕ) : ℝ) : ℂ) := by push_cast; ring
    rw [h2, ē (by norm_num) (by positivity)]
    simp only [ċ, 𝒶]
  have htsum_sub : ∑' k : ℕ, etaTerm k s =
      (∑' k : ℕ, ((2 * k + 1 : ℕ) : ℂ) ^ (-s)) - (∑' k : ℕ, ((2 * k + 2 : ℕ) : ℂ) ^ (-s)) :=
    hsum_odd.tsum_sub hsum_even
  have h2pow : (2 : ℂ) ^ (1 - s) = 2 * (2 : ℂ) ^ (-s) := by
    rw [sub_eq_add_neg, 𝔗 _ _ (by norm_num), 𝕊]
  rw [hζ, htsum_sub, h2pow]
  have hodd_eq : (∑' k : ℕ, ((2 * k + 1 : ℕ) : ℂ) ^ (-s)) =
      (∑' n : ℕ, (n : ℂ) ^ (-s)) - (∑' k : ℕ, ((2 * k + 2 : ℕ) : ℂ) ^ (-s)) := by
    rw [hsplit]; ring
  rw [hodd_eq, heven_eq]; ring

lemma zetaReg_real_ne_zero {σ : ℝ} (hσ : 0 < σ) : zetaReg (σ : ℂ) ≠ 0 := by
  by_cases h1 : 1 ≤ σ
  · exact zetaReg_ne_zero_of_one_le_re (by simp [h1])
  · push Not at h1
    let lhs : ℂ → ℂ := 𝔈 (fun s : ℂ => (1 - (2 : ℂ) ^ (1 - s)) * riemannZeta s) 1 (𝒞 2 : ℂ)
    have hlhs_diff : DifferentiableOn ℂ lhs {s : ℂ | 0 < s.re} := by
      intro s _
      rcases ne_or_eq s 1 with hs | rfl
      · have h1' : DifferentiableAt ℂ (fun z : ℂ => (1 - (2 : ℂ) ^ (1 - z)) * riemannZeta z) s :=
          ((differentiableAt_const 1).sub ((differentiableAt_const _).cpow
            ((differentiableAt_const 1).sub differentiableAt_id) (Or.inl (by simp)))).mul
            (differentiableAt_riemannZeta hs)
        exact (h1'.congr_of_eventuallyEq (𝒩 (isOpen_ne.mem_nhds hs)
          fun z hz => 𝓪 (show z ≠ 1 from hz) _ _)).differentiableWithinAt
      · refine (analyticAt_of_differentiable_on_punctured_nhds_of_continuousAt ?_ ?_).differentiableAt.differentiableWithinAt
        · filter_upwards [self_mem_nhdsWithin] with z hz
          have hz' : z ≠ 1 := hz
          have h1' : DifferentiableAt ℂ (fun w : ℂ => (1 - (2 : ℂ) ^ (1 - w)) * riemannZeta w) z :=
            ((differentiableAt_const 1).sub ((differentiableAt_const _).cpow
              ((differentiableAt_const 1).sub differentiableAt_id) (Or.inl (by simp)))).mul
              (differentiableAt_riemannZeta hz')
          exact h1'.congr_of_eventuallyEq (𝒩 (isOpen_ne.mem_nhds hz')
            fun w hw => 𝓪 (show w ≠ 1 from hw) _ _)
        · change ContinuousAt (𝔈 (fun s : ℂ => (1 - (2 : ℂ) ^ (1 - s)) * riemannZeta s) 1 (𝒞 2 : ℂ)) 1
          rw [continuousAt_update_same]
          have hd : HasDerivAt (fun z : ℂ => -(2 : ℂ) ^ (1 - z)) (𝒞 2 : ℂ) 1 := by
            have hsub : HasDerivAt (fun z : ℂ => (1 : ℂ) - z) (-1) 1 :=
              ((hasDerivAt_const (1 : ℂ) (1 : ℂ)).sub (hasDerivAt_id (1 : ℂ))).congr_deriv (by ring)
            have hc := (hsub.const_cpow (Or.inl (by norm_num : (2 : ℂ) ≠ 0))).neg
            refine hc.congr_deriv ?_
            rw [𝓩 (by norm_num : (0 : ℝ) ≤ 2)]; simp
          have hslope : Tendsto (fun z : ℂ => (1 - (2 : ℂ) ^ (1 - z)) / (z - 1)) (𝓝[≠] 1) (𝓝 (𝒞 2 : ℂ)) := by
            have h2' := hasDerivAt_iff_tendsto_slope.mp hd
            refine h2'.congr' ?_
            filter_upwards [self_mem_nhdsWithin] with z hz
            simp only [slope_def_field, sub_self, 𝕹, sub_neg_eq_add]
            ring
          have hprod := hslope.mul riemannZeta_residue_one
          rw [mul_one] at hprod
          refine hprod.congr' ?_
          filter_upwards [self_mem_nhdsWithin] with z hz
          have hz0 : z - 1 ≠ 0 := sub_ne_zero.mpr hz
          field_simp [hz0]
    have heq_all : ∀ s : ℂ, 0 < s.re → lhs s = ∑' k : ℕ, etaTerm k s := by
      have hopen : IsOpen {s : ℂ | 0 < s.re} := continuous_re.isOpen_preimage _ isOpen_Ioi
      have hconn : IsPreconnected {s : ℂ | 0 < s.re} := (convex_halfSpace_re_gt 0).isPreconnected
      have han1 : AnalyticOnNhd ℂ lhs {s : ℂ | 0 < s.re} := hlhs_diff.analyticOnNhd hopen
      have han2 : AnalyticOnNhd ℂ (fun s => ∑' k : ℕ, etaTerm k s) {s : ℂ | 0 < s.re} :=
        etaSum_differentiableOn.analyticOnNhd hopen
      have hev : lhs =ᶠ[𝓝 (2 : ℂ)] (fun s => ∑' k : ℕ, etaTerm k s) := by
        filter_upwards [(continuous_re.isOpen_preimage _ isOpen_Ioi).mem_nhds (by simp : (1 : ℝ) < (2 : ℂ).re)] with z hz
        have hz1 : z ≠ 1 := fun h => by rw [h] at hz; simp at hz
        simp only [lhs, 𝓪 hz1]
        exact eta_eq_tsum_of_one_lt_re hz
      exact fun s hs => han1.eqOn_of_preconnected_of_eventuallyEq han2 hconn (by simp : (2 : ℂ) ∈ {s : ℂ | 0 < s.re}) hev hs
    have hσ_eq := heq_all (σ : ℂ) (by simp [hσ])
    have hσ_ne1 : (σ : ℂ) ≠ 1 := by
      intro h; have := congrArg 𝓃 h; simp at this; linarith
    simp only [lhs, 𝓪 hσ_ne1] at hσ_eq
    have hre_pos : 0 < (∑' k : ℕ, etaTerm k (σ : ℂ)).re := by
      have hterm_re : ∀ k : ℕ, (etaTerm k (σ : ℂ)).re =
          ((2 * k + 1 : ℕ) : ℝ) ^ (-σ) - ((2 * k + 2 : ℕ) : ℝ) ^ (-σ) := by
        intro k; unfold etaTerm
        rw [𝓄, ← 𝕳, ← 𝒶, ← 𝒶,
          ← 𝓬 (by positivity), ← 𝓬 (by positivity), 𝓜, 𝓜]
      have hsumm : Summable (fun k : ℕ => etaTerm k (σ : ℂ)) := by
        refine Summable.of_norm_bounded (g := fun k => ‖(σ : ℂ)‖ * ((2 * k + 1 : ℕ) : ℝ) ^ (-(σ + 1)))
          ((summable_etaTerm_bound hσ).mul_left _) fun k => ?_
        have h1 := norm_etaTerm_le k (by rw [𝓜]; exact hσ)
        rw [𝓜] at h1
        exact h1
      rw [ă hsumm]
      simp_rw [hterm_re]
      have hnn : ∀ k : ℕ, 0 ≤ ((2 * k + 1 : ℕ) : ℝ) ^ (-σ) - ((2 * k + 2 : ℕ) : ℝ) ^ (-σ) := fun k => by
        have hle : ((2 * k + 2 : ℕ) : ℝ) ^ (-σ) ≤ ((2 * k + 1 : ℕ) : ℝ) ^ (-σ) := 𝕟 (by positivity) (by exact_mod_cast (by omega : 2 * k + 1 ≤ 2 * k + 2)) (by linarith)
        linarith
      have h0pos : 0 < ((2 * 0 + 1 : ℕ) : ℝ) ^ (-σ) - ((2 * 0 + 2 : ℕ) : ℝ) ^ (-σ) := by
        have hlt : ((2 : ℝ) ^ (-σ)) < (1 : ℝ) ^ (-σ) := by
          rw [Real.one_rpow, 𝔫 (by norm_num)]
          exact inv_lt_one_of_one_lt₀ (Real.one_lt_rpow (by norm_num) hσ)
        simpa using sub_pos.mpr hlt
      have hre_summ : Summable (fun k : ℕ => ((2 * k + 1 : ℕ) : ℝ) ^ (-σ) - ((2 * k + 2 : ℕ) : ℝ) ^ (-σ)) := by
        simpa [hterm_re] using 𝔨.summable hsumm
      exact lt_of_lt_of_le h0pos (hre_summ.le_tsum 0 fun k _ => hnn k)
    intro hzero
    rw [zetaReg_of_ne_one hσ_ne1] at hzero
    rcases mul_eq_zero.mp hzero with hsub | hζ0
    · exact hσ_ne1 (sub_eq_zero.mp hsub)
    · rw [hζ0, mul_zero] at hσ_eq
      rw [← hσ_eq, 𝖂] at hre_pos
      exact lt_irrefl 0 hre_pos


/- ### Section 2: Holomorphic antiderivative and logarithm on convex open sets -/

lemma exists_holomorphic_antideriv_on_convex {U : Set ℂ} (hU : IsOpen U)
    (hconv : Convex ℝ U) {c : ℂ} (hc : c ∈ U) {f : ℂ → ℂ} (hf : DifferentiableOn ℂ f U) :
    ∃ F : ℂ → ℂ, F c = 0 ∧ ∀ z ∈ U, HasDerivAt F (f z) z := by
  let F : ℂ → ℂ := fun z => ∫ t in (0 : ℝ)..1, f (c + (t : ℂ) * (z - c)) * (z - c)
  refine ⟨F, by simp [F], fun z0 hz0 => ?_⟩
  obtain ⟨r, hrpos, hball⟩ := Metric.isOpen_iff.mp hU z0 hz0
  have hball_half : Metric.closedBall z0 (r / 2) ⊆ U :=
    (Metric.closedBall_subset_ball (by linarith)).trans hball
  let K : Set ℂ := (fun p : ℝ × ℂ => c + (p.1 : ℂ) * (p.2 - c)) ''
    (Set.Icc (0 : ℝ) 1 ×ˢ Metric.closedBall z0 (r / 2))
  have hK_sub : K ⊆ U := by
    rintro _ ⟨⟨t, w⟩, ⟨ht, hw⟩, rfl⟩
    dsimp only
    have h1 : c + (t : ℂ) * (w - c) = (1 - t) • c + t • w := by
      rw [𝕸, 𝕸]; push_cast; ring
    rw [h1]
    exact hconv hc (hball_half hw) (by linarith [ht.2]) ht.1 (by ring)
  have hK_comp : IsCompact K :=
    (isCompact_Icc.prod (isCompact_closedBall z0 (r / 2))).image (by fun_prop)
  have hfc_cont : ContinuousOn f K := (hf.continuousOn).mono hK_sub
  have hdf_diff : DifferentiableOn ℂ (deriv f) U := hf.deriv hU
  have hdf_cont : ContinuousOn (deriv f) K := (hdf_diff.continuousOn).mono hK_sub
  obtain ⟨M1, hM1⟩ := hK_comp.exists_bound_of_continuousOn hfc_cont
  obtain ⟨M2, hM2⟩ := hK_comp.exists_bound_of_continuousOn hdf_cont
  let B : ℝ := max 0 M2 * (‖z0 - c‖ + r / 2) + max 0 M1
  let G : ℂ → ℝ → ℂ := fun z t => f (c + (t : ℂ) * (z - c)) * (z - c)
  let G' : ℂ → ℝ → ℂ := fun z t =>
    deriv f (c + (t : ℂ) * (z - c)) * (t : ℂ) * (z - c) + f (c + (t : ℂ) * (z - c))
  have hmemK : ∀ z ∈ Metric.ball z0 (r / 2), ∀ t ∈ Set.Icc (0 : ℝ) 1,
      c + (t : ℂ) * (z - c) ∈ K := fun z hz t ht =>
    ⟨(t, z), ⟨ht, Metric.ball_subset_closedBall hz⟩, rfl⟩
  have hG_deriv : ∀ z ∈ Metric.ball z0 (r / 2), ∀ t ∈ Set.Icc (0 : ℝ) 1,
      HasDerivAt (fun w => G w t) (G' z t) z := by
    intro z hz t ht
    have hpt : c + (t : ℂ) * (z - c) ∈ U := hK_sub (hmemK z hz t ht)
    have hf_at : HasDerivAt f (deriv f (c + (t : ℂ) * (z - c))) (c + (t : ℂ) * (z - c)) :=
      (hf.differentiableAt (hU.mem_nhds hpt)).hasDerivAt
    have hin : HasDerivAt (fun w => c + (t : ℂ) * (w - c)) (t : ℂ) z := by
      have h1 := ((hasDerivAt_id z).sub_const c).const_mul (t : ℂ)
      simpa using h1.const_add c
    have hcomp := hf_at.comp z hin
    have hsub : HasDerivAt (fun w => w - c) 1 z := (hasDerivAt_id z).sub_const c
    have hmul := hcomp.mul hsub
    refine hmul.congr_deriv ?_
    dsimp [G']; ring
  have hG_bound : ∀ z ∈ Metric.ball z0 (r / 2), ∀ t ∈ Set.Icc (0 : ℝ) 1, ‖G' z t‖ ≤ B := by
    intro z hz t ht
    have hpt := hmemK z hz t ht
    have h1 : ‖deriv f (c + (t : ℂ) * (z - c))‖ ≤ max 0 M2 :=
      le_trans (hM2 _ hpt) (le_max_right _ _)
    have h2 : ‖f (c + (t : ℂ) * (z - c))‖ ≤ max 0 M1 :=
      le_trans (hM1 _ hpt) (le_max_right _ _)
    have h3 : ‖(t : ℂ)‖ ≤ 1 := by
      rw [𝒡, 𝒢 ht.1]; exact ht.2
    have h4 : ‖z - c‖ ≤ ‖z0 - c‖ + r / 2 := by
      have hzdist : ‖z - z0‖ < r / 2 := by simpa [Metric.mem_ball, dist_eq_norm] using hz
      calc ‖z - c‖ = ‖(z - z0) + (z0 - c)‖ := by ring_nf
        _ ≤ ‖z - z0‖ + ‖z0 - c‖ := norm_add_le _ _
        _ ≤ ‖z0 - c‖ + r / 2 := by linarith
    dsimp [G']
    calc
      ‖deriv f (c + (t : ℂ) * (z - c)) * (t : ℂ) * (z - c) + f (c + (t : ℂ) * (z - c))‖
          ≤ ‖deriv f (c + (t : ℂ) * (z - c)) * (t : ℂ) * (z - c)‖ +
              ‖f (c + (t : ℂ) * (z - c))‖ := norm_add_le _ _
      _ = ‖deriv f (c + (t : ℂ) * (z - c))‖ * ‖(t : ℂ)‖ * ‖z - c‖ +
              ‖f (c + (t : ℂ) * (z - c))‖ := by rw [norm_mul, norm_mul]
      _ ≤ (max 0 M2) * 1 * (‖z0 - c‖ + r / 2) + max 0 M1 := by
            have hmul1 : ‖deriv f (c + (t : ℂ) * (z - c))‖ * ‖(t : ℂ)‖ ≤ max 0 M2 * 1 :=
              mul_le_mul h1 h3 (norm_nonneg _) (le_max_left _ _)
            exact add_le_add (mul_le_mul hmul1 h4 (norm_nonneg _) (by positivity)) h2
      _ = B := by dsimp [B]; ring
  have hcont_G : ∀ z ∈ Metric.ball z0 (r / 2), ContinuousOn (G z) (Set.Icc 0 1) := fun z hz =>
    (hfc_cont.comp (by fun_prop) (fun t ht => hmemK z hz t ht)).mul continuousOn_const
  have hcont_G' : ContinuousOn (G' z0) (Set.Icc 0 1) := by
    have hz0m : z0 ∈ Metric.ball z0 (r / 2) := Metric.mem_ball_self (by positivity)
    exact (((hdf_cont.comp (by fun_prop) (fun t ht => hmemK z0 hz0m t ht)).mul
      (𝒣.continuousOn)).mul continuousOn_const).add
      (hfc_cont.comp (by fun_prop) (fun t ht => hmemK z0 hz0m t ht))
  have hz0m : z0 ∈ Metric.ball z0 (r / 2) := Metric.mem_ball_self (by positivity)
  have hciB : IntervalIntegrable (fun _ : ℝ => B) volume 0 1 := intervalIntegrable_const
  have hdiff_int := (intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (s := Metric.ball z0 (r / 2)) (bound := fun _ => B)
    (Metric.isOpen_ball.mem_nhds hz0m)
    (𝒩 (Metric.isOpen_ball.mem_nhds hz0m) fun z hz =>
      ((hcont_G z hz).mono (by rw [𝔔 zero_le_one]; exact 𝓛)).aestronglyMeasurable
        measurableSet_uIoc)
    ((hcont_G z0 hz0m).intervalIntegrable_of_Icc zero_le_one)
    ((hcont_G'.mono (by rw [𝔔 zero_le_one]; exact 𝓛)).aestronglyMeasurable
      measurableSet_uIoc)
    (𝒱 fun t ht z hz =>
      hG_bound z hz t (𝓛 (by rwa [𝔔 zero_le_one] at ht)))
    hciB
    (𝒱 fun t ht z hz =>
      hG_deriv z hz t (𝓛 (by rwa [𝔔 zero_le_one] at ht)))).2
  have hftc_deriv : ∀ t ∈ 𝔄 (0 : ℝ) 1,
      HasDerivAt (fun s : ℝ => (s : ℂ) * f (c + (s : ℂ) * (z0 - c))) (G' z0 t) t := by
    intro t ht
    rw [𝓊 zero_le_one] at ht
    have hpt : c + (t : ℂ) * (z0 - c) ∈ U := hK_sub (hmemK z0 hz0m t ht)
    have hf_at : HasDerivAt f (deriv f (c + (t : ℂ) * (z0 - c))) (c + (t : ℂ) * (z0 - c)) :=
      (hf.differentiableAt (hU.mem_nhds hpt)).hasDerivAt
    have hin : HasDerivAt (fun s : ℝ => c + (s : ℂ) * (z0 - c)) (z0 - c) t := by
      have h0 : HasDerivAt (fun s : ℝ => (s : ℂ)) 1 t := 𝓐.hasDerivAt
      have h1 := (h0.mul_const (z0 - c)).const_add c
      simpa using h1
    have hcomp := hf_at.comp t hin
    have hmul := (𝓐.hasDerivAt (x := t)).mul hcomp
    refine hmul.congr_deriv ?_
    dsimp [G']; ring
  have hint_ftc : IntervalIntegrable (G' z0) volume 0 1 :=
    hcont_G'.intervalIntegrable_of_Icc zero_le_one
  have heval := intervalIntegral.integral_eq_sub_of_hasDerivAt hftc_deriv hint_ftc
  have hval : ∫ t in (0 : ℝ)..1, G' z0 t = f z0 := by
    rw [heval]; simp
  exact hdiff_int.congr_deriv hval

lemma exists_holomorphic_log_on_convex {U : Set ℂ} (hU : IsOpen U)
    (hconv : Convex ℝ U) {c : ℂ} (hc : c ∈ U) {f : ℂ → ℂ}
    (hf : DifferentiableOn ℂ f U) (hne : ∀ z ∈ U, f z ≠ 0) (v0 : ℂ) (hv0 : 𝒝 v0 = f c) :
    ∃ L : ℂ → ℂ, L c = v0 ∧ (∀ z ∈ U, HasDerivAt L (deriv f z / f z) z) ∧
      ∀ z ∈ U, 𝒝 (L z) = f z := by
  have hld : DifferentiableOn ℂ (fun z => deriv f z / f z) U :=
    (hf.deriv hU).div hf hne
  obtain ⟨F, hFc, hFderiv⟩ := exists_holomorphic_antideriv_on_convex hU hconv hc hld
  let L : ℂ → ℂ := fun z => v0 + F z
  have hLderiv : ∀ z ∈ U, HasDerivAt L (deriv f z / f z) z := fun z hz =>
    (hFderiv z hz).const_add v0
  have hconst : ∀ z ∈ U, f z * 𝒝 (-L z) = 1 := by
    have hQd : ∀ z ∈ U, HasDerivAt (fun w => f w * 𝒝 (-L w)) 0 z := by
      intro z hz
      have hf' := (hf.differentiableAt (hU.mem_nhds hz)).hasDerivAt
      have hE' : HasDerivAt (fun w => 𝒝 (-L w))
          (𝒝 (-L z) * -(deriv f z / f z)) z := ((hLderiv z hz).neg).cexp
      have hmul : HasDerivAt (fun w => f w * 𝒝 (-L w))
          (deriv f z * 𝒝 (-L z) + f z * (𝒝 (-L z) * -(deriv f z / f z))) z :=
        hf'.mul hE'
      have hzero : deriv f z * 𝒝 (-L z) +
          f z * (𝒝 (-L z) * -(deriv f z / f z)) = 0 := by
        have hfz := hne z hz
        field_simp [hfz]; ring
      exact hmul.congr_deriv hzero
    intro z hz
    have hQeq := hconv.is_const_of_fderivWithin_eq_zero
      (f := fun w => f w * 𝒝 (-L w))
      (fun w hw => (hQd w hw).differentiableAt.differentiableWithinAt)
      (fun w hw => by rw [fderivWithin_of_isOpen hU hw, (hQd w hw).hasFDerivAt.fderiv]; simp)
      hz hc
    rw [hQeq]
    simp [L, hFc, ← hv0, ← 𝒹]
  refine ⟨L, by simp [L, hFc], hLderiv, fun z hz => ?_⟩
  have h1 := hconst z hz
  calc
    𝒝 (L z) = 1 * 𝒝 (L z) := (one_mul _).symm
    _ = (f z * 𝒝 (-L z)) * 𝒝 (L z) := by rw [h1]
    _ = f z * (𝒝 (-L z) * 𝒝 (L z)) := by ring
    _ = f z := by rw [← 𝒹, neg_add_cancel, 𝔖, mul_one]

lemma exists_holomorphic_log_on_ball {f : ℂ → ℂ} {c : ℂ} {R : ℝ} (hR : 0 < R)
    (hf : DifferentiableOn ℂ f (Metric.ball c R)) (hne : ∀ z ∈ Metric.ball c R, f z ≠ 0)
    (v0 : ℂ) (hv0 : 𝒝 v0 = f c) :
    ∃ F : ℂ → ℂ, DifferentiableOn ℂ F (Metric.ball c R) ∧
      F c = v0 ∧ ∀ z ∈ Metric.ball c R, 𝒝 (F z) = f z := by
  obtain ⟨F, hFc, hFd, hFexp⟩ := exists_holomorphic_log_on_convex Metric.isOpen_ball
    (convex_ball c R) (Metric.mem_ball_self hR) hf hne v0 hv0
  exact ⟨F, fun z hz => (hFd z hz).differentiableAt.differentiableWithinAt, hFc, hFexp⟩

/- ### Section 3: Mellin transforms of `piWeight` and `Real.logIntegral` -/

noncomputable def piWeight (t : ℝ) : ℝ :=
  ∑ k ∈ 𝓷 0 ⌊t⌋₊, vonMangoldt k / 𝒞 (k : ℝ)

noncomputable def Hfun (t : ℝ) : ℝ :=
  piWeight t + (𝒞 2)⁻¹ - Real.logIntegral t

lemma measurable_piWeight : Measurable piWeight := by
  have : piWeight = (fun n : ℕ => ∑ k ∈ 𝓷 0 n, vonMangoldt k / 𝒞 (k : ℝ)) ∘ Nat.floor := rfl
  rw [this]
  exact Measurable.comp (measurable_of_countable _) 𝕀

lemma hasDerivAt_logIntegral {x : ℝ} (hx : 1 < x) :
    HasDerivAt Real.logIntegral (1 / 𝒞 x) x := by
  have hcont : ContinuousOn (fun u : ℝ => 1 / 𝒞 u) (Set.Ioi (1 : ℝ)) := by
    refine continuousOn_const.div (𝓽.mono ?_) ?_
    · intro u hu; exact (zero_lt_one.trans hu).ne'
    · intro u hu; exact (𝓔 hu).ne'
  have hint : IntervalIntegrable (fun u : ℝ => 1 / 𝒞 u) volume 2 x := by
    refine (hcont.mono ?_).intervalIntegrable
    intro u hu
    rcases le_total 2 x with h2x | hx2
    · rw [𝓊 h2x] at hu; exact lt_of_lt_of_le one_lt_two hu.1
    · rw [Set.uIcc_comm, 𝓊 hx2] at hu; exact lt_of_lt_of_le hx hu.1
  have hderiv := intervalIntegral.integral_hasDerivAt_right hint
    (by
      rw [← nhdsWithin_eq_nhds.mpr (isOpen_Ioi.mem_nhds hx)]
      exact hcont.stronglyMeasurableAtFilter_nhdsWithin measurableSet_Ioi x)
    (hcont.continuousAt (isOpen_Ioi.mem_nhds hx))
  have heq : Real.logIntegral = fun u : ℝ => Real.logIntegralTwo + ∫ t in (2 : ℝ)..u, 1 / 𝒞 t :=
    funext fun _ => rfl
  rw [heq]
  exact hderiv.const_add Real.logIntegralTwo

lemma continuousOn_logIntegral_Ioi : ContinuousOn Real.logIntegral (Set.Ioi (1 : ℝ)) :=
  fun _ hx => (hasDerivAt_logIntegral hx).continuousAt.continuousWithinAt

lemma aestronglyMeasurable_Hfun {N : ℕ} (hN : 3 ≤ N) :
    AEStronglyMeasurable Hfun (volume.restrict (Set.Ioi (N : ℝ))) := by
  have hsub : Set.Ioi (N : ℝ) ⊆ Set.Ioi (1 : ℝ) := 𝓆 (by exact_mod_cast (by omega : 1 ≤ N))
  have hli : AEStronglyMeasurable Real.logIntegral (volume.restrict (Set.Ioi (N : ℝ))) :=
    (continuousOn_logIntegral_Ioi.mono hsub).aestronglyMeasurable measurableSet_Ioi
  exact ((measurable_piWeight.aestronglyMeasurable).add aestronglyMeasurable_const).sub hli

lemma abs_piWeight_le {t : ℝ} (ht : 0 ≤ t) : |piWeight t| ≤ t := by
  have hnn : 0 ≤ piWeight t := 𝓻 fun k _ =>
    div_nonneg vonMangoldt_nonneg (𝕨 k)
  rw [abs_of_nonneg hnn]
  have hle : piWeight t ≤ (⌊t⌋₊ : ℝ) := by
    calc piWeight t ≤ ∑ _k ∈ 𝓷 0 ⌊t⌋₊, (1 : ℝ) := by
          refine 𝓂 fun k hk => ?_
          have hk1 : 1 ≤ k := (𝕛.mp hk).1
          by_cases hk2 : k = 1
          · subst hk2; simp
          · have hlogpos : 0 < 𝒞 (k : ℝ) := 𝓔 (by exact_mod_cast (by omega : 1 < k))
            exact (div_le_one hlogpos).mpr vonMangoldt_le_log
      _ = (⌊t⌋₊ : ℝ) := by simp
  exact hle.trans (𝔣 ht)

lemma abs_logIntegral_le {t : ℝ} (ht : 2 ≤ t) :
    |Real.logIntegral t| ≤ (|Real.logIntegralTwo| + 2) * t := by
  have hcont : ContinuousOn (fun u : ℝ => 1 / 𝒞 u) (Set.Icc 2 t) := by
    refine continuousOn_const.div (𝓽.mono ?_) ?_
    · intro u hu; exact ne_of_gt (by linarith [hu.1])
    · intro u hu; exact (𝓔 (by linarith [hu.1])).ne'
  have hint_nn : 0 ≤ ∫ u in (2 : ℝ)..t, 1 / 𝒞 u :=
    intervalIntegral.integral_nonneg ht fun u hu =>
      one_div_nonneg.mpr (𝒺 (by linarith [hu.1]))
  have hlog2 : (1 / 2 : ℝ) < 𝒞 2 := by linarith [𝔤]
  have hmono := intervalIntegral.integral_mono_on ht (hcont.intervalIntegrable_of_Icc ht)
    (intervalIntegrable_const (μ := volume) (c := (2 : ℝ))) fun u hu => by
      have hlu : (1 / 2 : ℝ) < 𝒞 u := lt_of_lt_of_le hlog2 (𝓍 (by norm_num) hu.1)
      rw [div_le_iff₀ (by linarith)]; linarith
  simp only [intervalIntegral.integral_const, smul_eq_mul] at hmono
  have hint_le : |∫ u in (2 : ℝ)..t, 1 / 𝒞 u| ≤ 2 * t := by
    rw [abs_of_nonneg hint_nn]; linarith
  have h1 : |Real.logIntegralTwo| ≤ |Real.logIntegralTwo| * t :=
    le_mul_of_one_le_right (abs_nonneg _) (by linarith)
  rw [Real.logIntegral]
  calc |Real.logIntegralTwo + ∫ u in (2 : ℝ)..t, 1 / 𝒞 u|
      ≤ |Real.logIntegralTwo| + |∫ u in (2 : ℝ)..t, 1 / 𝒞 u| := abs_add_le _ _
    _ ≤ |Real.logIntegralTwo| * t + 2 * t := add_le_add h1 hint_le
    _ = (|Real.logIntegralTwo| + 2) * t := by ring

lemma abs_Hfun_le {t : ℝ} (ht : 2 ≤ t) : |Hfun t| ≤ (|Real.logIntegralTwo| + 4) * t := by
  have h1 := abs_piWeight_le (by linarith : 0 ≤ t)
  have h2 := abs_logIntegral_le ht
  have hlog2 : (1 / 2 : ℝ) < 𝒞 2 := by linarith [𝔤]
  have hinv : (𝒞 2)⁻¹ ≤ 2 := by
    rw [inv_le_iff_one_le_mul₀ (by linarith)]; linarith
  have hinv_nn : 0 ≤ (𝒞 2)⁻¹ := inv_nonneg.mpr (by linarith)
  dsimp [Hfun]
  calc |piWeight t + (𝒞 2)⁻¹ - Real.logIntegral t|
      ≤ |piWeight t + (𝒞 2)⁻¹| + |Real.logIntegral t| := abs_sub _ _
    _ ≤ |piWeight t| + |(𝒞 2)⁻¹| + |Real.logIntegral t| := by gcongr; exact abs_add_le _ _
    _ = |piWeight t| + (𝒞 2)⁻¹ + |Real.logIntegral t| := by rw [abs_of_nonneg hinv_nn]
    _ ≤ t + 2 + (|Real.logIntegralTwo| + 2) * t := by linarith
    _ ≤ (|Real.logIntegralTwo| + 4) * t := by linarith

lemma riemannZeta_eq_exp_mul_integral {s : ℂ} (hs : 1 < s.re) :
    riemannZeta s = 𝒝 (s * ∫ t in Set.Ioi (1 : ℝ),
      (piWeight t : ℂ) * (t : ℂ) ^ (-(s + 1))) := by
  have h1 : riemannZeta s = (1 : DirichletCharacter ℂ 1).LFunction s := by
    rw [DirichletCharacter.LFunction_modOne_eq]
  rw [h1, DirichletCharacter.LFunction_eq_LSeries (1 : DirichletCharacter ℂ 1) hs,
    ← DirichletCharacter.LSeries_eq_exp_LSeries (1 : DirichletCharacter ℂ 1) hs]
  congr 1
  have hcongr : (fun n : ℕ => (1 : DirichletCharacter ℂ 1) (n : ZMod 1) * (vonMangoldt n : ℂ) /
      (𝒞 n : ℂ)) = (fun n : ℕ => ((vonMangoldt n / 𝒞 (n : ℝ) : ℝ) : ℂ)) := by
    ext n
    have h1n : (1 : DirichletCharacter ℂ 1) (n : ZMod 1) = 1 := by
      have hu : IsUnit (n : ZMod 1) := isUnit_of_subsingleton _
      exact MulChar.one_apply hu
    rw [h1n, one_mul]; push_cast; rfl
  rw [hcongr]
  have hO : (fun n : ℕ => ∑ k ∈ 𝕗 1 n, ‖((vonMangoldt k / 𝒞 (k : ℝ) : ℝ) : ℂ)‖) =O[atTop]
      fun n : ℕ => (n : ℝ) ^ (1 : ℝ) := by
    refine Asymptotics.isBigO_of_le atTop fun n => ?_
    rw [𝒢 (𝓻 fun _ _ => norm_nonneg _), 𝔌, 𝒢 (𝒳 n)]
    calc ∑ k ∈ 𝕗 1 n, ‖((vonMangoldt k / 𝒞 (k : ℝ) : ℝ) : ℂ)‖
        ≤ ∑ _k ∈ 𝕗 1 n, (1 : ℝ) := by
          refine 𝓂 fun k hk => ?_
          rw [𝒡, 𝒢 (div_nonneg vonMangoldt_nonneg (𝕨 k))]
          have hk1 : 1 ≤ k := (Ĳ.mp hk).1
          by_cases hk2 : k = 1
          · subst hk2; simp
          · exact (div_le_one (𝓔 (by exact_mod_cast (by omega : 1 < k)))).mpr vonMangoldt_le_log
      _ = (n : ℝ) := by simp
  rw [LSeries_eq_mul_integral' (fun n => ((vonMangoldt n / 𝒞 (n        : ℝ) : ℝ) : ℂ)) zero_le_one hs hO]
  congr 1
  refine setIntegral_congr_fun measurableSet_Ioi fun t _ => ?_
  have hIcc : 𝕗 1 ⌊t⌋₊ = 𝓷 0 ⌊t⌋₊ := by ext k; simp; omega
  rw [hIcc, ← Ĉ]; rfl

lemma integrableOn_piWeight_cpow {s : ℂ} (hs : 1 < s.re) :
    IntegrableOn (fun t : ℝ => (piWeight t : ℂ) * (t : ℂ) ^ (-(s + 1))) (Set.Ioi (1 : ℝ)) := by
  have hmeas : AEStronglyMeasurable (fun t : ℝ => (piWeight t : ℂ) * (t : ℂ) ^ (-(s + 1)))
      (volume.restrict (Set.Ioi (1 : ℝ))) := by
    have h1 : Measurable (fun t : ℝ => (piWeight t : ℂ)) :=
      𝒣.measurable.comp measurable_piWeight
    have h2 : ContinuousOn (fun t : ℝ => (t : ℂ) ^ (-(s + 1))) (Set.Ioi (1 : ℝ)) := fun t ht =>
      (𝒧 t _ (Or.inr (zero_lt_one.trans ht).ne')).continuousWithinAt
    exact h1.aestronglyMeasurable.mul (h2.aestronglyMeasurable measurableSet_Ioi)
  have hint : IntegrableOn (fun t : ℝ => t ^ (-s.re)) (Set.Ioi (1 : ℝ)) :=
    integrableOn_Ioi_rpow_of_lt (by linarith) zero_lt_one
  refine hint.mono' hmeas ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
  have htpos : 0 < t := zero_lt_one.trans ht
  rw [norm_mul, 𝒡, 𝒬, 𝒤 htpos, neg_re, add_re, one_re]
  calc |piWeight t| * t ^ (-(s.re + 1))
      ≤ t * t ^ (-(s.re + 1)) := mul_le_mul_of_nonneg_right (abs_piWeight_le htpos.le) (𝒴 htpos.le _)
    _ = t ^ (1 : ℝ) * t ^ (-(s.re + 1)) := by rw [𝔌]
    _ = t ^ (-s.re) := by rw [← 𝓨 htpos]; congr 1; ring

lemma integral_Ioc_piWeight_eq_sum (N : ℕ) (hN : 1 ≤ N) {s : ℂ} (hs : 0 < s.re) :
    s * ∫ t in Set.Ioc (1 : ℝ) (N : ℝ), (piWeight t : ℂ) * (t : ℂ) ^ (-(s + 1)) =
      ∑ m ∈ 𝓅 1 N, (piWeight (m : ℝ) : ℂ) * (((m : ℂ) ^ (-s)) - (((m + 1 : ℕ) : ℂ) ^ (-s))) := by
  have hs0 : s ≠ 0 := fun h => by rw [h, zero_re] at hs; exact lt_irrefl 0 hs
  induction N, hN using Nat.le_induction with
  | base => simp
  | succ m hm ih =>
    have h1m : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
    have hm1 : (m : ℝ) ≤ ((m + 1 : ℕ) : ℝ) := by exact_mod_cast 𝕖 m
    have hpiece : s * ∫ t in Set.Ioc (m : ℝ) ((m + 1 : ℕ) : ℝ), (piWeight t : ℂ) * (t : ℂ) ^ (-(s + 1)) =
        (piWeight (m : ℝ) : ℂ) * (((m : ℂ) ^ (-s)) - (((m + 1 : ℕ) : ℂ) ^ (-s))) := by
      have hcongr : ∫ t in Set.Ioc (m : ℝ) ((m + 1 : ℕ) : ℝ), (piWeight t : ℂ) * (t : ℂ) ^ (-(s + 1)) =
          (piWeight (m : ℝ) : ℂ) * ∫ t in (m : ℝ)..((m + 1 : ℕ) : ℝ), (t : ℂ) ^ (-(s + 1)) := by
        rw [← intervalIntegral.integral_of_le hm1, ← intervalIntegral.integral_const_mul]
        refine intervalIntegral.integral_congr_ae ?_
        have hne : ∀ᵐ t ∂volume, t ≠ ((m + 1 : ℕ) : ℝ) := by
          rw [ae_iff]; simp
        filter_upwards [hne] with t ht hmem
        rw [𝔔 hm1] at hmem
        have hfl : ⌊t⌋₊ = m := by
          have hlt : t < ((m + 1 : ℕ) : ℝ) := lt_of_le_of_ne hmem.2 ht
          exact (𝖑 (by linarith [hmem.1])).mpr ⟨hmem.1.le, by simpa using hlt⟩
        simp [piWeight, hfl]
      rw [hcongr]
      have hderiv : ∀ t ∈ 𝔄 (m : ℝ) ((m + 1 : ℕ) : ℝ),
          HasDerivAt (fun u : ℝ => -((u : ℂ) ^ (-s))) (s * (t : ℂ) ^ (-(s + 1))) t := by
        intro t ht
        rw [𝓊 hm1] at ht
        have htpos : 0 < t := by linarith [ht.1]
        have h2 : HasDerivAt (fun u : ℝ => (u : ℂ) ^ (-s)) ((-s) * (t : ℂ) ^ (-s - 1) * 1) t :=
          ((hasDerivAt_id (t : ℂ)).cpow_const (Or.inl (by simp [htpos]))).comp_ofReal
        refine h2.neg.congr_deriv ?_
        have : -s - 1 = -(s + 1) := by ring
        rw [this]; ring
      have hcont : ContinuousOn (fun t : ℝ => s * (t : ℂ) ^ (-(s + 1))) (𝔄 (m : ℝ) ((m + 1 : ℕ) : ℝ)) := by
        rw [𝓊 hm1]
        refine continuousOn_const.mul fun t ht => ?_
        exact (𝒧 t _ (Or.inr (by linarith [ht.1]))).continuousWithinAt
      have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hcont.intervalIntegrable
      rw [intervalIntegral.integral_const_mul] at hftc
      calc s * ((piWeight (m : ℝ) : ℂ) * ∫ t in (m : ℝ)..((m + 1 : ℕ) : ℝ), (t : ℂ) ^ (-(s + 1)))
          = (piWeight (m : ℝ) : ℂ) * (s * ∫ t in (m : ℝ)..((m + 1 : ℕ) : ℝ), (t : ℂ) ^ (-(s + 1))) := by ring
        _ = (piWeight (m : ℝ) : ℂ) * ((((m : ℂ) ^ (-s)) - (((m + 1 : ℕ) : ℂ) ^ (-s)))) := by
            rw [hftc]; simp only [𝒶]; ring
    have hint1 : IntegrableOn (fun t : ℝ => (piWeight t : ℂ) * (t : ℂ) ^ (-(s + 1))) (Set.Ioc (1 : ℝ) (m : ℝ)) := by
      have hmeas : AEStronglyMeasurable (fun t : ℝ => (piWeight t : ℂ) * (t : ℂ) ^ (-(s + 1)))
          (volume.restrict (Set.Ioc (1 : ℝ) (m : ℝ))) := by
        have h1 : Measurable (fun t : ℝ => (piWeight t : ℂ)) :=
          𝒣.measurable.comp measurable_piWeight
        have h2 : ContinuousOn (fun t : ℝ => (t : ℂ) ^ (-(s + 1))) (Set.Ioc (1 : ℝ) (m : ℝ)) := fun t ht =>
          (𝒧 t _ (Or.inr (zero_lt_one.trans ht.1).ne')).continuousWithinAt
        exact h1.aestronglyMeasurable.mul (h2.aestronglyMeasurable measurableSet_Ioc)
      refine (integrableOn_const (C := (m : ℝ)) (hs := measure_Ioc_lt_top.ne)).mono' hmeas ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
      have ht1 : 1 < t := ht.1
      rw [norm_mul, 𝒡, 𝒬, 𝒤 (zero_lt_one.trans ht1), neg_re, add_re, one_re]
      calc |piWeight t| * t ^ (-(s.re + 1))
          ≤ t * 1 := mul_le_mul (abs_piWeight_le (by linarith))
            (𝔉 ht1.le (by linarith))
            (𝒴 (by linarith) _) (by linarith)
        _ ≤ (m : ℝ) := by linarith [ht.2]
    have hint2 : IntegrableOn (fun t : ℝ => (piWeight t : ℂ) * (t : ℂ) ^ (-(s + 1))) (Set.Ioc (m : ℝ) ((m + 1 : ℕ) : ℝ)) := by
      have hmeas : AEStronglyMeasurable (fun t : ℝ => (piWeight t : ℂ) * (t : ℂ) ^ (-(s + 1)))
          (volume.restrict (Set.Ioc (m : ℝ) ((m + 1 : ℕ) : ℝ))) := by
        have h1 : Measurable (fun t : ℝ => (piWeight t : ℂ)) :=
          𝒣.measurable.comp measurable_piWeight
        have h2 : ContinuousOn (fun t : ℝ => (t : ℂ) ^ (-(s + 1))) (Set.Ioc (m : ℝ) ((m + 1 : ℕ) : ℝ)) := fun t ht =>
          (𝒧 t _ (Or.inr (by linarith [ht.1]))).continuousWithinAt
        exact h1.aestronglyMeasurable.mul (h2.aestronglyMeasurable measurableSet_Ioc)
      refine (integrableOn_const (C := ((m + 1 : ℕ) : ℝ)) (hs := measure_Ioc_lt_top.ne)).mono' hmeas ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
      have ht1 : 1 < t := by linarith [ht.1]
      rw [norm_mul, 𝒡, 𝒬, 𝒤 (zero_lt_one.trans ht1), neg_re, add_re, one_re]
      calc |piWeight t| * t ^ (-(s.re + 1))
          ≤ t * 1 := mul_le_mul (abs_piWeight_le (by linarith))
            (𝔉 ht1.le (by linarith))
            (𝒴 (by linarith) _) (by linarith)
        _ ≤ ((m + 1 : ℕ) : ℝ) := by linarith [ht.2]
    rw [← Set.Ioc_union_Ioc_eq_Ioc h1m hm1,
      setIntegral_union (Set.Ioc_disjoint_Ioc_of_le le_rfl) measurableSet_Ioc hint1 hint2,
      mul_add, ih, hpiece, 𝔏 hm]

lemma integral_Ioi_const_cpow {N : ℕ} (hN : 1 ≤ N) {s : ℂ} (hs : 0 < s.re) :
    s * ∫ t in Set.Ioi (N : ℝ), (t : ℂ) ^ (-(s + 1)) = (N : ℂ) ^ (-s) := by
  have hs0 : s ≠ 0 := fun h => by rw [h, zero_re] at hs; exact lt_irrefl 0 hs
  have hre : (-(s + 1)).re < -1 := by simp only [neg_re, add_re, one_re]; linarith
  have h1 := integral_Ioi_cpow_of_lt hre (by exact_mod_cast (show 0 < N by omega) : (0 : ℝ) < (N : ℝ))
  have hexp : -(s + 1) + 1 = -s := by ring
  rw [h1, hexp]
  simp only [𝒶]
  field_simp [hs0]

lemma integrableOn_logIntegral_cpow {N : ℕ} (hN : 3 ≤ N) {s : ℂ} (hs : 1 < s.re) :
    IntegrableOn (fun t : ℝ => (Real.logIntegral t : ℂ) * (t : ℂ) ^ (-(s + 1))) (Set.Ioi (N : ℝ)) := by
  have hN1 : (1 : ℝ) < (N : ℝ) := by exact_mod_cast (show 1 < N by omega)
  have hmeas : AEStronglyMeasurable (fun t : ℝ => (Real.logIntegral t : ℂ) * (t : ℂ) ^ (-(s + 1)))
      (volume.restrict (Set.Ioi (N : ℝ))) := by
    have h1 : ContinuousOn (fun t : ℝ => (Real.logIntegral t : ℂ)) (Set.Ioi (N : ℝ)) :=
      𝒣.comp_continuousOn (continuousOn_logIntegral_Ioi.mono (𝓆 hN1.le))
    have h2 : ContinuousOn (fun t : ℝ => (t : ℂ) ^ (-(s + 1))) (Set.Ioi (N : ℝ)) := fun t ht =>
      (𝒧 t _ (Or.inr (ne_of_gt (by linarith [hN1, ht.out])))).continuousWithinAt
    exact (h1.mul h2).aestronglyMeasurable measurableSet_Ioi
  have hint : IntegrableOn (fun t : ℝ => (|Real.logIntegralTwo| + 2) * t ^ (-s.re)) (Set.Ioi (N : ℝ)) :=
    (integrableOn_Ioi_rpow_of_lt (by linarith) (by positivity : (0 : ℝ) < (N : ℝ))).const_mul (|Real.logIntegralTwo| + 2)
  refine hint.mono' hmeas ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
  have ht2 : 2 ≤ t := le_trans (by exact_mod_cast (show 2 ≤ N by omega)) ht.le
  have htpos : 0 < t := by linarith
  rw [norm_mul, 𝒡, 𝒬, 𝒤 htpos, neg_re, add_re, one_re]
  calc |Real.logIntegral t| * t ^ (-(s.re + 1))
      ≤ ((|Real.logIntegralTwo| + 2) * t) * t ^ (-(s.re + 1)) := mul_le_mul_of_nonneg_right (abs_logIntegral_le ht2) (𝒴 htpos.le _)
    _ = (|Real.logIntegralTwo| + 2) * (t ^ (1 : ℝ) * t ^ (-(s.re + 1))) := by rw [𝔌]; ring
    _ = (|Real.logIntegralTwo| + 2) * t ^ (-s.re) := by rw [← 𝓨 htpos]; congr 2; ring

lemma integrableOn_cpow_div_log {N : ℕ} (hN : 3 ≤ N) {s : ℂ} (hs : 1 < s.re) :
    IntegrableOn (fun t : ℝ => (t : ℂ) ^ (-s) / (𝒞 t : ℂ)) (Set.Ioi (N : ℝ)) := by
  have hN2 : (2 : ℝ) < (N : ℝ) := by exact_mod_cast (show 2 < N by omega)
  have hmeas : AEStronglyMeasurable (fun t : ℝ => (t : ℂ) ^ (-s) / (𝒞 t : ℂ))
      (volume.restrict (Set.Ioi (N : ℝ))) := by
    have h1 : ContinuousOn (fun t : ℝ => (t : ℂ) ^ (-s)) (Set.Ioi (N : ℝ)) := fun t ht =>
      (𝒧 t _ (Or.inr (ne_of_gt (by linarith [hN2, ht.out])))).continuousWithinAt
    have h2 : ContinuousOn (fun t : ℝ => (𝒞 t : ℂ)) (Set.Ioi (N : ℝ)) :=
      𝒣.comp_continuousOn (𝓽.mono fun t ht => ne_of_gt (by linarith [hN2, ht.out]))
    exact (h1.div h2 fun t ht => 𝒭.mpr (𝓔 (by linarith [hN2, ht.out])).ne').aestronglyMeasurable measurableSet_Ioi
  have hint : IntegrableOn (fun t : ℝ => 2 * t ^ (-s.re)) (Set.Ioi (N : ℝ)) :=
    (integrableOn_Ioi_rpow_of_lt (by linarith) (by positivity : (0 : ℝ) < (N : ℝ))).const_mul 2
  refine hint.mono' hmeas ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
  have ht2 : 2 < t := lt_trans hN2 ht
  have htpos : 0 < t := by linarith
  have hlog2 : (1 / 2 : ℝ) < 𝒞 t := lt_trans (by linarith [𝔤]) (𝕘 (by norm_num) ht2)
  rw [norm_div, 𝒤 htpos, neg_re, 𝒡, 𝒢 (by linarith)]
  rw [div_le_iff₀ (by linarith)]
  nlinarith [𝒴 htpos.le (-s.re)]

lemma integral_Ioi_logIntegral_eq {N : ℕ} (hN : 3 ≤ N) {s : ℂ} (hs : 1 < s.re) :
    s * ∫ t in Set.Ioi (N : ℝ), (Real.logIntegral t : ℂ) * (t : ℂ) ^ (-(s + 1)) =
      (Real.logIntegral N : ℂ) * (N : ℂ) ^ (-s) +
      ∫ t in Set.Ioi (N : ℝ), (t : ℂ) ^ (-s) / (𝒞 t : ℂ) := by
  have hN1 : (1 : ℝ) < (N : ℝ) := by exact_mod_cast (show 1 < N by omega)
  have hN2 : (2 : ℝ) ≤ (N : ℝ) := by exact_mod_cast (show 2 ≤ N by omega)
  have hNpos : (0 : ℝ) < (N : ℝ) := by positivity
  -- Integration by parts on [N, R] for R ≥ N
  have hibp : ∀ R : ℝ, (N : ℝ) ≤ R →
      s * ∫ t in (N : ℝ)..R, (Real.logIntegral t : ℂ) * (t : ℂ) ^ (-(s + 1)) =
        (Real.logIntegral N : ℂ) * (N : ℂ) ^ (-s) - (Real.logIntegral R : ℂ) * (R : ℂ) ^ (-s) +
        ∫ t in (N : ℝ)..R, (t : ℂ) ^ (-s) / (𝒞 t : ℂ) := by
    intro R hNR
    have hderiv : ∀ t ∈ 𝔄 (N : ℝ) R,
        HasDerivAt (fun u : ℝ => -(Real.logIntegral u : ℂ) * (u : ℂ) ^ (-s))
          (-(t : ℂ) ^ (-s) / (𝒞 t : ℂ) + s * ((Real.logIntegral t : ℂ) * (t : ℂ) ^ (-(s + 1)))) t := by
      intro t ht
      rw [𝓊 hNR] at ht
      have ht1 : 1 < t := lt_of_lt_of_le hN1 ht.1
      have htpos : 0 < t := zero_lt_one.trans ht1
      have hli_d : HasDerivAt (fun u : ℝ => (Real.logIntegral u : ℂ)) ((1 / 𝒞 t : ℝ) : ℂ) t :=
        (hasDerivAt_logIntegral ht1).ofReal_comp
      have hpow_d : HasDerivAt (fun u : ℝ => (u : ℂ) ^ (-s)) ((-s) * (t : ℂ) ^ (-s - 1) * 1) t :=
        ((hasDerivAt_id (t : ℂ)).cpow_const (Or.inl (by simp [htpos]))).comp_ofReal
      have hmul := (hli_d.neg).mul hpow_d
      refine hmul.congr_deriv ?_
      have h1 : (𝒞 t : ℂ) ≠ 0 := 𝒭.mpr (𝓔 ht1).ne'
      have hexp : -s - 1 = -(s + 1) := by ring
      simp only [Pi.neg_apply]
      rw [hexp]; push_cast; field_simp [h1]
    have hcont1 : ContinuousOn (fun t : ℝ => -(t : ℂ) ^ (-s) / (𝒞 t : ℂ)) (𝔄 (N : ℝ) R) := by
      rw [𝓊 hNR]
      have ha : ContinuousOn (fun t : ℝ => -(t : ℂ) ^ (-s)) (Set.Icc (N : ℝ) R) := fun t ht =>
        (𝒧 t _ (Or.inr (ne_of_gt (by linarith [hN1, ht.1])))).neg.continuousWithinAt
      have hb : ContinuousOn (fun t : ℝ => (𝒞 t : ℂ)) (Set.Icc (N : ℝ) R) :=
        𝒣.comp_continuousOn (𝓽.mono fun t ht => ne_of_gt (by linarith [hN1, ht.1]))
      exact ha.div hb fun t ht => 𝒭.mpr (𝓔 (by linarith [hN1, ht.1])).ne'
    have hcont2 : ContinuousOn (fun t : ℝ => s * ((Real.logIntegral t : ℂ) * (t : ℂ) ^ (-(s + 1)))) (𝔄 (N : ℝ) R) := by
      rw [𝓊 hNR]
      have ha : ContinuousOn (fun t : ℝ => (Real.logIntegral t : ℂ)) (Set.Icc (N : ℝ) R) :=
        𝒣.comp_continuousOn (continuousOn_logIntegral_Ioi.mono fun t ht => show (1 : ℝ) < t by linarith [hN1, ht.1])
      have hb : ContinuousOn (fun t : ℝ => (t : ℂ) ^ (-(s + 1))) (Set.Icc (N : ℝ) R) := fun t ht =>
        (𝒧 t _ (Or.inr (ne_of_gt (by linarith [hN1, ht.1])))).continuousWithinAt
      exact continuousOn_const.mul (ha.mul hb)
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv (hcont1.add hcont2).intervalIntegrable
    rw [intervalIntegral.integral_add hcont1.intervalIntegrable hcont2.intervalIntegrable,
      intervalIntegral.integral_const_mul] at hftc
    have hneg_int : ∫ t in (N : ℝ)..R, -(t : ℂ) ^ (-s) / (𝒞 t : ℂ) =
        -(∫ t in (N : ℝ)..R, (t : ℂ) ^ (-s) / (𝒞 t : ℂ)) := by
      rw [← intervalIntegral.integral_neg]
      refine intervalIntegral.integral_congr fun t _ => by ring
    rw [hneg_int] at hftc
    simp only [𝒶] at hftc
    linear_combination hftc
  -- Take R → ∞
  have hLHS : Tendsto (fun R : ℝ => s * ∫ t in (N : ℝ)..R, (Real.logIntegral t : ℂ) * (t : ℂ) ^ (-(s + 1)))
      atTop (𝓝 (s * ∫ t in Set.Ioi (N : ℝ), (Real.logIntegral t : ℂ) * (t : ℂ) ^ (-(s + 1)))) :=
    (intervalIntegral_tendsto_integral_Ioi (N : ℝ) (integrableOn_logIntegral_cpow hN hs) tendsto_id).const_mul s
  have hInt2 : Tendsto (fun R : ℝ => ∫ t in (N : ℝ)..R, (t : ℂ) ^ (-s) / (𝒞 t : ℂ))
      atTop (𝓝 (∫ t in Set.Ioi (N : ℝ), (t : ℂ) ^ (-s) / (𝒞 t : ℂ))) :=
    intervalIntegral_tendsto_integral_Ioi (N : ℝ) (integrableOn_cpow_div_log hN hs) tendsto_id
  have hbdry : Tendsto (fun R : ℝ => (Real.logIntegral R : ℂ) * (R : ℂ) ^ (-s)) atTop (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    have hpow : Tendsto (fun R : ℝ => (|Real.logIntegralTwo| + 2) * R ^ (1 - s.re)) atTop (𝓝 0) := by
      have h1 : Tendsto (fun R : ℝ => (|Real.logIntegralTwo| + 2) * R ^ (-(s.re - 1))) atTop (𝓝 0) := by
        simpa using (tendsto_rpow_neg_atTop (by linarith : 0 < s.re - 1)).const_mul (|Real.logIntegralTwo| + 2)
      refine h1.congr fun R => by congr 2; ring
    refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ hpow
    filter_upwards [eventually_ge_atTop (2 : ℝ)] with R hR
    have hRpos : 0 < R := by linarith
    rw [norm_mul, 𝒡, 𝒬, 𝒤 hRpos, neg_re]
    calc |Real.logIntegral R| * R ^ (-s.re)
        ≤ ((|Real.logIntegralTwo| + 2) * R) * R ^ (-s.re) := mul_le_mul_of_nonneg_right (abs_logIntegral_le hR) (𝒴 hRpos.le _)
      _ = (|Real.logIntegralTwo| + 2) * (R ^ (1 : ℝ) * R ^ (-s.re)) := by rw [𝔌]; ring
      _ = (|Real.logIntegralTwo| + 2) * R ^ (1 - s.re) := by rw [← 𝓨 hRpos, sub_eq_add_neg]
  have hRHS : Tendsto (fun R : ℝ => (Real.logIntegral N : ℂ) * (N : ℂ) ^ (-s) -
      (Real.logIntegral R : ℂ) * (R : ℂ) ^ (-s) +
      ∫ t in (N : ℝ)..R, (t : ℂ) ^ (-s) / (𝒞 t : ℂ))
      atTop (𝓝 ((Real.logIntegral N : ℂ) * (N : ℂ) ^ (-s) +
      ∫ t in Set.Ioi (N : ℝ), (t : ℂ) ^ (-s) / (𝒞 t : ℂ))) := by
    simpa using ((tendsto_const_nhds.sub hbdry).add hInt2)
  have hev : (fun R : ℝ => s * ∫ t in (N : ℝ)..R, (Real.logIntegral t : ℂ) * (t : ℂ) ^ (-(s + 1))) =ᶠ[atTop]
      (fun R : ℝ => (Real.logIntegral N : ℂ) * (N : ℂ) ^ (-s) - (Real.logIntegral R : ℂ) * (R : ℂ) ^ (-s) +
      ∫ t in (N : ℝ)..R, (t : ℂ) ^ (-s) / (𝒞 t : ℂ)) := 𝒩 (eventually_ge_atTop (N : ℝ)) hibp
  exact tendsto_nhds_unique (hLHS.congr' hev) hRHS

lemma hasDerivAt_integral_cpow_div_log {N : ℕ} (hN : 3 ≤ N) {s₀ : ℂ} (hs₀ : 1 < s₀.re) :
    HasDerivAt (fun s : ℂ => ∫ t in Set.Ioi (N : ℝ), (t : ℂ) ^ (-s) / (𝒞 t : ℂ))
      (-(N : ℂ) ^ (1 - s₀) / (s₀ - 1)) s₀ := by
  have hNpos : (0 : ℝ) < (N : ℝ) := by positivity
  have hN2 : (2 : ℝ) < (N : ℝ) := by exact_mod_cast (show 2 < N by omega)
  set δ := (s₀.re - 1) / 2 with hδ_def
  have hδ : 0 < δ := by positivity
  let μ := volume.restrict (Set.Ioi (N : ℝ))
  let F : ℂ → ℝ → ℂ := fun s t => (t : ℂ) ^ (-s) / (𝒞 t : ℂ)
  let F' : ℂ → ℝ → ℂ := fun s t => -((t : ℂ) ^ (-s))
  have hmeas : ∀ s : ℂ, AEStronglyMeasurable (F s) μ := fun s => by
    have h1 : ContinuousOn (fun t : ℝ => (t : ℂ) ^ (-s)) (Set.Ioi (N : ℝ)) := fun t ht =>
      (𝒧 t _ (Or.inr (ne_of_gt (by linarith [hN2, ht.out])))).continuousWithinAt
    have h2 : ContinuousOn (fun t : ℝ => (𝒞 t : ℂ)) (Set.Ioi (N : ℝ)) :=
      𝒣.comp_continuousOn (𝓽.mono fun t ht => ne_of_gt (by linarith [hN2, ht.out]))
    exact (h1.div h2 fun t ht => 𝒭.mpr (𝓔 (by linarith [hN2, ht.out])).ne').aestronglyMeasurable measurableSet_Ioi
  have hmeas' : AEStronglyMeasurable (F' s₀) μ := by
    have h1 : ContinuousOn (fun t : ℝ => -((t : ℂ) ^ (-s₀))) (Set.Ioi (N : ℝ)) := fun t ht =>
      (𝒧 t _ (Or.inr (ne_of_gt (by linarith [hN2, ht.out])))).neg.continuousWithinAt
    exact h1.aestronglyMeasurable measurableSet_Ioi
  have hbound_int : Integrable (fun t : ℝ => t ^ (-(1 + δ))) μ :=
    integrableOn_Ioi_rpow_of_lt (by linarith) hNpos
  have hbound : ∀ᵐ t ∂μ, ∀ s ∈ Metric.ball s₀ δ, ‖F' s t‖ ≤ t ^ (-(1 + δ)) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht s hs
    have ht1 : 1 < t := by linarith [hN2, ht.out]
    have htpos : 0 < t := zero_lt_one.trans ht1
    have hsre : 1 + δ ≤ s.re := by
      have h1 := 𝒪 (s - s₀)
      simp only [𝓄, 𝔂] at h1
      have h2 : ‖s - s₀‖ < δ := by simpa [Metric.mem_ball, dist_eq_norm] using hs
      have h3 := (abs_lt.mp (lt_of_le_of_lt h1 h2)).1
      linarith [hδ_def]
    dsimp [F']
    rw [norm_neg, 𝒤 htpos, neg_re]
    exact 𝒼 ht1.le (by linarith)
  have hdiff : ∀ᵐ t ∂μ, ∀ s ∈ Metric.ball s₀ δ, HasDerivAt (F · t) (F' s t) s := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht s _
    have htpos : 0 < t := lt_trans hNpos ht
    have htne : (t : ℂ) ≠ 0 := 𝒭.mpr htpos.ne'
    have hlogne : (𝒞 t : ℂ) ≠ 0 := 𝒭.mpr (𝓔 (by linarith [hN2, ht.out])).ne'
    have h1 : HasDerivAt (fun z : ℂ => (t : ℂ) ^ (-z)) ((t : ℂ) ^ (-s) * 𝓌 (t : ℂ) * (-1)) s :=
      (hasDerivAt_id s).neg.const_cpow (Or.inl htne)
    rw [← 𝓩 htpos.le] at h1
    have h2 := h1.div_const (𝒞 t : ℂ)
    refine h2.congr_deriv ?_
    dsimp [F']; field_simp [hlogne]
  have hres := (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self hδ))
    (Eventually.of_forall hmeas) (integrableOn_cpow_div_log hN hs₀) hmeas' hbound hbound_int hdiff).2
  have hval : ∫ t, F' s₀ t ∂μ = -(N : ℂ) ^ (1 - s₀) / (s₀ - 1) := by
    have hre : (-s₀).re < -1 := by simp only [neg_re]; linarith
    have hint := integral_Ioi_cpow_of_lt hre hNpos
    have hneg : ∫ t, F' s₀ t ∂μ = -(∫ t in Set.Ioi (N : ℝ), (t : ℂ) ^ (-s₀)) := by
      dsimp [F', μ]; rw [integral_neg]
    rw [hneg, hint]
    have h1 : -s₀ + 1 = 1 - s₀ := by ring
    have hne : s₀ - 1 ≠ 0 := fun h => by have := congrArg 𝓃 h; simp at this; linarith
    have hne2 : 1 - s₀ ≠ 0 := fun h => hne (by linear_combination -h)
    rw [h1]; simp only [𝒶]; field_simp [hne, hne2]; ring
  rw [hval] at hres
  exact hres

lemma exists_entire_logIntegral_mellin (N : ℕ) (hN : 3 ≤ N) :
    ∃ E : ℂ → ℂ, Differentiable ℂ E ∧
      ∀ s : ℂ, 1 < s.re →
        𝒝 (s * ∫ t in Set.Ioi (N : ℝ), (Real.logIntegral t : ℂ) * (t : ℂ) ^ (-(s + 1))) =
          (s - 1)⁻¹ * 𝒝 (E s) := by
  have hNpos : (0 : ℝ) < (N : ℝ) := by positivity
  have hNne : (N : ℂ) ≠ 0 := 𝒭.mpr hNpos.ne'
  let h : ℂ → ℂ := 𝔈 (fun z : ℂ => (1 - (N : ℂ) ^ (1 - z)) / (z - 1)) 1 (𝒞 N : ℂ)
  have hh_diff : Differentiable ℂ h := by
    intro s
    rcases ne_or_eq s 1 with hs | rfl
    · have h1 : DifferentiableAt ℂ (fun z : ℂ => (1 - (N : ℂ) ^ (1 - z)) / (z - 1)) s :=
        ((differentiableAt_const 1).sub ((differentiableAt_const _).cpow
          ((differentiableAt_const 1).sub differentiableAt_id) (Or.inl (by simp [hNpos])))).div
          (differentiableAt_id.sub_const 1) (sub_ne_zero.mpr hs)
      exact h1.congr_of_eventuallyEq (𝒩 (isOpen_ne.mem_nhds hs)
        fun z hz => 𝓪 (show z ≠ 1 from hz) _ _)
    · refine (analyticAt_of_differentiable_on_punctured_nhds_of_continuousAt ?_ ?_).differentiableAt
      · filter_upwards [self_mem_nhdsWithin] with z hz
        have hz' : z ≠ 1 := hz
        have h1 : DifferentiableAt ℂ (fun w : ℂ => (1 - (N : ℂ) ^ (1 - w)) / (w - 1)) z :=
          ((differentiableAt_const 1).sub ((differentiableAt_const _).cpow
            ((differentiableAt_const 1).sub differentiableAt_id) (Or.inl (by simp [hNpos])))).div
            (differentiableAt_id.sub_const 1) (sub_ne_zero.mpr hz')
        exact h1.congr_of_eventuallyEq (𝒩 (isOpen_ne.mem_nhds hz')
          fun w hw => 𝓪 (show w ≠ 1 from hw) _ _)
      · change ContinuousAt (𝔈 (fun z : ℂ => (1 - (N : ℂ) ^ (1 - z)) / (z - 1)) 1 (𝒞 N : ℂ)) 1
        rw [continuousAt_update_same]
        have hd : HasDerivAt (fun z : ℂ => -(N : ℂ) ^ (1 - z)) (𝒞 N : ℂ) 1 := by
          have hsub : HasDerivAt (fun z : ℂ => (1 : ℂ) - z) (-1) 1 :=
            ((hasDerivAt_const (1 : ℂ) (1 : ℂ)).sub (hasDerivAt_id (1 : ℂ))).congr_deriv (by ring)
          have hc := (hsub.const_cpow (Or.inl hNne)).neg
          refine hc.congr_deriv ?_
          rw [𝓩 hNpos.le]; simp
        have h2 := hasDerivAt_iff_tendsto_slope.mp hd
        refine h2.congr' ?_
        filter_upwards [self_mem_nhdsWithin] with z hz
        simp only [slope_def_field, sub_self, 𝕹, sub_neg_eq_add]
        ring
  obtain ⟨E₁, hE₁_zero, hE₁_deriv⟩ := exists_holomorphic_antideriv_on_convex isOpen_univ convex_univ
    (𝓁 (2 : ℂ)) hh_diff.differentiableOn
  let J : ℂ → ℂ := fun s => ∫ t in Set.Ioi (N : ℝ), (t : ℂ) ^ (-s) / (𝒞 t : ℂ)
  let E : ℂ → ℂ := fun s => (Real.logIntegral N : ℂ) * (N : ℂ) ^ (-s) + J 2 + E₁ s
  have hE_diff : Differentiable ℂ E := fun s =>
    (((differentiableAt_const _).mul ((differentiableAt_const _).cpow differentiableAt_id.neg
      (Or.inl (by simp [hNpos])))).add (differentiableAt_const _)).add (hE₁_deriv s (𝓁 s)).differentiableAt
  refine ⟨E, hE_diff, fun s hs => ?_⟩
  rw [integral_Ioi_logIntegral_eq hN hs]
  have hQ_eq : (s - 1) * 𝒝 (J s - (J 2 + E₁ s)) = 1 := by
    have hopen : IsOpen {z : ℂ | 1 < z.re} := continuous_re.isOpen_preimage _ isOpen_Ioi
    have hconv : Convex ℝ {z : ℂ | 1 < z.re} := convex_halfSpace_re_gt 1
    have hQd : ∀ z ∈ {w : ℂ | 1 < w.re}, HasDerivAt (fun w : ℂ => (w - 1) * 𝒝 (J w - (J 2 + E₁ w))) 0 z := by
      intro z hz
      have hz1 : z ≠ 1 := fun heq => by rw [heq] at hz; simp at hz
      have hzsub : z - 1 ≠ 0 := sub_ne_zero.mpr hz1
      have hJd : HasDerivAt J (-(N : ℂ) ^ (1 - z) / (z - 1)) z := hasDerivAt_integral_cpow_div_log hN hz
      have hEd : HasDerivAt (fun w => J 2 + E₁ w) (h z) z := (hE₁_deriv z (𝓁 z)).const_add (J 2)
      have hexp_d := (hJd.sub hEd).cexp
      have hmul := ((hasDerivAt_id z).sub_const 1).mul hexp_d
      refine hmul.congr_deriv ?_
      have hhz : h z = (1 - (N : ℂ) ^ (1 - z)) / (z - 1) := by simp [h, hz1]
      rw [hhz]; dsimp only [id_eq]; field_simp [hzsub]; ring
    have hconst := hconv.is_const_of_fderivWithin_eq_zero
      (f := fun w : ℂ => (w - 1) * 𝒝 (J w - (J 2 + E₁ w)))
      (fun w hw => (hQd w hw).differentiableAt.differentiableWithinAt)
      (fun w hw => by rw [fderivWithin_of_isOpen hopen hw, (hQd w hw).hasFDerivAt.fderiv]; simp)
      hs (by simp : (2 : ℂ) ∈ {w : ℂ | 1 < w.re})
    rw [hconst, hE₁_zero]
    simp; norm_num
  have hs1 : s - 1 ≠ 0 := fun h => by have := congrArg 𝓃 h; simp at this; linarith
  have hJexp : 𝒝 (J s) = (s - 1)⁻¹ * 𝒝 (J 2 + E₁ s) := by
    have h1 : 𝒝 (J s) = 𝒝 (J s - (J 2 + E₁ s)) * 𝒝 (J 2 + E₁ s) := by
      rw [← 𝒹]; congr 1; ring
    have h2 : 𝒝 (J s - (J 2 + E₁ s)) = (s - 1)⁻¹ :=
      eq_inv_of_mul_eq_one_right hQ_eq
    rw [h1, h2]
  dsimp only [E, J] at hJexp ⊢
  rw [𝒹, hJexp, 𝒹, 𝒹, 𝒹]
  ring

/- ### Section 4: Completed zeta `xiZeta`, Schwarz reflection, positivity, and Euler-Maclaurin bound -/

noncomputable def xiZeta (s : ℂ) : ℂ :=
  s * (s - 1) * completedRiemannZeta₀ s + 1

lemma xiZeta_differentiable : Differentiable ℂ xiZeta :=
  ((differentiable_id.mul (differentiable_id.sub_const 1)).mul differentiable_completedZeta₀).add
    (differentiable_const 1)

lemma xiZeta_functional_eq (s : ℂ) : xiZeta (1 - s) = xiZeta s := by
  unfold xiZeta
  rw [completedRiemannZeta₀_one_sub]
  ring

lemma xiZeta_eq_mul_zetaReg_mul_gammaℝ {s : ℂ} (hs : 0 < s.re) :
    xiZeta s = s * zetaReg s * Complex.Gammaℝ s := by
  by_cases hs1 : s = 1
  · subst hs1
    simp [xiZeta, zetaReg_one, Complex.Gammaℝ_one]
  · have hs0 : s ≠ 0 := fun h => by rw [h, zero_re] at hs; exact lt_irrefl 0 hs
    have h1s : 1 - s ≠ 0 := sub_ne_zero.mpr (Ne.symm hs1)
    have hGne : Complex.Gammaℝ s ≠ 0 := Complex.Gammaℝ_ne_zero_of_re_pos hs
    rw [zetaReg_of_ne_one hs1, riemannZeta_def_of_ne_zero hs0, completedRiemannZeta_eq]
    unfold xiZeta
    field_simp [hs0, h1s, hGne]
    ring

lemma differentiableAt_conj_comp {f : ℂ → ℂ} {z : ℂ}
    (hf : DifferentiableAt ℂ f (starRingEnd ℂ z)) :
    DifferentiableAt ℂ (fun w : ℂ => starRingEnd ℂ (f (starRingEnd ℂ w))) z := by
  have hc : HasDerivAt f (deriv f (starRingEnd ℂ z)) (starRingEnd ℂ z) := hf.hasDerivAt
  rw [hasDerivAt_iff_tendsto_slope_zero] at hc
  refine HasDerivAt.differentiableAt (f' := starRingEnd ℂ (deriv f (starRingEnd ℂ z))) ?_
  rw [hasDerivAt_iff_tendsto_slope_zero]
  have hconj0 : Tendsto (starRingEnd ℂ) (𝓝[≠] 0) (𝓝[≠] 0) :=
    tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
      (by simpa using (𝓒.tendsto (0 : ℂ)).mono_left nhdsWithin_le_nhds)
      (eventually_nhdsWithin_of_forall fun t ht => by
        simpa [Set.mem_compl_iff, 𝔹] using ht)
  have h1 := hc.comp hconj0
  refine ((𝓒.tendsto _).comp h1).congr fun t => ?_
  simp only [𝔷, smul_eq_mul, map_mul, map_inv₀, map_sub, map_add, 𝓠]

lemma zetaReg_conj (s : ℂ) : zetaReg (starRingEnd ℂ s) = starRingEnd ℂ (zetaReg s) := by
  by_cases hs1 : s = 1
  · subst hs1; simp [zetaReg_one]
  · have hcs1 : starRingEnd ℂ s ≠ 1 := fun h => hs1 (by simpa using congrArg (starRingEnd ℂ) h)
    rw [zetaReg_of_ne_one hcs1, zetaReg_of_ne_one hs1, riemannZeta_conj]
    simp

lemma Gammaℝ_conj {s : ℂ} (hs : 0 < s.re) :
    Complex.Gammaℝ (starRingEnd ℂ s) = starRingEnd ℂ (Complex.Gammaℝ s) := by
  rw [Complex.Gammaℝ_def, Complex.Gammaℝ_def, map_mul]
  congr 1
  · have hpi_arg : (Real.pi : ℂ).arg ≠ Real.pi := by
      rw [ĝ 𝒾.le]; exact 𝒾.ne
    have h1 := Ě (Real.pi : ℂ) (-s / 2) hpi_arg
    simpa [𝓇, map_div₀, map_neg, map_ofNat] using h1
  · have h2 := Ħ (s / 2)
    simpa [map_div₀, map_ofNat] using h2

lemma xiZeta_conj (s : ℂ) : xiZeta (starRingEnd ℂ s) = starRingEnd ℂ (xiZeta s) := by
  have hdiff : Differentiable ℂ (fun w => starRingEnd ℂ (xiZeta (starRingEnd ℂ w))) := fun w =>
    differentiableAt_conj_comp (xiZeta_differentiable _)
  have han1 : AnalyticOnNhd ℂ (fun w => starRingEnd ℂ (xiZeta (starRingEnd ℂ w))) 𝔎 :=
    hdiff.differentiableOn.analyticOnNhd isOpen_univ
  have han2 : AnalyticOnNhd ℂ xiZeta 𝔎 :=
    xiZeta_differentiable.differentiableOn.analyticOnNhd isOpen_univ
  have hev : (fun w => starRingEnd ℂ (xiZeta (starRingEnd ℂ w))) =ᶠ[𝓝 (2 : ℂ)] xiZeta := by
    refine 𝒩
      ((continuous_re.isOpen_preimage _ isOpen_Ioi).mem_nhds (by simp : (0 : ℝ) < (2 : ℂ).re)) ?_
    intro w hw
    dsimp only
    have hcw : 0 < (starRingEnd ℂ w).re := by simpa using hw
    rw [xiZeta_eq_mul_zetaReg_mul_gammaℝ hcw, xiZeta_eq_mul_zetaReg_mul_gammaℝ hw,
      zetaReg_conj, Gammaℝ_conj hw]
    simp
  have heq := han1.eqOn_of_preconnected_of_eventuallyEq han2 isPreconnected_univ (𝓁 2) hev
    (𝓁 s)
  have h1 := congrArg (starRingEnd ℂ) heq
  simpa using h1

lemma zetaReg_real_pos {σ : ℝ} (hσ : 0 < σ) :
    ∃ r : ℝ, 0 < r ∧ zetaReg (σ : ℂ) = (r : ℂ) ∧ (1 < σ → σ - 1 ≤ r) := by
  have hreal : (zetaReg (σ : ℂ)).im = 0 := by
    have h := zetaReg_conj (σ : ℂ)
    rw [𝓇] at h
    have him := congrArg 𝔊 h
    simp only [𝖅] at him
    linarith
  have hcast : zetaReg (σ : ℂ) = ((zetaReg (σ : ℂ)).re : ℂ) := 𝔋 rfl (by simp [hreal])
  rcases lt_trichotomy σ 1 with hlt | rfl | hgt
  · -- 0 < σ < 1: continuous nonvanishing real function on [σ, 1] with value 1 at 1 ⇒ positive at σ
    have hcont : ContinuousOn (fun x : ℝ => (zetaReg (x : ℂ)).re) (Set.Icc σ 1) :=
      (𝓺.comp (zetaReg_differentiable.continuous.comp 𝒣)).continuousOn
    have hpos : 0 < (zetaReg (σ : ℂ)).re := by
      by_contra! hle
      have h1val : (zetaReg ((1 : ℝ) : ℂ)).re = 1 := by simp [zetaReg_one]
      have h0mem : (0 : ℝ) ∈ Set.Icc (zetaReg (σ : ℂ)).re (zetaReg ((1 : ℝ) : ℂ)).re :=
        ⟨hle, by linarith⟩
      obtain ⟨c, hc, hczero⟩ := intermediate_value_Icc hlt.le hcont h0mem
      have hcpos : 0 < c := lt_of_lt_of_le hσ hc.1
      have hcim : (zetaReg (c : ℂ)).im = 0 := by
        have h := zetaReg_conj (c : ℂ)
        rw [𝓇] at h
        have him := congrArg 𝔊 h
        simp only [𝖅] at him
        linarith
      exact zetaReg_real_ne_zero hcpos (𝔋 (by simpa using hczero) (by simpa using hcim))
    exact ⟨(zetaReg (σ : ℂ)).re, hpos, hcast, fun h => by linarith⟩
  · -- σ = 1
    exact ⟨1, zero_lt_one, by simp [zetaReg_one], fun h => by linarith⟩
  · -- 1 < σ
    have hσ_ne1 : (σ : ℂ) ≠ 1 := by
      intro h; have := congrArg 𝓃 h; simp at this; linarith
    have hζ_eq := zeta_eq_tsum_one_div_nat_cpow (by simpa using hgt : 1 < (σ : ℂ).re)
    have hsumm : Summable (fun n : ℕ => ((n : ℝ) ^ σ)⁻¹) :=
      𝔦.mpr hgt
    have hζ_real : riemannZeta (σ : ℂ) = ((∑' n : ℕ, ((n : ℝ) ^ σ)⁻¹ : ℝ) : ℂ) := by
      rw [hζ_eq, ć]
      refine tsum_congr fun n => ?_
      rw [one_div, ← 𝒶, ← 𝓬 (𝒳 n), Č]
    have hge1 : 1 ≤ ∑' n : ℕ, ((n : ℝ) ^ σ)⁻¹ := by
      have h1 := hsumm.le_tsum 1 fun n _ => inv_nonneg.mpr (𝒴 (𝒳 n) σ)
      simpa using h1
    refine ⟨(σ - 1) * ∑' n : ℕ, ((n : ℝ) ^ σ)⁻¹, by nlinarith, ?_, fun _ => by nlinarith⟩
    rw [zetaReg_of_ne_one hσ_ne1, hζ_real]
    push_cast; ring

/-- Euler-Maclaurin identity: `zetaReg s = s - s * (s - 1) * ∫_1^∞ (t - ⌊t⌋) * t^(-s-1) dt` for `0 < s.re`. -/
lemma zetaReg_euler_maclaurin {s : ℂ} (hs : 0 < s.re) :
    zetaReg s = s - s * (s - 1) * ∫ t in Set.Ioi (1 : ℝ),
      (((t - (⌊t⌋₊ : ℝ) : ℝ) : ℂ) * (t : ℂ) ^ (-(s + 1))) := by
  let F : ℂ → ℂ := fun z => z - z * (z - 1) * ∫ t in Set.Ioi (1 : ℝ),
    (((t - (⌊t⌋₊ : ℝ) : ℝ) : ℂ) * (t : ℂ) ^ (-(z + 1)))
  have hmeas_fl : Measurable (fun t : ℝ => (⌊t⌋₊ : ℝ)) :=
    (measurable_of_countable (𝖝 : ℕ → ℝ)).comp 𝕀
  have hmeas_frac : Measurable (fun t : ℝ => t - (⌊t⌋₊ : ℝ)) :=
    measurable_id.sub hmeas_fl
  have hfrac_bdd : ∀ t : ℝ, 0 ≤ t → 0 ≤ t - (⌊t⌋₊ : ℝ) ∧ t - (⌊t⌋₊ : ℝ) ≤ 1 := fun t ht =>
    ⟨sub_nonneg.mpr (𝔣 ht), by linarith [𝔜 t]⟩
  have hcpow_meas : ∀ z : ℂ, AEStronglyMeasurable (fun t : ℝ => (t : ℂ) ^ (-(z + 1)))
      (volume.restrict (Set.Ioi (1 : ℝ))) := fun z =>
    ContinuousOn.aestronglyMeasurable
      (fun t ht => (𝒧 t _ (Or.inr (by linarith [𝒽.mp ht]))).continuousWithinAt)
      measurableSet_Ioi
  have hF_diff : DifferentiableOn ℂ F {z : ℂ | 0 < z.re} := by
    intro s0 hs0
    have hs0' : 0 < s0.re := hs0
    set δ := s0.re / 2 with hδ_def
    have hδ : 0 < δ := by dsimp [δ]; linarith
    have hint_diff : DifferentiableAt ℂ (fun z : ℂ => ∫ t in Set.Ioi (1 : ℝ),
        (((t - (⌊t⌋₊ : ℝ) : ℝ) : ℂ) * (t : ℂ) ^ (-(z + 1)))) s0 := by
      let G : ℂ → ℝ → ℂ := fun z t => ((t - (⌊t⌋₊ : ℝ) : ℝ) : ℂ) * (t : ℂ) ^ (-(z + 1))
      let G' : ℂ → ℝ → ℂ := fun z t =>
        -(((t - (⌊t⌋₊ : ℝ) : ℝ) : ℂ) * (𝒞 t : ℂ) * (t : ℂ) ^ (-(z + 1)))
      have hG_meas : ∀ z : ℂ, AEStronglyMeasurable (G z) (volume.restrict (Set.Ioi (1 : ℝ))) := fun z =>
        ((𝒣.measurable.comp hmeas_frac).aestronglyMeasurable).mul (hcpow_meas z)
      have hG'_meas : AEStronglyMeasurable (G' s0) (volume.restrict (Set.Ioi (1 : ℝ))) :=
        (((𝒣.measurable.comp hmeas_frac).aestronglyMeasurable.mul
          (𝒣.measurable.comp 𝓱).aestronglyMeasurable).mul
          (hcpow_meas s0)).neg
      have hG_int : IntegrableOn (G s0) (Set.Ioi (1 : ℝ)) := by
        refine (integrableOn_Ioi_rpow_of_lt (by linarith : -(s0.re + 1) < -1) zero_lt_one).mono' (hG_meas s0) ?_
        filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
        have htpos : 0 < t := zero_lt_one.trans ht
        have hb := hfrac_bdd t htpos.le
        dsimp [G]
        rw [norm_mul, 𝒡, 𝒢 hb.1, 𝒤 htpos, neg_re, add_re, one_re]
        exact mul_le_of_le_one_left (𝒴 htpos.le _) hb.2
      have hdom : IntegrableOn (fun t : ℝ => (2 / δ) * t ^ (-(1 + δ / 2))) (Set.Ioi (1 : ℝ)) :=
        (integrableOn_Ioi_rpow_of_lt (by linarith) zero_lt_one).const_mul (2 / δ)
      refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le (F := G) (F' := G')
        (bound := fun t => (2 / δ) * t ^ (-(1 + δ / 2)))
        (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self hδ))
        (Eventually.of_forall hG_meas) hG_int hG'_meas
        (by
          filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht z hz
          have ht1 : 1 < t := ht
          have htpos : 0 < t := zero_lt_one.trans ht1
          have hb := hfrac_bdd t htpos.le
          have hzre : δ ≤ z.re := by
            have h1 := 𝒪 (z - s0)
            rw [𝓄] at h1
            have h2 : ‖z - s0‖ < δ := by simpa [Metric.mem_ball, dist_eq_norm] using hz
            linarith [(abs_lt.mp (lt_of_le_of_lt h1 h2)).1, hδ_def]
          have hlog_le : 𝒞 t ≤ (2 / δ) * t ^ (δ / 2) := by
            have h1 := 𝓧 ((δ / 2) * 𝒞 t)
            have h2 : 𝒠 ((δ / 2) * 𝒞 t) = t ^ (δ / 2) := by
              rw [𝔃 htpos, mul_comm]
            have h3 : (δ / 2) * 𝒞 t ≤ t ^ (δ / 2) := by linarith
            have h4 := mul_le_mul_of_nonneg_left h3 (by positivity : 0 ≤ 2 / δ)
            have hsimp : (2 / δ) * ((δ / 2) * 𝒞 t) = 𝒞 t := by field_simp [hδ.ne']
            linarith
          dsimp [G']
          rw [norm_neg, norm_mul, norm_mul, 𝒡, 𝒢 hb.1, 𝒡, 𝒢 (𝒺 ht1.le), 𝒤 htpos, neg_re, add_re, one_re]
          calc (t - ↑⌊t⌋₊) * 𝒞 t * t ^ (-(z.re + 1))
              ≤ 1 * ((2 / δ) * t ^ (δ / 2)) * t ^ (-(δ + 1)) := by
                refine mul_le_mul (mul_le_mul hb.2 hlog_le (𝒺 ht1.le) zero_le_one)
                  (𝒼 ht1.le (by linarith))
                  (𝒴 htpos.le _) (by positivity)
            _ = (2 / δ) * (t ^ (δ / 2) * t ^ (-(δ + 1))) := by ring
            _ = (2 / δ) * t ^ (-(1 + δ / 2)) := by rw [← 𝓨 htpos]; congr 2; ring)
        hdom
        (by
          filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht z _
          have htpos : 0 < t := zero_lt_one.trans ht
          dsimp [G, G']
          have h1 : HasDerivAt (fun w : ℂ => (t : ℂ) ^ (-(w + 1)))
              ((t : ℂ) ^ (-(z + 1)) * 𝓌 (t : ℂ) * (-1)) z :=
            ((hasDerivAt_id z).add_const 1).neg.const_cpow (Or.inl (𝒭.mpr htpos.ne'))
          have h2 := h1.const_mul ((t - (⌊t⌋₊ : ℝ) : ℝ) : ℂ)
          refine h2.congr_deriv ?_
          rw [← 𝓩 htpos.le]; ring)).2.differentiableAt
    exact (differentiableAt_id.sub ((differentiableAt_id.mul (differentiableAt_id.sub_const 1)).mul hint_diff)).differentiableWithinAt
  have heq_gt1 : ∀ z : ℂ, 1 < z.re → zetaReg z = F z := by
    intro z hz
    have hz1 : z ≠ 1 := fun h => by rw [h] at hz; simp at hz
    have hz0 : z ≠ 0 := fun h => by rw [h] at hz; simp at hz; linarith
    have hzsub : z - 1 ≠ 0 := sub_ne_zero.mpr hz1
    have hint_t : IntegrableOn (fun t : ℝ => (t : ℂ) * (t : ℂ) ^ (-(z + 1))) (Set.Ioi (1 : ℝ)) := by
      have h1 : IntegrableOn (fun t : ℝ => (t : ℂ) ^ (-z)) (Set.Ioi (1 : ℝ)) :=
        integrableOn_Ioi_cpow_of_lt (by simpa using (by linarith : -z.re < -1)) zero_lt_one
      refine h1.congr_fun (fun t ht => ?_) measurableSet_Ioi
      have htpos : 0 < t := zero_lt_one.trans ht
      calc (t : ℂ) ^ (-z) = (t : ℂ) ^ (1 + -(z + 1)) := by congr 1; ring
        _ = (t : ℂ) ^ (1 : ℂ) * (t : ℂ) ^ (-(z + 1)) := 𝔗 _ _ (𝒭.mpr htpos.ne')
        _ = (t : ℂ) * (t : ℂ) ^ (-(z + 1)) := by rw [𝕊]
    have hint_fl : IntegrableOn (fun t : ℝ => ((⌊t⌋₊ : ℝ) : ℂ) * (t : ℂ) ^ (-(z + 1))) (Set.Ioi (1 : ℝ)) := by
      refine (integrableOn_Ioi_rpow_of_lt (by linarith : -z.re < -1) zero_lt_one).mono' ?_ ?_
      · exact ((𝒣.measurable.comp hmeas_fl).aestronglyMeasurable).mul (hcpow_meas z)
      · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
        have htpos : 0 < t := zero_lt_one.trans ht
        rw [norm_mul, 𝒡, 𝒢 (𝒳 _), 𝒤 htpos, neg_re, add_re, one_re]
        calc (⌊t⌋₊ : ℝ) * t ^ (-(z.re + 1))
            ≤ t * t ^ (-(z.re + 1)) := mul_le_mul_of_nonneg_right (𝔣 htpos.le) (𝒴 htpos.le _)
          _ = t ^ (1 : ℝ) * t ^ (-(z.re + 1)) := by rw [𝔌]
          _ = t ^ (-z.re) := by rw [← 𝓨 htpos]; congr 1; ring
    have hInt_t : ∫ t in Set.Ioi (1 : ℝ), (t : ℂ) * (t : ℂ) ^ (-(z + 1)) = (z - 1)⁻¹ := by
      have h1 : ∫ t in Set.Ioi (1 : ℝ), (t : ℂ) * (t : ℂ) ^ (-(z + 1)) =
          ∫ t in Set.Ioi (1 : ℝ), (t : ℂ) ^ (-z) := by
        refine setIntegral_congr_fun measurableSet_Ioi fun t ht => ?_
        have htpos : 0 < t := zero_lt_one.trans ht
        calc (t : ℂ) * (t : ℂ) ^ (-(z + 1))
            = (t : ℂ) ^ (1 : ℂ) * (t : ℂ) ^ (-(z + 1)) := by rw [𝕊]
          _ = (t : ℂ) ^ (1 + -(z + 1)) := (𝔗 _ _ (𝒭.mpr htpos.ne')).symm
          _ = (t : ℂ) ^ (-z) := by congr 1; ring
      rw [h1, integral_Ioi_cpow_of_lt (by simpa using (by linarith : -z.re < -1)) zero_lt_one]
      simp only [Ċ, Ć]
      have : -z + 1 = -(z - 1) := by ring
      rw [this]; field_simp [hzsub]
    have hInt_fl : ∫ t in Set.Ioi (1 : ℝ), ((⌊t⌋₊ : ℝ) : ℂ) * (t : ℂ) ^ (-(z + 1)) = riemannZeta z / z := by
      have hdisj : Pairwise (𝖞 Disjoint fun n : ℕ => Set.Ioc ((n + 1 : ℕ) : ℝ) ((n + 2 : ℕ) : ℝ)) := by
        intro i j hij
        change Disjoint _ _
        rw [Set.disjoint_left]
        intro x hxi hxj
        rcases lt_or_gt_of_ne hij with hlt | hgt
        · have : ((i + 2 : ℕ) : ℝ) ≤ ((j + 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : i + 2 ≤ j + 1)
          linarith [hxi.2, hxj.1]
        · have : ((j + 2 : ℕ) : ℝ) ≤ ((i + 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : j + 2 ≤ i + 1)
          linarith [hxj.2, hxi.1]
      have hunion : (⋃ n : ℕ, Set.Ioc ((n + 1 : ℕ) : ℝ) ((n + 2 : ℕ) : ℝ)) = Set.Ioi (1 : ℝ) := by
        ext t; simp only [𝓫, Set.mem_Ioc, 𝒽]
        constructor
        · rintro ⟨n, h1, _⟩; linarith [show (1 : ℝ) ≤ (n + 1 : ℕ) by exact_mod_cast 𝔳 n]
        · intro ht
          by_cases hfl : (⌊t⌋₊ : ℝ) = t
          · refine ⟨⌊t⌋₊ - 2, ?_, ?_⟩
            · have h2 : 2 ≤ ⌊t⌋₊ := by
                have : (1 : ℝ) < (⌊t⌋₊ : ℝ) := by linarith
                have : 1 < ⌊t⌋₊ := by exact_mod_cast this
                omega
              have : ((⌊t⌋₊ - 2 + 1 : ℕ) : ℝ) = (⌊t⌋₊ : ℝ) - 1 := by
                rw [show ⌊t⌋₊ - 2 + 1 = ⌊t⌋₊ - 1 by omega, Nat.cast_sub (by omega)]; simp
              linarith
            · have h2 : 2 ≤ ⌊t⌋₊ := by
                have : (1 : ℝ) < (⌊t⌋₊ : ℝ) := by linarith
                have : 1 < ⌊t⌋₊ := by exact_mod_cast this
                omega
              rw [show ⌊t⌋₊ - 2 + 2 = ⌊t⌋₊ by omega]; linarith
          · refine ⟨⌊t⌋₊ - 1, ?_, ?_⟩
            · have h1 : 1 ≤ ⌊t⌋₊ := 𝖘 (by norm_num; linarith)
              rw [show ⌊t⌋₊ - 1 + 1 = ⌊t⌋₊ by omega]
              exact lt_of_le_of_ne (𝔣 (by linarith)) hfl
            · have h1 : 1 ≤ ⌊t⌋₊ := 𝖘 (by norm_num; linarith)
              rw [show ⌊t⌋₊ - 1 + 2 = ⌊t⌋₊ + 1 by omega]; push_cast
              exact (𝔜 t).le
      rw [← hunion, integral_iUnion (fun _ => measurableSet_Ioc) hdisj (hunion.symm ▸ hint_fl)]
      have hterm : ∀ n : ℕ, ∫ t in Set.Ioc ((n + 1 : ℕ) : ℝ) ((n + 2 : ℕ) : ℝ),
          ((⌊t⌋₊ : ℝ) : ℂ) * (t : ℂ) ^ (-(z + 1)) =
          ((n + 1 : ℕ) : ℂ) * ((((n + 1 : ℕ) : ℂ) ^ (-z) - ((n + 2 : ℕ) : ℂ) ^ (-z)) / z) := fun n => by
        have hstep : ∫ t in Set.Ioc ((n + 1 : ℕ) : ℝ) ((n + 2 : ℕ) : ℝ),
            ((⌊t⌋₊ : ℝ) : ℂ) * (t : ℂ) ^ (-(z + 1)) =
            ∫ t in Set.Ioo ((n + 1 : ℕ) : ℝ) ((n + 2 : ℕ) : ℝ),
            ((n + 1 : ℕ) : ℂ) * (t : ℂ) ^ (-(z + 1)) := by
          rw [integral_Ioc_eq_integral_Ioo]
          refine setIntegral_congr_fun measurableSet_Ioo fun t ht => ?_
          have hfl : ⌊t⌋₊ = n + 1 := 𝖑 (lt_trans (by positivity) ht.1).le |>.mpr
            ⟨ht.1.le, by exact_mod_cast ht.2⟩
          rw [hfl]; simp
        rw [hstep, ← integral_Ioc_eq_integral_Ioo, integral_const_mul,
          ← intervalIntegral.integral_of_le (by exact_mod_cast (by omega : n + 1 ≤ n + 2))]
        congr 1
        have hint_pow : ∀ t ∈ 𝔄 ((n + 1 : ℕ) : ℝ) ((n + 2 : ℕ) : ℝ),
            HasDerivAt (fun u : ℝ => -(u : ℂ) ^ (-z) / z) ((t : ℂ) ^ (-(z + 1))) t := fun t ht => by
          rw [𝓊 (by exact_mod_cast (by omega : n + 1 ≤ n + 2))] at ht
          have htpos : 0 < t := lt_of_lt_of_le (by positivity) ht.1
          have hd : HasDerivAt (fun u : ℝ => (u : ℂ) ^ (-z)) ((-z) * (t : ℂ) ^ (-z - 1) * 1) t :=
            ((hasDerivAt_id (t : ℂ)).cpow_const (Or.inl (by simp [htpos]))).comp_ofReal
          refine (hd.neg.div_const z).congr_deriv ?_
          have hexp : -z - 1 = -(z + 1) := by ring
          rw [hexp]; field_simp [hz0]
        have hcont_pow : IntervalIntegrable (fun t : ℝ => (t : ℂ) ^ (-(z + 1))) volume
            ((n + 1 : ℕ) : ℝ) ((n + 2 : ℕ) : ℝ) := by
          refine ContinuousOn.intervalIntegrable fun t ht => ?_
          rw [𝓊 (by exact_mod_cast (by omega : n + 1 ≤ n + 2))] at ht
          have htpos : 0 < t := lt_of_lt_of_le (by positivity) ht.1
          exact (𝒧 t _ (Or.inr htpos.ne')).continuousWithinAt
        rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hint_pow hcont_pow]
        simp only [𝒶]
        ring
      simp_rw [hterm]
      -- Telescoping sum ∑_{n=0}^∞ (n+1) * ((n+1)^(-z) - (n+2)^(-z)) = ∑_{n=1}^∞ n^(-z) = ζ(z)
      have hsumm_z : Summable (fun n : ℕ => ((n + 1 : ℕ) : ℂ) ^ (-z)) := by
        refine Summable.of_norm_bounded (g := fun n : ℕ => ((n + 1 : ℕ) : ℝ) ^ (-z.re))
          ((ŀ.mpr (by linarith : -z.re < -1)).comp_injective 𝖇)
          fun n => by
            rw [← 𝒶, 𝒤 (by positivity), neg_re]
      have hlim : Tendsto (fun N : ℕ => ∑ n ∈ 𝒦 N,
          ((n + 1 : ℕ) : ℂ) * ((((n + 1 : ℕ) : ℂ) ^ (-z) - ((n + 2 : ℕ) : ℂ) ^ (-z)) / z))
          atTop (𝓝 (riemannZeta z / z)) := by
        have hpart : ∀ N : ℕ, ∑ n ∈ 𝒦 N,
            ((n + 1 : ℕ) : ℂ) * ((((n + 1 : ℕ) : ℂ) ^ (-z) - ((n + 2 : ℕ) : ℂ) ^ (-z)) / z) =
            ((∑ n ∈ 𝒦 N, ((n + 1 : ℕ) : ℂ) ^ (-z)) -
              (N : ℂ) * ((N + 1 : ℕ) : ℂ) ^ (-z)) / z := fun N => by
          induction N with
          | zero => simp
          | succ N ih =>
            rw [𝓏, 𝓏, ih]
            push_cast; field_simp [hz0]; ring
        simp_rw [hpart]
        have hsum_lim : Tendsto (fun N : ℕ => ∑ n ∈ 𝒦 N, ((n + 1 : ℕ) : ℂ) ^ (-z))
            atTop (𝓝 (riemannZeta z)) := by
          have h1 := hsumm_z.hasSum.tendsto_sum_nat
          have h2 : ∑' n : ℕ, ((n + 1 : ℕ) : ℂ) ^ (-z) = riemannZeta z := by
            rw [zeta_eq_tsum_one_div_nat_add_one_cpow hz]
            refine tsum_congr fun n => ?_
            rw [𝕼, one_div]; push_cast; rfl
          rwa [h2] at h1
        have hbd_lim : Tendsto (fun N : ℕ => (N : ℂ) * ((N + 1 : ℕ) : ℂ) ^ (-z)) atTop (𝓝 0) := by
          refine squeeze_zero_norm (a := fun N : ℕ => ((N + 1 : ℕ) : ℝ) ^ (1 - z.re)) (fun N => ?_) ?_
          · rw [norm_mul, 𝓙, ← 𝒶, 𝒤 (by positivity), neg_re]
            calc (N : ℝ) * ((N + 1 : ℕ) : ℝ) ^ (-z.re)
                ≤ ((N + 1 : ℕ) : ℝ) * ((N + 1 : ℕ) : ℝ) ^ (-z.re) :=
                  mul_le_mul_of_nonneg_right (by exact_mod_cast 𝕖 N) (𝒴 (by positivity) _)
              _ = ((N + 1 : ℕ) : ℝ) ^ (1 - z.re) := by
                  rw [sub_eq_add_neg, 𝓨 (by positivity), 𝔌]
          · have h1 : Tendsto (fun x : ℝ => x ^ (-(z.re - 1))) atTop (𝓝 0) :=
              tendsto_rpow_neg_atTop (by linarith)
            have h2 := h1.comp (tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1))
            refine h2.congr fun N => ?_
            simp only [𝔷]; congr 1; ring
        simpa using (hsum_lim.sub hbd_lim).div_const z
      have hsumm_term : Summable (fun n : ℕ =>
          ((n + 1 : ℕ) : ℂ) * ((((n + 1 : ℕ) : ℂ) ^ (-z) - ((n + 2 : ℕ) : ℂ) ^ (-z)) / z)) := by
        have := (hunion.symm ▸ hint_fl)
        have h1 := hasSum_integral_iUnion (fun _ => measurableSet_Ioc) hdisj this
        simpa only [hterm] using h1.summable
      exact tendsto_nhds_unique hsumm_term.hasSum.tendsto_sum_nat hlim
    have hsub_int : ∫ t in Set.Ioi (1 : ℝ), (((t - (⌊t⌋₊ : ℝ) : ℝ) : ℂ) * (t : ℂ) ^ (-(z + 1))) =
        (z - 1)⁻¹ - riemannZeta z / z := by
      have hfun : (fun t : ℝ => (((t - (⌊t⌋₊ : ℝ) : ℝ) : ℂ) * (t : ℂ) ^ (-(z + 1)))) =
          (fun t : ℝ => (t : ℂ) * (t : ℂ) ^ (-(z + 1)) - ((⌊t⌋₊ : ℝ) : ℂ) * (t : ℂ) ^ (-(z + 1))) := by
        ext t; push_cast; ring
      rw [hfun, integral_sub hint_t hint_fl, hInt_t, hInt_fl]
    dsimp [F]
    rw [hsub_int, zetaReg_of_ne_one hz1]
    field_simp [hz0, hzsub]
    ring
  have hopen : IsOpen {z : ℂ | 0 < z.re} := continuous_re.isOpen_preimage _ isOpen_Ioi
  have hconn : IsPreconnected {z : ℂ | 0 < z.re} := (convex_halfSpace_re_gt 0).isPreconnected
  have hev : zetaReg =ᶠ[𝓝 (2 : ℂ)] F := by
    filter_upwards [(continuous_re.isOpen_preimage _ isOpen_Ioi).mem_nhds (by simp : (1 : ℝ) < (2 : ℂ).re)] with z hz
    exact heq_gt1 z hz
  exact (zetaReg_differentiable.differentiableOn.analyticOnNhd hopen).eqOn_of_preconnected_of_eventuallyEq
    (hF_diff.analyticOnNhd hopen) hconn (by simp : (0 : ℝ) < (2 : ℂ).re) hev hs

lemma norm_zetaReg_le_of_half_le_re :
    ∃ C : ℝ, 0 < C ∧ ∀ s : ℂ, 1 / 2 ≤ s.re → ‖zetaReg s‖ ≤ C * (1 + ‖s‖) ^ 2 := by
  refine ⟨4, by norm_num, fun s hs => ?_⟩
  rw [zetaReg_euler_maclaurin (by linarith)]
  have hint_norm : ‖∫ t in Set.Ioi (1 : ℝ), (((t - (⌊t⌋₊ : ℝ) : ℝ) : ℂ) * (t : ℂ) ^ (-(s + 1)))‖ ≤ 2 := by
    have hdom : IntegrableOn (fun t : ℝ => t ^ (-(3 / 2 : ℝ))) (Set.Ioi (1 : ℝ)) :=
      integrableOn_Ioi_rpow_of_lt (by norm_num) zero_lt_one
    calc ‖∫ t in Set.Ioi (1 : ℝ), (((t - (⌊t⌋₊ : ℝ) : ℝ) : ℂ) * (t : ℂ) ^ (-(s + 1)))‖
        ≤ ∫ t in Set.Ioi (1 : ℝ), ‖(((t - (⌊t⌋₊ : ℝ) : ℝ) : ℂ) * (t : ℂ) ^ (-(s + 1)))‖ :=
          norm_integral_le_integral_norm _
      _ ≤ ∫ t in Set.Ioi (1 : ℝ), t ^ (-(3 / 2 : ℝ)) := by
          refine setIntegral_mono_on ?_ hdom measurableSet_Ioi fun t ht => ?_
          · refine hdom.mono' ?_ ?_
            · have hmeas_fl : Measurable (fun t : ℝ => (⌊t⌋₊ : ℝ)) :=
                (measurable_of_countable (𝖝 : ℕ → ℝ)).comp 𝕀
              exact (((𝒣.measurable.comp (measurable_id.sub hmeas_fl)).aestronglyMeasurable).mul
                (ContinuousOn.aestronglyMeasurable
                  (fun t ht => (𝒧 t _ (Or.inr (by linarith [𝒽.mp ht]))).continuousWithinAt)
                  measurableSet_Ioi)).norm
            · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
              have ht1 : 1 < t := ht
              have htpos : 0 < t := zero_lt_one.trans ht1
              rw [𝒢 (norm_nonneg _), norm_mul, 𝒡, 𝒢 (sub_nonneg.mpr (𝔣 htpos.le)), 𝒤 htpos, neg_re, add_re, one_re]
              have hb : t - (⌊t⌋₊ : ℝ) ≤ 1 := by linarith [𝔜 t]
              calc (t - ↑⌊t⌋₊) * t ^ (-(s.re + 1))
                  ≤ 1 * t ^ (-(3 / 2 : ℝ)) :=
                    mul_le_mul hb (𝒼 ht1.le (by linarith))
                      (𝒴 htpos.le _) zero_le_one
                _ = t ^ (-(3 / 2 : ℝ)) := one_mul _
          · have ht1 : 1 < t := ht
            have htpos : 0 < t := zero_lt_one.trans ht1
            rw [norm_mul, 𝒡, 𝒢 (sub_nonneg.mpr (𝔣 htpos.le)), 𝒤 htpos, neg_re, add_re, one_re]
            have hb : t - (⌊t⌋₊ : ℝ) ≤ 1 := by linarith [𝔜 t]
            calc (t - ↑⌊t⌋₊) * t ^ (-(s.re + 1))
                ≤ 1 * t ^ (-(3 / 2 : ℝ)) :=
                  mul_le_mul hb (𝒼 ht1.le (by linarith))
                    (𝒴 htpos.le _) zero_le_one
              _ = t ^ (-(3 / 2 : ℝ)) := one_mul _
      _ = 2 := by
          rw [integral_Ioi_rpow_of_lt (by norm_num) zero_lt_one]
          norm_num
  have hs1 : ‖s - 1‖ ≤ 1 + ‖s‖ := by
    calc ‖s - 1‖ ≤ ‖s‖ + ‖(1 : ℂ)‖ := norm_sub_le s 1
      _ = 1 + ‖s‖ := by simp [add_comm]
  calc ‖s - s * (s - 1) * ∫ t in Set.Ioi (1 : ℝ), (((t - (⌊t⌋₊ : ℝ) : ℝ) : ℂ) * (t : ℂ) ^ (-(s + 1)))‖
      ≤ ‖s‖ + ‖s * (s - 1) * ∫ t in Set.Ioi (1 : ℝ), (((t - (⌊t⌋₊ : ℝ) : ℝ) : ℂ) * (t : ℂ) ^ (-(s + 1)))‖ :=
        norm_sub_le _ _
    _ = ‖s‖ + ‖s‖ * ‖s - 1‖ * ‖∫ t in Set.Ioi (1 : ℝ), (((t - (⌊t⌋₊ : ℝ) : ℝ) : ℂ) * (t : ℂ) ^ (-(s + 1)))‖ := by
        rw [norm_mul, norm_mul]
    _ ≤ ‖s‖ + ‖s‖ * (1 + ‖s‖) * 2 := by
        gcongr
    _ ≤ 4 * (1 + ‖s‖) ^ 2 := by
        nlinarith [norm_nonneg s]

lemma xiZeta_real_lower_bound (m : ℕ) (hm : 1 ≤ m) :
    Real.pi ^ (-(2 * m + 1 : ℤ)) * (m : ℝ) ^ m ≤ ‖xiZeta ((4 * m + 2 : ℕ) : ℂ)‖ := by
  have hsre : (0 : ℝ) < ((4 * m + 2 : ℕ) : ℂ).re := by simp; positivity
  rw [xiZeta_eq_mul_zetaReg_mul_gammaℝ hsre, Complex.Gammaℝ_def, norm_mul, norm_mul, norm_mul]
  obtain ⟨r, hrpos, hreq, hrge⟩ := zetaReg_real_pos (σ := (4 * m + 2 : ℕ)) (by positivity)
  have h1 : (1 : ℝ) ≤ ‖((4 * m + 2 : ℕ) : ℂ)‖ := by
    rw [𝓙]; exact_mod_cast (by omega : 1 ≤ 4 * m + 2)
  have h2 : (1 : ℝ) ≤ ‖zetaReg ((4 * m + 2 : ℕ) : ℂ)‖ := by
    have hreq' : zetaReg ((4 * m + 2 : ℕ) : ℂ) = (r : ℂ) := by simpa using hreq
    rw [hreq', 𝒡, 𝒢 hrpos.le]
    have hgt1 : (1 : ℝ) < ((4 * m + 2 : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 < 4 * m + 2)
    have hge := hrge hgt1
    have : (2 : ℝ) ≤ ((4 * m + 2 : ℕ) : ℝ) := by exact_mod_cast (by omega : 2 ≤ 4 * m + 2)
    linarith
  have hpi : ‖(Real.pi : ℂ) ^ (-(((4 * m + 2 : ℕ) : ℂ)) / 2)‖ = Real.pi ^ (-(2 * m + 1 : ℤ)) := by
    rw [𝒤 𝒾]
    have hexp : (-(((4 * m + 2 : ℕ) : ℂ)) / 2).re = ((-(2 * m + 1 : ℤ) : ℤ) : ℝ) := by
      simp only [div_ofNat_re, neg_re, natCast_re]
      push_cast; ring
    rw [hexp, Real.rpow_intCast]
  have hgam : ‖𝒨 (((4 * m + 2 : ℕ) : ℂ) / 2)‖ = ((2 * m)! : ℝ) := by
    have hdiv : (((4 * m + 2 : ℕ) : ℂ) / 2) = (((2 * m : ℕ) : ℂ) + 1) := by
      push_cast; ring
    rw [hdiv, Ĥ, 𝓙]
  have hfac : (m : ℝ) ^ m ≤ ((2 * m)! : ℝ) := by
    have hnat : m ^ m ≤ (2 * m)! := by
      have hprod : m ^ m = ∏ _k ∈ 𝒦 m, m := by simp
      have hle : ∏ k ∈ 𝒦 m, m ≤ ∏ k ∈ 𝒦 m, (m + 1 + k) := 𝓡 (fun _ _ => Nat.zero_le _) (fun k _ => by omega)
      have hfac_eq : (2 * m)! = m ! * ∏ k ∈ 𝒦 m, (m + 1 + k) := by
        have hgen : ∀ j : ℕ, (m + j)! = m ! * ∏ k ∈ 𝒦 j, (m + 1 + k) := fun j => by
          induction j with
          | zero => simp
          | succ j ih =>
            rw [show m + (j + 1) = (m + j) + 1 by omega, 𝖈, ih, ī]
            ring
        simpa [two_mul] using hgen m
      rw [hprod, hfac_eq]
      exact le_trans hle (Nat.le_mul_of_pos_left _ (𝔕 m))
    exact_mod_cast hnat
  rw [hpi, hgam]
  have h12 : (1 : ℝ) ≤ ‖((4 * m + 2 : ℕ) : ℂ)‖ * ‖zetaReg ((4 * m + 2 : ℕ) : ℂ)‖ := by nlinarith
  have hpi_nn : 0 ≤ Real.pi ^ (-(2 * m + 1 : ℤ)) := zpow_nonneg 𝒾.le _
  calc Real.pi ^ (-(2 * m + 1 : ℤ)) * (m : ℝ) ^ m
      ≤ 1 * (Real.pi ^ (-(2 * m + 1 : ℤ)) * ((2 * m)! : ℝ)) := by
        rw [one_mul]; exact mul_le_mul_of_nonneg_left hfac hpi_nn
    _ ≤ (‖((4 * m + 2 : ℕ) : ℂ)‖ * ‖zetaReg ((4 * m + 2 : ℕ) : ℂ)‖) *
          (Real.pi ^ (-(2 * m + 1 : ℤ)) * ((2 * m)! : ℝ)) :=
        mul_le_mul_of_nonneg_right h12 (by positivity)


noncomputable def HfunUpper (B0 : ℝ) (t : ℝ) : ℝ :=
  B0 * 𝒥 t - (piWeight t - Real.logIntegral t)

lemma aestronglyMeasurable_HfunUpper (B0 : ℝ) {N : ℕ} (hN : 3 ≤ N) :
    AEStronglyMeasurable (HfunUpper B0) (volume.restrict (Set.Ioi (N : ℝ))) := by
  have hsub : Set.Ioi (N : ℝ) ⊆ Set.Ioi (1 : ℝ) := 𝓆 (by exact_mod_cast (by omega : 1 ≤ N))
  have hli : AEStronglyMeasurable Real.logIntegral (volume.restrict (Set.Ioi (N : ℝ))) :=
    (continuousOn_logIntegral_Ioi.mono hsub).aestronglyMeasurable measurableSet_Ioi
  have hsq : AEStronglyMeasurable (fun t : ℝ => B0 * 𝒥 t) (volume.restrict (Set.Ioi (N : ℝ))) :=
    (continuous_const.mul Real.continuous_sqrt).aestronglyMeasurable
  exact hsq.sub (measurable_piWeight.aestronglyMeasurable.sub hli)

lemma abs_HfunUpper_le {B0 : ℝ} (hB0 : 1 ≤ B0) {t : ℝ} (ht : 2 ≤ t) :
    |HfunUpper B0 t| ≤ (B0 + |Real.logIntegralTwo| + 3) * t := by
  have h1 := abs_piWeight_le (by linarith : 0 ≤ t)
  have h2 := abs_logIntegral_le ht
  have hsq : 𝒥 t ≤ t := by
    have : 𝒥 t ≤ 𝒥 (t * t) := 𝕐 (by nlinarith)
    rwa [𝕽 (by linarith)] at this
  have hsq_nn : 0 ≤ 𝒥 t := 𝓚 t
  dsimp [HfunUpper]
  calc |B0 * 𝒥 t - (piWeight t - Real.logIntegral t)|
      ≤ |B0 * 𝒥 t| + |piWeight t - Real.logIntegral t| := abs_sub _ _
    _ ≤ B0 * 𝒥 t + (|piWeight t| + |Real.logIntegral t|) := by
        rw [abs_of_nonneg (mul_nonneg (by linarith) hsq_nn)]
        gcongr; exact abs_sub _ _
    _ ≤ B0 * t + (t + (|Real.logIntegralTwo| + 2) * t) := by
        have : B0 * 𝒥 t ≤ B0 * t := mul_le_mul_of_nonneg_left hsq (by linarith)
        linarith
    _ = (B0 + |Real.logIntegralTwo| + 3) * t := by ring

noncomputable def gDerivUpper (B0 : ℝ) (N : ℕ) (k : ℕ) (s : ℂ) : ℂ :=
  (-1 : ℂ) ^ k * ∫ t in Set.Ioi (N : ℝ),
    (HfunUpper B0 t : ℂ) * ((𝒞 t : ℂ) ^ k) * (t : ℂ) ^ (-(s + 1))

lemma integrableOn_HfunUpper_log_pow {B0 : ℝ} (hB0 : 1 ≤ B0) {N : ℕ} (hN : 3 ≤ N) (k : ℕ)
    {σ : ℝ} (hσ : 1 < σ) :
    IntegrableOn (fun t : ℝ => |HfunUpper B0 t| * (𝒞 t) ^ k * t ^ (-(σ + 1)))
      (Set.Ioi (N : ℝ)) := by
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
  have hN2 : (2 : ℝ) ≤ (N : ℝ) := by exact_mod_cast (show 2 ≤ N by omega)
  set δ := (σ - 1) / 2
  have hδ : 0 < δ := by positivity
  have hmeas : AEStronglyMeasurable (fun t : ℝ => |HfunUpper B0 t| * (𝒞 t) ^ k * t ^ (-(σ + 1)))
      (volume.restrict (Set.Ioi (N : ℝ))) :=
    ((continuous_abs.comp_aestronglyMeasurable (aestronglyMeasurable_HfunUpper B0 hN)).mul
      (𝓱.pow_const k).aestronglyMeasurable).mul
      (measurable_id.pow_const _).aestronglyMeasurable
  let C : ℝ := (B0 + |Real.logIntegralTwo| + 3) * ((k : ℝ) / δ) ^ k
  have hint : IntegrableOn (fun t : ℝ => C * t ^ (-(1 + δ))) (Set.Ioi (N : ℝ)) :=
    (integrableOn_Ioi_rpow_of_lt (by linarith) hNpos).const_mul C
  refine hint.mono' hmeas ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
  have ht2 : 2 ≤ t := le_trans hN2 ht.le
  have ht1 : 1 < t := by linarith
  have htpos : 0 < t := zero_lt_one.trans ht1
  have hlog_nn : 0 ≤ 𝒞 t := 𝒺 ht1.le
  have hpow_le : (𝒞 t) ^ k ≤ ((k : ℝ) / δ) ^ k * t ^ δ := by
    by_cases hk0 : k = 0
    · subst hk0; simp [Real.one_le_rpow ht1.le hδ.le]
    · have hkpos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hk0
      have h2 : 𝒞 t ≤ ((k : ℝ) / δ) * t ^ (δ / (k : ℝ)) := by
        have h1 := 𝓧 ((δ / (k                   : ℝ)) * 𝒞 t)
        have hexp : 𝒠 ((δ / (k : ℝ)) * 𝒞 t) = t ^ (δ / (k : ℝ)) := by
          rw [𝔃 htpos, mul_comm]
        have h3 : (δ / (k : ℝ)) * 𝒞 t ≤ t ^ (δ / (k : ℝ)) := by linarith
        have h4 := mul_le_mul_of_nonneg_left h3 (by positivity : 0 ≤ (k : ℝ) / δ)
        have hsimp : ((k : ℝ) / δ) * ((δ / (k : ℝ)) * 𝒞 t) = 𝒞 t := by
          field_simp [hδ.ne', hkpos.ne']
        linarith
      calc (𝒞 t) ^ k
          ≤ (((k : ℝ) / δ) * t ^ (δ / (k : ℝ))) ^ k := pow_le_pow_left₀ hlog_nn h2 k
        _ = ((k : ℝ) / δ) ^ k * (t ^ (δ / (k : ℝ))) ^ k := mul_pow _ _ _
        _ = ((k : ℝ) / δ) ^ k * t ^ δ := by
            congr 1; rw [← 𝔩, ← 𝕤 htpos.le]
            congr 1; field_simp [hkpos.ne']
  rw [𝒢 (mul_nonneg (mul_nonneg (abs_nonneg _) (pow_nonneg hlog_nn k)) (𝒴 htpos.le _))]
  calc |HfunUpper B0 t| * (𝒞 t) ^ k * t ^ (-(σ + 1))
      ≤ ((B0 + |Real.logIntegralTwo| + 3) * t) * (((k : ℝ) / δ) ^ k * t ^ δ) * t ^ (-(σ + 1)) := by
        refine mul_le_mul_of_nonneg_right
          (mul_le_mul (abs_HfunUpper_le hB0 ht2) hpow_le (pow_nonneg hlog_nn k) (by positivity))
          (𝒴 htpos.le _)
    _ = C * (t ^ (1 : ℝ) * t ^ δ * t ^ (-(σ + 1))) := by dsimp [C]; rw [𝔌]; ring
    _ = C * t ^ (-(1 + δ)) := by
        congr 1; rw [← 𝓨 htpos, ← 𝓨 htpos]
        congr 1; dsimp [δ]; ring

lemma hasDerivAt_gDerivUpper {B0 : ℝ} (hB0 : 1 ≤ B0) {N : ℕ} (hN : 3 ≤ N) (k : ℕ)
    {s₀ : ℂ} (hs₀ : 1 < s₀.re) :
    HasDerivAt (gDerivUpper B0 N k) (gDerivUpper B0 N (k + 1) s₀) s₀ := by
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
  set δ := (s₀.re - 1) / 2 with hδ_def
  have hδ : 0 < δ := by positivity
  let μ := volume.restrict (Set.Ioi (N : ℝ))
  let F : ℂ → ℝ → ℂ := fun s t => (HfunUpper B0 t : ℂ) * ((𝒞 t : ℂ) ^ k) * (t : ℂ) ^ (-(s + 1))
  let F' : ℂ → ℝ → ℂ := fun s t =>
    -((HfunUpper B0 t : ℂ) * ((𝒞 t : ℂ) ^ (k + 1)) * (t : ℂ) ^ (-(s + 1)))
  have hF_meas : ∀ s : ℂ, AEStronglyMeasurable (F s) μ := fun s =>
    (((𝒣.comp_aestronglyMeasurable (aestronglyMeasurable_HfunUpper B0 hN)).mul
      ((𝒣.measurable.comp 𝓱).pow_const k).aestronglyMeasurable).mul
      (ContinuousOn.aestronglyMeasurable
        (fun t ht => (𝒧 t _ (Or.inr (ne_of_gt (lt_trans hNpos ht)))).continuousWithinAt)
        measurableSet_Ioi))
  have hF'_meas : AEStronglyMeasurable (F' s₀) μ :=
    ((((𝒣.comp_aestronglyMeasurable (aestronglyMeasurable_HfunUpper B0 hN)).mul
      ((𝒣.measurable.comp 𝓱).pow_const (k + 1)).aestronglyMeasurable).mul
      (ContinuousOn.aestronglyMeasurable
        (fun t ht => (𝒧 t _ (Or.inr (ne_of_gt (lt_trans hNpos ht)))).continuousWithinAt)
        measurableSet_Ioi))).neg
  have hF_int : Integrable (F s₀) μ := by
    refine (integrableOn_HfunUpper_log_pow hB0 hN k hs₀).mono' (hF_meas s₀) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    have htpos : 0 < t := lt_trans hNpos ht
    have ht1 : 1 < t := lt_of_le_of_lt (by exact_mod_cast (show 1 ≤ N by omega)) ht
    dsimp [F]
    rw [norm_mul, norm_mul, 𝒡, 𝒬, norm_pow, 𝒡, 𝒢 (𝒺 ht1.le), 𝒤 htpos, neg_re, add_re, one_re]
  have hbound_int : Integrable (fun t : ℝ => |HfunUpper B0 t| * (𝒞 t) ^ (k + 1) * t ^ (-(1 + δ + 1))) μ :=
    integrableOn_HfunUpper_log_pow hB0 hN (k + 1) (by linarith)
  have hdiff := (hasDerivAt_integral_of_dominated_loc_of_deriv_le (F := F) (F' := F')
    (bound := fun t => |HfunUpper B0 t| * (𝒞 t) ^ (k + 1) * t ^ (-(1 + δ + 1)))
    (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self hδ))
    (Eventually.of_forall hF_meas) hF_int hF'_meas
    (by
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht s hs
      have htpos : 0 < t := lt_trans hNpos ht
      have ht1 : 1 < t := lt_of_le_of_lt (by exact_mod_cast (show 1 ≤ N by omega)) ht
      have hsre : 1 + δ ≤ s.re := by
        have h1 := 𝒪 (s - s₀)
        simp only [𝓄] at h1
        have h2 : ‖s - s₀‖ < δ := by simpa [Metric.mem_ball, dist_eq_norm] using hs
        linarith [(abs_lt.mp (lt_of_le_of_lt h1 h2)).1, hδ_def]
      dsimp [F']
      rw [norm_neg, norm_mul, norm_mul, 𝒡, 𝒬, norm_pow, 𝒡, 𝒢 (𝒺 ht1.le), 𝒤 htpos, neg_re, add_re, one_re]
      have hlog_nn : 0 ≤ 𝒞 t := 𝒺 ht1.le
      exact mul_le_mul_of_nonneg_left (𝒼 ht1.le (by linarith)) (by positivity))
    hbound_int
    (by
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht s _
      have htpos : 0 < t := lt_trans hNpos ht
      dsimp [F, F']
      have h1 : HasDerivAt (fun z : ℂ => (t : ℂ) ^ (-(z + 1)))
          ((t : ℂ) ^ (-(s + 1)) * 𝓌 (t : ℂ) * (-1)) s :=
        ((hasDerivAt_id s).add_const 1).neg.const_cpow (Or.inl (𝒭.mpr htpos.ne'))
      have h2 := h1.const_mul ((HfunUpper B0 t : ℂ) * ((𝒞 t : ℂ) ^ k))
      refine h2.congr_deriv ?_
      rw [← 𝓩 htpos.le, pow_succ]; ring)).2
  have hmul := hdiff.const_mul ((-1 : ℂ) ^ k)
  refine hmul.congr_deriv ?_
  dsimp [gDerivUpper, F']
  rw [integral_neg, pow_succ]; ring

lemma iteratedDeriv_gDerivUpper_zero {B0 : ℝ} (hB0 : 1 ≤ B0) {N : ℕ} (hN : 3 ≤ N) (k : ℕ) :
    ∀ s : ℂ, 1 < s.re → iteratedDeriv k (gDerivUpper B0 N 0) s = gDerivUpper B0 N k s := by
  induction k with
  | zero => intro s _; simp [iteratedDeriv_zero]
  | succ k ih =>
    intro s hs
    rw [iteratedDeriv_succ]
    have hev : iteratedDeriv k (gDerivUpper B0 N 0) =ᶠ[𝓝 s] gDerivUpper B0 N k := 𝒩 ((continuous_re.isOpen_preimage _ isOpen_Ioi).mem_nhds hs) ih
    rw [hev.deriv_eq]
    exact (hasDerivAt_gDerivUpper hB0 hN k hs).deriv

lemma differentiableOn_g0Upper_of_integrableOn {B0 : ℝ} {N : ℕ} (hN : 3 ≤ N) {σ₁ : ℝ}
    (hH_nn : ∀ t ∈ Set.Ioi (N : ℝ), 0 ≤ HfunUpper B0 t)
    (hInt : IntegrableOn (fun t : ℝ => HfunUpper B0 t * t ^ (-σ₁ - 1)) (Set.Ioi (N : ℝ))) :
    DifferentiableOn ℂ (gDerivUpper B0 N 0) {s : ℂ | σ₁ < s.re} := by
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
  intro s₀ hs₀
  set δ := (s₀.re - σ₁) / 2 with hδ_def
  have hδ : 0 < δ := by have : σ₁ < s₀.re := hs₀; dsimp [δ]; linarith
  let μ := volume.restrict (Set.Ioi (N : ℝ))
  let F : ℂ → ℝ → ℂ := fun s t => (HfunUpper B0 t : ℂ) * (t : ℂ) ^ (-(s + 1))
  let F' : ℂ → ℝ → ℂ := fun s t => -((HfunUpper B0 t : ℂ) * (𝒞 t : ℂ) * (t : ℂ) ^ (-(s + 1)))
  have hF_meas : ∀ s : ℂ, AEStronglyMeasurable (F s) μ := fun s =>
    (𝒣.comp_aestronglyMeasurable (aestronglyMeasurable_HfunUpper B0 hN)).mul
      (ContinuousOn.aestronglyMeasurable
        (fun t ht => (𝒧 t _ (Or.inr (ne_of_gt (lt_trans hNpos ht)))).continuousWithinAt)
        measurableSet_Ioi)
  have hF'_meas : AEStronglyMeasurable (F' s₀) μ :=
    (((𝒣.comp_aestronglyMeasurable (aestronglyMeasurable_HfunUpper B0 hN)).mul
      (𝒣.measurable.comp 𝓱).aestronglyMeasurable).mul
      (ContinuousOn.aestronglyMeasurable
        (fun t ht => (𝒧 t _ (Or.inr (ne_of_gt (lt_trans hNpos ht)))).continuousWithinAt)
        measurableSet_Ioi)).neg
  have hF_int : Integrable (F s₀) μ := by
    refine hInt.mono' (hF_meas s₀) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    have htpos : 0 < t := lt_trans hNpos ht
    have ht1 : 1 < t := lt_of_le_of_lt (by exact_mod_cast (show 1 ≤ N by omega)) ht
    dsimp [F]
    rw [norm_mul, 𝒡, 𝒢 (hH_nn t ht), 𝒤 htpos, neg_re, add_re, one_re]
    exact mul_le_mul_of_nonneg_left (𝒼 ht1.le (by have : σ₁ < s₀.re := hs₀; linarith)) (hH_nn t ht)
  have hbound_int : Integrable (fun t : ℝ => (1 / δ) * (HfunUpper B0 t * t ^ (-σ₁ - 1))) μ :=
    hInt.const_mul (1 / δ)
  have hdiff := (hasDerivAt_integral_of_dominated_loc_of_deriv_le (F := F) (F' := F')
    (bound := fun t => (1 / δ) * (HfunUpper B0 t * t ^ (-σ₁ - 1)))
    (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self hδ))
    (Eventually.of_forall hF_meas) hF_int hF'_meas
    (by
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht s hs
      have htpos : 0 < t := lt_trans hNpos ht
      have ht1 : 1 < t := lt_of_le_of_lt (by exact_mod_cast (show 1 ≤ N by omega)) ht
      have hsre : σ₁ + δ ≤ s.re := by
        have h1 := 𝒪 (s - s₀)
        simp only [𝓄] at h1
        have h2 : ‖s - s₀‖ < δ := by simpa [Metric.mem_ball, dist_eq_norm] using hs
        linarith [(abs_lt.mp (lt_of_le_of_lt h1 h2)).1, hδ_def]
      have hlog_le : 𝒞 t ≤ (1 / δ) * t ^ δ := by
        have h1 := 𝓧 (δ * 𝒞 t)
        have hexp : 𝒠 (δ * 𝒞 t) = t ^ δ := by rw [𝔃 htpos, mul_comm]
        have h3 : δ * 𝒞 t ≤ t ^ δ := by linarith
        have h4 := mul_le_mul_of_nonneg_left h3 (by positivity : 0 ≤ 1 / δ)
        have hsimp : (1 / δ) * (δ * 𝒞 t) = 𝒞 t := by field_simp [hδ.ne']
        linarith
      dsimp [F']
      rw [norm_neg, norm_mul, norm_mul, 𝒡, 𝒢 (hH_nn t ht), 𝒡, 𝒢 (𝒺 ht1.le), 𝒤 htpos, neg_re, add_re, one_re]
      have hlog_nn : 0 ≤ 𝒞 t := 𝒺 ht1.le
      have hH_nn' : 0 ≤ HfunUpper B0 t := hH_nn t ht
      calc HfunUpper B0 t * 𝒞 t * t ^ (-(s.re + 1))
          ≤ HfunUpper B0 t * ((1 / δ) * t ^ δ) * t ^ (-(σ₁ + δ + 1)) := by
            refine mul_le_mul (mul_le_mul_of_nonneg_left hlog_le hH_nn')
              (𝒼 ht1.le (by linarith))
              (𝒴 htpos.le _) (by positivity)
        _ = (1 / δ) * (HfunUpper B0 t * (t ^ δ * t ^ (-(σ₁ + δ + 1)))) := by ring
        _ = (1 / δ) * (HfunUpper B0 t * t ^ (-σ₁ - 1)) := by
            congr 2; rw [← 𝓨 htpos]; congr 1; ring)
    hbound_int
    (by
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht s _
      have htpos : 0 < t := lt_trans hNpos ht
      dsimp [F, F']
      have h1 : HasDerivAt (fun z : ℂ => (t : ℂ) ^ (-(z + 1)))
          ((t : ℂ) ^ (-(s + 1)) * 𝓌 (t : ℂ) * (-1)) s :=
        ((hasDerivAt_id s).add_const 1).neg.const_cpow (Or.inl (𝒭.mpr htpos.ne'))
      have h2 := h1.const_mul (HfunUpper B0 t : ℂ)
      refine h2.congr_deriv ?_
      rw [← 𝓩 htpos.le]; ring)).2
  have heq : gDerivUpper B0 N 0 = fun s => ∫ t in Set.Ioi (N : ℝ), F s t := by
    ext s; simp [gDerivUpper, F]
  rw [heq]
  exact hdiff.differentiableAt.differentiableWithinAt

/-- Mellin transform of `√t` on `(N, ∞)` for `1 / 2 < s.re`. -/
lemma integral_Ioi_sqrt_cpow {N : ℕ} (hN : 1 ≤ N) {s : ℂ} (hs : 1 / 2 < s.re) :
    ∫ t in Set.Ioi (N : ℝ), (𝒥 t : ℂ) * (t : ℂ) ^ (-(s + 1)) =
      (N : ℂ) ^ ((1 / 2 : ℂ) - s) / (s - 1 / 2) := by
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
  have hfun : ∀ t ∈ Set.Ioi (N : ℝ),
      (𝒥 t : ℂ) * (t : ℂ) ^ (-(s + 1)) = (t : ℂ) ^ (-(s + 1 / 2)) := by
    intro t ht
    have htpos : 0 < t := lt_trans hNpos ht
    rw [𝓾, 𝓬 htpos.le]
    push_cast
    rw [← 𝔗 _ _ (𝒭.mpr htpos.ne')]
    congr 1; ring
  rw [setIntegral_congr_fun measurableSet_Ioi hfun]
  have hlt : (-(s + 1 / 2)).re < -1 := by
    simp only [neg_re, add_re, div_ofNat_re, one_re, ofReal_re]
    linarith
  rw [integral_Ioi_cpow_of_lt hlt hNpos]
  have hexp : -(s + 1 / 2) + 1 = (1 / 2 : ℂ) - s := by ring
  have hden : -(s + 1 / 2) + 1 = -(s - 1 / 2) := by ring
  rw [hexp, 𝒶]
  calc -((N : ℂ) ^ ((1 / 2 : ℂ) - s)) / ((1 / 2 : ℂ) - s)
      = -((N : ℂ) ^ ((1 / 2 : ℂ) - s)) / (-(s - 1 / 2)) := by congr 1; ring
    _ = (N : ℂ) ^ ((1 / 2 : ℂ) - s) / (s - 1 / 2) := by rw [div_neg]; ring

set_option maxHeartbeats 800000 in
/-- Part A: Landau's one-sided singularity argument forces `zetaReg s ≠ 0` on `Re s > 1/2`. -/
theorem landau_zero_free_upper {B0 : ℝ} (hB0 : 1 ≤ B0)
    (hup : ∀ᶠ x : ℝ in atTop, piWeight x - Real.logIntegral x ≤ B0 * (𝒥 x / 𝒞 x)) :
    ∀ s : ℂ, 1 / 2 < s.re → zetaReg s ≠ 0 := by
  classical
  obtain ⟨X, hX⟩ := 𝓰.mp hup
  let N : ℕ := max ⌈X⌉₊ 3
  have hN3 : 3 ≤ N := le_max_right _ _
  have hN1 : 1 ≤ N := by omega
  have hNpos : 0 < N := by omega
  have hlog3 : (1 : ℝ) < 𝒞 3 := by
    have h1 : 𝒠 1 < 3 := by linarith [𝔥]
    simpa [𝔆] using 𝕘 (𝒰 1) h1
  have hH_nonneg : ∀ t ∈ Set.Ioi (N : ℝ), 0 ≤ HfunUpper B0 t := by
    intro t ht
    have htN : (N : ℝ) ≤ t := ht.le
    have htX : X ≤ t := le_trans (𝓸 X) (le_trans (by exact_mod_cast le_max_left ⌈X⌉₊ 3) htN)
    have ht3 : (3 : ℝ) ≤ t := le_trans (by exact_mod_cast hN3) htN
    have hlogt : 1 < 𝒞 t := lt_of_lt_of_le hlog3 (𝓍 (by norm_num) ht3)
    have h1 := hX t htX
    have h2 : 𝒥 t / 𝒞 t ≤ 𝒥 t :=
      div_le_self (𝓚 t) hlogt.le
    have h3 : B0 * (𝒥 t / 𝒞 t) ≤ B0 * 𝒥 t :=
      mul_le_mul_of_nonneg_left h2 (by linarith)
    dsimp [HfunUpper]; linarith
  -- Finite-interval Mellin piece P(s) (entire) and logIntegral entire piece Eli(s)
  let P : ℂ → ℂ := fun s =>
    ∑ m ∈ 𝓅 1 N, (piWeight m : ℂ) * ((m : ℂ) ^ (-s) - ((m + 1 : ℕ) : ℂ) ^ (-s))
  have hP_diff : Differentiable ℂ P := by
    refine Differentiable.fun_sum fun m hm => ?_
    have hmpos : 0 < (m : ℝ) := by exact_mod_cast (𝔡.mp hm).1
    exact (differentiable_const _).mul
      (((differentiable_const _).cpow differentiable_id.neg (fun _ => Or.inl (by simp [hmpos]))).sub
        ((differentiable_const _).cpow differentiable_id.neg (fun _ => Or.inl (by simp; positivity))))
  obtain ⟨Eli, hEli_diff, hEli_eq⟩ := exists_entire_logIntegral_mellin N hN3
  -- Q(s) = B0 * s / (s - 1/2) * N^(1/2 - s) + P(s) + Eli(s), holomorphic on {s | 1/2 < s.re}
  let Q : ℂ → ℂ := fun s =>
    (B0 : ℂ) * s / (s - 1 / 2) * (N : ℂ) ^ ((1 / 2 : ℂ) - s) + P s + Eli s
  have hQ_diff : DifferentiableOn ℂ Q {s : ℂ | 1 / 2 < s.re} := by
    intro s hs
    have hsre : 1 / 2 < s.re := hs
    have hsne : s - 1 / 2 ≠ 0 := by
      intro h; have := congrArg 𝓃 h; simp at this; linarith
    have h1 : DifferentiableAt ℂ (fun z : ℂ => (B0 : ℂ) * z / (z - 1 / 2)) s :=
      ((differentiableAt_const _).mul differentiableAt_id).div (differentiableAt_id.sub_const _) hsne
    have h2 : DifferentiableAt ℂ (fun z : ℂ => (N : ℂ) ^ ((1 / 2 : ℂ) - z)) s :=
      (differentiableAt_const _).cpow ((differentiableAt_const _).sub differentiableAt_id)
        (Or.inl (by simp [hNpos]))
    exact (((h1.mul h2).add (hP_diff s)).add (hEli_diff s)).differentiableWithinAt
  let Ψ : ℂ → ℂ := fun s => Q s - s * gDerivUpper B0 N 0 s
  have hzeta_eq_exp_Ψ : ∀ s : ℂ, 1 < s.re → zetaReg s = 𝒝 (Ψ s) := by
    intro s hs
    have hs1 : s ≠ 1 := fun h => by rw [h] at hs; simp at hs
    have hsne_half : s - 1 / 2 ≠ 0 := by
      intro h; have := congrArg 𝓃 h; simp at this; linarith
    have hint_sq : IntegrableOn (fun t : ℝ => ((B0 : ℂ) * (𝒥 t : ℂ)) * (t : ℂ) ^ (-(s + 1))) (Set.Ioi (N : ℝ)) := by
      have h1 : IntegrableOn (fun t : ℝ => (t : ℂ) ^ (-(s + 1 / 2))) (Set.Ioi (N : ℝ)) :=
        integrableOn_Ioi_cpow_of_lt (by simp only [neg_re, add_re, div_ofNat_re, one_re]; linarith) (by positivity)
      refine IntegrableOn.congr_fun (h1.const_mul (B0 : ℂ)) (fun t ht => ?_) measurableSet_Ioi
      have htpos : 0 < t := lt_trans (by positivity) ht
      rw [mul_assoc, 𝓾, 𝓬 htpos.le]
      push_cast
      rw [← 𝔗 _ _ (𝒭.mpr htpos.ne')]
      congr 2; ring
    have hint_pi : IntegrableOn (fun t : ℝ => (piWeight t : ℂ) * (t : ℂ) ^ (-(s + 1))) (Set.Ioi (N : ℝ)) :=
      (integrableOn_piWeight_cpow hs).mono_set (𝓆 (by exact_mod_cast hN1))
    have hint_li : IntegrableOn (fun t : ℝ => (Real.logIntegral t : ℂ) * (t : ℂ) ^ (-(s + 1))) (Set.Ioi (N : ℝ)) :=
      integrableOn_logIntegral_cpow hN3 hs
    have hsplit : gDerivUpper B0 N 0 s =
        (B0 : ℂ) * ((N : ℂ) ^ ((1 / 2 : ℂ) - s) / (s - 1 / 2)) -
        ((∫ t in Set.Ioi (N : ℝ), (piWeight t : ℂ) * (t : ℂ) ^ (-(s + 1))) -
         (∫ t in Set.Ioi (N : ℝ), (Real.logIntegral t : ℂ) * (t : ℂ) ^ (-(s + 1)))) := by
      dsimp [gDerivUpper, HfunUpper]
      simp only [pow_zero, one_mul, mul_one]
      have hfun : (fun t : ℝ => ((B0 * 𝒥 t - (piWeight t - Real.logIntegral t) : ℝ) : ℂ) * (t : ℂ) ^ (-(s + 1))) =
          (fun t : ℝ => ((B0 : ℂ) * (𝒥 t : ℂ)) * (t : ℂ) ^ (-(s + 1)) -
            ((piWeight t : ℂ) * (t : ℂ) ^ (-(s + 1)) - (Real.logIntegral t : ℂ) * (t : ℂ) ^ (-(s + 1)))) := by
        ext t; push_cast; ring
      have hint_sub : IntegrableOn (fun t : ℝ => (piWeight t : ℂ) * (t : ℂ) ^ (-(s + 1)) -
          (Real.logIntegral t : ℂ) * (t : ℂ) ^ (-(s + 1))) (Set.Ioi (N : ℝ)) := hint_pi.sub hint_li
      rw [hfun, integral_sub hint_sq hint_sub, integral_sub hint_pi hint_li]
      congr 1
      have hmul_eq : (fun t : ℝ => ((B0 : ℂ) * (𝒥 t : ℂ)) * (t : ℂ) ^ (-(s + 1))) =
          (fun t : ℝ => (B0 : ℂ) * ((𝒥 t : ℂ) * (t : ℂ) ^ (-(s + 1)))) := by ext t; ring
      rw [hmul_eq, integral_const_mul, integral_Ioi_sqrt_cpow hN1 (by linarith)]
    have hpi_split : ∫ t in Set.Ioi (1 : ℝ), (piWeight t : ℂ) * (t : ℂ) ^ (-(s + 1)) =
        (∫ t in Set.Ioc (1 : ℝ) (N : ℝ), (piWeight t : ℂ) * (t : ℂ) ^ (-(s + 1))) +
        (∫ t in Set.Ioi (N : ℝ), (piWeight t : ℂ) * (t : ℂ) ^ (-(s + 1))) := by
      have hunion : Set.Ioc (1 : ℝ) (N : ℝ) ∪ Set.Ioi (N : ℝ) = Set.Ioi (1 : ℝ) := 𝓯 (by exact_mod_cast hN1)
      rw [← hunion, setIntegral_union (𝔅 le_rfl) measurableSet_Ioi
        ((integrableOn_piWeight_cpow hs).mono_set 𝓦) hint_pi]
    have hP_eq : s * ∫ t in Set.Ioc (1 : ℝ) (N : ℝ), (piWeight t : ℂ) * (t : ℂ) ^ (-(s + 1)) = P s :=
      integral_Ioc_piWeight_eq_sum N hN1 (by linarith)
    have hΨ_eq : Ψ s =
        (s * ∫ t in Set.Ioi (1 : ℝ), (piWeight t : ℂ) * (t : ℂ) ^ (-(s + 1))) -
        (s * ∫ t in Set.Ioi (N : ℝ), (Real.logIntegral t : ℂ) * (t : ℂ) ^ (-(s + 1))) + Eli s := by
      dsimp [Ψ, Q]
      rw [hsplit, hpi_split, mul_add, hP_eq]
      field_simp [hsne_half]; ring
    rw [hΨ_eq, 𝒹, 𝔙, ← riemannZeta_eq_exp_mul_integral hs, hEli_eq s hs,
      zetaReg_of_ne_one hs1]
    have hs1sub : s - 1 ≠ 0 := sub_ne_zero.mpr hs1
    have hexp_ne : 𝒝 (Eli s) ≠ 0 := 𝓖 _
    field_simp [hs1sub, hexp_ne]
  -- Now prove by contradiction that zetaReg s ≠ 0 for all s with 1/2 < s.re
  intro s_bad hs_bad_re hbad_zero
  let S : Set ℝ := {σ : ℝ | ∃ t : ℝ, zetaReg ((σ : ℂ) + (t : ℂ) * I) = 0}
  have hS_nonempty : S.Nonempty := ⟨s_bad.re, s_bad.im, by simpa [𝕄] using hbad_zero⟩
  have hS_bdd : BddAbove S := ⟨1, fun σ ⟨t, hzero⟩ => by
    by_contra! hgt
    exact zetaReg_ne_zero_of_one_le_re (by simp [hgt.le]) hzero⟩
  set σ₀ : ℝ := sSup S with hσ₀_def
  have hσ₀_gt : 1 / 2 < σ₀ := lt_of_lt_of_le hs_bad_re (le_csSup hS_bdd ⟨s_bad.im, by simpa [𝕄] using hbad_zero⟩)
  have hσ₀_le : σ₀ ≤ 1 := csSup_le hS_nonempty fun σ ⟨t, hzero⟩ => by
    by_contra! hgt
    exact zetaReg_ne_zero_of_one_le_re (by simp [hgt.le]) hzero
  have hZσ₀ : zetaReg (σ₀ : ℂ) ≠ 0 := zetaReg_real_ne_zero (by linarith)
  have hopen_nz : IsOpen {z : ℂ | zetaReg z ≠ 0} := isOpen_ne.preimage zetaReg_differentiable.continuous
  obtain ⟨r₀, hr₀pos, hr₀ball⟩ := Metric.isOpen_iff.mp hopen_nz (σ₀ : ℂ) hZσ₀
  let r : ℝ := min r₀ ((σ₀ - 1 / 2) / 2)
  have hrpos : 0 < r := lt_min hr₀pos (by linarith)
  have hr_sub : ∀ z ∈ Metric.ball (σ₀ : ℂ) r, zetaReg z ≠ 0 := fun z hz =>
    hr₀ball (Metric.ball_subset_ball (min_le_left _ _) hz)
  let ε : ℝ := min (r / 2) (r ^ 2 / 8)
  have hεpos : 0 < ε := lt_min (by positivity) (by positivity)
  have hε_lt_r : ε < r := lt_of_le_of_lt (min_le_left _ _) (by linarith)
  let R : ℝ := 2 - σ₀ + ε
  have hRpos : 0 < R := by linarith
  have hball_re : ∀ z ∈ Metric.ball (2 : ℂ) R, 1 / 2 < z.re := by
    intro z hz
    have h1 := 𝒪 (z - 2)
    simp only [𝓄, 𝔂] at h1
    have h2 : ‖z - 2‖ < R := by simpa [Metric.mem_ball, dist_eq_norm] using hz
    have h3 := (abs_lt.mp (lt_of_le_of_lt h1 h2)).1
    have hrle : r ≤ (σ₀ - 1 / 2) / 2 := min_le_right _ _
    dsimp [R] at h3; linarith
  have hball_nz : ∀ z ∈ Metric.ball (2 : ℂ) R, zetaReg z ≠ 0 := by
    intro z hz
    by_cases hgt : σ₀ < z.re
    · intro hzero
      exact (not_le_of_gt hgt) (le_csSup hS_bdd ⟨z.im, by simpa [𝕄] using hzero⟩)
    · push Not at hgt
      refine hr_sub z ?_
      rw [Metric.mem_ball, dist_eq_norm] at hz ⊢
      have hre_gt : σ₀ - ε < z.re := by
        have h1 := 𝒪 (z - 2)
        simp only [𝓄, 𝔂] at h1
        have h3 := (abs_lt.mp (lt_of_le_of_lt h1 hz)).1
        linarith
      have hnorm2 : ‖z - 2‖ ^ 2 < R ^ 2 := by nlinarith [norm_nonneg (z - 2)]
      have hsq2 : ‖z - 2‖ ^ 2 = (z.re - 2) ^ 2 + z.im ^ 2 := by
        rw [← 𝕞, 𝕪]; simp [sq]
      have hsqσ : ‖z - (σ₀ : ℂ)‖ ^ 2 = (z.re - σ₀) ^ 2 + z.im ^ 2 := by
        rw [← 𝕞, 𝕪]; simp [sq]
      have hre_sq : (2 - σ₀) ^ 2 ≤ (z.re - 2) ^ 2 := by nlinarith
      have him_sq : z.im ^ 2 < 2 * ε * (2 - σ₀) + ε ^ 2 := by dsimp [R] at hnorm2; nlinarith
      have hdiff_sq : (z.re - σ₀) ^ 2 < ε ^ 2 := by nlinarith
      have hε_le1 : ε ≤ r / 2 := min_le_left _ _
      have hε_le2 : ε ≤ r ^ 2 / 8 := min_le_right _ _
      have h2σ : 2 - σ₀ ≤ 3 / 2 := by linarith
      have htot : ‖z - (σ₀ : ℂ)‖ ^ 2 < r ^ 2 := by
        rw [hsqσ]
        have h3 : 2 * ε * (2 - σ₀) ≤ 3 * ε := by nlinarith
        have h4 : 2 * ε ^ 2 ≤ r ^ 2 / 2 := by nlinarith
        have h5 : 3 * ε ≤ 3 * r ^ 2 / 8 := by linarith
        nlinarith
      nlinarith [norm_nonneg (z - (σ₀ : ℂ))]
  -- Construct holomorphic log F of zetaReg on Metric.ball 2 R with F 2 = Ψ 2
  obtain ⟨F, hF_diff, hF_two, hF_exp⟩ :=
    exists_holomorphic_log_on_ball hRpos zetaReg_differentiable.differentiableOn hball_nz
      (Ψ 2) (hzeta_eq_exp_Ψ 2 (by simp)).symm
  let gTilde : ℂ → ℂ := fun z => (Q z - F z) / z
  have hgTilde_diff : DifferentiableOn ℂ gTilde (Metric.ball (2 : ℂ) R) := by
    intro z hz
    have hzre := hball_re z hz
    have hz0 : z ≠ 0 := fun h => by rw [h, zero_re] at hzre; linarith
    have hQz : DifferentiableWithinAt ℂ Q (Metric.ball (2 : ℂ) R) z :=
      (hQ_diff.mono hball_re) z hz
    exact (hQz.sub (hF_diff z hz)).div differentiableWithinAt_id hz0
  have hR_gt_half : (1 / 2 : ℝ) < R := by dsimp [R]; linarith
  have hΨ_diff_half : DifferentiableOn ℂ Ψ (Metric.ball (2 : ℂ) (1 / 2)) := by
    intro z hz
    have hzre : 1 < z.re := by
      have h1 := 𝒪 (z - 2)
      simp only [𝓄, 𝔂] at h1
      have h2 : ‖z - 2‖ < 1 / 2 := by simpa [Metric.mem_ball, dist_eq_norm] using hz
      linarith [(abs_lt.mp (lt_of_le_of_lt h1 h2)).1]
    have hg0 : DifferentiableAt ℂ (gDerivUpper B0 N 0) z := (hasDerivAt_gDerivUpper hB0 hN3 0 hzre).differentiableAt
    have hQz : DifferentiableAt ℂ Q z :=
      hQ_diff.differentiableAt ((continuous_re.isOpen_preimage _ isOpen_Ioi).mem_nhds (by linarith : (1 / 2 : ℝ) < z.re))
    exact (hQz.sub (differentiableAt_id.mul hg0)).differentiableWithinAt
  have hF_eq_Ψ : ∀ z ∈ Metric.ball (2 : ℂ) (1 / 2), F z = Ψ z := by
    have hsub : Metric.ball (2 : ℂ) (1 / 2) ⊆ Metric.ball (2 : ℂ) R :=
      Metric.ball_subset_ball hR_gt_half.le
    have hexp_eq : ∀ z ∈ Metric.ball (2 : ℂ) (1 / 2), 𝒝 (F z - Ψ z) = 1 := by
      intro z hz
      have hzre : 1 < z.re := by
        have h1 := 𝒪 (z - 2)
        simp only [𝓄, 𝔂] at h1
        have h2 : ‖z - 2‖ < 1 / 2 := by simpa [Metric.mem_ball, dist_eq_norm] using hz
        linarith [(abs_lt.mp (lt_of_le_of_lt h1 h2)).1]
      rw [𝔙, hF_exp z (hsub hz), ← hzeta_eq_exp_Ψ z hzre, div_self (hball_nz z (hsub hz))]
    have hD : ∀ z ∈ Metric.ball (2 : ℂ) (1 / 2), deriv (fun w => F w - Ψ w) z = 0 := by
      intro z hz
      have hdiff_sub : DifferentiableAt ℂ (fun w => F w - Ψ w) z :=
        ((hF_diff.mono hsub).differentiableAt (Metric.isOpen_ball.mem_nhds hz)).sub
          (hΨ_diff_half.differentiableAt (Metric.isOpen_ball.mem_nhds hz))
      have h1 : HasDerivAt (fun w => 𝒝 (F w - Ψ w))
          (𝒝 (F z - Ψ z) * deriv (fun w => F w - Ψ w) z) z := hdiff_sub.hasDerivAt.cexp
      have h2 : HasDerivAt (fun w => 𝒝 (F w - Ψ w)) 0 z :=
        (hasDerivAt_const z (1 : ℂ)).congr_of_eventuallyEq
          (𝒩 (Metric.isOpen_ball.mem_nhds hz) fun w hw => hexp_eq w hw)
      have heq := h1.unique h2
      rw [hexp_eq z hz, one_mul] at heq
      exact heq
    intro z hz
    have h2mem : (2 : ℂ) ∈ Metric.ball (2 : ℂ) (1 / 2) := Metric.mem_ball_self (by norm_num)
    have h0 : F z - Ψ z = F 2 - Ψ 2 :=
      (convex_ball (2 : ℂ) (1 / 2)).is_const_of_fderivWithin_eq_zero
        (f := fun w => F w - Ψ w) ((hF_diff.mono hsub).sub hΨ_diff_half)
        (fun w hw => by
          have hdiff_sub : DifferentiableAt ℂ (fun u => F u - Ψ u) w :=
            ((hF_diff.mono hsub).differentiableAt (Metric.isOpen_ball.mem_nhds hw)).sub
              (hΨ_diff_half.differentiableAt (Metric.isOpen_ball.mem_nhds hw))
          rw [fderivWithin_of_isOpen Metric.isOpen_ball hw, hdiff_sub.hasDerivAt.hasFDerivAt.fderiv, hD w hw]
          simp)
        hz h2mem
    rw [hF_two, sub_self] at h0
    exact sub_eq_zero.mp h0
  have hgTilde_eq_g0 : gTilde =ᶠ[𝓝 (2 : ℂ)] gDerivUpper B0 N 0 := by
    refine 𝒩 (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self (by norm_num : (0 : ℝ) < 1 / 2))) ?_
    intro z hz
    have hzre : 1 < z.re := by
      have h1 := 𝒪 (z - 2)
      simp only [𝓄, 𝔂] at h1
      have h2 : ‖z - 2‖ < 1 / 2 := by simpa [Metric.mem_ball, dist_eq_norm] using hz
      linarith [(abs_lt.mp (lt_of_le_of_lt h1 h2)).1]
    have hz0 : z ≠ 0 := fun h => by rw [h, zero_re] at hzre; linarith
    dsimp [gTilde]
    rw [hF_eq_Ψ z hz]
    dsimp [Ψ]; field_simp [hz0]; ring
  -- Taylor series at σ₁ = σ₀ - ε / 2 ∈ Metric.ball 2 R (and 1/2 < σ₁)
  let σ₁ : ℝ := σ₀ - ε / 2
  have hσ₁_gt_half : 1 / 2 < σ₁ := by
    have hrle : r ≤ (σ₀ - 1 / 2) / 2 := min_le_right _ _
    dsimp [σ₁]; linarith
  have hσ₁_mem : (σ₁ : ℂ) ∈ Metric.ball (2 : ℂ) R := by
    rw [Metric.mem_ball, dist_eq_norm]
    have : ((σ₁ : ℂ) - 2) = ((σ₁ - 2 : ℝ) : ℂ) := by push_cast; ring
    rw [this, 𝒡, 𝒬, abs_of_neg (by dsimp [σ₁]; linarith)]
    dsimp [σ₁, R]; linarith
  have hTaylor := 𝔿 hgTilde_diff hσ₁_mem
  let c : ℕ → ℝ := fun k =>
    ((2 - σ₁) ^ k / (k ! : ℝ)) * ∫ t in Set.Ioi (N : ℝ), HfunUpper B0 t * (𝒞 t) ^ k * t ^ (-3 : ℝ)
  have hc_term : ∀ k : ℕ, (k ! : ℂ)⁻¹ • ((σ₁ : ℂ) - 2) ^ k • iteratedDeriv k gTilde 2 = (c k : ℂ) := by
    intro k
    have hiter : iteratedDeriv k gTilde 2 = gDerivUpper B0 N k 2 := by
      rw [hgTilde_eq_g0.iteratedDeriv_eq k]
      exact iteratedDeriv_gDerivUpper_zero hB0 hN3 k 2 (by simp)
    rw [hiter]
    dsimp [gDerivUpper, c]
    have hint_real : IntegrableOn (fun t : ℝ => HfunUpper B0 t * (𝒞 t) ^ k * t ^ (-3 : ℝ)) (Set.Ioi (N : ℝ)) := by
      refine (integrableOn_HfunUpper_log_pow hB0 hN3 k (by norm_num : (1 : ℝ) < 2)).congr_fun (fun t ht => ?_) measurableSet_Ioi
      dsimp only; rw [abs_of_nonneg (hH_nonneg t ht)]; norm_num
    have hint_cast : ∫ t in Set.Ioi (N : ℝ), (HfunUpper B0 t : ℂ) * ((𝒞 t : ℂ) ^ k) * (t : ℂ) ^ (-((2 : ℂ) + 1)) =
        ((∫ t in Set.Ioi (N : ℝ), HfunUpper B0 t * (𝒞 t) ^ k * t ^ (-3 : ℝ) : ℝ) : ℂ) := by
      change _ = 𝓐 _
      rw [← 𝓐.integral_comp_comm hint_real]
      refine setIntegral_congr_fun measurableSet_Ioi fun t ht => ?_
      have htpos : 0 < t := lt_trans (by positivity) ht
      simp only [ď]
      rw [show -((2 : ℂ) + 1) = ((-3 : ℝ) : ℂ) by norm_num, ← 𝓬 htpos.le]
      push_cast; ring
    rw [hint_cast]
    have hsign : ((σ₁ : ℂ) - 2) ^ k * (-1 : ℂ) ^ k = ((2 - σ₁ : ℝ) : ℂ) ^ k := by
      rw [← mul_pow]; congr 1; push_cast; ring
    set Ival : ℝ := ∫ t in Set.Ioi (N : ℝ), HfunUpper B0 t * (𝒞 t) ^ k * t ^ (-3 : ℝ)
    push_cast
    calc ((k ! : ℂ)⁻¹ * (((σ₁ : ℂ) - 2) ^ k * ((-1 : ℂ) ^ k * (Ival : ℂ))))
        = (k ! : ℂ)⁻¹ * ((((σ₁ : ℂ) - 2) ^ k * (-1 : ℂ) ^ k) * (Ival : ℂ)) := by ring
      _ = (k ! : ℂ)⁻¹ * (((2 - σ₁ : ℝ) : ℂ) ^ k * (Ival : ℂ)) := by rw [hsign]
      _ = ((2 - σ₁ : ℂ) ^ k / (k ! : ℂ)) * (Ival : ℂ) := by push_cast; ring
  simp_rw [hc_term] at hTaylor
  have hc_summable : Summable c := by
    have hre := 𝔨.hasSum hTaylor
    exact hre.summable.congr fun k => by simp
  have hc_nonneg : ∀ k : ℕ, 0 ≤ c k := fun k =>
    mul_nonneg (div_nonneg (pow_nonneg (by dsimp [σ₁]; linarith) k) (𝒳 _))
      (setIntegral_nonneg measurableSet_Ioi fun t ht =>
        mul_nonneg (mul_nonneg (hH_nonneg t ht) (pow_nonneg (𝒺 (by
          have : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN1
          linarith [ht.out])) k)) (𝒴 (lt_trans (by positivity) ht).le _))
  -- Tonelli: ∫_{N}^∞ HfunUpper B0 t * t^(-σ₁ - 1) dt < ∞
  let μ := volume.restrict (Set.Ioi (N : ℝ))
  let psi : ℕ → ℝ → ENNReal := fun k t => 𝓗 (((2 - σ₁) ^ k / (k ! : ℝ)) * (HfunUpper B0 t * (𝒞 t) ^ k * t ^ (-3 : ℝ)))
  have hpsi_meas : ∀ k : ℕ, AEMeasurable (psi k) μ := fun k =>
    𝖟.measurable.comp_aemeasurable
      (((aestronglyMeasurable_HfunUpper B0 hN3).aemeasurable.mul
        (𝓱.pow_const k).aemeasurable).mul
        (measurable_id.pow_const _).aemeasurable |>.const_mul _)
  have hpsi_lint : ∀ k : ℕ, ∫⁻ t, psi k t ∂μ = 𝓗 (c k) := fun k => by
    have hint_k : Integrable (fun t : ℝ => ((2 - σ₁) ^ k / (k ! : ℝ)) * (HfunUpper B0 t * (𝒞 t) ^ k * t ^ (-3 : ℝ))) μ := by
      refine ((integrableOn_HfunUpper_log_pow hB0 hN3 k (by norm_num : (1 : ℝ) < 2)).congr_fun (fun t ht => ?_) measurableSet_Ioi).const_mul _
      rw [abs_of_nonneg (hH_nonneg t ht)]; norm_num
    rw [← ofReal_integral_eq_lintegral_ofReal hint_k (by
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
      exact mul_nonneg (div_nonneg (pow_nonneg (by dsimp [σ₁]; linarith) k) (𝒳 _))
        (mul_nonneg (mul_nonneg (hH_nonneg t ht) (pow_nonneg (𝒺 (by
          have : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN1
          linarith [ht.out])) k)) (𝒴 (lt_trans (by positivity) ht).le _)))]
    rw [integral_const_mul]
  have htonelli : ∫⁻ t, 𝓗 (HfunUpper B0 t * t ^ (-σ₁ - 1)) ∂μ = 𝓗 (∑' k : ℕ, c k) := by
    have hpt : ∀ᵐ t ∂μ, 𝓗 (HfunUpper B0 t * t ^ (-σ₁ - 1)) = ∑' k : ℕ, psi k t := by
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
      have htpos : 0 < t := lt_trans (by positivity) ht
      have ht1 : 1 < t := lt_of_le_of_lt (by exact_mod_cast hN1) ht
      have hexp : HasSum (fun k : ℕ => ((2 - σ₁) * 𝒞 t) ^ k / (k ! : ℝ)) (𝒠 ((2 - σ₁) * 𝒞 t)) := by
        simpa [div_eq_mul_inv, Real.exp_eq_exp_ℝ] using NormedSpace.expSeries_div_hasSum_exp ((2 - σ₁) * 𝒞 t)
      have hpow : 𝒠 ((2 - σ₁) * 𝒞 t) = t ^ (2 - σ₁) := by
        rw [𝔃 htpos, mul_comm]
      rw [hpow] at hexp
      have hmul := hexp.mul_left (HfunUpper B0 t * t ^ (-3 : ℝ))
      have hval : HfunUpper B0 t * t ^ (-3 : ℝ) * t ^ (2 - σ₁) = HfunUpper B0 t * t ^ (-σ₁ - 1) := by
        rw [mul_assoc, ← 𝓨 htpos]; congr 2; ring
      rw [hval] at hmul
      have hcongr : (fun k : ℕ => HfunUpper B0 t * t ^ (-3 : ℝ) * (((2 - σ₁) * 𝒞 t) ^ k / (k ! : ℝ))) =
          (fun k : ℕ => ((2 - σ₁) ^ k / (k ! : ℝ)) * (HfunUpper B0 t * (𝒞 t) ^ k * t ^ (-3 : ℝ))) := by
        ext k; rw [mul_pow]; ring
      rw [hcongr] at hmul
      rw [← hmul.tsum_eq, 𝓵 (fun k =>
        mul_nonneg (div_nonneg (pow_nonneg (by dsimp [σ₁]; linarith) k) (𝒳 _))
          (mul_nonneg (mul_nonneg (hH_nonneg t ht) (pow_nonneg (𝒺 ht1.le) k))
            (𝒴 htpos.le _))) hmul.summable]
    rw [lintegral_congr_ae hpt, lintegral_tsum hpsi_meas]
    simp_rw [hpsi_lint]
    rw [𝓵 hc_nonneg hc_summable]
  have hInt_σ₁ : IntegrableOn (fun t : ℝ => HfunUpper B0 t * t ^ (-σ₁ - 1)) (Set.Ioi (N : ℝ)) := by
    refine ⟨(aestronglyMeasurable_HfunUpper B0 hN3).mul (measurable_id.pow_const _).aestronglyMeasurable, ?_⟩
    rw [HasFiniteIntegral]
    have hcongr : ∫⁻ t, ‖HfunUpper B0 t * t ^ (-σ₁ - 1)‖ₑ ∂μ = ∫⁻ t, 𝓗 (HfunUpper B0 t * t ^ (-σ₁ - 1)) ∂μ := by
      refine lintegral_congr_ae ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
      rw [Real.enorm_eq_ofReal (mul_nonneg (hH_nonneg t ht) (𝒴 (lt_trans (by positivity) ht).le _))]
    rw [hcongr, htonelli]
    exact 𝕧
  -- Holomorphic extension of exp(Ψ(s)) to {s | σ₁ < s.re}
  have hg0_diff : DifferentiableOn ℂ (gDerivUpper B0 N 0) {s : ℂ | σ₁ < s.re} :=
    differentiableOn_g0Upper_of_integrableOn hN3 hH_nonneg hInt_σ₁
  have hΨ_diff : DifferentiableOn ℂ Ψ {s : ℂ | σ₁ < s.re} := fun s hs =>
    ((hQ_diff.mono fun z hz => lt_trans hσ₁_gt_half hz) s hs).sub
      (differentiableWithinAt_id.mul (hg0_diff s hs))
  have hzeta_ext : ∀ s : ℂ, σ₁ < s.re → zetaReg s = 𝒝 (Ψ s) := by
    have hopen : IsOpen {z : ℂ | σ₁ < z.re} := continuous_re.isOpen_preimage _ isOpen_Ioi
    have hconn : IsPreconnected {z : ℂ | σ₁ < z.re} := (convex_halfSpace_re_gt σ₁).isPreconnected
    have han1 : AnalyticOnNhd ℂ zetaReg {z : ℂ | σ₁ < z.re} :=
      zetaReg_differentiable.differentiableOn.analyticOnNhd hopen
    have han2 : AnalyticOnNhd ℂ (fun z => 𝒝 (Ψ z)) {z : ℂ | σ₁ < z.re} :=
      hΨ_diff.cexp.analyticOnNhd hopen
    have hev : zetaReg =ᶠ[𝓝 (2 : ℂ)] (fun z => 𝒝 (Ψ z)) := 𝒩 ((continuous_re.isOpen_preimage _ isOpen_Ioi).mem_nhds (by simp : (1 : ℝ) < (2 : ℂ).re))
        fun z hz => hzeta_eq_exp_Ψ z hz
    exact fun s hs => han1.eqOn_of_preconnected_of_eventuallyEq han2 hconn
      (show σ₁ < (2 : ℂ).re by dsimp [σ₁]; linarith) hev hs
  -- Contradiction: σ₁ < σ₀ = sSup S, so there is σ ∈ S with σ₁ < σ
  have hlt_sup : σ₁ < σ₀ := by dsimp [σ₁]; linarith
  obtain ⟨σ, ⟨t, hzero⟩, hσ_gt⟩ := exists_lt_of_lt_csSup hS_nonempty hlt_sup
  have hne : zetaReg ((σ : ℂ) + (t : ℂ) * I) ≠ 0 := by
    rw [hzeta_ext ((σ : ℂ) + (t : ℂ) * I) (by simp [hσ_gt])]
    exact 𝓖 _
  exact hne hzero


/- ### Part B1: Parameterized critical-line zero count -/

lemma real_gamma_le_of_three_quarters_le {x : ℝ} (hx : 3 / 4 ≤ x) :
    𝕈 x ≤ 2 + (x + 1) ^ (⌈x⌉₊) := by
  have hxpos : 0 < x := by linarith
  rw [𝔱 hxpos]
  let n : ℕ := ⌈x⌉₊
  have hxn : x ≤ (n : ℝ) := 𝓸 x
  have hn1 : 1 ≤ n := by
    have : 0 < n := 𝕮.mpr hxpos
    omega
  have hint_x : IntegrableOn (fun t : ℝ => 𝒠 (-t) * t ^ (x - 1)) (Set.Ioi (0 : ℝ)) := by
    have h : IntegrableOn (fun t : ℝ => ‖(𝒠 (-t) : ℂ) * (t : ℂ) ^ ((x : ℂ) - 1)‖) (Set.Ioi (0 : ℝ)) :=
      (𝕇 (s := (x : ℂ)) (by simpa using hxpos)).norm
    refine IntegrableOn.congr_fun h (fun t ht => ?_) measurableSet_Ioi
    rw [norm_mul, 𝒡, 𝒢 (𝒰 _).le, 𝒤 ht, sub_re, ofReal_re, one_re]
  have hunion : Set.Ioc (0 : ℝ) 1 ∪ Set.Ioi (1 : ℝ) = Set.Ioi (0 : ℝ) := 𝓯 zero_le_one
  have hsplit : ∫ t in Set.Ioi (0 : ℝ), 𝒠 (-t) * t ^ (x - 1) =
      (∫ t in Set.Ioc (0 : ℝ) 1, 𝒠 (-t) * t ^ (x - 1)) +
      (∫ t in Set.Ioi (1 : ℝ), 𝒠 (-t) * t ^ (x - 1)) := by
    rw [← hunion, setIntegral_union (𝔅 le_rfl) measurableSet_Ioi
      (hint_x.mono_set 𝓦)
      (hint_x.mono_set (𝓆 zero_le_one))]
  rw [hsplit]
  have hpart1 : ∫ t in Set.Ioc (0 : ℝ) 1, 𝒠 (-t) * t ^ (x - 1) ≤ 2 := by
    have hdom : IntegrableOn (fun t : ℝ => t ^ (-1 / 4 : ℝ)) (Set.Ioc (0 : ℝ) 1) := by
      have h1 : IntervalIntegrable (fun t : ℝ => t ^ (-1 / 4 : ℝ)) volume 0 1 :=
        intervalIntegral.intervalIntegrable_rpow' (by norm_num)
      exact (intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).mp h1
    have hle1 : ∫ t in Set.Ioc (0 : ℝ) 1, 𝒠 (-t) * t ^ (x - 1) ≤
        ∫ t in Set.Ioc (0 : ℝ) 1, t ^ (-1 / 4 : ℝ) := by
      refine setIntegral_mono_on (hint_x.mono_set 𝓦) hdom measurableSet_Ioc ?_
      intro t ht
      have htpos : 0 < t := ht.1
      have ht1 : t ≤ 1 := ht.2
      have hexp : 𝒠 (-t) ≤ 1 := 𝓲.mpr (by linarith)
      have hrp : t ^ (x - 1) ≤ t ^ (-1 / 4 : ℝ) :=
        Real.rpow_le_rpow_of_exponent_ge htpos ht1 (by linarith)
      calc
        𝒠 (-t) * t ^ (x - 1) ≤ 1 * t ^ (-1 / 4 : ℝ) :=
          mul_le_mul hexp hrp (𝒴 htpos.le _) zero_le_one
        _ = t ^ (-1 / 4 : ℝ) := one_mul _
    have hval : ∫ t in Set.Ioc (0 : ℝ) 1, t ^ (-1 / 4 : ℝ) = 4 / 3 := by
      rw [← intervalIntegral.integral_of_le zero_le_one, integral_rpow (Or.inl (by norm_num))]
      norm_num
    linarith
  have hpart2 : ∫ t in Set.Ioi (1 : ℝ), 𝒠 (-t) * t ^ (x - 1) ≤ (x + 1) ^ n := by
    have hnpos : (0 : ℝ) < (n : ℝ) := by positivity
    have hint_n : IntegrableOn (fun t : ℝ => 𝒠 (-t) * t ^ ((n : ℝ) - 1)) (Set.Ioi (0 : ℝ)) := by
      have h : IntegrableOn (fun t : ℝ => ‖(𝒠 (-t) : ℂ) * (t : ℂ) ^ (((n : ℝ) : ℂ) - 1)‖) (Set.Ioi (0 : ℝ)) :=
        (𝕇 (s := ((n : ℝ) : ℂ)) (by simpa using hnpos)).norm
      refine IntegrableOn.congr_fun h (fun t ht => ?_) measurableSet_Ioi
      rw [norm_mul, 𝒡, 𝒢 (𝒰 _).le, 𝒤 ht, sub_re, ofReal_re, one_re]
    have hle_n : ∫ t in Set.Ioi (1 : ℝ), 𝒠 (-t) * t ^ (x - 1) ≤
        ∫ t in Set.Ioi (1 : ℝ), 𝒠 (-t) * t ^ ((n : ℝ) - 1) := by
      refine setIntegral_mono_on (hint_x.mono_set (𝓆 zero_le_one))
        (hint_n.mono_set (𝓆 zero_le_one)) measurableSet_Ioi ?_
      intro t ht
      exact mul_le_mul_of_nonneg_left
        (𝒼 ht.le (by linarith)) (𝒰 _).le
    have hle_full : ∫ t in Set.Ioi (1 : ℝ), 𝒠 (-t) * t ^ ((n : ℝ) - 1) ≤
        ∫ t in Set.Ioi (0 : ℝ), 𝒠 (-t) * t ^ ((n : ℝ) - 1) := by
      refine setIntegral_mono_set hint_n ?_ (𝓆 zero_le_one).eventuallyLE
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
      exact mul_nonneg (𝒰 _).le (𝒴 ht.le _)
    have hgam : ∫ t in Set.Ioi (0 : ℝ), 𝒠 (-t) * t ^ ((n : ℝ) - 1) = ((n - 1)! : ℝ) := by
      rw [← 𝔱 hnpos]
      have : (n : ℝ) = ((n - 1 : ℕ) : ℝ) + 1 := by
        have : n = (n - 1) + 1 := (𝕉 hn1).symm
        exact_mod_cast this
      rw [this, Real.Gamma_nat_eq_factorial]
    have hfac : ((n - 1)! : ℝ) ≤ (x + 1) ^ n := by
      have h1 : (n - 1)! ≤ n ^ n :=
        le_trans (𝖒 (Nat.sub_le n 1)) (Nat.factorial_le_pow n)
      have h2 : (n : ℝ) ≤ x + 1 := (𝓴 hxpos.le).le
      calc
        ((n - 1)! : ℝ) ≤ (n : ℝ) ^ n := by exact_mod_cast h1
        _ ≤ (x + 1) ^ n := pow_le_pow_left₀ (𝒳 n) h2 n
    linarith
  linarith


lemma norm_xiZeta_le_exp_R_log_R :
    ∃ C : ℝ, 0 < C ∧ ∀ s : ℂ, 2 ≤ ‖s - 1 / 2‖ →
      ‖xiZeta s‖ ≤ 𝒠 (C * ‖s - 1 / 2‖ * 𝒞 ‖s - 1 / 2‖) := by
  obtain ⟨CL, hCLpos, hCL⟩ := norm_zetaReg_le_of_half_le_re
  have hright : ∃ C1 : ℝ, 0 < C1 ∧ ∀ s : ℂ, 1 / 2 ≤ s.re → 2 ≤ ‖s - 1 / 2‖ →
      ‖xiZeta s‖ ≤ 𝒠 (C1 * ‖s - 1 / 2‖ * 𝒞 ‖s - 1 / 2‖) := by
    let C1 : ℝ := 216 * CL + 20
    refine ⟨C1, by positivity, fun s hsre hR => ?_⟩
    set R := ‖s - 1 / 2‖ with hR_def
    have hRpos : 0 < R := by linarith
    have hlogR : 1 / 2 ≤ 𝒞 R := by
      have h1 : 𝒠 (1 / 2) ≤ 2 := by
        have := 𝔥
        have hsq : 𝒠 (1 / 2) ^ 2 = 𝒠 1 := by
          rw [sq, ← 𝓑]; norm_num
        nlinarith [𝒰 (1 / 2)]
      simpa [𝔆] using 𝓍 (𝒰 _) (le_trans h1 hR)
    have hnorm_s : ‖s‖ ≤ 2 * R := by
      calc ‖s‖ = ‖(s - 1 / 2) + 1 / 2‖ := by ring_nf
        _ ≤ R + ‖(1 / 2 : ℂ)‖ := norm_add_le _ _
        _ ≤ 2 * R := by norm_num; linarith
    have hsre_le : s.re ≤ 2 * R := le_trans (𝕁 s) hnorm_s
    rw [xiZeta_eq_mul_zetaReg_mul_gammaℝ (by linarith), Complex.Gammaℝ_def, norm_mul, norm_mul, norm_mul]
    have hpi_le : ‖(Real.pi : ℂ) ^ (-s / 2)‖ ≤ 1 := by
      rw [𝒤 𝒾]
      have hexp : (-s / 2).re ≤ 0 := by simp only [div_ofNat_re, neg_re]; linarith
      exact 𝔉 (by linarith [𝔇]) hexp
    have hgam_le : ‖𝒨 (s / 2)‖ ≤ 𝕈 (s / 2).re := by
      have hre_pos : 0 < (s / 2).re := by simp only [div_ofNat_re]; linarith
      rw [ĥ hre_pos, 𝔱 hre_pos]
      refine (norm_integral_le_integral_norm _).trans_eq ?_
      refine setIntegral_congr_fun measurableSet_Ioi fun t ht => ?_
      rw [norm_mul, 𝒡, 𝒢 (𝒰 _).le, 𝒤 ht, sub_re, one_re]
    have hs2re : 3 / 4 ≤ (s / 2).re + 1 := by simp only [div_ofNat_re]; linarith
    have hgam_shift : 𝕈 (s / 2).re ≤ 4 * 𝕈 ((s / 2).re + 1) := by
      have hpos : (0 : ℝ) < (s / 2).re := by simp only [div_ofNat_re]; linarith
      have hge : (1 / 4 : ℝ) ≤ (s / 2).re := by simp only [div_ofNat_re]; linarith
      rw [Real.Gamma_add_one hpos.ne']
      nlinarith [Real.Gamma_pos_of_pos hpos]
    have hgam_bound : 𝕈 ((s / 2).re + 1) ≤ 2 + ((s / 2).re + 2) ^ (⌈(s / 2).re + 1⌉₊) := by
      have h := real_gamma_le_of_three_quarters_le hs2re
      simpa [add_assoc, one_add_one_eq_two] using h
    have hgam_exp : 2 + ((s / 2).re + 2) ^ (⌈(s / 2).re + 1⌉₊) ≤ 3 * 𝒠 (4 * R * 𝒞 R) := by
      have hx_le : (s / 2).re + 2 ≤ R + 2 := by simp only [div_ofNat_re]; linarith
      have hceil_le : (⌈(s / 2).re + 1⌉₊ : ℝ) ≤ R + 2 := by
        have h1 : (⌈(s / 2).re + 1⌉₊ : ℝ) < ((s / 2).re + 1) + 1 := 𝓴 (by linarith)
        have h2 : (s / 2).re = s.re / 2 := by simp
        linarith
      have hpow_le : ((s / 2).re + 2) ^ (⌈(s / 2).re + 1⌉₊) ≤ 𝒠 (4 * R * 𝒞 R) := by
        have hbase_pos : 0 < (s / 2).re + 2 := by simp only [div_ofNat_re]; linarith
        have h1 : ((s / 2).re + 2) ^ (⌈(s / 2).re + 1⌉₊) ≤ (R + 2) ^ (⌈(s / 2).re + 1⌉₊) :=
          pow_le_pow_left₀ hbase_pos.le hx_le _
        have h2 : (R + 2) ^ (⌈(s / 2).re + 1⌉₊) = 𝒠 ((⌈(s / 2).re + 1⌉₊ : ℝ) * 𝒞 (R + 2)) := by
          rw [← 𝔩, 𝔃 (by linarith), mul_comm]
        have hlog2 : 𝒞 (R + 2) ≤ 2 * 𝒞 R := by
          have hle : R + 2 ≤ R ^ 2 := by nlinarith
          have := 𝓍 (by linarith) hle
          rwa [𝕫, Nat.cast_ofNat] at this
        have h3 : (⌈(s / 2).re + 1⌉₊ : ℝ) * 𝒞 (R + 2) ≤ 4 * R * 𝒞 R := by
          have hlog_nn : 0 ≤ 𝒞 (R + 2) := 𝒺 (by linarith)
          calc (⌈(s / 2).re + 1⌉₊ : ℝ) * 𝒞 (R + 2)
              ≤ (R + 2) * (2 * 𝒞 R) := mul_le_mul hceil_le hlog2 hlog_nn (by linarith)
            _ ≤ (2 * R) * (2 * 𝒞 R) := mul_le_mul_of_nonneg_right (by linarith) (by linarith)
            _ = 4 * R * 𝒞 R := by ring
        exact h1.trans (h2 ▸ 𝒷.mpr h3)
      have hexp1 : 1 ≤ 𝒠 (4 * R * 𝒞 R) := Real.one_le_exp (by nlinarith)
      linarith
    have hL_le : ‖s‖ * ‖zetaReg s‖ ≤ 18 * CL * R ^ 3 := by
      have h1 := hCL s hsre
      have h2 : (1 + ‖s‖) ^ 2 ≤ (3 * R) ^ 2 := pow_le_pow_left₀ (by positivity) (by linarith) 2
      have h3 : ‖zetaReg s‖ ≤ CL * (9 * R ^ 2) := by
        have : (3 * R) ^ 2 = 9 * R ^ 2 := by ring
        nlinarith
      nlinarith [norm_nonneg s, norm_nonneg (zetaReg s)]
    have hR3_exp : 216 * CL * R ^ 3 ≤ 𝒠 ((216 * CL + 16) * R * 𝒞 R) := by
      have hR_exp : R ≤ 𝒠 (2 * R * 𝒞 R) := by
        have := 𝓧 (2 * R * 𝒞 R)
        nlinarith [mul_le_mul_of_nonneg_left hlogR hRpos.le]
      have hR3 : R ^ 3 ≤ 𝒠 (6 * R * 𝒞 R) := by
        calc R ^ 3 ≤ (𝒠 (2 * R * 𝒞 R)) ^ 3 := pow_le_pow_left₀ hRpos.le hR_exp 3
          _ = 𝒠 (6 * R * 𝒞 R) := by rw [← 𝔘]; congr 1; push_cast; ring
      have hc : 216 * CL ≤ 𝒠 ((216 * CL + 10) * R * 𝒞 R) := by
        have := 𝓧 ((216 * CL + 10) * R * 𝒞 R)
        have hmul : 1 ≤ R * 𝒞 R := by nlinarith
        nlinarith [mul_le_mul_of_nonneg_left hmul (by positivity : 0 ≤ 216 * CL + 10)]
      calc 216 * CL * R ^ 3
          ≤ 𝒠 ((216 * CL + 10) * R * 𝒞 R) * 𝒠 (6 * R * 𝒞 R) :=
            mul_le_mul hc hR3 (by positivity) (𝒰 _).le
        _ = 𝒠 ((216 * CL + 16) * R * 𝒞 R) := by rw [← 𝓑]; congr 1; ring
    have hGtot : ‖(Real.pi : ℂ) ^ (-s / 2)‖ * ‖𝒨 (s / 2)‖ ≤ 12 * 𝒠 (4 * R * 𝒞 R) := by
      have hG : ‖𝒨 (s / 2)‖ ≤ 12 * 𝒠 (4 * R * 𝒞 R) := by linarith
      calc ‖(Real.pi : ℂ) ^ (-s / 2)‖ * ‖𝒨 (s / 2)‖
          ≤ 1 * (12 * 𝒠 (4 * R * 𝒞 R)) := mul_le_mul hpi_le hG (norm_nonneg _) zero_le_one
        _ = 12 * 𝒠 (4 * R * 𝒞 R) := one_mul _
    calc ‖s‖ * ‖zetaReg s‖ * (‖(Real.pi : ℂ) ^ (-s / 2)‖ * ‖𝒨 (s / 2)‖)
        ≤ (18 * CL * R ^ 3) * (12 * 𝒠 (4 * R * 𝒞 R)) :=
          mul_le_mul hL_le hGtot (by positivity) (by positivity)
      _ = (216 * CL * R ^ 3) * 𝒠 (4 * R * 𝒞 R) := by ring
      _ ≤ 𝒠 ((216 * CL + 16) * R * 𝒞 R) * 𝒠 (4 * R * 𝒞 R) :=
          mul_le_mul_of_nonneg_right hR3_exp (𝒰 _).le
      _ = 𝒠 (C1 * R * 𝒞 R) := by dsimp [C1]; rw [← 𝓑]; congr 1; ring
  obtain ⟨C1, hC1pos, hC1⟩ := hright
  refine ⟨C1, hC1pos, fun s hR => ?_⟩
  by_cases hsre : 1 / 2 ≤ s.re
  · exact hC1 s hsre hR
  · push Not at hsre
    let s' : ℂ := 1 - s
    have hs're : 1 / 2 ≤ s'.re := by simp [s']; linarith
    have hs'norm : ‖s' - 1 / 2‖ = ‖s - 1 / 2‖ := by
      have : s' - 1 / 2 = -(s - 1 / 2) := by dsimp [s']; ring
      rw [this, norm_neg]
    have hfe := xiZeta_functional_eq s'
    have h1s' : 1 - s' = s := by dsimp [s']; ring
    rw [h1s'] at hfe
    rw [hfe]
    have h2 := hC1 s' hs're (by rwa [hs'norm])
    rwa [hs'norm] at h2
/- ### Step 3: Entire holomorphic logarithm and Fourier-coefficient growth bound -/

/-- Term-by-term antiderivative power series centered at 0 with value v0 at 0. -/
noncomputable def antiderivEntire (f : ℂ → ℂ) (v0 z : ℂ) : ℂ :=
  v0 + ∑' n : ℕ, (((n + 1)! : ℕ) : ℂ)⁻¹ * iteratedDeriv n f 0 * z ^ (n + 1)

lemma antiderivEntire_hasDerivAt {f : ℂ → ℂ} (hf : Differentiable ℂ f) (v0 z : ℂ) :
    HasDerivAt (antiderivEntire f v0) (f z) z := by
  let r1 : ℝ := ‖z‖ + 1
  let r2 : ℝ := ‖z‖ + 2
  have hr1pos : 0 < r1 := by positivity
  have hr2pos : 0 < r2 := by positivity
  have hr1r2 : r1 < r2 := by dsimp [r1, r2]; linarith
  have hsum2 : Summable (fun n : ℕ => (n ! : ℂ)⁻¹ * iteratedDeriv n f 0 * (r2 : ℂ) ^ n) := by
    have h := (𝒿 hf 0 (r2                                     : ℂ)).summable
    refine h.congr fun n => ?_
    simp [smul_eq_mul]; ring
  have htend0 : Tendsto (fun n : ℕ => ‖(n ! : ℂ)⁻¹ * iteratedDeriv n f 0 * (r2 : ℂ) ^ n‖)
      atTop (𝓝 0) := by
    have h := (𝔺 ▸ hsum2.tendsto_cofinite_zero).norm
    simpa only [norm_zero] using h
  obtain ⟨N, hN⟩ := (Metric.tendsto_atTop.mp htend0) 1 zero_lt_one
  let b : ℕ → ℝ := fun n => ‖(n ! : ℂ)⁻¹ * iteratedDeriv n f 0‖ * r2 ^ n
  have hne_rng : (𝒦 (N + 1)).Nonempty := ⟨0, 𝓎.mpr (𝔳 N)⟩
  let M : ℝ := max 1 ((𝒦 (N + 1)).sup' hne_rng b)
  have hM : ∀ n : ℕ, ‖(n ! : ℂ)⁻¹ * iteratedDeriv n f 0‖ * r2 ^ n ≤ M := fun n => by
    by_cases hn : n < N + 1
    · exact le_trans (𝕜 b (𝓎.mpr hn)) (le_max_right _ _)
    · have h1 := hN n (by omega)
      rw [𝕎, sub_zero, abs_of_nonneg (norm_nonneg _)] at h1
      have h2 : ‖(n ! : ℂ)⁻¹ * iteratedDeriv n f 0‖ * r2 ^ n =
          ‖(n ! : ℂ)⁻¹ * iteratedDeriv n f 0 * (r2 : ℂ) ^ n‖ := by
        symm; rw [norm_mul, norm_pow, 𝒡, 𝒢 hr2pos.le]
      rw [h2]
      exact le_trans h1.le (le_max_left _ _)
  let F : ℕ → ℂ → ℂ := fun n w => (((n + 1)! : ℕ) : ℂ)⁻¹ * iteratedDeriv n f 0 * w ^ (n + 1)
  have hu_sum : Summable (fun n : ℕ => M * r1 * (r1 / r2) ^ n) :=
    (summable_geometric_of_lt_one (div_nonneg hr1pos.le hr2pos.le)
      ((div_lt_one hr2pos).mpr hr1r2)).mul_left _
  have hF_le : ∀ n : ℕ, ∀ w ∈ Metric.ball (0 : ℂ) r1, ‖F n w‖ ≤ M * r1 * (r1 / r2) ^ n := by
    intro n w hw
    have hw1 : ‖w‖ ≤ r1 := by
      have : ‖w‖ < r1 := by simpa [Metric.mem_ball, dist_eq_norm] using hw
      exact this.le
    dsimp [F]
    rw [norm_mul, norm_mul, norm_pow]
    have hfac : ‖(((n + 1)! : ℕ) : ℂ)⁻¹‖ ≤ ‖(n ! : ℂ)⁻¹‖ := by
      rw [norm_inv, norm_inv, 𝓙, 𝓙]
      exact inv_anti₀ (by exact_mod_cast 𝔕 n)
        (by exact_mod_cast 𝖒 (𝕖 n))
    have hpow : ‖w‖ ^ (n + 1) ≤ r1 * r1 ^ n := by
      rw [pow_succ']
      exact mul_le_mul hw1 (pow_le_pow_left₀ (norm_nonneg _) hw1 n) (by positivity) hr1pos.le
    calc
      ‖(((n + 1)! : ℕ) : ℂ)⁻¹‖ * ‖iteratedDeriv n f 0‖ * ‖w‖ ^ (n + 1)
          ≤ ‖(n ! : ℂ)⁻¹‖ * ‖iteratedDeriv n f 0‖ * (r1 * r1 ^ n) :=
            mul_le_mul (mul_le_mul_of_nonneg_right hfac (norm_nonneg _)) hpow
              (by positivity) (by positivity)
      _ = (‖(n ! : ℂ)⁻¹ * iteratedDeriv n f 0‖ * r2 ^ n) * r1 * (r1 / r2) ^ n := by
            rw [norm_mul, div_pow]; field_simp [hr2pos.ne']
      _ ≤ M * r1 * (r1 / r2) ^ n :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (hM n) hr1pos.le) (by positivity)
  have hF_diff : ∀ n : ℕ, DifferentiableOn ℂ (F n) (Metric.ball (0 : ℂ) r1) := fun n =>
    ((differentiable_const _).mul (differentiable_id.pow (n + 1))).differentiableOn
  have hz_ball1 : z ∈ Metric.ball (0 : ℂ) r1 := by
    rw [Metric.mem_ball, dist_zero_right]; dsimp [r1]; linarith
  have hdiff_sum : DifferentiableOn ℂ (fun w => ∑' n : ℕ, F n w) (Metric.ball (0 : ℂ) r1) :=
    differentiableOn_tsum_of_summable_norm hu_sum hF_diff Metric.isOpen_ball hF_le
  have hderiv_sum := hasSum_deriv_of_summable_norm hu_sum hF_diff Metric.isOpen_ball hF_le hz_ball1
  have hterm_deriv : ∀ n : ℕ, deriv (F n) z = (n ! : ℂ)⁻¹ • (z - 0) ^ n • iteratedDeriv n f 0 := by
    intro n
    have hd : HasDerivAt (F n)
        ((((n + 1)! : ℕ) : ℂ)⁻¹ * iteratedDeriv n f 0 * (((n + 1 : ℕ) : ℂ) * z ^ n)) z := by
      have h1 := (hasDerivAt_id z).pow (n + 1)
      simpa [F, mul_one] using h1.const_mul ((((n + 1)! : ℕ) : ℂ)⁻¹ * iteratedDeriv n f 0)
    rw [hd.deriv]
    have hfac : (((n + 1)! : ℕ) : ℂ) = ((n + 1 : ℕ) : ℂ) * (n ! : ℂ) := by
      rw [𝖈, Nat.cast_mul]
    have hn1 : ((n + 1 : ℕ) : ℂ) ≠ 0 := 𝖓.mpr (Nat.succ_ne_zero n)
    have hnf : (n ! : ℂ) ≠ 0 := 𝖓.mpr (Nat.factorial_ne_zero n)
    rw [hfac, sub_zero, smul_eq_mul, smul_eq_mul]
    field_simp [hn1, hnf]
  simp_rw [hterm_deriv] at hderiv_sum
  have hval : deriv (fun w => ∑' n : ℕ, F n w) z = f z :=
    hderiv_sum.unique (𝒿 hf 0 z)
  have hda : HasDerivAt (fun w => ∑' n : ℕ, F n w) (f z) z := by
    rw [← hval]
    exact (hdiff_sum.differentiableAt (Metric.isOpen_ball.mem_nhds hz_ball1)).hasDerivAt
  exact hda.const_add v0

lemma exists_entire_log {Q : ℂ → ℂ} (hQ : Differentiable ℂ Q) (hne : ∀ z, Q z ≠ 0) :
    ∃ h : ℂ → ℂ, Differentiable ℂ h ∧ ∀ z, 𝒝 (h z) = Q z := by
  have hld : Differentiable ℂ (fun z => deriv Q z / Q z) :=
    (hQ.deriv).div hQ hne
  let h := antiderivEntire (fun z => deriv Q z / Q z) (𝓌 (Q 0))
  have hh_deriv : ∀ z, HasDerivAt h (deriv Q z / Q z) z :=
    fun z => antiderivEntire_hasDerivAt hld _ z
  have hh_diff : Differentiable ℂ h := fun z => (hh_deriv z).differentiableAt
  have hconst : ∀ z, Q z * 𝒝 (-h z) = 1 := by
    have hQderiv : ∀ z, HasDerivAt (fun w => Q w * 𝒝 (-h w)) 0 z := fun z => by
      have hE : HasDerivAt (fun w => 𝒝 (-h w))
          (𝒝 (-h z) * -(deriv Q z / Q z)) z :=
        ((hh_deriv z).neg).cexp
      have hm : HasDerivAt (fun w => Q w * 𝒝 (-h w))
          (deriv Q z * 𝒝 (-h z) + Q z * (𝒝 (-h z) * -(deriv Q z / Q z))) z :=
        (hQ z).hasDerivAt.mul hE
      have hz0 : deriv Q z * 𝒝 (-h z) +
          Q z * (𝒝 (-h z) * -(deriv Q z / Q z)) = 0 := by
        have hqz := hne z
        field_simp [hqz]; ring
      exact hm.congr_deriv hz0
    intro z
    have h0 := is_const_of_deriv_eq_zero (fun w => (hQderiv w).differentiableAt)
      (fun w => (hQderiv w).deriv) z 0
    rw [h0]
    have hh0 : h 0 = 𝓌 (Q 0) := by simp [h, antiderivEntire]
    rw [hh0, 𝖄, 𝕓 (hne 0), mul_inv_cancel₀ (hne 0)]
  refine ⟨h, hh_diff, fun z => ?_⟩
  have h1 := hconst z
  calc
    𝒝 (h z) = 1 * 𝒝 (h z) := (one_mul _).symm
    _ = (Q z * 𝒝 (-h z)) * 𝒝 (h z) := by rw [h1]
    _ = Q z * (𝒝 (-h z) * 𝒝 (h z)) := by ring
    _ = Q z := by rw [← 𝒹, neg_add_cancel, 𝔖, mul_one]

lemma integral_exp_int_mul_I (m : ℤ) :
    ∫ θ in (0 : ℝ)..(2 * Real.pi), 𝒝 ((m : ℂ) * (θ : ℂ) * 𝒜) =
      if m = 0 then (2 * Real.pi : ℂ) else 0 := by
  by_cases hm : m = 0
  · subst hm; simp
  · rw [if_neg hm]
    have hne : (m : ℂ) * 𝒜 ≠ 0 := mul_ne_zero (Int.cast_ne_zero.mpr hm) Ģ
    have hderiv : ∀ θ ∈ 𝔄 (0 : ℝ) (2 * Real.pi),
        HasDerivAt (fun x : ℝ => 𝒝 ((m : ℂ) * (x : ℂ) * 𝒜) / ((m : ℂ) * 𝒜))
          (𝒝 ((m : ℂ) * (θ : ℂ) * 𝒜)) θ := fun θ _ => by
      have h1 : HasDerivAt (fun x : ℝ => (m : ℂ) * (x : ℂ) * 𝒜) ((m : ℂ) * 𝒜) θ := by
        have h0 : HasDerivAt (fun x : ℝ => (x : ℂ)) 1 θ := 𝓐.hasDerivAt
        have h2 := (h0.const_mul (m : ℂ)).mul_const 𝒜
        simpa [mul_one] using h2
      have h3 := h1.cexp.div_const ((m : ℂ) * 𝒜)
      have h4 : 𝒝 ((m : ℂ) * (θ : ℂ) * 𝒜) * ((m : ℂ) * 𝒜) /
          ((m : ℂ) * 𝒜) = 𝒝 ((m : ℂ) * (θ : ℂ) * 𝒜) :=
        mul_div_cancel_right₀ _ hne
      exact h3.congr_deriv h4
    have hint : IntervalIntegrable (fun θ : ℝ => 𝒝 ((m : ℂ) * (θ : ℂ) * 𝒜))
        volume 0 (2 * Real.pi) :=
      (Continuous.intervalIntegrable (by fun_prop) _ _)
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
    have h2pi : 𝒝 ((m : ℂ) * ((2 * Real.pi : ℝ) : ℂ) * 𝒜) = 1 := by
      have : (m : ℂ) * ((2 * Real.pi : ℝ) : ℂ) * 𝒜 = (m : ℂ) * (2 * Real.pi * 𝒜) := by
        push_cast; ring
      rw [this]
      exact Ę m
    rw [h2pi]; simp

/-- Elementary Borel-Caratheodory coefficient bound via Fourier orthogonality on a circle. -/
lemma norm_taylor_coeff_le_of_re_le {h : ℂ → ℂ} (hh : Differentiable ℂ h)
    (c : ℂ) {R M : ℝ} (hR : 0 < R)
    (hM : ∀ θ : ℝ, (h (c + (R : ℂ) * 𝒝 ((θ : ℂ) * 𝒜))).re ≤ M)
    (n : ℕ) (hn : 1 ≤ n) :
    ‖(n ! : ℂ)⁻¹ * iteratedDeriv n h c‖ * R ^ n ≤ 2 * (M - (h c).re) := by
  let a : ℕ → ℂ := fun k => (k ! : ℂ)⁻¹ * iteratedDeriv k h c
  have hsumR : Summable (fun k : ℕ => ‖a k‖ * R ^ k) := by
    have h2R : Summable (fun k : ℕ => ‖a k * ((2 * R : ℝ) : ℂ) ^ k‖) := by
      have hts := (𝒿 hh c (c + ((2 * R : ℝ) : ℂ))).summable
      have hts' : Summable (fun k : ℕ => a k * ((2 * R : ℝ) : ℂ) ^ k) := by
        refine hts.congr fun k => ?_
        simp [a, smul_eq_mul]; ring
      have hts2 := (𝒿 hh c (c + ((4 * R : ℝ) : ℂ))).summable
      have hts2' : Summable (fun k : ℕ => a k * ((4 * R : ℝ) : ℂ) ^ k) := by
        refine hts2.congr fun k => ?_
        simp [a, smul_eq_mul]; ring
      have htend : Tendsto (fun k : ℕ => ‖a k * ((4 * R : ℝ) : ℂ) ^ k‖) atTop (𝓝 0) := by
        have h := (𝔺 ▸ hts2'.tendsto_cofinite_zero).norm
        simpa only [norm_zero] using h
      obtain ⟨N, hN⟩ := (Metric.tendsto_atTop.mp htend) 1 zero_lt_one
      let b : ℕ → ℝ := fun k => ‖a k‖ * (4 * R) ^ k
      have hne_rng : (𝒦 (N + 1)).Nonempty := ⟨0, 𝓎.mpr (𝔳 N)⟩
      let B : ℝ := max 1 ((𝒦 (N + 1)).sup' hne_rng b)
      have hB : ∀ k : ℕ, ‖a k‖ * (4 * R) ^ k ≤ B := fun k => by
        by_cases hk : k < N + 1
        · exact le_trans (𝕜 b (𝓎.mpr hk)) (le_max_right _ _)
        · have h1 := hN k (by omega)
          rw [𝕎, sub_zero, abs_of_nonneg (norm_nonneg _)] at h1
          have h2 : ‖a k‖ * (4 * R) ^ k = ‖a k * ((4 * R : ℝ) : ℂ) ^ k‖ := by
            symm; rw [norm_mul, norm_pow, 𝒡, 𝒢 (by linarith)]
          rw [h2]; exact le_trans h1.le (le_max_left _ _)
      refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun k => ?_)
        ((summable_geometric_of_lt_one (by norm_num) (by norm_num : (1 / 2 : ℝ) < 1)).mul_left B)
      rw [norm_mul, norm_pow, 𝒡, 𝒢 (by linarith)]
      have hpow : (2 * R) ^ k = (4 * R) ^ k * (1 / 2 : ℝ) ^ k := by
        rw [← mul_pow]; congr 1; ring
      rw [hpow, ← mul_assoc]
      exact mul_le_mul_of_nonneg_right (hB k) (by positivity)
    refine h2R.of_nonneg_of_le (fun _ => by positivity) (fun k => ?_)
    have hrhs : ‖a k * ((2 * R : ℝ) : ℂ) ^ k‖ = ‖a k‖ * (2 * R) ^ k := by
      rw [norm_mul, norm_pow, 𝒡, 𝒢 (by linarith)]
    rw [hrhs]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hR.le (by linarith) k) (norm_nonneg _)
  have hseries : ∀ θ : ℝ,
      h (c + (R : ℂ) * 𝒝 ((θ : ℂ) * 𝒜)) =
      ∑' k : ℕ, a k * (R : ℂ) ^ k * 𝒝 ((k : ℂ) * (θ : ℂ) * 𝒜) := fun θ => by
    have h1 := (𝒿 hh c
      (c + (R : ℂ) * 𝒝 ((θ : ℂ) * 𝒜))).tsum_eq.symm
    rw [h1]
    refine tsum_congr fun k => ?_
    rw [add_sub_cancel_left, smul_eq_mul, smul_eq_mul, mul_pow, ← 𝔚]
    dsimp [a]; ring_nf
  have hnorm_exp : ∀ (m : ℤ) (θ : ℝ), ‖𝒝 ((m : ℂ) * (θ : ℂ) * 𝒜)‖ = 1 := by
    intro m θ
    have : (m : ℂ) * (θ : ℂ) * 𝒜 = (((m : ℝ) * θ : ℝ) : ℂ) * 𝒜 := by
      push_cast; ring
    rw [this, 𝒵]
  have hint_pos : ∀ m : ℕ,
      ∫ θ in (0 : ℝ)..(2 * Real.pi),
        h (c + (R : ℂ) * 𝒝 ((θ : ℂ) * 𝒜)) * 𝒝 (-((m : ℂ) * (θ : ℂ) * 𝒜)) =
      (2 * Real.pi : ℂ) * a m * (R : ℂ) ^ m := by
    intro m
    let F : ℕ → ℝ → ℂ := fun k θ =>
      a k * (R : ℂ) ^ k * 𝒝 ((((k : ℤ) - (m : ℤ) : ℤ) : ℂ) * (θ : ℂ) * 𝒜)
    have hcongr : ∀ θ : ℝ,
        h (c + (R : ℂ) * 𝒝 ((θ : ℂ) * 𝒜)) * 𝒝 (-((m : ℂ) * (θ : ℂ) * 𝒜)) = ∑' k : ℕ, F k θ := fun θ => by
      rw [hseries θ, ← tsum_mul_right]
      refine tsum_congr fun k => ?_
      dsimp [F]
      rw [mul_assoc, ← 𝒹]
      congr 2; push_cast; ring
    simp_rw [hcongr]
    have hint_tsum : ∫ θ in (0 : ℝ)..(2 * Real.pi), ∑' k : ℕ, F k θ =
        ∑' k : ℕ, ∫ θ in (0 : ℝ)..(2 * Real.pi), F k θ := by
      rw [intervalIntegral.integral_of_le (by positivity)]
      simp_rw [intervalIntegral.integral_of_le (by positivity : (0 : ℝ) ≤ 2 * Real.pi)]
      refine (hasSum_integral_of_summable_integral_norm (F := F)
        (μ := volume.restrict (Set.Ioc (0 : ℝ) (2 * Real.pi))) (fun k => ?_) ?_).tsum_eq.symm
      · exact (Continuous.intervalIntegrable (by dsimp [F]; fun_prop) 0 (2 * Real.pi)).1
      · refine (hsumR.mul_left (2 * Real.pi)).of_nonneg_of_le
          (fun k => integral_nonneg fun _ => norm_nonneg _) (fun k => ?_)
        have hconst : ∀ θ : ℝ, ‖F k θ‖ = ‖a k‖ * R ^ k := fun θ => by
          dsimp [F]
          rw [norm_mul, norm_mul, norm_pow, 𝒡, 𝒢 hR.le,
            hnorm_exp _ θ, mul_one]
        simp_rw [hconst]
        rw [setIntegral_const, smul_eq_mul, Measure.real_def, 𝔴,
          sub_zero, 𝓹 (by positivity)]
    rw [hint_tsum]
    have hterm : ∀ k : ℕ, ∫ θ in (0 : ℝ)..(2 * Real.pi), F k θ =
        if k = m then (2 * Real.pi : ℂ) * a m * (R : ℂ) ^ m else 0 := fun k => by
      dsimp [F]
      rw [intervalIntegral.integral_const_mul, integral_exp_int_mul_I]
      by_cases hkm : k = m
      · subst hkm; simp; ring
      · have hne : (k : ℤ) - (m : ℤ) ≠ 0 := by omega
        simp [hne, hkm]
    simp_rw [hterm, tsum_ite_eq]
  have hint_neg :
      ∫ θ in (0 : ℝ)..(2 * Real.pi),
        starRingEnd ℂ (h (c + (R : ℂ) * 𝒝 ((θ : ℂ) * 𝒜))) * 𝒝 (-((n : ℂ) * (θ : ℂ) * 𝒜)) = 0 := by
    let G : ℕ → ℝ → ℂ := fun k θ =>
      starRingEnd ℂ (a k) * (R : ℂ) ^ k * 𝒝 (((-((k : ℤ) + (n : ℤ)) : ℤ) : ℂ) * (θ : ℂ) * 𝒜)
    have hcongr : ∀ θ : ℝ,
        starRingEnd ℂ (h (c + (R : ℂ) * 𝒝 ((θ : ℂ) * 𝒜))) * 𝒝 (-((n : ℂ) * (θ : ℂ) * 𝒜)) = ∑' k : ℕ, G k θ := fun θ => by
      rw [hseries θ]
      have hsθ : Summable (fun k : ℕ => a k * (R : ℂ) ^ k * 𝒝 ((k : ℂ) * (θ : ℂ) * 𝒜)) := by
        refine Summable.of_norm_bounded hsumR fun k => ?_
        rw [norm_mul, norm_mul, norm_pow, 𝒡, 𝒢 hR.le,
          show (k : ℂ) * (θ : ℂ) * 𝒜 = (((k : ℝ) * θ : ℝ) : ℂ) * 𝒜 by push_cast; ring, 𝒵, mul_one]
      have hconj_tsum : starRingEnd ℂ (∑' k : ℕ, a k * (R : ℂ) ^ k * 𝒝 ((k : ℂ) * (θ : ℂ) * 𝒜)) =
          ∑' k : ℕ, starRingEnd ℂ (a k * (R : ℂ) ^ k * 𝒝 ((k : ℂ) * (θ : ℂ) * 𝒜)) :=
        (hsθ.hasSum.map (starRingEnd ℂ).toAddMonoidHom 𝓒).tsum_eq.symm
      rw [hconj_tsum, ← tsum_mul_right]
      refine tsum_congr fun k => ?_
      dsimp [G]
      simp only [map_mul, map_pow, 𝓇, ← 𝔪,
        map_natCast, 𝓮]
      rw [mul_assoc, ← 𝒹]
      congr 2; push_cast; ring
    simp_rw [hcongr]
    have hint_tsum : ∫ θ in (0 : ℝ)..(2 * Real.pi), ∑' k : ℕ, G k θ =
        ∑' k : ℕ, ∫ θ in (0 : ℝ)..(2 * Real.pi), G k θ := by
      rw [intervalIntegral.integral_of_le (by positivity)]
      simp_rw [intervalIntegral.integral_of_le (by positivity : (0 : ℝ) ≤ 2 * Real.pi)]
      refine (hasSum_integral_of_summable_integral_norm (F := G)
        (μ := volume.restrict (Set.Ioc (0 : ℝ) (2 * Real.pi))) (fun k => ?_) ?_).tsum_eq.symm
      · exact (Continuous.intervalIntegrable (by dsimp [G]; fun_prop) 0 (2 * Real.pi)).1
      · refine (hsumR.mul_left (2 * Real.pi)).of_nonneg_of_le
          (fun k => integral_nonneg fun _ => norm_nonneg _) (fun k => ?_)
        have hconst : ∀ θ : ℝ, ‖G k θ‖ = ‖a k‖ * R ^ k := fun θ => by
          dsimp [G]
          rw [norm_mul, norm_mul, RCLike.norm_conj, norm_pow, 𝒡, 𝒢 hR.le, hnorm_exp _ θ, mul_one]
        simp_rw [hconst]
        rw [setIntegral_const, smul_eq_mul, Measure.real_def, 𝔴,
          sub_zero, 𝓹 (by positivity)]
    rw [hint_tsum]
    have hall0 : ∀ k : ℕ, ∫ θ in (0 : ℝ)..(2 * Real.pi), G k θ = 0 := fun k => by
      dsimp [G]
      rw [intervalIntegral.integral_const_mul, integral_exp_int_mul_I]
      have hne : -((k : ℤ) + (n : ℤ)) ≠ 0 := by omega
      rw [if_neg hne, mul_zero]
    simp [hall0]
  -- Combine hint_pos n and hint_neg to extract Re(h)
  have hcont_h : Continuous (fun θ : ℝ => h (c + (R : ℂ) * 𝒝 ((θ : ℂ) * 𝒜))) :=
    hh.continuous.comp (by fun_prop)
  have hint_M : ∫ θ in (0 : ℝ)..(2 * Real.pi),
      (M : ℂ) * 𝒝 (-((n : ℂ) * (θ : ℂ) * 𝒜)) = 0 := by
    rw [intervalIntegral.integral_const_mul]
    have h1 := integral_exp_int_mul_I (-(n : ℤ))
    have hne : -(n : ℤ) ≠ 0 := by omega
    rw [if_neg hne] at h1
    have h2 : (fun θ : ℝ => 𝒝 (-((n : ℂ) * (θ : ℂ) * 𝒜))) =
        (fun θ : ℝ => 𝒝 (((-(n : ℤ) : ℤ) : ℂ) * (θ : ℂ) * 𝒜)) := by
      ext θ; congr 1; push_cast; ring
    rw [h2, h1, mul_zero]
  have hint_re_n : ∫ θ in (0 : ℝ)..(2 * Real.pi),
      ((M - (h (c + (R : ℂ) * 𝒝 ((θ : ℂ) * 𝒜))).re : ℝ) : ℂ) * 𝒝 (-((n : ℂ) * (θ : ℂ) * 𝒜)) =
      -(Real.pi : ℂ) * a n * (R : ℂ) ^ n := by
    have hsub : ∀ θ : ℝ,
        ((M - (h (c + (R : ℂ) * 𝒝 ((θ : ℂ) * 𝒜))).re : ℝ) : ℂ) * 𝒝 (-((n : ℂ) * (θ : ℂ) * 𝒜)) =
        (M : ℂ) * 𝒝 (-((n : ℂ) * (θ : ℂ) * 𝒜)) -
          (1 / 2 : ℂ) * (h (c + (R : ℂ) * 𝒝 ((θ : ℂ) * 𝒜)) * 𝒝 (-((n : ℂ) * (θ : ℂ) * 𝒜)) +
          starRingEnd ℂ (h (c + (R : ℂ) * 𝒝 ((θ : ℂ) * 𝒜))) * 𝒝 (-((n : ℂ) * (θ : ℂ) * 𝒜))) := fun θ => by
      have hre := Ğ (h (c + (R : ℂ) * 𝒝 ((θ : ℂ) * 𝒜)))
      push_cast at hre ⊢
      linear_combination (1 / 2 : ℂ) * 𝒝 (-((n : ℂ) * (θ : ℂ) * 𝒜)) * hre
    simp_rw [hsub]
    have hi1 : IntervalIntegrable (fun θ : ℝ => (M : ℂ) * 𝒝 (-((n : ℂ) * (θ : ℂ) * 𝒜)))
        volume 0 (2 * Real.pi) := Continuous.intervalIntegrable (by fun_prop) _ _
    have hi2 : IntervalIntegrable (fun θ : ℝ => h (c + (R : ℂ) * 𝒝 ((θ : ℂ) * 𝒜)) * 𝒝 (-((n : ℂ) * (θ : ℂ) * 𝒜))) volume 0 (2 * Real.pi) :=
      Continuous.intervalIntegrable (hcont_h.mul (by fun_prop)) _ _
    have hi3 : IntervalIntegrable (fun θ : ℝ => starRingEnd ℂ (h (c + (R : ℂ) * 𝒝 ((θ : ℂ) * 𝒜))) * 𝒝 (-((n : ℂ) * (θ : ℂ) * 𝒜))) volume 0 (2 * Real.pi) :=
      Continuous.intervalIntegrable ((𝓒.comp hcont_h).mul (by fun_prop)) _ _
    rw [intervalIntegral.integral_sub hi1 ((hi2.add hi3).const_mul _),
      hint_M, intervalIntegral.integral_const_mul, intervalIntegral.integral_add hi2 hi3,
      hint_pos n, hint_neg]
    ring
  -- Mean value of Re(h) on the circle equals Re(h(c))
  have hint_re_0 : ∫ θ in (0 : ℝ)..(2 * Real.pi),
      (M - (h (c + (R : ℂ) * 𝒝 ((θ : ℂ) * 𝒜))).re) =
      2 * Real.pi * (M - (h c).re) := by
    have h0 := hint_pos 0
    simp only [𝔬, zero_mul, neg_zero, 𝔖, mul_one, pow_zero, a,
      Nat.factorial_zero, 𝕯, inv_one, one_mul, iteratedDeriv_zero] at h0
    have h0re : ∫ θ in (0 : ℝ)..(2 * Real.pi),
        (h (c + (R : ℂ) * 𝒝 ((θ : ℂ) * 𝒜))).re = 2 * Real.pi * (h c).re := by
      have hch : IntervalIntegrable
          (fun θ : ℝ => h (c + (R : ℂ) * 𝒝 ((θ : ℂ) * 𝒜))) volume 0 (2 * Real.pi) :=
        hcont_h.intervalIntegrable 0 (2 * Real.pi)
      have hcomp := 𝔨.intervalIntegral_comp_comm hch
      rw [h0] at hcomp
      simpa using hcomp
    have hci : IntervalIntegrable (fun _ : ℝ => M) volume 0 (2 * Real.pi) := intervalIntegrable_const
    have hcont_re : Continuous (fun θ : ℝ => (h (c + (R : ℂ) * 𝒝 ((θ : ℂ) * 𝒜))).re) :=
      𝓺.comp hcont_h
    have hcre : IntervalIntegrable
        (fun θ : ℝ => (h (c + (R : ℂ) * 𝒝 ((θ : ℂ) * 𝒜))).re) volume 0 (2 * Real.pi) :=
      hcont_re.intervalIntegrable 0 (2 * Real.pi)
    rw [intervalIntegral.integral_sub hci hcre,
      intervalIntegral.integral_const, sub_zero, smul_eq_mul, h0re]
    ring
  have hnorm_bound : Real.pi * (‖a n‖ * R ^ n) ≤ 2 * Real.pi * (M - (h c).re) := by
    have h1 := intervalIntegral.norm_integral_le_integral_norm (μ := volume) (a := (0 : ℝ)) (b := 2 * Real.pi)
      (f := fun θ : ℝ =>
        ((M - (h (c + (R : ℂ) * 𝒝 ((θ : ℂ) * 𝒜))).re : ℝ) : ℂ) * 𝒝 (-((n : ℂ) * (θ : ℂ) * 𝒜))) (by positivity)
    rw [hint_re_n] at h1
    have hlhs : ‖-(Real.pi : ℂ) * a n * (R : ℂ) ^ n‖ = Real.pi * (‖a n‖ * R ^ n) := by
      rw [norm_mul, norm_mul, norm_neg, 𝒡, 𝒢 𝒾.le,
        norm_pow, 𝒡, 𝒢 hR.le, mul_assoc]
    have hrhs : ∫ θ in (0 : ℝ)..(2 * Real.pi),
        ‖((M - (h (c + (R : ℂ) * 𝒝 ((θ : ℂ) * 𝒜))).re : ℝ) : ℂ) * 𝒝 (-((n : ℂ) * (θ : ℂ) * 𝒜))‖ =
        2 * Real.pi * (M - (h c).re) := by
      rw [← hint_re_0]
      refine intervalIntegral.integral_congr fun θ _ => ?_
      have hnn : 0 ≤ M - (h (c + (R : ℂ) * 𝒝 ((θ : ℂ) * 𝒜))).re := by
        linarith [hM θ]
      rw [norm_mul, 𝒡, 𝒢 hnn,
        show -((n : ℂ) * (θ : ℂ) * 𝒜) = (((-(n : ℝ)) * θ : ℝ) : ℂ) * 𝒜 by
          push_cast; ring, 𝒵, mul_one]
    linarith
  nlinarith [𝒾]

/- ### Step 4: 1D Pigeonhole on [X, 2 * X] and discrete zeros -/

lemma pigeonhole_radius {X : ℝ} (hX : 0 < X) (S : Finset ℝ) :
    ∃ R ∈ Set.Icc X (2 * X), ∀ g ∈ S, X / (2 * (S.card + 1 : ℝ)) ≤ |R - g| := by
  let M : ℕ := S.card
  let Rpt : ℕ → ℝ := fun j => X + ((2 * (j : ℝ) + 1) / (2 * (M + 1 : ℝ))) * X
  let δ : ℝ := X / (2 * (M + 1 : ℝ))
  have hM1 : (0 : ℝ) < (M + 1 : ℝ) := by positivity
  have hδpos : 0 < δ := by positivity
  have hmem : ∀ j ∈ 𝒦 (M + 1), Rpt j ∈ Set.Icc X (2 * X) := by
    intro j hj
    have hjlt : j < M + 1 := 𝓎.mp hj
    have hjle : (j : ℝ) ≤ (M : ℝ) := by exact_mod_cast (show j ≤ M by omega)
    constructor
    · dsimp [Rpt]
      have : 0 ≤ (2 * (j : ℝ) + 1) / (2 * (M + 1 : ℝ)) * X := by positivity
      linarith
    · dsimp [Rpt]
      have hfrac : (2 * (j : ℝ) + 1) / (2 * (M + 1 : ℝ)) ≤ 1 := by
        rw [div_le_one (by positivity)]; linarith
      nlinarith
  have hsep : ∀ j1 j2 : ℕ, j1 ≠ j2 → 2 * δ ≤ |Rpt j1 - Rpt j2| := by
    intro j1 j2 hne
    have hdiff : Rpt j1 - Rpt j2 = (((j1 : ℝ) - (j2 : ℝ)) / (M + 1 : ℝ)) * X := by
      dsimp [Rpt]; field_simp [hM1.ne']; ring
    rw [hdiff, abs_mul, abs_div, abs_of_pos hM1, abs_of_pos hX]
    have habs : (1 : ℝ) ≤ |(j1 : ℝ) - (j2 : ℝ)| := by
      rcases lt_or_gt_of_ne hne with h | h
      · have hle : (j1 : ℝ) + 1 ≤ (j2 : ℝ) := by exact_mod_cast h
        rw [abs_of_neg (by linarith)]
        linarith
      · have hle : (j2 : ℝ) + 1 ≤ (j1 : ℝ) := by exact_mod_cast h
        rw [abs_of_pos (by linarith)]
        linarith
    dsimp [δ]
    have h2δ : 2 * (X / (2 * (M + 1 : ℝ))) = (1 / (M + 1 : ℝ)) * X := by field_simp [hM1.ne']
    rw [h2δ]
    exact mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right habs hM1.le) hX.le
  -- Every g ∈ S is within < δ of at most one j ∈ range (M + 1)
  let bad := (𝒦 (M + 1)).filter (fun j => ∃ g ∈ S, |Rpt j - g| < δ)
  have hbad_card : bad.card ≤ S.card := by
    have hchoose : ∀ j ∈ bad, ∃ g ∈ S, |Rpt j - g| < δ := fun j hj => (𝒻.mp hj).2
    classical
    let f : ℕ → ℝ := fun j => if hj : j ∈ bad then (hchoose j hj).choose else 0
    refine ķ f (fun j hj => ?_) (fun j1 hj1 j2 hj2 heq => ?_)
    · simp only [𝕚] at hj ⊢
      dsimp [f]; rw [dif_pos hj]; exact (hchoose j hj).choose_spec.1
    · simp only [𝕚] at hj1 hj2
      dsimp [f] at heq
      rw [dif_pos hj1, dif_pos hj2] at heq
      by_contra hne
      have h1 := (hchoose j1 hj1).choose_spec.2
      have h2 := (hchoose j2 hj2).choose_spec.2
      rw [← heq] at h2
      have htri : |Rpt j1 - Rpt j2| ≤ |Rpt j1 - (hchoose j1 hj1).choose| +
          |Rpt j2 - (hchoose j1 hj1).choose| := by
        have := abs_sub_le (Rpt j1) (hchoose j1 hj1).choose (Rpt j2)
        rwa [abs_sub_comm (hchoose j1 hj1).choose (Rpt j2)] at this
      have hs := hsep j1 j2 hne
      linarith
  have hlt : bad.card < (𝒦 (M + 1)).card := by
    rw [Ķ]; dsimp [M]; omega
  obtain ⟨j, hj_mem, hj_not⟩ := ĵ hlt
  refine ⟨Rpt j, hmem j hj_mem, fun g hg => ?_⟩
  by_contra hlt'
  push Not at hlt'
  exact hj_not (𝒻.mpr ⟨hj_mem, g, hg, hlt'⟩)

lemma finite_zeros_on_Ioc (T : ℝ) :
    Set.Finite {g : ℝ | 0 < g ∧ g ≤ T ∧ zetaReg (1 / 2 + (g : ℂ) * 𝒜) = 0} := by
  let K : Set ℂ := (fun g : ℝ => (1 / 2 : ℂ) + (g : ℂ) * 𝒜) '' Set.Icc 0 T
  have hK_compact : IsCompact K := isCompact_Icc.image (by fun_prop)
  let Z : Set ℂ := {z ∈ K | zetaReg z = 0}
  have hZ_closed : IsClosed Z :=
    hK_compact.isClosed.inter (isClosed_eq zetaReg_differentiable.continuous continuous_const)
  have hZ_compact : IsCompact Z := hK_compact.of_isClosed_subset hZ_closed (Set.sep_subset K _)
  have hZ_discrete : ∀ z ∈ Z, ∃ U ∈ 𝓝 z, U ∩ Z = {z} := by
    intro z hz
    have hne_all : ¬ 𝖜 zetaReg 0 𝔎 := fun heq =>
      zetaReg_real_ne_zero (by norm_num : (0 : ℝ) < 1) (heq (𝓁 (1 : ℂ)))
    have han : AnalyticOnNhd ℂ zetaReg 𝔎 :=
      zetaReg_differentiable.differentiableOn.analyticOnNhd isOpen_univ
    have hnotfreq : ¬ ∃ᶠ w in 𝓝[≠] z, zetaReg w = 0 := fun hfreq =>
      hne_all (han.eqOn_zero_of_preconnected_of_frequently_eq_zero isPreconnected_univ
        (𝓁 z) hfreq)
    rw [ĺ, eventually_nhdsWithin_iff] at hnotfreq
    obtain ⟨U, hU_sub, hU_open, hzU⟩ := eventually_nhds_iff.mp hnotfreq
    refine ⟨U, hU_open.mem_nhds hzU, ?_⟩
    ext w
    simp only [Set.mem_inter_iff, 𝔹]
    constructor
    · rintro ⟨hwU, hwZ⟩
      by_contra hwne
      exact hU_sub w hwU hwne hwZ.2
    · rintro rfl; exact ⟨hzU, hz⟩
  have hZ_fin : Z.Finite := by
    have hopen_cov : Z ⊆ ⋃ z : Z, interior (hZ_discrete z.1 z.2).choose := fun z hz =>
      𝓫.mpr ⟨⟨z, hz⟩, mem_interior_iff_mem_nhds.mpr (hZ_discrete z hz).choose_spec.1⟩
    obtain ⟨F, hF⟩ := hZ_compact.elim_finite_subcover
      (fun z : Z => interior (hZ_discrete z.1 z.2).choose)
      (fun z => isOpen_interior) hopen_cov
    have hsub : Z ⊆ F.image Subtype.val := by
      intro w hw
      have hwU := hF hw
      simp only [𝓫] at hwU
      obtain ⟨z, hzF, hwint⟩ := hwU
      have hwmem : w ∈ (hZ_discrete z.1 z.2).choose ∩ Z := ⟨interior_subset hwint, hw⟩
      rw [(hZ_discrete z.1 z.2).choose_spec.2, 𝔹] at hwmem
      subst hwmem
      exact 𝕚.mpr (ı Subtype.val hzF)
    exact (F.image Subtype.val).finite_toSet.subset hsub
  have hinj : Set.InjOn (fun g : ℝ => (1 / 2 : ℂ) + (g : ℂ) * 𝒜)
      {g : ℝ | 0 < g ∧ g ≤ T ∧ zetaReg (1 / 2 + (g : ℂ) * 𝒜) = 0} := by
    intro g1 _ g2 _ heq
    have := congrArg 𝔊 heq
    simpa using this
  refine 𝖛 (hZ_fin.subset ?_) hinj
  rintro _ ⟨g, ⟨hg0, hgT, hgz⟩, rfl⟩
  exact ⟨⟨g, ⟨hg0.le, hgT⟩, rfl⟩, hgz⟩

lemma analyticOrderAt_finset_prod_aux {ι : Type*} (s : Finset ι) (F : ι → ℂ → ℂ) (z : ℂ)
    (hF : ∀ i ∈ s, AnalyticAt ℂ (F i) z) :
    analyticOrderAt (fun w => ∏ i ∈ s, F i w) z = ∑ i ∈ s, analyticOrderAt (F i) z := by
  classical
  induction s using 𝕱 with
  | empty =>
    simp only [į, 𝖁]
    exact analyticAt_const.analyticOrderAt_eq_zero.mpr one_ne_zero
  | @insert a s ha ih =>
    have hFa : AnalyticAt ℂ (F a) z := hF a (𝔯 a s)
    have hFs : AnalyticAt ℂ (fun w => ∏ i ∈ s, F i w) z := 𝔁 s fun i hi => hF i (𝓢 hi)
    have hprod_eq : (fun w => ∏ i ∈ insert a s, F i w) = F a * (fun w => ∏ i ∈ s, F i w) := by
      ext w; simp [𝕃 ha]
    rw [hprod_eq, analyticOrderAt_mul hFa hFs, 𝕺 ha,
      ih (fun i hi => hF i (𝓢 hi))]

set_option maxHeartbeats 1600000 in
theorem critical_line_zero_count_param (M_param : ℝ) (hM_param : 0 < M_param)
    (hRH : ∀ s : ℂ, 1 / 2 < s.re → zetaReg s ≠ 0) :
    ∃ (T : ℝ) (Z : Finset ℝ), 2 ≤ T ∧
      (∀ g : ℝ, g ∈ Z ↔ 0 < g ∧ g ≤ T ∧ zetaReg (1 / 2 + (g : ℂ) * 𝒜) = 0) ∧
      M_param * T < ∑ g ∈ Z.filter (fun g => 1 ≤ g ∧ g ≤ T / 2),
        ((analyticOrderAt zetaReg (1 / 2 + (g : ℂ) * 𝒜)).toNat : ℝ) := by
  classical
  -- Step 5a: All zeros of xiZeta lie on Re(s) = 1/2 with Im(s) ≠ 0
  have hxi_nz_off : ∀ s : ℂ, s.re ≠ 1 / 2 → xiZeta s ≠ 0 := by
    intro s hs
    rcases lt_or_gt_of_ne hs with hlt | hgt
    · have h1s : 1 / 2 < (1 - s).re := by simp; linarith
      have hne1 : xiZeta (1 - s) ≠ 0 := by
        rw [xiZeta_eq_mul_zetaReg_mul_gammaℝ (by linarith)]
        have h1sne : (1 - s) ≠ 0 := fun h => by rw [h, zero_re] at h1s; linarith
        exact mul_ne_zero (mul_ne_zero h1sne (hRH (1 - s) h1s))
          (Complex.Gammaℝ_ne_zero_of_re_pos (by linarith))
      rwa [xiZeta_functional_eq] at hne1
    · rw [xiZeta_eq_mul_zetaReg_mul_gammaℝ (by linarith)]
      have hsne : s ≠ 0 := fun h => by rw [h, zero_re] at hgt; linarith
      exact mul_ne_zero (mul_ne_zero hsne (hRH s hgt))
        (Complex.Gammaℝ_ne_zero_of_re_pos (by linarith))
  have hxi_half_ne : xiZeta (1 / 2 : ℂ) ≠ 0 := by
    rw [xiZeta_eq_mul_zetaReg_mul_gammaℝ (by norm_num)]
    exact mul_ne_zero (mul_ne_zero (by norm_num) (by simpa using zetaReg_real_ne_zero (by norm_num : (0 : ℝ) < 1 / 2)))
      (Complex.Gammaℝ_ne_zero_of_re_pos (by norm_num))
  -- Analytic orders of xiZeta and zetaReg agree on Re(s) = 1/2, and are symmetric under conjugation
  have hord_xi_eq_L : ∀ g : ℝ,
      analyticOrderAt xiZeta (1 / 2 + (g : ℂ) * 𝒜) =
      analyticOrderAt zetaReg (1 / 2 + (g : ℂ) * 𝒜) := by
    intro g
    set z : ℂ := 1 / 2 + (g : ℂ) * 𝒜
    have hre : 0 < z.re := by simp [z]
    have hev : xiZeta =ᶠ[𝓝 z] fun w => zetaReg w * (w * Complex.Gammaℝ w) := by
      refine 𝒩
        ((continuous_re.isOpen_preimage _ isOpen_Ioi).mem_nhds hre) ?_
      intro w hw; rw [xiZeta_eq_mul_zetaReg_mul_gammaℝ hw]; ring
    have hG_an : AnalyticAt ℂ (fun w => w * Complex.Gammaℝ w) z := by
      have hopen : IsOpen {w : ℂ | 0 < w.re} := continuous_re.isOpen_preimage _ isOpen_Ioi
      have hdiff : DifferentiableOn ℂ (fun w => w * Complex.Gammaℝ w) {w : ℂ | 0 < w.re} := by
        intro w hw
        have hw' : 0 < w.re := hw
        have hwre : 0 < (w / 2).re := by simp only [div_ofNat_re]; linarith
        have hGdiff : DifferentiableAt ℂ 𝒨 (w / 2) := 𝕌 _ (fun m => by
            intro hm
            have := congrArg 𝓃 hm
            simp only [neg_re, natCast_re] at this
            linarith [𝒳 (α := ℝ) m])
        have hpi : DifferentiableAt ℂ (fun u : ℂ => (Real.pi : ℂ) ^ (-u / 2)) w :=
          (differentiableAt_const _).cpow
            (differentiableAt_id.neg.div_const 2)
            (Or.inl (by simp; exact 𝒾))
        have hcomp : DifferentiableAt ℂ (fun u : ℂ => 𝒨 (u / 2)) w :=
          hGdiff.comp w (differentiableAt_id.div_const 2)
        have hmul : DifferentiableAt ℂ
            (fun u : ℂ => u * ((Real.pi : ℂ) ^ (-u / 2) * 𝒨 (u / 2))) w :=
          differentiableAt_id.fun_mul (hpi.fun_mul hcomp)
        have heq : (fun u : ℂ => u * ((Real.pi : ℂ) ^ (-u / 2) * 𝒨 (u / 2))) =
            (fun u : ℂ => u * Complex.Gammaℝ u) := by
          ext u; simp [Complex.Gammaℝ_def]
        rw [heq] at hmul
        exact hmul.differentiableWithinAt
      exact (hdiff.analyticOnNhd hopen) z hre
    have hG_nz : z * Complex.Gammaℝ z ≠ 0 := by
      have hz0 : z ≠ 0 := fun h => by rw [h, zero_re] at hre; linarith
      exact mul_ne_zero hz0 (Complex.Gammaℝ_ne_zero_of_re_pos hre)
    rw [analyticOrderAt_congr hev]
    change analyticOrderAt (zetaReg * fun w => w * Complex.Gammaℝ w) z = analyticOrderAt zetaReg z
    rw [analyticOrderAt_mul (zetaReg_differentiable.analyticAt z) hG_an,
      hG_an.analyticOrderAt_eq_zero.mpr hG_nz, add_zero]
  have hord_xi_ne_top : ∀ z : ℂ, analyticOrderAt xiZeta z ≠ ⊤ := by
    intro z
    rw [ne_eq, analyticOrderAt_eq_top]
    intro hev
    have h0 := (xiZeta_differentiable.differentiableOn.analyticOnNhd isOpen_univ).eqOn_zero_of_preconnected_of_eventuallyEq_zero
      isPreconnected_univ (𝓁 z) hev (𝓁 (1 / 2 : ℂ))
    exact hxi_half_ne h0
  have hord_xi_conj : ∀ g : ℝ,
      analyticOrderAt xiZeta (1 / 2 - (g : ℂ) * 𝒜) =
      analyticOrderAt xiZeta (1 / 2 + (g : ℂ) * 𝒜) := by
    intro g
    set z : ℂ := 1 / 2 + (g : ℂ) * 𝒜
    set zc : ℂ := 1 / 2 - (g : ℂ) * 𝒜
    have hzc : starRingEnd ℂ z = zc := by
      dsimp [z, zc]
      simp only [map_add, map_mul, map_div₀, map_one, map_ofNat, 𝓇, 𝓮]
      ring
    have hzc' : starRingEnd ℂ zc = z := by
      rw [← hzc, 𝓠]
    have hfin := hord_xi_ne_top z
    obtain ⟨f, hf_an, hfz, hfeq⟩ := (xiZeta_differentiable.analyticAt z).analyticOrderAt_ne_top.mp hfin
    let n := analyticOrderNatAt xiZeta z
    have hn_eq : analyticOrderAt xiZeta z = (n : ℕ∞) := (𝓉 hfin).symm
    let fc : ℂ → ℂ := fun w => starRingEnd ℂ (f (starRingEnd ℂ w))
    have hfc_an : AnalyticAt ℂ fc zc := by
      have hdiff_on : ∀ᶠ w in 𝓝 z, DifferentiableAt ℂ f w :=
        (hf_an.eventually_analyticAt).mono fun w hw => hw.differentiableAt
      obtain ⟨U, hUsub, hUopen, hzU⟩ := eventually_nhds_iff.mp hdiff_on
      have hUc_open : IsOpen (starRingEnd ℂ ⁻¹' U) := hUopen.preimage 𝓒
      have hzcU : zc ∈ starRingEnd ℂ ⁻¹' U := by
        change starRingEnd ℂ zc ∈ U
        rwa [hzc']
      have hdiff_c : DifferentiableOn ℂ fc (starRingEnd ℂ ⁻¹' U) := fun w hw =>
        (differentiableAt_conj_comp (hUsub _ hw)).differentiableWithinAt
      exact (DifferentiableOn.analyticOnNhd hdiff_c hUc_open) zc hzcU
    have hfcz : fc zc ≠ 0 := by
      dsimp [fc]; rw [hzc']; exact (map_ne_zero (starRingEnd ℂ)).mpr hfz
    have hfeqc : ∀ᶠ w in 𝓝 zc, xiZeta w = (w - zc) ^ n • fc w := by
      have hnh : 𝖍 (starRingEnd ℂ) (𝓝 zc) (𝓝 z) := by
        simpa [hzc'] using 𝓒.tendsto zc
      filter_upwards [hnh hfeq] with w hw
      have h1 := congrArg (starRingEnd ℂ) hw
      rw [← xiZeta_conj, 𝓠, smul_eq_mul, map_mul, map_pow, map_sub, 𝓠, hzc] at h1
      simpa [fc, smul_eq_mul] using h1
    rw [hn_eq, (xiZeta_differentiable.analyticAt zc).analyticOrderAt_eq_natCast]
    exact ⟨fc, hfc_an, hfcz, hfeqc⟩
  -- Step 5b: Assume for contradiction that no cutoff T ≥ 2 has > 32 * T zeros on [1, T/2]
  by_contra hcontra
  have hbound_all : ∀ T : ℝ, 2 ≤ T →
      ∑ g ∈ ((finite_zeros_on_Ioc T).toFinset).filter (fun g => 1 ≤ g ∧ g ≤ T / 2),
        ((analyticOrderAt zetaReg (1 / 2 + (g : ℂ) * 𝒜)).toNat : ℝ) ≤ M_param * T := by
    intro T hT
    by_contra hgt
    push Not at hgt
    exact hcontra ⟨T, (finite_zeros_on_Ioc T).toFinset, hT,
      fun g => (finite_zeros_on_Ioc T).mem_toFinset, hgt⟩
  -- Define unit annulus blocks B k = zeros in (k, k + 1]
  let B : ℕ → Finset ℝ := fun k =>
    ((finite_zeros_on_Ioc (k + 1 : ℝ)).toFinset).filter (fun g => (k : ℝ) < g)
  let mult : ℝ → ℕ := fun g => (analyticOrderAt zetaReg (1 / 2 + (g : ℂ) * 𝒜)).toNat
  have hB_mem : ∀ k g, g ∈ B k ↔ (k : ℝ) < g ∧ g ≤ (k + 1 : ℝ) ∧
      zetaReg (1 / 2 + (g : ℂ) * 𝒜) = 0 := by
    intro k g
    simp only [B, 𝒻, 𝕔, 𝖌]
    constructor
    · rintro ⟨⟨_, hle, hz⟩, hgt⟩; exact ⟨hgt, hle, hz⟩
    · rintro ⟨hgt, hle, hz⟩
      exact ⟨⟨lt_of_le_of_lt (𝒳 k) hgt, hle, hz⟩, hgt⟩
  have hB_disj : Pairwise (fun k1 k2 => Disjoint (B k1) (B k2)) := by
    intro k1 k2 hne
    rw [𝔀]
    intro g hg1 hg2
    have h1 := (hB_mem k1 g).mp hg1
    have h2 := (hB_mem k2 g).mp hg2
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have : (k1 + 1 : ℝ) ≤ (k2 : ℝ) := by exact_mod_cast hlt
      linarith
    · have : (k2 + 1 : ℝ) ≤ (k1 : ℝ) := by exact_mod_cast hgt
      linarith
  -- Weight of block k and cumulative count Ncount K = ∑_{k < K} w k
  let w : ℕ → ℝ := fun k => ∑ g ∈ B k, (mult g : ℝ)
  let Ncount : ℕ → ℝ := fun K => ∑ k ∈ 𝒦 K, w k
  have hw_nn : ∀ k, 0 ≤ w k := fun k => 𝓻 fun _ _ => 𝒳 _
  have hNcount_le : ∀ K : ℕ, Ncount K ≤ w 0 + (2 * M_param) * (K : ℝ) := by
    intro K
    rcases K with _ | K
    · simp [Ncount, hw_nn 0]
    · by_cases hK0 : K = 0
      · subst hK0; simp [Ncount]; linarith
      · have hK1 : 1 ≤ K := by omega
        let T : ℝ := 2 * (K + 1 : ℝ)
        have hT2 : 2 ≤ T := by
          dsimp [T]
          have : (1 : ℝ) ≤ K := by exact_mod_cast hK1
          linarith
        have hsum_split : Ncount (K + 1) = w 0 + ∑ k ∈ 𝓅 1 (K + 1), w k := by
          dsimp [Ncount]
          simpa using ħ w (𝔳 K)
        rw [hsum_split]
        have hbi : ∑ k ∈ 𝓅 1 (K + 1), w k =
            ∑ g ∈ (𝓅 1 (K + 1)).biUnion B, (mult g : ℝ) := by
          rw [𝕂 (fun a _ b _ hab => hB_disj hab)]
        have hsub : (𝓅 1 (K + 1)).biUnion B ⊆
            ((finite_zeros_on_Ioc T).toFinset).filter (fun g => 1 ≤ g ∧ g ≤ T / 2) := by
          intro g hg
          obtain ⟨k, hk, hgk⟩ := 𝔍.mp hg
          obtain ⟨hk1, hkK⟩ := 𝔡.mp hk
          obtain ⟨hgt, hle, hz⟩ := (hB_mem k g).mp hgk
          simp only [𝒻, 𝕔, 𝖌]
          have h1k : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk1
          have hk1le : (k + 1 : ℝ) ≤ (K + 1 : ℝ) := by exact_mod_cast hkK
          refine ⟨⟨by linarith, by dsimp [T]; linarith, hz⟩, by linarith, by dsimp [T]; linarith⟩
        have hle_T := hbound_all T hT2
        have hle_sub : ∑ g ∈ (𝓅 1 (K + 1)).biUnion B, (mult g : ℝ) ≤
            ∑ g ∈ ((finite_zeros_on_Ioc T).toFinset).filter (fun g => 1 ≤ g ∧ g ≤ T / 2),
              (mult g : ℝ) := 𝓣 hsub fun _ _ _ => 𝒳 _
        have hT64 : M_param * T = (2 * M_param) * ((K + 1 : ℕ) : ℝ) := by dsimp [T]; push_cast; ring
        linarith
  -- Step 5c: Tail convergence of ∑_{k ≥ K0} w k / k^2 ≤ 5 * C0 / K0
  let C0 : ℝ := w 0 + 2 * M_param + 1
  have hC0pos : 0 < C0 := by dsimp [C0]; linarith [hw_nn 0]
  have hsum_tail_bound : ∀ K0 : ℕ, 1 ≤ K0 →
      Summable (fun k : ℕ => w (K0 + k) / ((K0 + k : ℕ) : ℝ) ^ 2) ∧
      ∑' k : ℕ, w (K0 + k) / ((K0 + k : ℕ) : ℝ) ^ 2 ≤ 5 * C0 / (K0 : ℝ) := by
    intro K0 hK0
    have htel_all : ∀ m : ℕ,
        ∑ k ∈ 𝒦 m, (1 / ((K0 + k : ℕ) : ℝ) - 1 / ((K0 + k + 1 : ℕ) : ℝ)) =
          1 / (K0 : ℝ) - 1 / ((K0 + m : ℕ) : ℝ) := by
      intro m
      induction m with
      | zero => simp
      | succ d ihd =>
        rw [𝓏, ihd]
        have hadd : K0 + (d + 1) = K0 + d + 1 := by omega
        rw [hadd]; ring
    have hpart_le : ∀ M : ℕ,
        ∑ k ∈ 𝒦 M, w (K0 + k) / ((K0 + k : ℕ) : ℝ) ^ 2 ≤ 5 * C0 / (K0 : ℝ) := by
      intro M
      rcases M with _ | M
      · simp; positivity
      · have hstep : ∀ k : ℕ, w (K0 + k) = Ncount (K0 + k + 1) - Ncount (K0 + k) := fun k => by
          dsimp [Ncount]; rw [𝓏]; ring
        have hsbp : ∑ k ∈ 𝒦 (M + 1), w (K0 + k) / ((K0 + k : ℕ) : ℝ) ^ 2 =
            Ncount (K0 + M + 1) / ((K0 + M : ℕ) : ℝ) ^ 2 -
            Ncount K0 / (K0 : ℝ) ^ 2 +
            ∑ k ∈ 𝒦 M, Ncount (K0 + k + 1) *
              (1 / ((K0 + k : ℕ) : ℝ) ^ 2 - 1 / ((K0 + k + 1 : ℕ) : ℝ) ^ 2) := by
          induction M with
          | zero => simp [hstep]; ring
          | succ m ih =>
            rw [𝓏, ih, 𝓏, hstep (m + 1)]
            have hadd : K0 + (m + 1) = K0 + m + 1 := by omega
            rw [hadd]
            ring
        rw [hsbp]
        have hN_nonneg : 0 ≤ Ncount K0 / (K0 : ℝ) ^ 2 := by
          refine div_nonneg (𝓻 fun _ _ => hw_nn _) (sq_nonneg _)
        have hterm_top : Ncount (K0 + M + 1) / ((K0 + M : ℕ) : ℝ) ^ 2 ≤ 2 * C0 / (K0 : ℝ) := by
          have h1 := hNcount_le (K0 + M + 1)
          have hKM : (K0 : ℝ) ≤ ((K0 + M : ℕ) : ℝ) := by exact_mod_cast 𝖐 K0 M
          have hKMpos : (0 : ℝ) < ((K0 + M : ℕ) : ℝ) := by positivity
          have hnum : Ncount (K0 + M + 1) ≤ 2 * C0 * ((K0 + M : ℕ) : ℝ) := by
            have h1' : (1 : ℝ) ≤ (K0 : ℝ) + (M : ℝ) := by
              have : (1 : ℝ) ≤ ((K0 + M : ℕ) : ℝ) := by exact_mod_cast (show 1 ≤ K0 + M by omega)
              simpa using this
            dsimp [C0] at *; push_cast at h1 ⊢; nlinarith [hw_nn 0]
          calc
            Ncount (K0 + M + 1) / ((K0 + M : ℕ) : ℝ) ^ 2
                ≤ (2 * C0 * ((K0 + M : ℕ) : ℝ)) / ((K0 + M : ℕ) : ℝ) ^ 2 :=
                  div_le_div_of_nonneg_right hnum (sq_nonneg _)
            _ = 2 * C0 / ((K0 + M : ℕ) : ℝ) := by field_simp [hKMpos.ne']
            _ ≤ 2 * C0 / (K0 : ℝ) := div_le_div_of_nonneg_left (by positivity) (by positivity) hKM
        have hsum_diff : ∑ k ∈ 𝒦 M, Ncount (K0 + k + 1) *
              (1 / ((K0 + k : ℕ) : ℝ) ^ 2 - 1 / ((K0 + k + 1 : ℕ) : ℝ) ^ 2) ≤
            3 * C0 / (K0 : ℝ) := by
          have htele : ∑ k ∈ 𝒦 M,
              (3 * C0) * (1 / ((K0 + k : ℕ) : ℝ) - 1 / ((K0 + k + 1 : ℕ) : ℝ)) ≤
              3 * C0 / (K0 : ℝ) := by
            rw [← 𝓿, htel_all M]
            have : 0 ≤ 1 / ((K0 + M : ℕ) : ℝ) := by positivity
            nlinarith [show (3 * C0) * (1 / (K0 : ℝ)) = 3 * C0 / (K0 : ℝ) by ring]
          refine le_trans ?_ htele
          refine 𝓂 fun k _ => ?_
          set x : ℝ := ((K0 + k : ℕ) : ℝ)
          have hx1 : 1 ≤ x := by dsimp [x]; exact_mod_cast (show 1 ≤ K0 + k by omega)
          have hxpos : 0 < x := by linarith
          have hx1pos : 0 < x + 1 := by linarith
          have hN_le : Ncount (K0 + k + 1) ≤ C0 * (x + 1) := by
            have h1 := hNcount_le (K0 + k + 1)
            dsimp [C0, x] at *; push_cast at h1 ⊢; nlinarith [hw_nn 0]
          have hdiff_nn : 0 ≤ 1 / x ^ 2 - 1 / (x + 1) ^ 2 := by
            rw [sub_nonneg]; exact one_div_le_one_div_of_le (sq_pos_of_pos hxpos) (by nlinarith)
          have hcast : ((K0 + k + 1 : ℕ) : ℝ) = x + 1 := by dsimp [x]; push_cast; ring
          rw [hcast]
          calc
            Ncount (K0 + k + 1) * (1 / x ^ 2 - 1 / (x + 1) ^ 2)
                ≤ (C0 * (x + 1)) * (1 / x ^ 2 - 1 / (x + 1) ^ 2) :=
                  mul_le_mul_of_nonneg_right hN_le hdiff_nn
            _ = C0 * ((2 * x + 1) / (x ^ 2 * (x + 1))) := by
                  field_simp [hxpos.ne', hx1pos.ne']; ring
            _ ≤ (3 * C0) * (1 / x - 1 / (x + 1)) := by
                  have : (3 * C0) * (1 / x - 1 / (x + 1)) = C0 * (3 / (x * (x + 1))) := by
                    field_simp [hxpos.ne', hx1pos.ne']; ring
                  rw [this]
                  refine mul_le_mul_of_nonneg_left ?_ hC0pos.le
                  rw [div_le_div_iff₀ (by positivity) (by positivity)]
                  nlinarith
        have hadd5 : 2 * C0 / (K0 : ℝ) + 3 * C0 / (K0 : ℝ) = 5 * C0 / (K0 : ℝ) := by ring
        linarith
    have hsum : Summable (fun k : ℕ => w (K0 + k) / ((K0 + k : ℕ) : ℝ) ^ 2) :=
      summable_of_sum_range_le (fun k => div_nonneg (hw_nn _) (sq_nonneg _)) hpart_le
    exact ⟨hsum, hsum.tsum_le_of_sum_range_le hpart_le⟩
  -- Step 5d: Annulus-blocked canonical product P(s)
  let Fblk : ℕ → ℂ → ℂ := fun k s =>
    ∏ g ∈ B k, (1 + (s - 1 / 2) ^ 2 / (g : ℂ) ^ 2) ^ (mult g)
  let tailLog : ℕ → ℂ → ℂ := fun K0 s =>
    ∑' k : ℕ, ∑ g ∈ B (K0 + k), (mult g : ℂ) * 𝓌 (1 + (s - 1 / 2) ^ 2 / (g : ℂ) ^ 2)
  let P : ℂ → ℂ := fun s => limUnder atTop (fun N : ℕ => ∏ k ∈ 𝒦 N, Fblk k s)
  -- Local representation of P on Metric.ball (1/2) R for K0 ≥ 2 * R + 1
  have hP_local : ∀ (R : ℝ), 0 < R → ∀ (K0 : ℕ), 1 ≤ K0 → 2 * R ≤ (K0 : ℝ) →
      DifferentiableOn ℂ (tailLog K0) (Metric.ball (1 / 2 : ℂ) R) ∧
      (∀ s ∈ Metric.ball (1 / 2 : ℂ) R,
        ‖tailLog K0 s‖ ≤ 8 * C0 * R ^ 2 / (K0 : ℝ) ∧
        P s = (∏ k ∈ 𝒦 K0, Fblk k s) * 𝒝 (tailLog K0 s)) := by
    intro R hR K0 hK0 h2R
    let termK : ℕ → ℂ → ℂ := fun k s =>
      ∑ g ∈ B (K0 + k), (mult g : ℂ) * 𝓌 (1 + (s - 1 / 2) ^ 2 / (g : ℂ) ^ 2)
    let u : ℕ → ℝ := fun k => (3 / 2 : ℝ) * R ^ 2 * (w (K0 + k) / ((K0 + k : ℕ) : ℝ) ^ 2)
    have hu_sum : Summable u := (hsum_tail_bound K0 hK0).1.mul_left _
    have hratio_le : ∀ k : ℕ, ∀ g ∈ B (K0 + k), ∀ s ∈ Metric.ball (1 / 2 : ℂ) R,
        ‖(s - 1 / 2) ^ 2 / (g : ℂ) ^ 2‖ ≤ 1 / 4 ∧
        ‖(s - 1 / 2) ^ 2 / (g : ℂ) ^ 2‖ ≤ R ^ 2 / ((K0 + k : ℕ) : ℝ) ^ 2 := by
      intro k g hg s hs
      have hgt : ((K0 + k : ℕ) : ℝ) < g := (hB_mem (K0 + k) g).mp hg |>.1
      have hKpos : (0 : ℝ) < ((K0 + k : ℕ) : ℝ) := by positivity
      have hgpos : 0 < g := hKpos.trans hgt
      have hsR : ‖s - 1 / 2‖ < R := by simpa [Metric.mem_ball, dist_eq_norm] using hs
      have hnorm_eq : ‖(s - 1 / 2) ^ 2 / (g : ℂ) ^ 2‖ = ‖s - 1 / 2‖ ^ 2 / g ^ 2 := by
        rw [norm_div, norm_pow, norm_pow, 𝒡, 𝒢 hgpos.le]
      rw [hnorm_eq]
      have hle_R : ‖s - 1 / 2‖ ^ 2 / g ^ 2 ≤ R ^ 2 / ((K0 + k : ℕ) : ℝ) ^ 2 := by
        refine div_le_div₀ (sq_nonneg R) (pow_le_pow_left₀ (norm_nonneg _) hsR.le 2)
          (sq_pos_of_pos hKpos) (pow_le_pow_left₀ hKpos.le hgt.le 2)
      have hle_quarter : R ^ 2 / ((K0 + k : ℕ) : ℝ) ^ 2 ≤ 1 / 4 := by
        have h2Rk : 2 * R ≤ ((K0 + k : ℕ) : ℝ) :=
          le_trans h2R (by exact_mod_cast 𝖐 K0 k)
        rw [div_le_iff₀ (sq_pos_of_pos hKpos)]
        nlinarith
      exact ⟨hle_R.trans hle_quarter, hle_R⟩
    have hterm_le : ∀ k : ℕ, ∀ s ∈ Metric.ball (1 / 2 : ℂ) R, ‖termK k s‖ ≤ u k := by
      intro k s hs
      dsimp [termK, u]
      calc
        ‖∑ g ∈ B (K0 + k), (mult g : ℂ) * 𝓌 (1 + (s - 1 / 2) ^ 2 / (g : ℂ) ^ 2)‖
            ≤ ∑ g ∈ B (K0 + k), ‖(mult g : ℂ) * 𝓌 (1 + (s - 1 / 2) ^ 2 / (g : ℂ) ^ 2)‖ :=
              norm_sum_le _ _
        _ ≤ ∑ g ∈ B (K0 + k), (mult g : ℝ) * ((3 / 2 : ℝ) * (R ^ 2 / ((K0 + k : ℕ) : ℝ) ^ 2)) := by
              refine 𝓂 fun g hg => ?_
              rw [norm_mul, 𝓙]
              have ⟨hr1, hr2⟩ := hratio_le k g hg s hs
              have hlog := Đ (by linarith : ‖(s - 1 / 2) ^ 2 / (g : ℂ) ^ 2‖ ≤ 1 / 2)
              exact mul_le_mul_of_nonneg_left (hlog.trans (by linarith)) (𝒳 _)
        _ = (3 / 2 : ℝ) * R ^ 2 * (w (K0 + k) / ((K0 + k : ℕ) : ℝ) ^ 2) := by
              rw [← 𝔞]; dsimp [w]; ring
    have hterm_diff : ∀ k : ℕ, DifferentiableOn ℂ (termK k) (Metric.ball (1 / 2 : ℂ) R) := by
      intro k s hs
      refine DifferentiableAt.differentiableWithinAt ?_
      refine DifferentiableAt.fun_sum fun g hg => ?_
      have hgt : ((K0 + k : ℕ) : ℝ) < g := (hB_mem (K0 + k) g).mp hg |>.1
      have hgpos : 0 < g := lt_trans (by positivity) hgt
      have hre : 0 < (1 + (s - 1 / 2) ^ 2 / (g : ℂ) ^ 2).re := by
        have hr1 := (hratio_le k g hg s hs).1
        have hre_le : |((s - 1 / 2) ^ 2 / (g : ℂ) ^ 2).re| ≤ 1 / 4 :=
          (𝒪 _).trans hr1
        have := (abs_le.mp hre_le).1
        simp only [add_re, one_re]; linarith
      have hinner : DifferentiableAt ℂ (fun z : ℂ => 1 + (z - 1 / 2) ^ 2 / (g : ℂ) ^ 2) s := by
        fun_prop
      exact (differentiableAt_const _).mul (hinner.clog (Or.inl hre))
    have hdiff_tail : DifferentiableOn ℂ (tailLog K0) (Metric.ball (1 / 2 : ℂ) R) :=
      differentiableOn_tsum_of_summable_norm hu_sum hterm_diff Metric.isOpen_ball hterm_le
    refine ⟨hdiff_tail, fun s hs => ⟨?_, ?_⟩⟩
    · have hnorm_tsum : ‖tailLog K0 s‖ ≤ ∑' k : ℕ, u k := by
        have hsum_k : Summable (fun k => termK k s) :=
          Summable.of_norm_bounded hu_sum (fun k => hterm_le k s hs)
        exact (norm_tsum_le_tsum_norm hsum_k.norm).trans
          (Summable.tsum_le_tsum (fun k => hterm_le k s hs) hsum_k.norm hu_sum)
      have hu_tsum : ∑' k : ℕ, u k ≤ 8 * C0 * R ^ 2 / (K0 : ℝ) := by
        dsimp [u]
        rw [tsum_mul_left]
        have htb := (hsum_tail_bound K0 hK0).2
        calc
          (3 / 2 : ℝ) * R ^ 2 * ∑' k : ℕ, w (K0 + k) / ((K0 + k : ℕ) : ℝ) ^ 2
              ≤ (3 / 2 : ℝ) * R ^ 2 * (5 * C0 / (K0 : ℝ)) :=
                mul_le_mul_of_nonneg_left htb (by positivity)
          _ ≤ 8 * C0 * R ^ 2 / (K0 : ℝ) := by
                have hpos : (0 : ℝ) ≤ C0 * R ^ 2 / (K0 : ℝ) := by positivity
                linarith [show (3 / 2 : ℝ) * R ^ 2 * (5 * C0 / (K0 : ℝ)) =
                  (15 / 2 : ℝ) * (C0 * R ^ 2 / (K0 : ℝ)) by ring,
                  show 8 * C0 * R ^ 2 / (K0 : ℝ) = 8 * (C0 * R ^ 2 / (K0 : ℝ)) by ring]
      exact hnorm_tsum.trans hu_tsum
    · -- Show partial products converge to (∏_{k < K0} Fblk k s) * exp(tailLog K0 s)
      have hsum_k : Summable (fun k => termK k s) :=
        Summable.of_norm_bounded hu_sum (fun k => hterm_le k s hs)
      have hF_eq_exp : ∀ k : ℕ, Fblk (K0 + k) s = 𝒝 (termK k s) := fun k => by
        dsimp [Fblk, termK]
        rw [𝖃]
        refine 𝕻 rfl fun g hg => ?_
        have hre : 0 < (1 + (s - 1 / 2) ^ 2 / (g : ℂ) ^ 2).re := by
          have hr1 := (hratio_le k g hg s hs).1
          have := (abs_le.mp ((𝒪 _).trans hr1)).1
          simp only [add_re, one_re]; linarith
        have hne : 1 + (s - 1 / 2) ^ 2 / (g : ℂ) ^ 2 ≠ 0 := fun h => by
          rw [h, zero_re] at hre; linarith
        rw [𝔚, 𝕓 hne]
      have htend : Tendsto (fun N : ℕ => ∏ k ∈ 𝒦 N, Fblk k s) atTop
          (𝓝 ((∏ k ∈ 𝒦 K0, Fblk k s) * 𝒝 (tailLog K0 s))) := by
        have h1 : Tendsto (fun m : ℕ => (∏ k ∈ 𝒦 K0, Fblk k s) * 𝒝 (∑ k ∈ 𝒦 m, termK k s)) atTop
            (𝓝 ((∏ k ∈ 𝒦 K0, Fblk k s) * 𝒝 (tailLog K0 s))) :=
          ((𝕢.tendsto _).comp hsum_k.hasSum.tendsto_sum_nat).const_mul _
        rw [← tendsto_add_atTop_iff_nat K0]
        refine h1.congr fun m => ?_
        rw [add_comm m K0, ĭ]
        congr 1
        rw [𝖃]
        exact (𝕻 rfl fun k _ => hF_eq_exp k).symm
      exact htend.limUnder_eq
  have hP_diff : Differentiable ℂ P := by
    intro s
    let R : ℝ := ‖s - 1 / 2‖ + 1
    let K0 : ℕ := ⌈2 * R⌉₊ + 1
    have hR : 0 < R := by positivity
    have hK0 : 1 ≤ K0 := by omega
    have h2R : 2 * R ≤ (K0 : ℝ) := by
      dsimp [K0]; push_cast; linarith [𝓸 (2 * R)]
    obtain ⟨htd, hrep⟩ := hP_local R hR K0 hK0 h2R
    have hs_mem : s ∈ Metric.ball (1 / 2 : ℂ) R := by
      rw [Metric.mem_ball, dist_eq_norm]; dsimp [R]; linarith
    have hprod_diff : Differentiable ℂ (fun z => ∏ k ∈ 𝒦 K0, Fblk k z) := by
      intro z
      refine DifferentiableAt.fun_finsetProd fun k _ => ?_
      refine DifferentiableAt.fun_finsetProd fun g _ => ?_
      fun_prop
    have hev : P =ᶠ[𝓝 s] fun z => (∏ k ∈ 𝒦 K0, Fblk k z) * 𝒝 (tailLog K0 z) := by
      refine 𝒩 (Metric.isOpen_ball.mem_nhds hs_mem) ?_
      intro z hz; exact (hrep z hz).2
    exact ((hprod_diff s).mul ((htd.differentiableAt (Metric.isOpen_ball.mem_nhds hs_mem)).cexp)).congr_of_eventuallyEq hev
  -- Step 5e: Exact order matching analyticOrderAt P z = analyticOrderAt xiZeta z for all z ∈ ℂ
  have hord_P_eq_xi : ∀ z : ℂ, analyticOrderAt P z = analyticOrderAt xiZeta z := by
    intro z
    let R : ℝ := ‖z - 1 / 2‖ + 2
    let K0 : ℕ := ⌈2 * R⌉₊ + 1
    have hR : 0 < R := by positivity
    have hK0 : 1 ≤ K0 := by omega
    have h2R : 2 * R ≤ (K0 : ℝ) := by
      dsimp [K0]; push_cast; linarith [𝓸 (2 * R)]
    obtain ⟨htd, hrep⟩ := hP_local R hR K0 hK0 h2R
    have hz_mem : z ∈ Metric.ball (1 / 2 : ℂ) R := by
      rw [Metric.mem_ball, dist_eq_norm]; dsimp [R]; linarith
    have hevP : P =ᶠ[𝓝 z] fun w => (∏ k ∈ 𝒦 K0, Fblk k w) * 𝒝 (tailLog K0 w) := 𝒩 (Metric.isOpen_ball.mem_nhds hz_mem) fun w hw => (hrep w hw).2
    have hexp_an : AnalyticAt ℂ (fun w => 𝒝 (tailLog K0 w)) z :=
      ((htd.analyticOnNhd Metric.isOpen_ball) z hz_mem).cexp
    have hprod_an : AnalyticAt ℂ (fun w => ∏ k ∈ 𝒦 K0, Fblk k w) z := by
      refine 𝔁 _ fun k _ => ?_
      refine 𝔁 _ fun g _ => ?_
      exact ((analyticAt_const.add (((analyticAt_id.sub analyticAt_const).pow 2).div analyticAt_const
        (by
          have hgt := (hB_mem k g).mp ‹_› |>.1
          have hgpos : 0 < g := lt_of_le_of_lt (𝒳 k) hgt
          exact pow_ne_zero 2 (𝒭.mpr hgpos.ne')))).pow _)
    rw [analyticOrderAt_congr hevP]
    change analyticOrderAt
      ((fun w => ∏ k ∈ 𝒦 K0, Fblk k w) * (fun w => 𝒝 (tailLog K0 w))) z = _
    rw [analyticOrderAt_mul hprod_an hexp_an,
      hexp_an.analyticOrderAt_eq_zero.mpr (𝓖 _), add_zero]
    -- Compute order of finite product of (1 + (w - 1/2)^2 / g^2)^(mult g) at z
    have hfactor_ord : ∀ k ∈ 𝒦 K0, ∀ g ∈ B k,
        analyticOrderAt (fun w : ℂ => (1 + (w - 1 / 2) ^ 2 / (g : ℂ) ^ 2) ^ (mult g)) z =
          if z = 1 / 2 + (g : ℂ) * 𝒜 ∨ z = 1 / 2 - (g : ℂ) * 𝒜 then (mult g : ℕ∞) else 0 := by
      intro k _ g hg
      have hgt := (hB_mem k g).mp hg |>.1
      have hgpos : 0 < g := lt_of_le_of_lt (𝒳 k) hgt
      have hgne : (g : ℂ) ≠ 0 := 𝒭.mpr hgpos.ne'
      have hfac_eq : (fun w : ℂ => 1 + (w - 1 / 2) ^ 2 / (g : ℂ) ^ 2) =
          (fun _ : ℂ => ((g : ℂ) ^ 2)⁻¹) *
            ((fun w : ℂ => w - (1 / 2 + (g : ℂ) * 𝒜)) *
             (fun w : ℂ => w - (1 / 2 - (g : ℂ) * 𝒜))) := by
        ext w; simp only [Pi.mul_apply]; field_simp [hgne]; ring_nf; simp [𝕡]
      have han_base : AnalyticAt ℂ (fun w : ℂ => 1 + (w - 1 / 2) ^ 2 / (g : ℂ) ^ 2) z := by
        rw [hfac_eq]
        exact analyticAt_const.mul ((analyticAt_id.sub analyticAt_const).mul
          (analyticAt_id.sub analyticAt_const))
      change analyticOrderAt ((fun w : ℂ => 1 + (w - 1 / 2) ^ 2 / (g : ℂ) ^ 2) ^ (mult g)) z = _
      rw [analyticOrderAt_pow han_base]
      rw [hfac_eq]
      have h1 : AnalyticAt ℂ (fun _ : ℂ => ((g : ℂ) ^ 2)⁻¹) z := analyticAt_const
      have h2 : AnalyticAt ℂ (fun w : ℂ => w - (1 / 2 + (g : ℂ) * 𝒜)) z := by fun_prop
      have h3 : AnalyticAt ℂ (fun w : ℂ => w - (1 / 2 - (g : ℂ) * 𝒜)) z := by fun_prop
      rw [analyticOrderAt_mul h1 (h2.mul h3), h1.analyticOrderAt_eq_zero.mpr (inv_ne_zero (pow_ne_zero 2 hgne)),
        zero_add, analyticOrderAt_mul h2 h3]
      have hne_pm : (1 / 2 : ℂ) + (g : ℂ) * 𝒜 ≠ 1 / 2 - (g : ℂ) * 𝒜 := by
        intro heq
        have := congrArg 𝔊 heq
        simp at this; linarith
      have hord_lin : ∀ a : ℂ, analyticOrderAt (fun w : ℂ => w - a) a = 1 := fun a => by
        have hlin : AnalyticAt ℂ (fun w : ℂ => w - a) a := by fun_prop
        change analyticOrderAt (fun w : ℂ => w - a) a = ((1 : ℕ) : ℕ∞)
        rw [hlin.analyticOrderAt_eq_natCast]
        exact ⟨fun _ => 1, analyticAt_const, one_ne_zero, 𝒱 fun w => by simp [smul_eq_mul]⟩
      by_cases hp : z = 1 / 2 + (g : ℂ) * 𝒜
      · subst hp
        rw [if_pos (Or.inl rfl)]
        have ho1 : analyticOrderAt (fun w : ℂ => w - (1 / 2 + (g : ℂ) * 𝒜))
            (1 / 2 + (g : ℂ) * 𝒜) = 1 := hord_lin _
        have ho2 : analyticOrderAt (fun w : ℂ => w - (1 / 2 - (g : ℂ) * 𝒜))
            (1 / 2 + (g : ℂ) * 𝒜) = 0 :=
          h3.analyticOrderAt_eq_zero.mpr (sub_ne_zero.mpr hne_pm)
        rw [ho1, ho2, add_zero, nsmul_eq_mul, mul_one]
      · by_cases hm : z = 1 / 2 - (g : ℂ) * 𝒜
        · subst hm
          rw [if_pos (Or.inr rfl)]
          have ho1 : analyticOrderAt (fun w : ℂ => w - (1 / 2 + (g : ℂ) * 𝒜))
              (1 / 2 - (g : ℂ) * 𝒜) = 0 :=
            h2.analyticOrderAt_eq_zero.mpr (sub_ne_zero.mpr hne_pm.symm)
          have ho2 : analyticOrderAt (fun w : ℂ => w - (1 / 2 - (g : ℂ) * 𝒜))
              (1 / 2 - (g : ℂ) * 𝒜) = 1 := hord_lin _
          rw [ho1, ho2, zero_add, nsmul_eq_mul, mul_one]
        · rw [if_neg (by tauto)]
          rw [h2.analyticOrderAt_eq_zero.mpr (sub_ne_zero.mpr hp),
            h3.analyticOrderAt_eq_zero.mpr (sub_ne_zero.mpr hm), add_zero, smul_zero]
    -- Expand analyticOrderAt of the double finite product
    have hprod_ord : analyticOrderAt (fun w => ∏ k ∈ 𝒦 K0, Fblk k w) z =
        ∑ k ∈ 𝒦 K0, ∑ g ∈ B k,
          if z = 1 / 2 + (g : ℂ) * 𝒜 ∨ z = 1 / 2 - (g : ℂ) * 𝒜 then (mult g : ℕ∞) else 0 := by
      have han_fac : ∀ k : ℕ, ∀ g ∈ B k,
          AnalyticAt ℂ (fun w : ℂ => (1 + (w - 1 / 2) ^ 2 / (g : ℂ) ^ 2) ^ (mult g)) z := by
        intro k g hg
        have hgpos : 0 < g := lt_of_le_of_lt (𝒳 k) ((hB_mem k g).mp hg).1
        exact ((analyticAt_const.add (((analyticAt_id.sub analyticAt_const).pow 2).div analyticAt_const
          (pow_ne_zero 2 (𝒭.mpr hgpos.ne')))).pow _)
      have hFblk_an : ∀ k ∈ 𝒦 K0, AnalyticAt ℂ (Fblk k) z := fun k _ => 𝔁 (B k) (han_fac k)
      rw [analyticOrderAt_finset_prod_aux (𝒦 K0) Fblk z hFblk_an]
      refine 𝓈 rfl fun k hk => ?_
      have hinner := analyticOrderAt_finset_prod_aux (B k)
        (fun g w => (1 + (w - 1 / 2) ^ 2 / (g : ℂ) ^ 2) ^ (mult g)) z (han_fac k)
      change analyticOrderAt (fun w => ∏ g ∈ B k, (1 + (w - 1 / 2) ^ 2 / (g : ℂ) ^ 2) ^ (mult g)) z = _
      rw [hinner]
      exact 𝓈 rfl fun g hg => hfactor_ord k hk g hg
    rw [hprod_ord]
    -- Now compare with analyticOrderAt xiZeta z by cases on whether xiZeta z = 0
    by_cases hxz : xiZeta z = 0
    · have hzre : z.re = 1 / 2 := by
        by_contra hne; exact hxi_nz_off z hne hxz
      have hzim_ne : z.im ≠ 0 := by
        intro h0
        have hz_half : z = 1 / 2 := 𝔋 (by simpa using hzre) (by simpa using h0)
        exact hxi_half_ne (hz_half ▸ hxz)
      let g0 : ℝ := |z.im|
      have hg0_pos : 0 < g0 := abs_pos.mpr hzim_ne
      have hg0_lt_K0 : g0 < (K0 : ℝ) := by
        have h1 : g0 = ‖z - 1 / 2‖ := by
          have : z - 1 / 2 = ((z.im : ℂ) * 𝒜) := 𝔋 (by simp [hzre]) (by simp)
          rw [this, norm_mul, 𝓭, mul_one, 𝒡, 𝒬]
        dsimp [R, K0] at h2R ⊢; linarith
      have hz_eq_pm : z = 1 / 2 + (g0 : ℂ) * 𝒜 ∨ z = 1 / 2 - (g0 : ℂ) * 𝒜 := by
        rcases lt_or_gt_of_ne hzim_ne with him | him
        · right
          apply 𝔋 <;> simp [hzre, g0, abs_of_neg him]
        · left
          apply 𝔋 <;> simp [hzre, g0, abs_of_pos him]
      have hxi_g0 : xiZeta (1 / 2 + (g0 : ℂ) * 𝒜) = 0 := by
        rcases hz_eq_pm with h | h
        · rwa [← h]
        · have hzc : starRingEnd ℂ z = 1 / 2 + (g0 : ℂ) * 𝒜 := by
            rw [h]
            simp only [map_sub, map_mul, map_div₀, map_one, map_ofNat, 𝓇, 𝓮]
            ring
          rw [← hzc, xiZeta_conj, hxz, _root_.map_zero]
      have hL_g0 : zetaReg (1 / 2 + (g0 : ℂ) * 𝒜) = 0 := by
        have hre0 : 0 < (1 / 2 + (g0 : ℂ) * 𝒜).re := by simp
        rw [xiZeta_eq_mul_zetaReg_mul_gammaℝ hre0] at hxi_g0
        have hne1 : (1 / 2 + (g0 : ℂ) * 𝒜) ≠ 0 := fun h => by rw [h, zero_re] at hre0; linarith
        have hne2 : Complex.Gammaℝ (1 / 2 + (g0 : ℂ) * 𝒜) ≠ 0 := Complex.Gammaℝ_ne_zero_of_re_pos hre0
        rcases mul_eq_zero.mp hxi_g0 with h1 | h2
        · exact (mul_eq_zero.mp h1).resolve_left hne1
        · exact absurd h2 hne2
      -- Find the unique k0 < K0 with g0 ∈ B k0
      let k0 : ℕ := ⌈g0⌉₊ - 1
      have hk0_lt : k0 < K0 := by
        have hceil : ⌈g0⌉₊ ≤ K0 := Nat.ceil_le.mpr hg0_lt_K0.le
        have hpos : 1 ≤ ⌈g0⌉₊ := 𝕮.mpr hg0_pos
        omega
      have hg0_in_B : g0 ∈ B k0 := by
        rw [hB_mem]
        have hpos : 1 ≤ ⌈g0⌉₊ := 𝕮.mpr hg0_pos
        have h1 : ((⌈g0⌉₊ - 1 : ℕ) : ℝ) < g0 := by
          have := Nat.lt_ceil.mp (show ⌈g0⌉₊ - 1 < ⌈g0⌉₊ by omega)
          exact this
        have h2 : g0 ≤ (((⌈g0⌉₊ - 1 : ℕ) : ℝ) + 1) := by
          have : ((⌈g0⌉₊ - 1 : ℕ) : ℝ) + 1 = (⌈g0⌉₊ : ℝ) := by
            have : (⌈g0⌉₊ - 1) + 1 = ⌈g0⌉₊ := 𝕉 hpos
            exact_mod_cast this
          rw [this]; exact 𝓸 g0
        exact ⟨h1, h2, hL_g0⟩
      -- Every other (k, g) contributes 0
      have huniq : ∀ k ∈ 𝒦 K0, ∀ g ∈ B k,
          (z = 1 / 2 + (g : ℂ) * 𝒜 ∨ z = 1 / 2 - (g : ℂ) * 𝒜) ↔
            k = k0 ∧ g = g0 := by
        intro k _ g hg
        constructor
        · intro hor
          have hgpos : 0 < g := lt_of_le_of_lt (𝒳 k) ((hB_mem k g).mp hg).1
          have hgeq : g = g0 := by
            rcases hor with h | h
            · have := congrArg 𝔊 h; simp at this; dsimp [g0]; rw [this, abs_of_pos hgpos]
            · have := congrArg 𝔊 h; simp at this; dsimp [g0]; rw [this, abs_neg, abs_of_pos hgpos]
          subst hgeq
          have hkeq : k = k0 := by
            by_contra hkne
            exact 𝔀.mp (hB_disj hkne) hg hg0_in_B
          exact ⟨hkeq, rfl⟩
        · rintro ⟨rfl, rfl⟩; exact hz_eq_pm
      have hsum_val : (∑ k ∈ 𝒦 K0, ∑ g ∈ B k,
          if z = 1 / 2 + (g : ℂ) * 𝒜 ∨ z = 1 / 2 - (g : ℂ) * 𝒜 then (mult g : ℕ∞) else 0) =
          (mult g0 : ℕ∞) := by
        rw [𝔸 k0]
        · rw [𝔸 g0]
          · rw [if_pos hz_eq_pm]
          · intro g hg hgne
            rw [if_neg (fun h => hgne ((huniq k0 (𝓎.mpr hk0_lt) g hg).mp h).2)]
          · intro hnot; exact absurd hg0_in_B hnot
        · intro k hk hkne
          refine 𝔢 fun g hg => ?_
          rw [if_neg (fun h => hkne ((huniq k hk g hg).mp h).1)]
        · intro hnot; exact absurd (𝓎.mpr hk0_lt) hnot
      rw [hsum_val]
      have hord_g0 : (mult g0 : ℕ∞) = analyticOrderAt xiZeta (1 / 2 + (g0 : ℂ) * 𝒜) := by
        dsimp [mult]
        rw [← hord_xi_eq_L g0, ENat.natCast_toNat (hord_xi_ne_top _)]
      rw [hord_g0]
      rcases hz_eq_pm with h | h
      · rw [h]
      · rw [h, hord_xi_conj]
    · -- xiZeta z ≠ 0: every term in the sum is 0
      rw [(xiZeta_differentiable.analyticAt z).analyticOrderAt_eq_zero.mpr hxz]
      refine 𝔢 fun k _ => 𝔢 fun g hg => ?_
      rw [if_neg]
      rintro (rfl | rfl)
      · have hLz := ((hB_mem k g).mp hg).2.2
        rw [xiZeta_eq_mul_zetaReg_mul_gammaℝ (by simp), hLz, mul_zero, zero_mul] at hxz
        exact hxz rfl
      · have hLz := ((hB_mem k g).mp hg).2.2
        have hxi_p : xiZeta (1 / 2 + (g : ℂ) * 𝒜) = 0 := by
          rw [xiZeta_eq_mul_zetaReg_mul_gammaℝ (by simp), hLz, mul_zero, zero_mul]
        have hzc : starRingEnd ℂ (1 / 2 + (g : ℂ) * 𝒜) = 1 / 2 - (g : ℂ) * 𝒜 := by
          simp only [map_add, map_mul, map_div₀, map_one, map_ofNat, 𝓇, 𝓮]
          ring
        rw [← hzc, xiZeta_conj, hxi_p, _root_.map_zero] at hxz
        exact hxz rfl
  -- Step 5f: Construct nowhere-zero entire quotient Q with xiZeta = P * Q and entire log h with exp h = Q
  have hP_nz_some : P (1 / 2 : ℂ) ≠ 0 := by
    intro h0
    have h1 := (hP_diff.analyticAt (1 / 2 : ℂ)).analyticOrderAt_ne_zero.mpr h0
    rw [hord_P_eq_xi, (xiZeta_differentiable.analyticAt (1 / 2 : ℂ)).analyticOrderAt_eq_zero.mpr hxi_half_ne] at h1
    exact h1 rfl
  have hord_P_ne_top : ∀ z, analyticOrderAt P z ≠ ⊤ := fun z => by
    rw [hord_P_eq_xi]; exact hord_xi_ne_top z
  have hQ_loc : ∀ z0 : ℂ, ∃ U : Set ℂ, IsOpen U ∧ z0 ∈ U ∧
      ∃ q : ℂ → ℂ, DifferentiableOn ℂ q U ∧ ∀ z ∈ U, q z ≠ 0 ∧ xiZeta z = P z * q z := by
    intro z0
    have hfinP := hord_P_ne_top z0
    have hfinXi := hord_xi_ne_top z0
    obtain ⟨f, hf_an, hfz, hfeq⟩ := (xiZeta_differentiable.analyticAt z0).analyticOrderAt_ne_top.mp hfinXi
    obtain ⟨g, hg_an, hgz, hgeq⟩ := (hP_diff.analyticAt z0).analyticOrderAt_ne_top.mp hfinP
    have hneq_ord : analyticOrderNatAt P z0 = analyticOrderNatAt xiZeta z0 := by
      have h1 := 𝓉 hfinP
      have h2 := 𝓉 hfinXi
      rw [hord_P_eq_xi z0] at h1
      exact 𝖉 (h1.trans h2.symm)
    let q : ℂ → ℂ := fun z => f z / g z
    have hq_an : AnalyticAt ℂ q z0 := hf_an.div hg_an hgz
    have hq_ev : ∀ᶠ z in 𝓝 z0, DifferentiableAt ℂ q z ∧ q z ≠ 0 ∧ xiZeta z = P z * q z := by
      filter_upwards [hq_an.eventually_analyticAt, hq_an.continuousAt.eventually_ne (div_ne_zero hfz hgz),
        hg_an.continuousAt.eventually_ne hgz, hfeq, hgeq] with z hqa hqnz hgnz hfz' hgz'
      refine ⟨hqa.differentiableAt, hqnz, ?_⟩
      rw [hfz', hgz', hneq_ord, smul_eq_mul, smul_eq_mul]
      dsimp [q]
      field_simp [hgnz]
    obtain ⟨U, hUsub, hUopen, hz0U⟩ := eventually_nhds_iff.mp hq_ev
    exact ⟨U, hUopen, hz0U, q, fun z hz => (hUsub z hz).1.differentiableWithinAt,
      fun z hz => ⟨(hUsub z hz).2.1, (hUsub z hz).2.2⟩⟩
  let Q : ℂ → ℂ := fun z0 => (hQ_loc z0).choose_spec.2.2.choose z0
  have hQ_eq_loc : ∀ z0 : ℂ, ∀ z ∈ (hQ_loc z0).choose,
      Q z = (hQ_loc z0).choose_spec.2.2.choose z := by
    intro z0 z hz
    let q0 := (hQ_loc z0).choose_spec.2.2.choose
    let qz := (hQ_loc z).choose_spec.2.2.choose
    have hU0 := (hQ_loc z0).choose_spec.1
    have hUz := (hQ_loc z).choose_spec.1
    have hzUz := (hQ_loc z).choose_spec.2.1
    have hq0_spec := (hQ_loc z0).choose_spec.2.2.choose_spec
    have hqz_spec := (hQ_loc z).choose_spec.2.2.choose_spec
    have hP_ev_ne : ∀ᶠ w in 𝓝[≠] z, P w ≠ 0 := by
      have hanP : AnalyticOnNhd ℂ P 𝔎 := hP_diff.differentiableOn.analyticOnNhd isOpen_univ
      by_contra hnot
      have hfreq : ∃ᶠ w in 𝓝[≠] z, P w = 0 := by simpa [𝔲] using hnot
      have h0 := hanP.eqOn_zero_of_preconnected_of_frequently_eq_zero isPreconnected_univ
        (𝓁 z) hfreq (𝓁 (1 / 2                       : ℂ))
      exact hP_nz_some h0
    have heq_punc : ∀ᶠ w in 𝓝[≠] z, qz w = q0 w := by
      filter_upwards [nhdsWithin_le_nhds ((hU0.inter hUz).mem_nhds ⟨hz, hzUz⟩), hP_ev_ne] with w hw hPw
      have h1 := (hqz_spec.2 w hw.2).2
      have h2 := (hq0_spec.2 w hw.1).2
      exact mul_left_cancel₀ hPw (h1.symm.trans h2)
    have hc1 : ContinuousAt qz z :=
      (hqz_spec.1.differentiableAt (hUz.mem_nhds hzUz)).continuousAt
    have hc2 : ContinuousAt q0 z :=
      (hq0_spec.1.differentiableAt (hU0.mem_nhds hz)).continuousAt
    exact tendsto_nhds_unique (hc1.tendsto.mono_left nhdsWithin_le_nhds)
      ((hc2.tendsto.mono_left nhdsWithin_le_nhds).congr' (heq_punc.mono fun _ h => h.symm))
  have hQ_diff : Differentiable ℂ Q := by
    intro z0
    have hU0 := (hQ_loc z0).choose_spec.1
    have hz0 := (hQ_loc z0).choose_spec.2.1
    have hq0_diff := (hQ_loc z0).choose_spec.2.2.choose_spec.1
    refine (hq0_diff.differentiableAt (hU0.mem_nhds hz0)).congr_of_eventuallyEq ?_
    exact 𝒩 (hU0.mem_nhds hz0) (hQ_eq_loc z0)
  have hQ_nz : ∀ z, Q z ≠ 0 := fun z =>
    ((hQ_loc z).choose_spec.2.2.choose_spec.2 z (hQ_loc z).choose_spec.2.1).1
  have hxi_eq_PQ : ∀ z, xiZeta z = P z * Q z := fun z =>
    ((hQ_loc z).choose_spec.2.2.choose_spec.2 z (hQ_loc z).choose_spec.2.1).2
  obtain ⟨h, hh_diff, hh_exp⟩ := exists_entire_log hQ_diff hQ_nz
  -- Step 5g: On pigeonhole radii R ∈ [X, 2X], Re(h(1/2 + R e^{iθ})) ≤ C_tot * R * log R
  obtain ⟨Cxi, hCxipos, hCxi⟩ := norm_xiZeta_le_exp_R_log_R
  have hRe_h_pigeonhole : ∃ Ctot : ℝ, 0 < Ctot ∧ ∀ X : ℝ, 4 ≤ X →
      ∃ R ∈ Set.Icc X (2 * X), ∀ θ : ℝ,
        (h (1 / 2 + (R : ℂ) * 𝒝 ((θ : ℂ) * 𝒜))).re ≤
          Ctot * R * 𝒞 R := by
    let Bconst : ℝ := 10 * C0 * (𝒞 (200 * C0) + 1)
    have hlog200_nn : 0 ≤ 𝒞 (200 * C0) := 𝒺 (by dsimp [C0]; linarith [hw_nn 0])
    have hBconst_nn : 0 ≤ Bconst := by dsimp [Bconst]; positivity
    let Ctot : ℝ := Cxi + 16 * C0 + Bconst + 10
    refine ⟨Ctot, by positivity, fun X hX => ?_⟩
    let K_hi : ℕ := ⌈4 * X⌉₊ + 2
    let S : Finset ℝ := (𝒦 K_hi).biUnion B
    have hS_card : (S.card : ℝ) ≤ C0 * (4 * X + 4) := by
      have h1 : (S.card : ℝ) ≤ ∑ g ∈ S, (mult g : ℝ) := by
        rw [ĸ, 𝖙]
        refine 𝓂 fun g hg => ?_
        obtain ⟨k, _, hgk⟩ := 𝔍.mp hg
        have hLz := ((hB_mem k g).mp hgk).2.2
        have hord_pos : 0 < mult g := by
          dsimp [mult]
          have hne0 : analyticOrderAt zetaReg (1 / 2 + (g : ℂ) * 𝒜) ≠ 0 :=
            (zetaReg_differentiable.analyticAt _).analyticOrderAt_ne_zero.mpr hLz
          have hnetop : analyticOrderAt zetaReg (1 / 2 + (g : ℂ) * 𝒜) ≠ ⊤ := by
            rw [← hord_xi_eq_L]; exact hord_xi_ne_top _
          have hcast := ENat.natCast_toNat hnetop
          by_contra h0
          have : (analyticOrderAt zetaReg (1 / 2 + (g : ℂ) * 𝒜)).toNat = 0 := by omega
          rw [this, 𝔬] at hcast
          exact hne0 hcast.symm
        exact_mod_cast hord_pos
      have h2 : ∑ g ∈ S, (mult g : ℝ) = Ncount K_hi := by
        dsimp [S, Ncount, w]
        rw [𝕂 (fun a _ b _ hab => hB_disj hab)]
      have h3 := hNcount_le K_hi
      have hK_le : (K_hi : ℝ) ≤ 4 * X + 3 := by
        dsimp [K_hi]; push_cast; linarith [(𝓴 (by positivity : 0 ≤ 4 * X)).le]
      dsimp [C0] at *; nlinarith [hw_nn 0]
    obtain ⟨R, hR_Icc, hR_sep⟩ := pigeonhole_radius (by linarith : 0 < X) S
    have hRX : X ≤ R := hR_Icc.1
    have hR2X : R ≤ 2 * X := hR_Icc.2
    have hR2 : 2 ≤ R := by linarith
    have hRpos : 0 < R := by linarith
    have hlogR_ge : 1 ≤ 𝒞 R := by
      have hexp1 : 𝒠 1 ≤ R := by linarith [𝔥]
      simpa [𝔆] using 𝓍 (𝒰 1) hexp1
    -- Separation bound: |R - g| ≥ 1 / (20 * C0) for all g ∈ S
    have hsep_const : ∀ g ∈ S, 1 / (20 * C0) ≤ |R - g| := fun g hg => by
      refine le_trans ?_ (hR_sep g hg)
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      have hC01 : 1 ≤ C0 := by dsimp [C0]; linarith [hw_nn 0]
      nlinarith
    -- Apply hP_local on Metric.ball (1/2) (R + 1) with K0 = K_hi
    have hK0_ge : 2 * (R + 1) ≤ (K_hi : ℝ) := by
      dsimp [K_hi]; push_cast; linarith [𝓸 (4 * X)]
    have hK0_1 : 1 ≤ K_hi := by dsimp [K_hi]; omega
    obtain ⟨_, hrep⟩ := hP_local (R + 1) (by positivity) K_hi hK0_1 hK0_ge
    refine ⟨R, hR_Icc, fun θ => ?_⟩
    set z : ℂ := 1 / 2 + (R : ℂ) * 𝒝 ((θ : ℂ) * 𝒜)
    have hz_norm : ‖z - 1 / 2‖ = R := by
      dsimp [z]
      rw [add_sub_cancel_left, norm_mul, 𝒡, 𝒢 hRpos.le, 𝒵, mul_one]
    have hz_mem : z ∈ Metric.ball (1 / 2 : ℂ) (R + 1) := by
      rw [Metric.mem_ball, dist_eq_norm, hz_norm]; linarith
    obtain ⟨htail_le, hPeq⟩ := hrep z hz_mem
    have hP_lower : 𝒠 (-(16 * C0 * R + Bconst * R * 𝒞 R)) ≤ ‖P z‖ := by
      rw [hPeq, norm_mul, 𝒸]
      -- Lower bound the finite product ∏_{k < K_hi} |Fblk k z|
      have hfin_lower : 𝒠 (-(Bconst * R * 𝒞 R)) ≤
          ‖∏ k ∈ 𝒦 K_hi, Fblk k z‖ := by
        rw [norm_prod]
        have hprod_ge : ∀ k ∈ 𝒦 K_hi, 𝒠 (-(w k * (2 * 𝒞 (200 * C0 * R)))) ≤ ‖Fblk k z‖ := by
          intro k hk
          dsimp [Fblk, w]
          rw [norm_prod, 𝔞, ← 𝔮, 𝔰]
          refine 𝓡 (fun _ _ => (𝒰 _).le) fun g hg => ?_
          rw [norm_pow]
          have hgS : g ∈ S := 𝔍.mpr ⟨k, hk, hg⟩
          have hgt := (hB_mem k g).mp hg |>.1
          have hgpos : 0 < g := lt_of_le_of_lt (𝒳 k) hgt
          have hgle : g ≤ (K_hi : ℝ) := by
            have h1 := ((hB_mem k g).mp hg).2.1
            have h2 : k + 1 ≤ K_hi := 𝓎.mp hk
            exact le_trans h1 (by exact_mod_cast h2)
          have hgle_R : g ≤ 5 * R := by
            have hK_le : (K_hi : ℝ) ≤ 4 * X + 3 := by
              dsimp [K_hi]; push_cast; linarith [(𝓴 (by positivity : 0 ≤ 4 * X)).le]
            linarith
          have hfac_ge : (1 / (200 * C0 * R)) ^ 2 ≤ ‖1 + (z - 1 / 2) ^ 2 / (g : ℂ) ^ 2‖ := by
            have hgne : (g : ℂ) ≠ 0 := 𝒭.mpr hgpos.ne'
            have hsplit : 1 + (z - 1 / 2) ^ 2 / (g : ℂ) ^ 2 =
                (((g : ℂ) + 𝒜 * (z - 1 / 2)) * ((g : ℂ) - 𝒜 * (z - 1 / 2))) /
                  (g : ℂ) ^ 2 := by
              field_simp [hgne]; ring_nf; simp [𝕡]; ring
            rw [hsplit, norm_div, norm_mul, norm_pow, 𝒡, 𝒢 hgpos.le]
            have htri1 : 1 / (20 * C0) ≤ ‖(g : ℂ) + 𝒜 * (z - 1 / 2)‖ := by
              have h1 := abs_norm_sub_norm_le (g : ℂ) (-(𝒜 * (z - 1 / 2)))
              rw [sub_neg_eq_add, norm_neg, norm_mul, 𝓭, one_mul, hz_norm, 𝒡, 𝒢 hgpos.le, abs_sub_comm] at h1
              exact (hsep_const g hgS).trans h1
            have htri2 : 1 / (20 * C0) ≤ ‖(g : ℂ) - 𝒜 * (z - 1 / 2)‖ := by
              have h1 := abs_norm_sub_norm_le (g : ℂ) (𝒜 * (z - 1 / 2))
              rw [norm_mul, 𝓭, one_mul, hz_norm, 𝒡, 𝒢 hgpos.le, abs_sub_comm] at h1
              exact (hsep_const g hgS).trans h1
            have hnum : (1 / (20 * C0)) ^ 2 ≤
                ‖(g : ℂ) + 𝒜 * (z - 1 / 2)‖ * ‖(g : ℂ) - 𝒜 * (z - 1 / 2)‖ := by
              rw [sq]; exact mul_le_mul htri1 htri2 (by positivity) (norm_nonneg _)
            have hden : g ^ 2 ≤ (5 * R) ^ 2 := pow_le_pow_left₀ hgpos.le hgle_R 2
            calc
              (1 / (200 * C0 * R)) ^ 2 ≤ (1 / (20 * C0)) ^ 2 / (5 * R) ^ 2 := by
                rw [div_pow, div_pow, one_pow, div_div]
                refine one_div_le_one_div_of_le (by positivity) ?_
                nlinarith [sq_nonneg (C0 * R)]
              _ ≤ (‖(g : ℂ) + 𝒜 * (z - 1 / 2)‖ * ‖(g : ℂ) - 𝒜 * (z - 1 / 2)‖) / g ^ 2 :=
                div_le_div₀ (by positivity) hnum (sq_pos_of_pos hgpos) hden
          have hexp_eq : 𝒠 (-((mult g : ℝ) * (2 * 𝒞 (200 * C0 * R)))) =
              ((1 / (200 * C0 * R)) ^ 2) ^ (mult g) := by
            have hpos : 0 < 200 * C0 * R := by positivity
            rw [show -((mult g : ℝ) * (2 * 𝒞 (200 * C0 * R))) =
                (mult g : ℝ) * ((-𝒞 (200 * C0 * R)) * 2) by ring, 𝔘, Real.exp_mul, Real.exp_neg, 𝔒 hpos,
              one_div, Ň]
          rw [hexp_eq]
          exact pow_le_pow_left₀ (by positivity) hfac_ge (mult g)
        have hprod_all := 𝓡 (fun _ _ => (𝒰 _).le) hprod_ge
        rw [← 𝔰, 𝔮, ← 𝔞] at hprod_all
        refine le_trans (𝒷.mpr ?_) hprod_all
        have hN_hi : ∑ k ∈ 𝒦 K_hi, w k ≤ C0 * (5 * R) := by
          have h1 := hNcount_le K_hi
          have hK_le : (K_hi : ℝ) ≤ 4 * X + 3 := by
            dsimp [K_hi]; push_cast; linarith [(𝓴 (by positivity : 0 ≤ 4 * X)).le]
          dsimp [Ncount, C0] at *; nlinarith [hw_nn 0]
        have hlog_le : 𝒞 (200 * C0 * R) ≤ (𝒞 (200 * C0) + 1) * 𝒞 R := by
          rw [𝖖 (by positivity) hRpos.ne']
          nlinarith
        have hsum_nn : 0 ≤ ∑ k ∈ 𝒦 K_hi, w k := 𝓻 fun k _ => hw_nn k
        have hlog_pos : 0 ≤ 2 * 𝒞 (200 * C0 * R) := by
          have : 1 ≤ 200 * C0 * R := by dsimp [C0]; nlinarith [hw_nn 0]
          linarith [𝒺 this]
        have hmul_le : (∑ k ∈ 𝒦 K_hi, w k) * (2 * 𝒞 (200 * C0 * R)) ≤
            Bconst * R * 𝒞 R := by
          calc
            (∑ k ∈ 𝒦 K_hi, w k) * (2 * 𝒞 (200 * C0 * R))
                ≤ (C0 * (5 * R)) * (2 * ((𝒞 (200 * C0) + 1) * 𝒞 R)) :=
                  mul_le_mul hN_hi (by linarith) hlog_pos (by positivity)
            _ = Bconst * R * 𝒞 R := by dsimp [Bconst]; ring
        linarith
      have htail_ge : 𝒠 (-(16 * C0 * R)) ≤ 𝒠 (tailLog K_hi z).re := by
        refine 𝒷.mpr ?_
        have h1 : -(tailLog K_hi z).re ≤ ‖tailLog K_hi z‖ := by
          have := (abs_le.mp (𝒪 (tailLog K_hi z))).1; linarith
        have h2 : 8 * C0 * (R + 1) ^ 2 / (K_hi : ℝ) ≤ 16 * C0 * R := by
          rw [div_le_iff₀ (by positivity : (0 : ℝ) < (K_hi : ℝ))]
          have hstep1 : 8 * (R + 1) ^ 2 ≤ 16 * R * (K_hi : ℝ) := by nlinarith [hK0_ge, hR2]
          calc
            8 * C0 * (R + 1) ^ 2 = C0 * (8 * (R + 1) ^ 2) := by ring
            _ ≤ C0 * (16 * R * (K_hi : ℝ)) := mul_le_mul_of_nonneg_left hstep1 hC0pos.le
            _ = 16 * C0 * R * (K_hi : ℝ) := by ring
        linarith
      calc
        𝒠 (-(16 * C0 * R + Bconst * R * 𝒞 R))
            = 𝒠 (-(Bconst * R * 𝒞 R)) * 𝒠 (-(16 * C0 * R)) := by
              rw [← 𝓑]; congr 1; ring
        _ ≤ ‖∏ k ∈ 𝒦 K_hi, Fblk k z‖ * 𝒠 (tailLog K_hi z).re :=
              mul_le_mul hfin_lower htail_ge (𝒰 _).le (norm_nonneg _)
    -- Now combine ‖xiZeta z‖ = ‖P z‖ * exp(Re(h z))
    have hnorm_eq : ‖xiZeta z‖ = ‖P z‖ * 𝒠 (h z).re := by
      rw [hxi_eq_PQ z, ← hh_exp z, norm_mul, 𝒸]
    have hxi_up := hCxi z (by rw [hz_norm]; exact hR2)
    rw [hz_norm] at hxi_up
    have hexp_le : 𝒠 (h z).re ≤ 𝒠 (Ctot * R * 𝒞 R) := by
      have h1 : 𝒠 (-(16 * C0 * R + Bconst * R * 𝒞 R)) * 𝒠 (h z).re ≤ 𝒠 (Cxi * R * 𝒞 R) := by
        calc
          _ ≤ ‖P z‖ * 𝒠 (h z).re := mul_le_mul_of_nonneg_right hP_lower (𝒰 _).le
          _ = ‖xiZeta z‖ := hnorm_eq.symm
          _ ≤ 𝒠 (Cxi * R * 𝒞 R) := hxi_up
      rw [← 𝓑, 𝒷] at h1
      refine 𝒷.mpr ?_
      dsimp [Ctot]
      nlinarith [mul_le_mul_of_nonneg_left hlogR_ge (by positivity : 0 ≤ 16 * C0 * R)]
    exact 𝒷.mp hexp_le
  -- Step 5h: Therefore iteratedDeriv n h (1/2) = 0 for all n ≥ 2, so h is linear!
  obtain ⟨Ctot, hCtot_pos, hCtot⟩ := hRe_h_pigeonhole
  have hderiv_zero : ∀ n : ℕ, 2 ≤ n → iteratedDeriv n h (1 / 2 : ℂ) = 0 := by
    intro n hn
    by_contra hne
    have hpos : 0 < ‖(n ! : ℂ)⁻¹ * iteratedDeriv n h (1 / 2 : ℂ)‖ := by
      rw [norm_mul, norm_inv, 𝓙]
      exact mul_pos (inv_pos.mpr (by exact_mod_cast 𝔕 n)) (norm_pos_iff.mpr hne)
    let c := ‖(n ! : ℂ)⁻¹ * iteratedDeriv n h (1 / 2 : ℂ)‖
    let X : ℝ := max 4 ((8 * Ctot + 4 * |(h (1 / 2 : ℂ)).re| + 4) / c) ^ 2 + 4
    have hX4 : 4 ≤ X := by
      dsimp [X]
      linarith [sq_nonneg (max 4 ((8 * Ctot + 4 * |(h (1 / 2 : ℂ)).re| + 4) / c))]
    obtain ⟨R, hR_Icc, hRM⟩ := hCtot X hX4
    have hRX : X ≤ R := hR_Icc.1
    have hRpos : 0 < R := by linarith
    have hR1 : 1 ≤ R := by linarith
    have hcb := norm_taylor_coeff_le_of_re_le hh_diff (1 / 2 : ℂ) hRpos hRM n (by omega)
    have hRn : R ^ 2 ≤ R ^ n := by
      have : R ^ 2 * 1 ≤ R ^ 2 * R ^ (n - 2) :=
        mul_le_mul_of_nonneg_left (one_le_pow₀ hR1) (sq_nonneg R)
      rw [mul_one, ← pow_add, 𝕿 hn] at this
      exact this
    have hlog_le_sqrt : 𝒞 R ≤ 2 * 𝒥 R := by
      have h1 := 𝔧 (𝕣.mpr hRpos)
      rw [𝖕 hRpos.le] at h1
      linarith
    have hsqrt_ge : (8 * Ctot + 4 * |(h (1 / 2 : ℂ)).re| + 4) / c ≤ 𝒥 R := by
      have hsq : ((8 * Ctot + 4 * |(h (1 / 2 : ℂ)).re| + 4) / c) ^ 2 ≤ R := by
        have h1 : ((8 * Ctot + 4 * |(h (1 / 2 : ℂ)).re| + 4) / c) ^ 2 ≤
            (max 4 ((8 * Ctot + 4 * |(h (1 / 2 : ℂ)).re| + 4) / c)) ^ 2 :=
          pow_le_pow_left₀ (by positivity) (le_max_right _ _) 2
        dsimp [X] at hRX; linarith
      have := 𝕐 hsq
      rwa [Ł (by positivity)] at this
    have hlt_contra : 2 * (Ctot * R * 𝒞 R - (h (1 / 2 : ℂ)).re) < c * R ^ 2 := by
      have hre_le : -(h (1 / 2 : ℂ)).re ≤ |(h (1 / 2 : ℂ)).re| := neg_le_abs _
      have hR_sqrt : R = 𝒥 R * 𝒥 R := (𝕾 hRpos.le).symm
      have hsqrt_pos : 0 < 𝒥 R := 𝕣.mpr hRpos
      have hsqrt_ge1 : 1 ≤ 𝒥 R := by
        simpa [ł] using 𝕐 hR1
      have hcR : 8 * Ctot + 4 * |(h (1 / 2 : ℂ)).re| + 4 ≤ c * 𝒥 R := by
        have h1 := (div_le_iff₀ hpos).mp hsqrt_ge
        dsimp [c] at *; linarith
      have h1 : 2 * Ctot * R * 𝒞 R ≤ 4 * Ctot * R * 𝒥 R := by
        nlinarith [mul_le_mul_of_nonneg_left hlog_le_sqrt (by positivity : 0 ≤ 2 * Ctot * R)]
      have h2 : 2 * |(h (1 / 2 : ℂ)).re| ≤ 2 * |(h (1 / 2 : ℂ)).re| * R * 𝒥 R := by
        have : 1 ≤ R * 𝒥 R := by nlinarith
        nlinarith [abs_nonneg (h (1 / 2 : ℂ)).re]
      have h3 : (8 * Ctot + 4 * |(h (1 / 2 : ℂ)).re| + 4) * R * 𝒥 R ≤ c * R ^ 2 := by
        calc
          (8 * Ctot + 4 * |(h (1 / 2 : ℂ)).re| + 4) * R * 𝒥 R
              ≤ (c * 𝒥 R) * R * 𝒥 R := by
                nlinarith [mul_le_mul_of_nonneg_right hcR (by positivity : 0 ≤ R * 𝒥 R)]
          _ = c * R * (𝒥 R * 𝒥 R) := by ring
          _ = c * R ^ 2 := by rw [← hR_sqrt]; ring
      nlinarith [mul_pos hRpos hsqrt_pos]
    have hge : c * R ^ 2 ≤ c * R ^ n := mul_le_mul_of_nonneg_left hRn hpos.le
    dsimp [c] at hlt_contra hge
    linarith
  have hh_linear : ∀ z : ℂ, h z = h (1 / 2 : ℂ) + deriv h (1 / 2 : ℂ) * (z - 1 / 2) := by
    intro z
    rw [← Ā hh_diff (1 / 2 : ℂ) z]
    rw [tsum_eq_sum (s := 𝒦 2)]
    · simp [𝓏, iteratedDeriv_zero, iteratedDeriv_one, smul_eq_mul]; ring
    · intro k hk
      have hk2 : 2 ≤ k := by simp only [𝓎, not_lt] at hk; exact hk
      rw [hderiv_zero k hk2, smul_zero, smul_zero]
  -- Step 5i: Exponential upper bound on ‖P(4m + 2)‖ and ‖xiZeta(4m + 2)‖ contradicts (2m)!
  have hP_exp_bound : ∃ Cp : ℝ, 0 < Cp ∧ ∀ m : ℕ, 2 ≤ m →
      ‖P ((4 * m + 2 : ℕ) : ℂ)‖ ≤ 𝒠 (Cp * (m : ℝ)) := by
    have hB0_min : ∃ δ0 : ℝ, 0 < δ0 ∧ δ0 ≤ 1 ∧ ∀ g ∈ B 0, δ0 ≤ g := by
      by_cases hne : (B 0).Nonempty
      · refine ⟨min 1 ((B 0).inf' hne id), lt_min zero_lt_one ?_, min_le_left _ _,
          fun g hg => le_trans (min_le_right _ _) (Ĵ id hg)⟩
        rw [ĳ]
        intro g hg
        simpa using ((hB_mem 0 g).mp hg).1
      · refine ⟨1, zero_lt_one, le_rfl, fun g hg => absurd ⟨g, hg⟩ hne⟩
    obtain ⟨δ0, hδ0pos, _, hδ0⟩ := hB0_min
    let Cp : ℝ := 240 * C0 + 10 * w 0 / δ0 + 10
    refine ⟨Cp, by have := hw_nn 0; positivity, fun m hm => ?_⟩
    set s : ℂ := ((4 * m + 2 : ℕ) : ℂ)
    set r : ℝ := 4 * (m : ℝ) + 3 / 2
    have hm1 : (2 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
    have hrpos : 0 < r := by dsimp [r]; linarith
    have hr_le : r ≤ 5 * (m : ℝ) := by dsimp [r]; linarith
    have hs_norm : ‖s - 1 / 2‖ = r := by
      have : s - 1 / 2 = (r : ℂ) := by dsimp [s, r]; push_cast; ring
      rw [this, 𝒡, 𝒢 hrpos.le]
    let K0 : ℕ := ⌈2 * (r + 1)⌉₊ + 2
    have hK0_2 : 2 ≤ K0 := by dsimp [K0]; omega
    have hK0_1 : 1 ≤ K0 := by omega
    have hK0_ge : 2 * (r + 1) ≤ (K0 : ℝ) := by
      dsimp [K0]; push_cast; linarith [𝓸 (2 * (r + 1))]
    have hK0_le : (K0 : ℝ) ≤ 16 * (m : ℝ) := by
      dsimp [K0]; push_cast
      linarith [(𝓴 (by linarith : 0 ≤ 2 * (r + 1))).le]
    obtain ⟨_, hrep⟩ := hP_local (r + 1) (by linarith) K0 hK0_1 hK0_ge
    have hs_mem : s ∈ Metric.ball (1 / 2 : ℂ) (r + 1) := by
      rw [Metric.mem_ball, dist_eq_norm, hs_norm]; linarith
    obtain ⟨htail_le, hPeq⟩ := hrep s hs_mem
    rw [hPeq, norm_mul, 𝒸, norm_prod]
    -- Bound tail
    have htail_up : (tailLog K0 s).re ≤ 24 * C0 * (m : ℝ) := by
      have h1 : (tailLog K0 s).re ≤ ‖tailLog K0 s‖ := 𝕁 _
      have h2 : 8 * C0 * (r + 1) ^ 2 / (K0 : ℝ) ≤ 4 * C0 * (r + 1) := by
        rw [div_le_iff₀ (by positivity : (0 : ℝ) < (K0 : ℝ))]
        have hstep1 : 8 * (r + 1) ^ 2 ≤ 4 * (r + 1) * (K0 : ℝ) := by nlinarith [hK0_ge, hrpos]
        calc
          8 * C0 * (r + 1) ^ 2 = C0 * (8 * (r + 1) ^ 2) := by ring
          _ ≤ C0 * (4 * (r + 1) * (K0 : ℝ)) := mul_le_mul_of_nonneg_left hstep1 hC0pos.le
          _ = 4 * C0 * (r + 1) * (K0 : ℝ) := by ring
      nlinarith [hC0pos]
    -- Split finite product into k = 0 and 1 ≤ k < K0
    rw [Ĭ _ hK0_1]
    -- Bound k = 0 block
    have hblk0 : ‖Fblk 0 s‖ ≤ 𝒠 (10 * w 0 / δ0 * (m : ℝ)) := by
      dsimp [Fblk, w]
      rw [norm_prod]
      have hsum_eq : 10 * (∑ g ∈ B 0, (mult g : ℝ)) / δ0 * (m : ℝ) =
          ∑ g ∈ B 0, (mult g : ℝ) * (10 * (m : ℝ) / δ0) := by
        rw [← 𝔞]; ring
      rw [hsum_eq, 𝔰]
      refine 𝓡 (fun _ _ => norm_nonneg _) fun g hg => ?_
      rw [norm_pow]
      have hgpos : 0 < g := lt_of_lt_of_le hδ0pos (hδ0 g hg)
      have h1 : ‖1 + (s - 1 / 2) ^ 2 / (g : ℂ) ^ 2‖ ≤ 1 + (r / δ0) ^ 2 := by
        calc
          ‖1 + (s - 1 / 2) ^ 2 / (g : ℂ) ^ 2‖
              ≤ ‖(1 : ℂ)‖ + ‖(s - 1 / 2) ^ 2 / (g : ℂ) ^ 2‖ := norm_add_le _ _
          _ = 1 + r ^ 2 / g ^ 2 := by
                rw [norm_one, norm_div, norm_pow, norm_pow, hs_norm, 𝒡, 𝒢 hgpos.le]
          _ ≤ 1 + r ^ 2 / δ0 ^ 2 := by
                gcongr; exact hδ0 g hg
          _ = 1 + (r / δ0) ^ 2 := by rw [div_pow]
      have h2 : 1 + (r / δ0) ^ 2 ≤ 𝒠 (10 * (m : ℝ) / δ0) := by
        have hsq : 1 + (r / δ0) ^ 2 ≤ (1 + r / δ0) ^ 2 := by nlinarith [div_nonneg hrpos.le hδ0pos.le]
        have hexp1 : 1 + r / δ0 ≤ 𝒠 (r / δ0) := by linarith [𝓧 (r / δ0)]
        have hexp2 : (1 + r / δ0) ^ 2 ≤ 𝒠 (2 * (r / δ0)) := by
          rw [show 2 * (r / δ0) = r / δ0 + r / δ0 by ring, 𝓑, ← sq]
          exact pow_le_pow_left₀ (by positivity) hexp1 2
        have h3 : 2 * (r / δ0) ≤ 10 * (m : ℝ) / δ0 := by
          rw [show 2 * (r / δ0) = (2 * r) / δ0 by ring]
          exact div_le_div_of_nonneg_right (by linarith) hδ0pos.le
        exact hsq.trans (hexp2.trans (𝒷.mpr h3))
      rw [𝔘]
      exact pow_le_pow_left₀ (norm_nonneg _) (h1.trans h2) (mult g)
    -- Bound 1 ≤ k < K0 blocks by summation by parts
    let fl : ℕ → ℝ := fun k => 𝒞 (1 + r ^ 2 / (k : ℝ) ^ 2)
    have hfl_nn : ∀ k : ℕ, 0 ≤ fl k := fun k => 𝒺 (by linarith [div_nonneg (sq_nonneg r) (sq_nonneg (k : ℝ))])
    have hblk_pos : ∏ k ∈ 𝓅 1 K0, ‖Fblk k s‖ ≤ 𝒠 (∑ k ∈ 𝓅 1 K0, w k * fl k) := by
      rw [𝔰]
      refine 𝓡 (fun _ _ => norm_nonneg _) fun k hk => ?_
      have hk1 : 1 ≤ k := (𝔡.mp hk).1
      have hkpos : (0 : ℝ) < (k : ℝ) := by positivity
      dsimp [Fblk, w]
      rw [norm_prod, 𝔞, 𝔰]
      refine 𝓡 (fun _ _ => norm_nonneg _) fun g hg => ?_
      rw [norm_pow, 𝔘, 𝔒 (by positivity : 0 < 1 + r ^ 2 / (k : ℝ) ^ 2)]
      have hgt : (k : ℝ) < g := ((hB_mem k g).mp hg).1
      have hgpos : 0 < g := hkpos.trans hgt
      refine pow_le_pow_left₀ (norm_nonneg _) ?_ (mult g)
      calc
        ‖1 + (s - 1 / 2) ^ 2 / (g : ℂ) ^ 2‖
            ≤ ‖(1 : ℂ)‖ + ‖(s - 1 / 2) ^ 2 / (g : ℂ) ^ 2‖ := norm_add_le _ _
        _ = 1 + r ^ 2 / g ^ 2 := by
              rw [norm_one, norm_div, norm_pow, norm_pow, hs_norm, 𝒡, 𝒢 hgpos.le]
        _ ≤ 1 + r ^ 2 / (k : ℝ) ^ 2 := by
              gcongr
    have hsum_fl : ∑ k ∈ 𝓅 1 K0, w k * fl k ≤ 180 * C0 * (m : ℝ) := by
      let M : ℕ := K0 - 2
      have hK0_eq : K0 = M + 2 := by dsimp [M]; omega
      have hstep : ∀ k : ℕ, w k = Ncount (k + 1) - Ncount k := fun k => by
        dsimp [Ncount]; rw [𝓏]; ring
      have hsbp : ∀ M' : ℕ, ∑ k ∈ 𝓅 1 (M' + 2), w k * fl k =
          Ncount (M' + 2) * fl (M' + 1) - Ncount 1 * fl 1 +
          ∑ k ∈ 𝓅 1 (M' + 1), Ncount (k + 1) * (fl k - fl (k + 1)) := by
        intro M'
        induction M' with
        | zero =>
          simp only [zero_add, Ĺ, 𝖁, add_zero, 𝔏 (le_refl 1), hstep 1]
          ring
        | succ d ih =>
          have h1 : ∑ k ∈ 𝓅 1 (d + 1 + 2), w k * fl k =
              (∑ k ∈ 𝓅 1 (d + 2), w k * fl k) + w (d + 2) * fl (d + 2) := by
            rw [show d + 1 + 2 = (d + 2) + 1 by omega, 𝔏 (by omega)]
          have h2 : ∑ k ∈ 𝓅 1 (d + 1 + 1), Ncount (k + 1) * (fl k - fl (k + 1)) =
              (∑ k ∈ 𝓅 1 (d + 1), Ncount (k + 1) * (fl k - fl (k + 1))) +
                Ncount (d + 2) * (fl (d + 1) - fl (d + 2)) := by
            rw [show d + 1 + 1 = (d + 1) + 1 by omega, 𝔏 (by omega)]
          rw [h1, h2, ih, hstep (d + 2)]
          ring
      rw [hK0_eq, hsbp M]
      have hN1_nn : 0 ≤ Ncount 1 * fl 1 :=
        mul_nonneg (𝓻 fun _ _ => hw_nn _) (hfl_nn 1)
      have htop : Ncount (M + 2) * fl (M + 1) ≤ 17 * C0 * (m : ℝ) := by
        have hfl_top : fl (M + 1) ≤ 1 := by
          dsimp [fl]
          have h1 := 𝔧 (by positivity : 0 < 1 + r ^ 2 / ((M + 1 : ℕ) : ℝ) ^ 2)
          have hM1 : r ≤ ((M + 1 : ℕ) : ℝ) := by
            have : (K0 : ℝ) - 1 = ((M + 1 : ℕ) : ℝ) := by
              have : M + 1 + 1 = K0 := by dsimp [M]; omega
              have hcast : ((M + 1 : ℕ) : ℝ) + 1 = (K0 : ℝ) := by exact_mod_cast this
              linarith
            linarith
          have hdiv : r ^ 2 / ((M + 1 : ℕ) : ℝ) ^ 2 ≤ 1 := by
            rw [div_le_one (by positivity)]
            exact pow_le_pow_left₀ hrpos.le hM1 2
          linarith
        have hN_top : Ncount (M + 2) ≤ 17 * C0 * (m : ℝ) := by
          rw [← hK0_eq]
          have h1 := hNcount_le K0
          dsimp [C0] at *; nlinarith [hw_nn 0]
        calc
          Ncount (M + 2) * fl (M + 1) ≤ (17 * C0 * (m : ℝ)) * 1 :=
            mul_le_mul hN_top hfl_top (hfl_nn _) (by positivity)
          _ = 17 * C0 * (m : ℝ) := mul_one _
      have hdiff_sum : ∑ k ∈ 𝓅 1 (M + 1), Ncount (k + 1) * (fl k - fl (k + 1)) ≤
          128 * C0 * (m : ℝ) := by
        have hterm_le : ∀ k ∈ 𝓅 1 (M + 1),
            Ncount (k + 1) * (fl k - fl (k + 1)) ≤ 8 * C0 := by
          intro k hk
          have hk1 : 1 ≤ k := (𝔡.mp hk).1
          set x : ℝ := (k : ℝ)
          have hx1 : 1 ≤ x := by dsimp [x]; exact_mod_cast hk1
          have hxpos : 0 < x := by linarith
          have hN_k : Ncount (k + 1) ≤ C0 * (x + 1) := by
            have h1 := hNcount_le (k + 1)
            dsimp [C0, x] at *; push_cast at h1 ⊢; nlinarith [hw_nn 0]
          have hcast : ((k + 1 : ℕ) : ℝ) = x + 1 := by dsimp [x]; push_cast; ring
          have hfl_diff : fl k - fl (k + 1) ≤
              r ^ 2 * (2 * x + 1) / (x ^ 2 * ((x + 1) ^ 2 + r ^ 2)) := by
            dsimp [fl]
            rw [hcast, ← Real.log_div (by positivity) (by positivity)]
            have hratio : (1 + r ^ 2 / x ^ 2) / (1 + r ^ 2 / (x + 1) ^ 2) =
                1 + r ^ 2 * (2 * x + 1) / (x ^ 2 * ((x + 1) ^ 2 + r ^ 2)) := by
              have h1 : (x : ℝ) ≠ 0 := hxpos.ne'
              have h2 : x + 1 ≠ 0 := by linarith
              have h3 : (x + 1) ^ 2 + r ^ 2 ≠ 0 := by positivity
              field_simp [h1, h2, h3]; ring
            rw [hratio]
            linarith [𝔧
              (by positivity : 0 < 1 + r ^ 2 * (2 * x + 1) / (x ^ 2 * ((x + 1) ^ 2 + r ^ 2)))]
          have hfl_nn_diff : 0 ≤ fl k - fl (k + 1) := by
            dsimp [fl]; rw [sub_nonneg]
            refine 𝓍 (by positivity) ?_
            gcongr; exact_mod_cast 𝕖 k
          calc
            Ncount (k + 1) * (fl k - fl (k + 1))
                ≤ (C0 * (x + 1)) * (r ^ 2 * (2 * x + 1) / (x ^ 2 * ((x + 1) ^ 2 + r ^ 2))) :=
                  mul_le_mul hN_k hfl_diff hfl_nn_diff (by positivity)
            _ ≤ 8 * C0 := by
                  rw [mul_div_assoc', div_le_iff₀ (by positivity : 0 < x ^ 2 * ((x + 1) ^ 2 + r ^ 2))]
                  have h1 : 2 * x + 1 ≤ 2 * (x + 1) := by linarith
                  have h2 : (x + 1) ^ 2 ≤ 4 * x ^ 2 := by nlinarith
                  have h3 : (x + 1) * (2 * x + 1) ≤ 8 * x ^ 2 := by nlinarith
                  have h4 : r ^ 2 ≤ (x + 1) ^ 2 + r ^ 2 := by linarith [sq_nonneg (x + 1)]
                  nlinarith [mul_le_mul h3 h4 (sq_nonneg r) (by positivity)]
        calc
          ∑ k ∈ 𝓅 1 (M + 1), Ncount (k + 1) * (fl k - fl (k + 1))
              ≤ ∑ _k ∈ 𝓅 1 (M + 1), (8 * C0) := 𝓂 hterm_le
          _ = ((𝓅 1 (M + 1)).card : ℝ) * (8 * C0) := by simp
          _ ≤ (K0 : ℝ) * (8 * C0) := by
                have hc : (𝓅 1 (M + 1)).card ≤ K0 := by simp; omega
                exact mul_le_mul_of_nonneg_right (by exact_mod_cast hc) (by positivity)
          _ ≤ (16 * (m : ℝ)) * (8 * C0) := mul_le_mul_of_nonneg_right hK0_le (by positivity)
          _ = 128 * C0 * (m : ℝ) := by ring
      have hCm_nn : 0 ≤ C0 * (m : ℝ) := by positivity
      linarith
    have hprod_tot : ‖Fblk 0 s‖ * (∏ k ∈ 𝓅 1 K0, ‖Fblk k s‖) * 𝒠 (tailLog K0 s).re ≤ 𝒠 (Cp * (m : ℝ)) := by
      calc
        ‖Fblk 0 s‖ * (∏ k ∈ 𝓅 1 K0, ‖Fblk k s‖) * 𝒠 (tailLog K0 s).re
            ≤ 𝒠 (10 * w 0 / δ0 * (m : ℝ)) * 𝒠 (180 * C0 * (m : ℝ)) * 𝒠 (24 * C0 * (m : ℝ)) := by
              refine mul_le_mul
                (mul_le_mul hblk0 (hblk_pos.trans (𝒷.mpr hsum_fl))
                  (Į fun _ _ => norm_nonneg _) (𝒰 _).le)
                (𝒷.mpr htail_up) (𝒰 _).le (by positivity)
        _ = 𝒠 ((10 * w 0 / δ0 + 204 * C0) * (m : ℝ)) := by
              rw [← 𝓑, ← 𝓑]; congr 1; ring
        _ ≤ 𝒠 (Cp * (m : ℝ)) := by
              refine 𝒷.mpr ?_
              dsimp [Cp]; nlinarith [show (0 : ℝ) ≤ (m : ℝ) by positivity]
    exact hprod_tot
  obtain ⟨Cp, hCppos, hCp⟩ := hP_exp_bound
  -- Combine with linear h(z) to get ‖xiZeta(4m+1)‖ ≤ exp(C_all * m)
  let Call : ℝ := Cp + |(h (1 / 2 : ℂ)).re| + 5 * ‖deriv h (1 / 2 : ℂ)‖ + 1
  have hCallpos : 0 < Call := by positivity
  have hxi_exp : ∀ m : ℕ, 2 ≤ m → ‖xiZeta ((4 * m + 2 : ℕ) : ℂ)‖ ≤ 𝒠 (Call * (m : ℝ)) := by
    intro m hm
    rw [hxi_eq_PQ, ← hh_exp, norm_mul, 𝒸, hh_linear]
    have hhm : (h (1 / 2 : ℂ) + deriv h (1 / 2 : ℂ) * (((4 * m + 2 : ℕ) : ℂ) - 1 / 2)).re ≤
        (|(h (1 / 2 : ℂ)).re| + 5 * ‖deriv h (1 / 2 : ℂ)‖) * (m : ℝ) := by
      have hm1 : (2 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
      have h1 : (h (1 / 2 : ℂ)).re ≤ |(h (1 / 2 : ℂ)).re| * (m : ℝ) :=
        le_trans (le_abs_self _) (le_mul_of_one_le_right (abs_nonneg _) (by linarith))
      have h2 : (deriv h (1 / 2 : ℂ) * (((4 * m + 2 : ℕ) : ℂ) - 1 / 2)).re ≤
          5 * ‖deriv h (1 / 2 : ℂ)‖ * (m : ℝ) := by
        refine (𝕁 _).trans ?_
        rw [norm_mul]
        have h3 : ‖((4 * m + 2 : ℕ) : ℂ) - 1 / 2‖ ≤ 5 * (m : ℝ) := by
          have : ((4 * m + 2 : ℕ) : ℂ) - 1 / 2 = ((4 * (m : ℝ) + 3 / 2 : ℝ) : ℂ) := by
            push_cast; ring
          rw [this, 𝒡, 𝒢 (by positivity)]
          linarith
        calc
          ‖deriv h (1 / 2 : ℂ)‖ * ‖((4 * m + 2 : ℕ) : ℂ) - 1 / 2‖
              ≤ ‖deriv h (1 / 2 : ℂ)‖ * (5 * (m : ℝ)) :=
                mul_le_mul_of_nonneg_left h3 (norm_nonneg _)
          _ = 5 * ‖deriv h (1 / 2 : ℂ)‖ * (m : ℝ) := by ring
      rw [𝖊]
      linarith
    calc
      ‖P ((4 * m + 2 : ℕ) : ℂ)‖ * 𝒠 (h (1 / 2 : ℂ) + deriv h (1 / 2 : ℂ) * (((4 * m + 2 : ℕ) : ℂ) - 1 / 2)).re
          ≤ 𝒠 (Cp * (m : ℝ)) * 𝒠 ((|(h (1 / 2 : ℂ)).re| + 5 * ‖deriv h (1 / 2 : ℂ)‖) * (m : ℝ)) :=
            mul_le_mul (hCp m hm) (𝒷.mpr hhm) (𝒰 _).le (𝒰 _).le
      _ = 𝒠 ((Cp + |(h (1 / 2 : ℂ)).re| + 5 * ‖deriv h (1 / 2 : ℂ)‖) * (m : ℝ)) := by
            rw [← 𝓑]; congr 1; ring
      _ ≤ 𝒠 (Call * (m : ℝ)) := by
            refine 𝒷.mpr ?_
            dsimp [Call]; nlinarith [show (0 : ℝ) ≤ (m : ℝ) by positivity]
  -- Pick m large enough that π^{-(2m+1)} * m^m > exp(Call * m)
  let m0 : ℕ := ⌈2 * Real.pi ^ 3 * 𝒠 Call⌉₊ + 2
  have hm0 : 2 ≤ m0 := by dsimp [m0]; omega
  have hlo : (1 / 2 : ℝ) * Real.pi ^ (-(2 * m0 + 1 : ℤ)) * (m0 : ℝ) ^ m0 ≤
      ‖xiZeta ((4 * m0 + 2 : ℕ) : ℂ)‖ := by
    have h1 := xiZeta_real_lower_bound m0 (by omega)
    have hnn : 0 ≤ Real.pi ^ (-(2 * m0 + 1 : ℤ)) * (m0 : ℝ) ^ m0 := by positivity
    linarith
  have hhi := hxi_exp m0 hm0
  have hm0_ge : 2 * Real.pi ^ 3 * 𝒠 Call ≤ (m0 : ℝ) := by
    dsimp [m0]; push_cast
    linarith [𝓸 (2 * Real.pi ^ 3 * 𝒠 Call)]
  have hcontra_num : 𝒠 (Call * (m0 : ℝ)) <
      (1 / 2 : ℝ) * Real.pi ^ (-(2 * m0 + 1 : ℤ)) * (m0 : ℝ) ^ m0 := by
    have hpi_gt1 : 1 < Real.pi := by linarith [𝔇]
    have hpow_gt : (2 * Real.pi ^ 3 * 𝒠 Call) ^ m0 ≤ (m0 : ℝ) ^ m0 :=
      pow_le_pow_left₀ (by positivity) hm0_ge m0
    have hlhs_eq : 𝒠 (Call * (m0 : ℝ)) = (𝒠 Call) ^ m0 := by
      rw [mul_comm, 𝔘]
    have hpi_pow : Real.pi ^ (-(2 * m0 + 1 : ℤ)) * (Real.pi ^ 3) ^ m0 = Real.pi ^ (m0 - 1 : ℕ) := by
      rw [← pow_mul, ← zpow_natCast, ← zpow_natCast, ← zpow_add₀ 𝒾.ne']
      congr 1; omega
    have h2m : (2 : ℝ) ≤ (2 : ℝ) ^ m0 := by
      have : (2 : ℝ) ^ 1 ≤ (2 : ℝ) ^ m0 := pow_le_pow_right₀ (by norm_num) (by omega : 1 ≤ m0)
      simpa using this
    have hpi_m1 : 1 ≤ Real.pi ^ (m0 - 1 : ℕ) := one_le_pow₀ hpi_gt1.le
    have hstrict : (𝒠 Call) ^ m0 <
        (1 / 2 : ℝ) * Real.pi ^ (-(2 * m0 + 1 : ℤ)) * (2 * Real.pi ^ 3 * 𝒠 Call) ^ m0 := by
      rw [mul_pow, mul_pow]
      have hrew : (1 / 2 : ℝ) * Real.pi ^ (-(2 * m0 + 1 : ℤ)) *
            ((2 : ℝ) ^ m0 * (Real.pi ^ 3) ^ m0 * (𝒠 Call) ^ m0) =
          ((1 / 2 : ℝ) * (2 : ℝ) ^ m0 * Real.pi ^ (m0 - 1 : ℕ)) * (𝒠 Call) ^ m0 := by
        rw [← hpi_pow]; ring
      rw [hrew]
      have hcoef : 1 < (1 / 2 : ℝ) * (2 : ℝ) ^ m0 * Real.pi ^ (m0 - 1 : ℕ) := by
        have h2m2 : (4 : ℝ) ≤ (2 : ℝ) ^ m0 := by
          have : (2 : ℝ) ^ 2 ≤ (2 : ℝ) ^ m0 := pow_le_pow_right₀ (by norm_num) (by dsimp [m0]; omega)
          norm_num at this; exact this
        nlinarith
      nlinarith [pow_pos (𝒰 Call) m0]
    rw [hlhs_eq]
    exact lt_of_lt_of_le hstrict (mul_le_mul_of_nonneg_left hpow_gt (by positivity))
  linarith


/- ### Part B2: Uniform upper bound on ∑ m(g) / (1/4 + g^2) -/

lemma integral_circle_entire {h : ℂ → ℂ} (hh : Differentiable ℂ h) (c : ℂ)
    {R : ℝ} (hR : 0 < R) :
    ∫ θ in (0 : ℝ)..(2 * Real.pi), h (c + (R : ℂ) * 𝒝 ((θ : ℂ) * 𝒜)) =
      (2 * Real.pi : ℂ) * h c := by
  let a : ℕ → ℂ := fun k => (k ! : ℂ)⁻¹ * iteratedDeriv k h c
  have hsumR : Summable (fun k : ℕ => ‖a k‖ * R ^ k) := by
    have h2R : Summable (fun k : ℕ => ‖a k * ((2 * R : ℝ) : ℂ) ^ k‖) := by
      have hts2 := (𝒿 hh c (c + ((4 * R : ℝ) : ℂ))).summable
      have hts2' : Summable (fun k : ℕ => a k * ((4 * R : ℝ) : ℂ) ^ k) := by
        refine hts2.congr fun k => ?_
        simp [a, smul_eq_mul]; ring
      have htend : Tendsto (fun k : ℕ => ‖a k * ((4 * R : ℝ) : ℂ) ^ k‖) atTop (𝓝 0) := by
        have h := (𝔺 ▸ hts2'.tendsto_cofinite_zero).norm
        simpa only [norm_zero] using h
      obtain ⟨N, hN⟩ := (Metric.tendsto_atTop.mp htend) 1 zero_lt_one
      let b : ℕ → ℝ := fun k => ‖a k‖ * (4 * R) ^ k
      have hne_rng : (𝒦 (N + 1)).Nonempty := ⟨0, 𝓎.mpr (𝔳 N)⟩
      let B : ℝ := max 1 ((𝒦 (N + 1)).sup' hne_rng b)
      have hB : ∀ k : ℕ, ‖a k‖ * (4 * R) ^ k ≤ B := fun k => by
        by_cases hk : k < N + 1
        · exact le_trans (𝕜 b (𝓎.mpr hk)) (le_max_right _ _)
        · have h1 := hN k (by omega)
          rw [𝕎, sub_zero, abs_of_nonneg (norm_nonneg _)] at h1
          have h2 : ‖a k‖ * (4 * R) ^ k = ‖a k * ((4 * R : ℝ) : ℂ) ^ k‖ := by
            symm; rw [norm_mul, norm_pow, 𝒡, 𝒢 (by linarith)]
          rw [h2]; exact le_trans h1.le (le_max_left _ _)
      refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun k => ?_)
        ((summable_geometric_of_lt_one (by norm_num) (by norm_num : (1 / 2 : ℝ) < 1)).mul_left B)
      rw [norm_mul, norm_pow, 𝒡, 𝒢 (by linarith)]
      have hpow : (2 * R) ^ k = (4 * R) ^ k * (1 / 2 : ℝ) ^ k := by
        rw [← mul_pow]; congr 1; ring
      rw [hpow, ← mul_assoc]
      exact mul_le_mul_of_nonneg_right (hB k) (by positivity)
    refine h2R.of_nonneg_of_le (fun _ => by positivity) (fun k => ?_)
    have hrhs : ‖a k * ((2 * R : ℝ) : ℂ) ^ k‖ = ‖a k‖ * (2 * R) ^ k := by
      rw [norm_mul, norm_pow, 𝒡, 𝒢 (by linarith)]
    rw [hrhs]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hR.le (by linarith) k) (norm_nonneg _)
  let F : ℕ → ℝ → ℂ := fun k θ =>
    a k * (R : ℂ) ^ k * 𝒝 ((k : ℂ) * (θ : ℂ) * 𝒜)
  have hseries : ∀ θ : ℝ,
      h (c + (R : ℂ) * 𝒝 ((θ : ℂ) * 𝒜)) = ∑' k : ℕ, F k θ := fun θ => by
    have h1 := (𝒿 hh c
      (c + (R : ℂ) * 𝒝 ((θ : ℂ) * 𝒜))).tsum_eq.symm
    rw [h1]
    refine tsum_congr fun k => ?_
    rw [add_sub_cancel_left, smul_eq_mul, smul_eq_mul, mul_pow, ← 𝔚]
    dsimp [F, a]; ring_nf
  simp_rw [hseries]
  have hint_tsum : ∫ θ in (0 : ℝ)..(2 * Real.pi), ∑' k : ℕ, F k θ =
      ∑' k : ℕ, ∫ θ in (0 : ℝ)..(2 * Real.pi), F k θ := by
    rw [intervalIntegral.integral_of_le (by positivity)]
    simp_rw [intervalIntegral.integral_of_le (by positivity : (0 : ℝ) ≤ 2 * Real.pi)]
    refine (hasSum_integral_of_summable_integral_norm (F := F)
      (μ := volume.restrict (Set.Ioc (0 : ℝ) (2 * Real.pi))) (fun k => ?_) ?_).tsum_eq.symm
    · exact (Continuous.intervalIntegrable (by dsimp [F]; fun_prop) 0 (2 * Real.pi)).1
    · refine (hsumR.mul_left (2 * Real.pi)).of_nonneg_of_le
        (fun k => integral_nonneg fun _ => norm_nonneg _) (fun k => ?_)
      have hconst : ∀ θ : ℝ, ‖F k θ‖ = ‖a k‖ * R ^ k := fun θ => by
        dsimp [F]
        rw [norm_mul, norm_mul, norm_pow, 𝒡, 𝒢 hR.le,
          show (k : ℂ) * (θ : ℂ) * 𝒜 = (((k : ℝ) * θ : ℝ) : ℂ) * 𝒜 by push_cast; ring, 𝒵, mul_one]
      simp_rw [hconst]
      rw [setIntegral_const, smul_eq_mul, Measure.real_def, 𝔴,
        sub_zero, 𝓹 (by positivity)]
  rw [hint_tsum]
  have hterm : ∀ k : ℕ, ∫ θ in (0 : ℝ)..(2 * Real.pi), F k θ =
      if k = 0 then (2 * Real.pi : ℂ) * h c else 0 := fun k => by
    dsimp [F]
    rw [intervalIntegral.integral_const_mul]
    have h1 := integral_exp_int_mul_I (k : ℤ)
    simp only [Int.cast_natCast] at h1
    rw [h1]
    by_cases hk : k = 0
    · subst hk
      simp [a, iteratedDeriv_zero]
      ring
    · have hne : (k : ℤ) ≠ 0 := Int.natCast_ne_zero.mpr hk
      rw [if_neg hne, if_neg hk, mul_zero]
  simp_rw [hterm, tsum_ite_eq]

lemma norm_le_of_circle_bound {h : ℂ → ℂ} (hh : Differentiable ℂ h) (c : ℂ)
    {R B : ℝ} (hR : 0 < R)
    (hbound : ∀ θ : ℝ, ‖h (c + (R : ℂ) * 𝒝 ((θ : ℂ) * 𝒜))‖ ≤ B) :
    ‖h c‖ ≤ B := by
  have hint := integral_circle_entire hh c hR
  have h1 : ‖(2 * Real.pi : ℂ) * h c‖ ≤ 2 * Real.pi * B := by
    rw [← hint]
    calc
      ‖∫ θ in (0 : ℝ)..(2 * Real.pi), h (c + (R : ℂ) * 𝒝 ((θ : ℂ) * 𝒜))‖
          ≤ ∫ θ in (0 : ℝ)..(2 * Real.pi), ‖h (c + (R : ℂ) * 𝒝 ((θ : ℂ) * 𝒜))‖ :=
            intervalIntegral.norm_integral_le_integral_norm (by positivity)
      _ ≤ ∫ _θ in (0 : ℝ)..(2 * Real.pi), B := by
            refine intervalIntegral.integral_mono_on (by positivity) ?_ intervalIntegrable_const
              (fun θ _ => hbound θ)
            exact (hh.continuous.comp (by fun_prop)).norm.intervalIntegrable _ _
      _ = 2 * Real.pi * B := by
            rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul]
  rw [norm_mul, show (2 * Real.pi : ℂ) = ((2 * Real.pi : ℝ) : ℂ) by push_cast; ring, 𝒡, 𝒢 (by positivity)] at h1
  nlinarith [𝒾]

lemma analyticOrderAt_xiZeta_eq_zetaReg (g : ℝ) :
    analyticOrderAt xiZeta (1 / 2 + (g : ℂ) * 𝒜) =
      analyticOrderAt zetaReg (1 / 2 + (g : ℂ) * 𝒜) := by
  set z : ℂ := 1 / 2 + (g : ℂ) * 𝒜
  have hre : 0 < z.re := by simp [z]
  have hev : xiZeta =ᶠ[𝓝 z] fun w => zetaReg w * (w * Complex.Gammaℝ w) := by
    refine 𝒩
      ((continuous_re.isOpen_preimage _ isOpen_Ioi).mem_nhds hre) ?_
    intro w hw; rw [xiZeta_eq_mul_zetaReg_mul_gammaℝ hw]; ring
  have hG_an : AnalyticAt ℂ (fun w => w * Complex.Gammaℝ w) z := by
    have hopen : IsOpen {w : ℂ | 0 < w.re} := continuous_re.isOpen_preimage _ isOpen_Ioi
    have hdiff : DifferentiableOn ℂ (fun w => w * Complex.Gammaℝ w) {w : ℂ | 0 < w.re} := by
      intro w hw
      have hw' : 0 < w.re := hw
      have hwre : 0 < (w / 2).re := by simp only [div_ofNat_re]; linarith
      have hGdiff : DifferentiableAt ℂ 𝒨 (w / 2) := 𝕌 _ (fun m => by
          intro hm
          have := congrArg 𝓃 hm
          simp only [neg_re, natCast_re] at this
          linarith [𝒳 (α := ℝ) m])
      have hpi : DifferentiableAt ℂ (fun u : ℂ => (Real.pi : ℂ) ^ (-u / 2)) w :=
        (differentiableAt_const _).cpow
          (differentiableAt_id.neg.div_const 2)
          (Or.inl (by simp; exact 𝒾))
      have hcomp : DifferentiableAt ℂ (fun u : ℂ => 𝒨 (u / 2)) w :=
        hGdiff.comp w (differentiableAt_id.div_const 2)
      have hmul : DifferentiableAt ℂ
          (fun u : ℂ => u * ((Real.pi : ℂ) ^ (-u / 2) * 𝒨 (u / 2))) w :=
        differentiableAt_id.fun_mul (hpi.fun_mul hcomp)
      have heq : (fun u : ℂ => u * ((Real.pi : ℂ) ^ (-u / 2) * 𝒨 (u / 2))) =
          (fun u : ℂ => u * Complex.Gammaℝ u) := by
        ext u; simp [Complex.Gammaℝ_def]
      rw [heq] at hmul
      exact hmul.differentiableWithinAt
    exact (hdiff.analyticOnNhd hopen) z hre
  have hG_nz : z * Complex.Gammaℝ z ≠ 0 := by
    have hz0 : z ≠ 0 := fun h => by rw [h, zero_re] at hre; linarith
    exact mul_ne_zero hz0 (Complex.Gammaℝ_ne_zero_of_re_pos hre)
  rw [analyticOrderAt_congr hev]
  change analyticOrderAt (zetaReg * fun w => w * Complex.Gammaℝ w) z = analyticOrderAt zetaReg z
  rw [analyticOrderAt_mul (zetaReg_differentiable.analyticAt z) hG_an,
    hG_an.analyticOrderAt_eq_zero.mpr hG_nz, add_zero]

lemma xiZeta_zero_count_upper :
    ∃ A : ℝ, 0 < A ∧ ∀ (R : ℝ) (S : Finset ℝ), 1 ≤ R →
      (∀ g ∈ S, 0 < g ∧ g ≤ R ∧ zetaReg (1 / 2 + (g : ℂ) * 𝒜) = 0) →
      ∑ g ∈ S, ((analyticOrderAt zetaReg (1 / 2 + (g : ℂ) * 𝒜)).toNat : ℝ) ≤
        A * R * 𝒞 (3 * R) := by
  classical
  obtain ⟨Cxi, hCxipos, hCxi⟩ := norm_xiZeta_le_exp_R_log_R
  have hxi_half_ne : xiZeta (1 / 2 : ℂ) ≠ 0 := by
    rw [xiZeta_eq_mul_zetaReg_mul_gammaℝ (by norm_num)]
    exact mul_ne_zero (mul_ne_zero (by norm_num) (by simpa using zetaReg_real_ne_zero (by norm_num : (0 : ℝ) < 1 / 2)))
      (Complex.Gammaℝ_ne_zero_of_re_pos (by norm_num))
  have hxi_half_pos : 0 < ‖xiZeta (1 / 2 : ℂ)‖ := norm_pos_iff.mpr hxi_half_ne
  have hord_xi_ne_top : ∀ z : ℂ, analyticOrderAt xiZeta z ≠ ⊤ := by
    intro z
    rw [ne_eq, analyticOrderAt_eq_top]
    intro hev
    have h0 := (xiZeta_differentiable.differentiableOn.analyticOnNhd isOpen_univ).eqOn_zero_of_preconnected_of_eventuallyEq_zero
      isPreconnected_univ (𝓁 z) hev (𝓁 (1 / 2 : ℂ))
    exact hxi_half_ne h0
  let A : ℝ := 6 * Cxi + 2 * |𝒞 ‖xiZeta (1 / 2 : ℂ)‖| + 1
  refine ⟨A, by positivity, fun R S hR hS => ?_⟩
  let mult : ℝ → ℕ := fun g => (analyticOrderAt zetaReg (1 / 2 + (g : ℂ) * 𝒜)).toNat
  let P : ℂ → ℂ := fun z => ∏ g ∈ S, (z - (1 / 2 + (g : ℂ) * 𝒜)) ^ mult g
  have hP_diff : Differentiable ℂ P := fun z =>
    DifferentiableAt.fun_finsetProd fun g _ => (differentiableAt_id.sub (differentiableAt_const _)).pow _
  have hP_half_ne : P (1 / 2 : ℂ) ≠ 0 := by
    refine 𝔐.mpr fun g hg => pow_ne_zero _ ?_
    have hg0 : 0 < g := (hS g hg).1
    intro h0
    have := congrArg 𝔊 h0
    simp at this; linarith
  have hord_P_le_xi : ∀ z : ℂ, analyticOrderAt P z ≤ analyticOrderAt xiZeta z := by
    intro z
    have han_fac : ∀ g ∈ S,
        AnalyticAt ℂ (fun w : ℂ => (w - (1 / 2 + (g : ℂ) * 𝒜)) ^ mult g) z :=
      fun g _ => (analyticAt_id.sub analyticAt_const).pow _
    rw [analyticOrderAt_finset_prod_aux S _ z han_fac]
    have hfac_ord : ∀ g ∈ S,
        analyticOrderAt (fun w : ℂ => (w - (1 / 2 + (g : ℂ) * 𝒜)) ^ mult g) z =
        if z = 1 / 2 + (g : ℂ) * 𝒜 then (mult g : ℕ∞) else 0 := by
      intro g _
      have hlin : AnalyticAt ℂ (fun w : ℂ => w - (1 / 2 + (g : ℂ) * 𝒜)) z := by fun_prop
      change analyticOrderAt ((fun w : ℂ => w - (1 / 2 + (g : ℂ) * 𝒜)) ^ mult g) z = _
      rw [analyticOrderAt_pow hlin]
      by_cases hzg : z = 1 / 2 + (g : ℂ) * 𝒜
      · subst hzg
        rw [if_pos rfl]
        have h1 : analyticOrderAt (fun w : ℂ => w - (1 / 2 + (g : ℂ) * 𝒜))
            (1 / 2 + (g : ℂ) * 𝒜) = ((1 : ℕ) : ℕ∞) := by
          have hlin' : AnalyticAt ℂ (fun w : ℂ => w - (1 / 2 + (g : ℂ) * 𝒜))
              (1 / 2 + (g : ℂ) * 𝒜) := by fun_prop
          rw [hlin'.analyticOrderAt_eq_natCast]
          exact ⟨fun _ => 1, analyticAt_const, one_ne_zero, 𝒱 fun w => by simp [smul_eq_mul]⟩
        rw [h1, 𝕯, nsmul_eq_mul, mul_one]
      · rw [if_neg hzg, hlin.analyticOrderAt_eq_zero.mpr (sub_ne_zero.mpr hzg), smul_zero]
    rw [𝓈 rfl hfac_ord]
    by_cases hex : ∃ g ∈ S, z = 1 / 2 + (g : ℂ) * 𝒜
    · obtain ⟨g0, hg0S, rfl⟩ := hex
      have hsum_eq : (∑ g ∈ S, if (1 / 2 : ℂ) + (g0 : ℂ) * 𝒜 = 1 / 2 + (g : ℂ) * 𝒜
          then (mult g : ℕ∞) else 0) = (mult g0 : ℕ∞) := by
        rw [𝔸 g0]
        · rw [if_pos rfl]
        · intro g _ hne
          rw [if_neg]
          intro heq
          have := congrArg 𝔊 heq
          simp at this
          exact hne this.symm
        · intro hnot; exact absurd hg0S hnot
      rw [hsum_eq]
      dsimp [mult]
      rw [← analyticOrderAt_xiZeta_eq_zetaReg g0, ENat.natCast_toNat (hord_xi_ne_top _)]
    · push Not at hex
      have hsum0 : (∑ g ∈ S, if z = 1 / 2 + (g : ℂ) * 𝒜 then (mult g : ℕ∞) else 0) = 0 := 𝔢 fun g hg => if_neg (hex g hg)
      rw [hsum0]
      exact bot_le
  have hord_P_ne_top : ∀ z : ℂ, analyticOrderAt P z ≠ ⊤ := fun z htop => by
    have hle := hord_P_le_xi z
    rw [htop] at hle
    exact hord_xi_ne_top z (top_le_iff.mp hle)
  have hQ_loc : ∀ z0 : ℂ, ∃ U : Set ℂ, IsOpen U ∧ z0 ∈ U ∧
      ∃ q : ℂ → ℂ, DifferentiableOn ℂ q U ∧ ∀ z ∈ U, xiZeta z = P z * q z := by
    intro z0
    have hfinP := hord_P_ne_top z0
    have hfinXi := hord_xi_ne_top z0
    obtain ⟨f, hf_an, _, hfeq⟩ := (xiZeta_differentiable.analyticAt z0).analyticOrderAt_ne_top.mp hfinXi
    obtain ⟨g, hg_an, hgz, hgeq⟩ := (hP_diff.analyticAt z0).analyticOrderAt_ne_top.mp hfinP
    have hle_nat : analyticOrderNatAt P z0 ≤ analyticOrderNatAt xiZeta z0 := by
      have h1 := 𝓉 hfinP
      have h2 := 𝓉 hfinXi
      have hle := hord_P_le_xi z0
      rw [← h1, ← h2] at hle
      exact Nat.cast_le.mp hle
    let d : ℕ := analyticOrderNatAt xiZeta z0 - analyticOrderNatAt P z0
    let q : ℂ → ℂ := fun z => (z - z0) ^ d * (f z / g z)
    have hq_an : AnalyticAt ℂ q z0 := ((analyticAt_id.sub analyticAt_const).pow d).mul (hf_an.div hg_an hgz)
    have hq_ev : ∀ᶠ z in 𝓝 z0, DifferentiableAt ℂ q z ∧ xiZeta z = P z * q z := by
      filter_upwards [hq_an.eventually_analyticAt, hg_an.continuousAt.eventually_ne hgz, hfeq, hgeq] with
        z hqa hgnz hfz' hgz'
      refine ⟨hqa.differentiableAt, ?_⟩
      rw [hfz', hgz', smul_eq_mul, smul_eq_mul]
      dsimp [q]
      have hpow : (z - z0) ^ analyticOrderNatAt xiZeta z0 =
          (z - z0) ^ analyticOrderNatAt P z0 * (z - z0) ^ d := by
        rw [← pow_add, 𝕿 hle_nat]
      rw [hpow]
      field_simp [hgnz]
    obtain ⟨U, hUsub, hUopen, hz0U⟩ := eventually_nhds_iff.mp hq_ev
    exact ⟨U, hUopen, hz0U, q, fun z hz => (hUsub z hz).1.differentiableWithinAt,
      fun z hz => (hUsub z hz).2⟩
  let Q : ℂ → ℂ := fun z0 => (hQ_loc z0).choose_spec.2.2.choose z0
  have hQ_eq_loc : ∀ z0 : ℂ, ∀ z ∈ (hQ_loc z0).choose,
      Q z = (hQ_loc z0).choose_spec.2.2.choose z := by
    intro z0 z hz
    let q0 := (hQ_loc z0).choose_spec.2.2.choose
    let qz := (hQ_loc z).choose_spec.2.2.choose
    have hU0 := (hQ_loc z0).choose_spec.1
    have hUz := (hQ_loc z).choose_spec.1
    have hzUz := (hQ_loc z).choose_spec.2.1
    have hq0_spec := (hQ_loc z0).choose_spec.2.2.choose_spec
    have hqz_spec := (hQ_loc z).choose_spec.2.2.choose_spec
    have hP_ev_ne : ∀ᶠ w in 𝓝[≠] z, P w ≠ 0 := by
      have hanP : AnalyticOnNhd ℂ P 𝔎 := hP_diff.differentiableOn.analyticOnNhd isOpen_univ
      by_contra hnot
      have hfreq : ∃ᶠ w in 𝓝[≠] z, P w = 0 := by simpa [𝔲] using hnot
      have h0 := hanP.eqOn_zero_of_preconnected_of_frequently_eq_zero isPreconnected_univ
        (𝓁 z) hfreq (𝓁 (1 / 2                       : ℂ))
      exact hP_half_ne h0
    have heq_punc : ∀ᶠ w in 𝓝[≠] z, qz w = q0 w := by
      filter_upwards [nhdsWithin_le_nhds ((hU0.inter hUz).mem_nhds ⟨hz, hzUz⟩), hP_ev_ne] with w hw hPw
      exact mul_left_cancel₀ hPw ((hqz_spec.2 w hw.2).symm.trans (hq0_spec.2 w hw.1))
    have hc1 : ContinuousAt qz z := (hqz_spec.1.differentiableAt (hUz.mem_nhds hzUz)).continuousAt
    have hc2 : ContinuousAt q0 z := (hq0_spec.1.differentiableAt (hU0.mem_nhds hz)).continuousAt
    exact tendsto_nhds_unique (hc1.tendsto.mono_left nhdsWithin_le_nhds)
      ((hc2.tendsto.mono_left nhdsWithin_le_nhds).congr' (heq_punc.mono fun _ h => h.symm))
  have hQ_diff : Differentiable ℂ Q := by
    intro z0
    have hU0 := (hQ_loc z0).choose_spec.1
    have hz0 := (hQ_loc z0).choose_spec.2.1
    have hq0_diff := (hQ_loc z0).choose_spec.2.2.choose_spec.1
    exact (hq0_diff.differentiableAt (hU0.mem_nhds hz0)).congr_of_eventuallyEq
      (𝒩 (hU0.mem_nhds hz0) (hQ_eq_loc z0))
  have hxi_eq_PQ : ∀ z : ℂ, xiZeta z = P z * Q z := fun z =>
    (hQ_loc z).choose_spec.2.2.choose_spec.2 z (hQ_loc z).choose_spec.2.1
  -- Circle bound on |z - 1/2| = 3 * R
  let N : ℕ := ∑ g ∈ S, mult g
  have hRpos : 0 < R := by linarith
  have hQ_circle : ∀ θ : ℝ,
      ‖Q (1 / 2 + ((3 * R : ℝ) : ℂ) * 𝒝 ((θ : ℂ) * 𝒜))‖ ≤ 𝒠 (Cxi * (3 * R) * 𝒞 (3 * R)) / (2 * R) ^ N := by
    intro θ
    set z : ℂ := 1 / 2 + ((3 * R : ℝ) : ℂ) * 𝒝 ((θ : ℂ) * 𝒜)
    have hznorm : ‖z - 1 / 2‖ = 3 * R := by
      dsimp [z]
      rw [add_sub_cancel_left, norm_mul, 𝒡, 𝒢 (by positivity), 𝒵, mul_one]
    have hxi_up : ‖xiZeta z‖ ≤ 𝒠 (Cxi * (3 * R) * 𝒞 (3 * R)) := by
      have h1 := hCxi z (by rw [hznorm]; linarith)
      rwa [hznorm] at h1
    have hP_lo : (2 * R) ^ N ≤ ‖P z‖ := by
      dsimp [P, N]
      rw [norm_prod, ← 𝕝]
      refine 𝓡 (fun _ _ => by positivity) fun g hg => ?_
      rw [norm_pow]
      refine pow_le_pow_left₀ (by positivity) ?_ (mult g)
      have ⟨hg0, hgR, _⟩ := hS g hg
      have hsub : z - (1 / 2 + (g : ℂ) * 𝒜) = (z - 1 / 2) - (g : ℂ) * 𝒜 := by ring
      rw [hsub]
      have htri := norm_sub_norm_le (z - 1 / 2) ((g : ℂ) * 𝒜)
      rw [hznorm, norm_mul, 𝓭, mul_one, 𝒡, 𝒢 hg0.le] at htri
      linarith
    have hPpos : 0 < ‖P z‖ := lt_of_lt_of_le (by positivity) hP_lo
    have hmul : ‖P z‖ * ‖Q z‖ = ‖xiZeta z‖ := by rw [← norm_mul, ← hxi_eq_PQ z]
    rw [le_div_iff₀ (by positivity : 0 < (2 * R) ^ N)]
    calc
      ‖Q z‖ * (2 * R) ^ N = (2 * R) ^ N * ‖Q z‖ := mul_comm _ _
      _ ≤ ‖P z‖ * ‖Q z‖ := mul_le_mul_of_nonneg_right hP_lo (norm_nonneg _)
      _ = ‖xiZeta z‖ := hmul
      _ ≤ 𝒠 (Cxi * (3 * R) * 𝒞 (3 * R)) := hxi_up
  have hQ_half : ‖Q (1 / 2 : ℂ)‖ ≤ 𝒠 (Cxi * (3 * R) * 𝒞 (3 * R)) / (2 * R) ^ N :=
    norm_le_of_circle_bound hQ_diff (1 / 2 : ℂ) (by positivity) hQ_circle
  have hP_half : ‖P (1 / 2 : ℂ)‖ ≤ R ^ N := by
    dsimp [P, N]
    rw [norm_prod, ← 𝕝]
    refine 𝓡 (fun _ _ => norm_nonneg _) fun g hg => ?_
    rw [norm_pow]
    have ⟨hg0, hgR, _⟩ := hS g hg
    have hnorm : ‖(1 / 2 : ℂ) - (1 / 2 + (g : ℂ) * 𝒜)‖ = g := by
      have : (1 / 2 : ℂ) - (1 / 2 + (g : ℂ) * 𝒜) = -((g : ℂ) * 𝒜) := by ring
      rw [this, norm_neg, norm_mul, 𝓭, mul_one, 𝒡, 𝒢 hg0.le]
    rw [hnorm]
    exact pow_le_pow_left₀ hg0.le hgR (mult g)
  have hxi_half_le : ‖xiZeta (1 / 2 : ℂ)‖ * (2 : ℝ) ^ N ≤ 𝒠 (Cxi * (3 * R) * 𝒞 (3 * R)) := by
    have h1 : ‖xiZeta (1 / 2 : ℂ)‖ ≤ R ^ N * (𝒠 (Cxi * (3 * R) * 𝒞 (3 * R)) / (2 * R) ^ N) := by
      rw [hxi_eq_PQ (1 / 2 : ℂ), norm_mul]
      exact mul_le_mul hP_half hQ_half (norm_nonneg _) (by positivity)
    have h2 : R ^ N * (𝒠 (Cxi * (3 * R) * 𝒞 (3 * R)) / (2 * R) ^ N) = 𝒠 (Cxi * (3 * R) * 𝒞 (3 * R)) / (2 : ℝ) ^ N := by
      rw [mul_pow]; field_simp [hRpos.ne']
    rw [h2, le_div_iff₀ (by positivity : (0 : ℝ) < (2 : ℝ) ^ N)] at h1
    exact h1
  have hlog_le := 𝓍 (by positivity) hxi_half_le
  rw [𝖖 hxi_half_pos.ne' (by positivity), 𝕫, 𝔆] at hlog_le
  have hlog2 : (1 / 2 : ℝ) ≤ 𝒞 2 := by linarith [𝔤]
  have hlog3R : 1 ≤ 𝒞 (3 * R) := by
    have hexp1 : 𝒠 1 ≤ 3 * R := by linarith [𝔥]
    simpa [𝔆] using 𝓍 (𝒰 1) hexp1
  have hRlog_ge1 : 1 ≤ R * 𝒞 (3 * R) := by nlinarith
  have hN_cast : ∑ g ∈ S, (mult g : ℝ) = (N : ℝ) := by dsimp [N]; rw [𝖙]
  rw [show ∑ g ∈ S, ((analyticOrderAt zetaReg (1 / 2 + (g : ℂ) * 𝒜)).toNat : ℝ) = (N : ℝ) from hN_cast]
  have hN_half : (1 / 2 : ℝ) * (N : ℝ) ≤ (N : ℝ) * 𝒞 2 := by
    nlinarith [𝒳 (α := ℝ) N]
  have hneg_log : -𝒞 ‖xiZeta (1 / 2 : ℂ)‖ ≤ |𝒞 ‖xiZeta (1 / 2 : ℂ)‖| := neg_le_abs _
  have habs_le : |𝒞 ‖xiZeta (1 / 2 : ℂ)‖| ≤ |𝒞 ‖xiZeta (1 / 2 : ℂ)‖| * (R * 𝒞 (3 * R)) :=
    le_mul_of_one_le_right (abs_nonneg _) hRlog_ge1
  dsimp [A]
  nlinarith

lemma sum_inv_sq_zeros_bounded :
    ∃ C0 : ℝ, 0 ≤ C0 ∧ ∀ (T : ℝ) (Z : Finset ℝ), 2 ≤ T →
      (∀ g : ℝ, g ∈ Z ↔ 0 < g ∧ g ≤ T ∧ zetaReg (1 / 2 + (g : ℂ) * 𝒜) = 0) →
      ∑ g ∈ Z, ((analyticOrderAt zetaReg (1 / 2 + (g : ℂ) * 𝒜)).toNat : ℝ) / (1 / 4 + g ^ 2) ≤ C0 := by
  classical
  obtain ⟨A, hApos, hA⟩ := xiZeta_zero_count_upper
  refine ⟨4 * A * 𝒞 3 + 16 * A, by
    have hlog3 : 0 ≤ 𝒞 3 := 𝒺 (by norm_num)
    positivity, fun T Z hT hZ => ?_⟩
  let mult : ℝ → ℕ := fun g => (analyticOrderAt zetaReg (1 / 2 + (g : ℂ) * 𝒜)).toNat
  let K : ℕ := ⌈T⌉₊
  let Z0 : Finset ℝ := Z.filter (fun g => g ≤ 1)
  let Zj : ℕ → Finset ℝ := fun j => Z.filter (fun g => (2 : ℝ) ^ j < g ∧ g ≤ (2 : ℝ) ^ (j + 1))
  have hcov : Z ⊆ Z0 ∪ (𝒦 K).biUnion Zj := by
    intro g hg
    obtain ⟨_, hgT, _⟩ := (hZ g).mp hg
    by_cases hg1 : g ≤ 1
    · exact 𝕩 _ (𝒻.mpr ⟨hg, hg1⟩)
    · push Not at hg1
      refine 𝕦 _ ?_
      have hpow : ∀ n : ℕ, (n : ℝ) ≤ (2 : ℝ) ^ n := by
        intro n
        induction n with
        | zero => norm_num
        | succ m ih =>
          rw [pow_succ]
          have h1 : (1 : ℝ) ≤ (2 : ℝ) ^ m := one_le_pow₀ (by norm_num)
          push_cast; linarith
      have hgK : g ≤ (2 : ℝ) ^ K := le_trans hgT (le_trans (𝓸 T) (hpow K))
      have hex : ∀ m : ℕ, 1 < g → g ≤ (2 : ℝ) ^ m →
          ∃ j < m, (2 : ℝ) ^ j < g ∧ g ≤ (2 : ℝ) ^ (j + 1) := by
        intro m
        induction m with
        | zero => intro h1 h2; norm_num at h2; linarith
        | succ d ih =>
          intro h1 h2
          by_cases hd : g ≤ (2 : ℝ) ^ d
          · obtain ⟨j, hjd, hlo, hhi⟩ := ih h1 hd
            exact ⟨j, Nat.lt_succ_of_lt hjd, hlo, hhi⟩
          · push Not at hd
            exact ⟨d, Nat.lt_succ_self d, hd, h2⟩
      obtain ⟨j, hjK, hlo, hhi⟩ := hex K hg1 hgK
      exact 𝔍.mpr ⟨j, 𝓎.mpr hjK,
        𝒻.mpr ⟨hg, hlo, hhi⟩⟩
  have hnn : ∀ g : ℝ, 0 ≤ (mult g : ℝ) / (1 / 4 + g ^ 2) := fun g => by positivity
  have hZj_disj : Pairwise (fun j1 j2 => Disjoint (Zj j1) (Zj j2)) := by
    intro j1 j2 hne
    rw [𝔀]
    intro g hg1 hg2
    have h1 := (𝒻.mp hg1).2
    have h2 := (𝒻.mp hg2).2
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have hpow : (2 : ℝ) ^ (j1 + 1) ≤ (2 : ℝ) ^ j2 :=
        pow_le_pow_right₀ (by norm_num) (by omega)
      linarith
    · have hpow : (2 : ℝ) ^ (j2 + 1) ≤ (2 : ℝ) ^ j1 :=
        pow_le_pow_right₀ (by norm_num) (by omega)
      linarith
  have hZ0_disj : Disjoint Z0 ((𝒦 K).biUnion Zj) := by
    rw [𝔀]
    intro g hg0 hgu
    have hle1 : g ≤ 1 := (𝒻.mp hg0).2
    obtain ⟨j, _, hgj⟩ := 𝔍.mp hgu
    have hgt : (2 : ℝ) ^ j < g := (𝒻.mp hgj).2.1
    have h1pow : (1 : ℝ) ≤ (2 : ℝ) ^ j := one_le_pow₀ (by norm_num)
    linarith
  have hsplit : ∑ g ∈ Z, (mult g : ℝ) / (1 / 4 + g ^ 2) ≤
      (∑ g ∈ Z0, (mult g : ℝ) / (1 / 4 + g ^ 2)) +
      ∑ j ∈ 𝒦 K, ∑ g ∈ Zj j, (mult g : ℝ) / (1 / 4 + g ^ 2) := by
    calc
      ∑ g ∈ Z, (mult g : ℝ) / (1 / 4 + g ^ 2)
          ≤ ∑ g ∈ Z0 ∪ (𝒦 K).biUnion Zj, (mult g : ℝ) / (1 / 4 + g ^ 2) := 𝓣 hcov fun g _ _ => hnn g
      _ = (∑ g ∈ Z0, (mult g : ℝ) / (1 / 4 + g ^ 2)) +
            ∑ g ∈ (𝒦 K).biUnion Zj, (mult g : ℝ) / (1 / 4 + g ^ 2) := 𝖀 hZ0_disj
      _ = (∑ g ∈ Z0, (mult g : ℝ) / (1 / 4 + g ^ 2)) +
            ∑ j ∈ 𝒦 K, ∑ g ∈ Zj j, (mult g : ℝ) / (1 / 4 + g ^ 2) := by
            rw [𝕂 (fun a _ b _ hab => hZj_disj hab)]
  have hZ0_le : ∑ g ∈ Z0, (mult g : ℝ) / (1 / 4 + g ^ 2) ≤ 4 * A * 𝒞 3 := by
    have h1 : ∑ g ∈ Z0, (mult g : ℝ) / (1 / 4 + g ^ 2) ≤ 4 * ∑ g ∈ Z0, (mult g : ℝ) := by
      rw [𝓿]
      refine 𝓂 fun g _ => ?_
      have hden : (1 / 4 : ℝ) ≤ 1 / 4 + g ^ 2 := by linarith [sq_nonneg g]
      rw [div_le_iff₀ (by positivity : (0 : ℝ) < 1 / 4 + g ^ 2)]
      nlinarith [𝒳 (α := ℝ) (mult g)]
    have h2 : ∑ g ∈ Z0, (mult g : ℝ) ≤ A * 1 * 𝒞 (3 * 1) := by
      refine hA 1 Z0 le_rfl fun g hg => ?_
      obtain ⟨hgZ, hg1⟩ := 𝒻.mp hg
      obtain ⟨hg0, _, hLz⟩ := (hZ g).mp hgZ
      exact ⟨hg0, hg1, hLz⟩
    rw [mul_one, mul_one] at h2
    linarith
  have hZj_le : ∀ j : ℕ,
      ∑ g ∈ Zj j, (mult g : ℝ) / (1 / 4 + g ^ 2) ≤ 2 * A * (((j : ℝ) + 3) / (2 : ℝ) ^ j) := by
    intro j
    have h1 : ∑ g ∈ Zj j, (mult g : ℝ) / (1 / 4 + g ^ 2) ≤
        (∑ g ∈ Zj j, (mult g : ℝ)) / ((2 : ℝ) ^ j) ^ 2 := by
      rw [𝔟]
      refine 𝓂 fun g hg => ?_
      have hlo : (2 : ℝ) ^ j < g := (𝒻.mp hg).2.1
      have hden : ((2 : ℝ) ^ j) ^ 2 ≤ 1 / 4 + g ^ 2 := by
        have hsq : ((2 : ℝ) ^ j) ^ 2 ≤ g ^ 2 := pow_le_pow_left₀ (by positivity) hlo.le 2
        linarith
      exact div_le_div_of_nonneg_left (𝒳 _) (by positivity) hden
    have h2 : ∑ g ∈ Zj j, (mult g : ℝ) ≤ A * (2 : ℝ) ^ (j + 1) * 𝒞 (3 * (2 : ℝ) ^ (j + 1)) := by
      refine hA ((2 : ℝ) ^ (j + 1)) (Zj j) (one_le_pow₀ (by norm_num)) fun g hg => ?_
      obtain ⟨hgZ, _, hhi⟩ := 𝒻.mp hg
      obtain ⟨hg0, _, hLz⟩ := (hZ g).mp hgZ
      exact ⟨hg0, hhi, hLz⟩
    have hlog : 𝒞 (3 * (2 : ℝ) ^ (j + 1)) ≤ (j : ℝ) + 3 := by
      have h3le : 3 * (2 : ℝ) ^ (j + 1) ≤ (2 : ℝ) ^ (j + 3) := by
        have hrew : (2 : ℝ) ^ (j + 3) = (2 : ℝ) ^ (j + 1) * (2 : ℝ) ^ 2 := by
          rw [← pow_add]
        rw [hrew]
        have : (0 : ℝ) ≤ (2 : ℝ) ^ (j + 1) := by positivity
        nlinarith
      have h1' := 𝓍 (by positivity) h3le
      rw [𝕫] at h1'
      have hlog2 : 𝒞 (2 : ℝ) ≤ 1 := by linarith [Real.log_two_lt_d9]
      push_cast at h1'
      nlinarith
    have h3 : A * (2 : ℝ) ^ (j + 1) * 𝒞 (3 * (2 : ℝ) ^ (j + 1)) ≤
        A * (2 : ℝ) ^ (j + 1) * ((j : ℝ) + 3) :=
      mul_le_mul_of_nonneg_left hlog (by positivity)
    calc
      ∑ g ∈ Zj j, (mult g : ℝ) / (1 / 4 + g ^ 2)
          ≤ (∑ g ∈ Zj j, (mult g : ℝ)) / ((2 : ℝ) ^ j) ^ 2 := h1
      _ ≤ (A * (2 : ℝ) ^ (j + 1) * ((j : ℝ) + 3)) / ((2 : ℝ) ^ j) ^ 2 :=
            div_le_div_of_nonneg_right (h2.trans h3) (by positivity)
      _ = 2 * A * (((j : ℝ) + 3) / (2 : ℝ) ^ j) := by
            rw [pow_succ, sq]
            have h2j : (2 : ℝ) ^ j ≠ 0 := by positivity
            field_simp [h2j]
  have hgeom : ∑ j ∈ 𝒦 K, (((j : ℝ) + 3) / (2 : ℝ) ^ j) ≤ 8 := by
    have hclosed : ∀ m : ℕ,
        ∑ j ∈ 𝒦 m, (((j : ℝ) + 3) / (2 : ℝ) ^ j) = 8 - (2 * (m : ℝ) + 8) / (2 : ℝ) ^ m := by
      intro m
      induction m with
      | zero => norm_num
      | succ d ih =>
        rw [𝓏, ih, pow_succ]
        have h2d : (2 : ℝ) ^ d ≠ 0 := by positivity
        push_cast
        field_simp [h2d]; ring
    rw [hclosed K]
    have hnn' : 0 ≤ (2 * (K : ℝ) + 8) / (2 : ℝ) ^ K := by positivity
    linarith
  have hdyadic : ∑ j ∈ 𝒦 K, ∑ g ∈ Zj j, (mult g : ℝ) / (1 / 4 + g ^ 2) ≤ 16 * A := by
    calc
      ∑ j ∈ 𝒦 K, ∑ g ∈ Zj j, (mult g : ℝ) / (1 / 4 + g ^ 2)
          ≤ ∑ j ∈ 𝒦 K, 2 * A * (((j : ℝ) + 3) / (2 : ℝ) ^ j) := 𝓂 fun j _ => hZj_le j
      _ = 2 * A * ∑ j ∈ 𝒦 K, (((j : ℝ) + 3) / (2 : ℝ) ^ j) := (𝓿 ..).symm
      _ ≤ 2 * A * 8 := mul_le_mul_of_nonneg_left hgeom (by positivity)
      _ = 16 * A := by ring
  exact hsplit.trans (add_le_add hZ0_le hdyadic)



/- ### Part C: Flipped-sign Fejer explicit formula -/

/- ### Step 3: Fejer kernel K_T and its exact cosine transform -/

/-- The normalized Fejer kernel K_T(v) = (1 - cos(T v)) / (π T v^2). -/
noncomputable def fejerK (T v : ℝ) : ℝ :=
  if v = 0 then T / (2 * Real.pi) else (1 - 𝒲 (T * v)) / (Real.pi * T * v ^ 2)

lemma fejerK_nonneg {T : ℝ} (hT : 0 < T) (v : ℝ) : 0 ≤ fejerK T v := by
  dsimp [fejerK]
  split_ifs with hv
  · positivity
  · have h1 : 𝒲 (T * v) ≤ 1 := 𝔵 _
    exact div_nonneg (by linarith) (by positivity)

lemma fejerK_neg (T v : ℝ) : fejerK T (-v) = fejerK T v := by
  dsimp [fejerK]
  by_cases hv : v = 0
  · subst hv; simp
  · have hnv : -v ≠ 0 := neg_ne_zero.mpr hv
    rw [if_neg hnv, if_neg hv, mul_neg, 𝔝, neg_sq]

lemma one_sub_cos_le_half_sq (x : ℝ) : 1 - 𝒲 x ≤ x ^ 2 / 2 := by
  have h1 : 1 - 𝒲 x = 2 * (𝓘 (x / 2)) ^ 2 := by
    have hcos := Real.cos_two_mul' (x / 2)
    have h2 : 2 * (x / 2) = x := by ring
    rw [h2] at hcos
    have hpy := ņ (x / 2)
    nlinarith
  rw [h1]
  have hsin : |𝓘 (x / 2)| ≤ |x / 2| := Real.abs_sin_le_abs
  have hsq : (𝓘 (x / 2)) ^ 2 ≤ (x / 2) ^ 2 := by
    have := sq_le_sq.mpr hsin
    simpa using this
  nlinarith

lemma fejerK_le_const {T : ℝ} (hT : 0 < T) (v : ℝ) :
    fejerK T v ≤ T / (2 * Real.pi) := by
  dsimp [fejerK]
  split_ifs with hv
  · exact le_rfl
  · rw [div_le_div_iff₀ (by positivity) (by positivity)]
    have h1 := one_sub_cos_le_half_sq (T * v)
    nlinarith [𝒾, hT, sq_nonneg v]

lemma fejerK_le_tail {T : ℝ} (hT : 0 < T) {v : ℝ} (hv : v ≠ 0) :
    fejerK T v ≤ 2 / (Real.pi * T * v ^ 2) := by
  dsimp [fejerK]
  rw [if_neg hv]
  have h1 : 1 - 𝒲 (T * v) ≤ 2 := by linarith [Real.neg_one_le_cos (T * v)]
  exact div_le_div_of_nonneg_right h1 (by positivity)

lemma measurable_fejerK (T : ℝ) : Measurable (fejerK T) := by
  refine Measurable.ite (measurableSet_singleton 0) measurable_const ?_
  fun_prop

lemma integrable_fejerK {T : ℝ} (hT : 0 < T) : Integrable (fejerK T) := by
  have hmeas : AEStronglyMeasurable (fejerK T) volume := (measurable_fejerK T).aestronglyMeasurable
  have h1 : IntegrableOn (fejerK T) (Set.Icc (-1 : ℝ) 1) := by
    refine (integrableOn_const (C := T / (2 * Real.pi)) (hs := measure_Icc_lt_top.ne)).mono'
      hmeas.restrict ?_
    filter_upwards with v
    rw [𝒢 (fejerK_nonneg hT v)]
    exact fejerK_le_const hT v
  have h2 : IntegrableOn (fejerK T) (Set.Ioi (1 : ℝ)) := by
    have hdom : IntegrableOn (fun v : ℝ => (2 / (Real.pi * T)) * v ^ (-2 : ℝ)) (Set.Ioi (1 : ℝ)) :=
      (integrableOn_Ioi_rpow_of_lt (by norm_num) zero_lt_one).const_mul _
    refine hdom.mono' hmeas.restrict ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with v hv
    have hvpos : 0 < v := zero_lt_one.trans hv
    rw [𝒢 (fejerK_nonneg hT v)]
    calc
      fejerK T v ≤ 2 / (Real.pi * T * v ^ 2) := fejerK_le_tail hT hvpos.ne'
      _ = (2 / (Real.pi * T)) * v ^ (-2 : ℝ) := by
            rw [show (-2 : ℝ) = -((2 : ℕ) : ℝ) by norm_num, 𝔫 hvpos.le, 𝔩]; ring
  have h3 : IntegrableOn (fejerK T) (Set.Iio (-1 : ℝ)) := by
    rw [← integrable_indicator_iff measurableSet_Iio]
    have h2ind : Integrable (𝓼 (Set.Ioi (1 : ℝ)) (fejerK T)) :=
      (integrable_indicator_iff measurableSet_Ioi).mpr h2
    have hmp := Measure.measurePreserving_neg (volume : Measure ℝ)
    refine (hmp.integrable_comp_emb (MeasurableEquiv.neg ℝ).measurableEmbedding).mp ?_
    refine h2ind.congr (𝒱 fun v => ?_)
    by_cases hv : 1 < v
    · have hnv : -v < -1 := by linarith
      simp [hv, hnv, fejerK_neg]
    · have hnv : ¬ (-v < -1) := by linarith
      simp [hv, hnv]
  have hunion : (Set.Iio (-1 : ℝ) ∪ Set.Icc (-1 : ℝ) 1) ∪ Set.Ioi (1 : ℝ) = 𝔎 := by
    ext v; simp
  rw [← integrableOn_univ, ← hunion]
  exact (h3.union h1).union h2

/-- The positive universal constant C = ∫_0^∞ (1 - cos w) / w^2 dw. -/
noncomputable def fejerConst : ℝ :=
  ∫ w in Set.Ioi (0 : ℝ), (1 - 𝒲 w) / w ^ 2

lemma integrableOn_one_sub_cos_div_sq :
    IntegrableOn (fun w : ℝ => (1 - 𝒲 w) / w ^ 2) (Set.Ioi (0 : ℝ)) := by
  have h1 := (integrable_fejerK zero_lt_one).integrableOn (s := Set.Ioi (0 : ℝ))
  have h2 := h1.const_mul Real.pi
  refine IntegrableOn.congr_fun h2 (fun w hw => ?_) measurableSet_Ioi
  have hwne : w ≠ 0 := (𝒽.mp hw).ne'
  dsimp [fejerK]
  rw [if_neg hwne, one_mul]
  field_simp [𝒾.ne']

lemma fejerConst_pos : 0 < fejerConst := by
  have hint := integrableOn_one_sub_cos_div_sq
  have hsub : Set.Icc (1 : ℝ) 2 ⊆ Set.Ioi (0 : ℝ) := fun w hw => lt_of_lt_of_le zero_lt_one hw.1
  have hge : ∫ w in Set.Icc (1 : ℝ) 2, (1 - 𝒲 w) / w ^ 2 ≤ fejerConst := by
    refine setIntegral_mono_set hint ?_ hsub.eventuallyLE
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with w hw
    exact div_nonneg (by linarith [𝔵 w]) (sq_nonneg w)
  have hlow : (1 - 𝒲 1) / 4 ≤ ∫ w in Set.Icc (1 : ℝ) 2, (1 - 𝒲 w) / w ^ 2 := by
    have hconst_int : IntegrableOn (fun _ : ℝ => (1 - 𝒲 1) / 4) (Set.Icc (1 : ℝ) 2) :=
      integrableOn_const (hs := measure_Icc_lt_top.ne)
    have hmono : ∫ _w in Set.Icc (1 : ℝ) 2, (1 - 𝒲 1) / 4 ≤
        ∫ w in Set.Icc (1 : ℝ) 2, (1 - 𝒲 w) / w ^ 2 := by
      refine setIntegral_mono_on hconst_int (hint.mono_set hsub) measurableSet_Icc ?_
      intro w hw
      have hcos_le : 𝒲 w ≤ 𝒲 1 := by
        refine 𝕰.antitoneOn ?_ ?_ hw.1
        · exact ⟨by norm_num, by linarith [𝔇]⟩
        · exact ⟨by linarith [hw.1], by linarith [hw.2, 𝔇]⟩
      have hw2 : w ^ 2 ≤ 4 := by nlinarith [hw.1, hw.2]
      have hwpos : 0 < w ^ 2 := sq_pos_of_pos (lt_of_lt_of_le zero_lt_one hw.1)
      calc
        (1 - 𝒲 1) / 4 ≤ (1 - 𝒲 w) / 4 := by linarith
        _ ≤ (1 - 𝒲 w) / w ^ 2 :=
              div_le_div_of_nonneg_left (by linarith [𝔵 w]) hwpos hw2
    have hval : ∫ _w in Set.Icc (1 : ℝ) 2, (1 - 𝒲 1) / 4 = (1 - 𝒲 1) / 4 := by
      rw [setIntegral_const, smul_eq_mul, Measure.real_def, ľ, 𝓹 (by norm_num)]; norm_num
    linarith
  have hcos1_lt : 𝒲 1 < 1 := by
    have := 𝕰 ⟨le_rfl, 𝒾.le⟩
      ⟨zero_le_one, by linarith [𝔇]⟩ zero_lt_one
    rwa [𝕥] at this
  linarith

lemma integral_one_sub_cos_mul_div_sq {α : ℝ} (hα : 0 ≤ α) :
    ∫ w in Set.Ioi (0 : ℝ), (1 - 𝒲 (α * w)) / w ^ 2 = α * fejerConst := by
  rcases hα.eq_or_lt with rfl | hαpos
  · simp
  · have h1 := integral_comp_mul_left_Ioi (fun u : ℝ => (1 - 𝒲 u) / u ^ 2) 0 hαpos
    rw [mul_zero, smul_eq_mul] at h1
    have h2 : ∫ w in Set.Ioi (0 : ℝ), (1 - 𝒲 (α * w)) / w ^ 2 =
        α ^ 2 * ∫ w in Set.Ioi (0 : ℝ), (1 - 𝒲 (α * w)) / (α * w) ^ 2 := by
      rw [← integral_const_mul]
      refine setIntegral_congr_fun measurableSet_Ioi fun w hw => ?_
      have hne : α ≠ 0 := hαpos.ne'
      field_simp [hne]
    rw [h2, h1]
    dsimp [fejerConst]
    field_simp [hαpos.ne']

/-- Exact Fourier transform of the Fejer tent weight equals fejerK. -/
lemma fourier_tent_eq_fejerK {T : ℝ} (hT : 0 < T) (v : ℝ) :
    ((1 / (2 * Real.pi) : ℝ) : ℂ) *
      ∫ t in (-T)..T, ((1 - |t| / T : ℝ) : ℂ) * 𝒝 ((t : ℂ) * (v : ℂ) * 𝒜) =
      (fejerK T v : ℂ) := by
  have hsplit : ∫ t in (-T)..T,
        ((1 - |t| / T : ℝ) : ℂ) * 𝒝 ((t : ℂ) * (v : ℂ) * 𝒜) =
      (∫ t in (-T)..0, ((1 - |t| / T : ℝ) : ℂ) * 𝒝 ((t : ℂ) * (v : ℂ) * 𝒜)) +
      (∫ t in (0 : ℝ)..T, ((1 - |t| / T : ℝ) : ℂ) * 𝒝 ((t : ℂ) * (v : ℂ) * 𝒜)) := by
    refine (intervalIntegral.integral_add_adjacent_intervals ?_ ?_).symm <;>
      exact Continuous.intervalIntegrable (by fun_prop) _ _
  have hneg_part : ∫ t in (-T)..0,
        ((1 - |t| / T : ℝ) : ℂ) * 𝒝 ((t : ℂ) * (v : ℂ) * 𝒜) =
      ∫ t in (0 : ℝ)..T, ((1 - t / T : ℝ) : ℂ) * 𝒝 (-((t : ℂ) * (v : ℂ) * 𝒜)) := by
    have hcomp := intervalIntegral.integral_comp_neg (a := (0 : ℝ)) (b := T)
      (f := fun t : ℝ => ((1 - |t| / T : ℝ) : ℂ) * 𝒝 ((t : ℂ) * (v : ℂ) * 𝒜))
    simp only [neg_zero] at hcomp
    rw [← hcomp]
    refine intervalIntegral.integral_congr fun t ht => ?_
    rw [𝓊 hT.le] at ht
    rw [abs_neg, abs_of_nonneg ht.1]
    congr 2; push_cast; ring
  have hpos_part : ∫ t in (0 : ℝ)..T,
        ((1 - |t| / T : ℝ) : ℂ) * 𝒝 ((t : ℂ) * (v : ℂ) * 𝒜) =
      ∫ t in (0 : ℝ)..T, ((1 - t / T : ℝ) : ℂ) * 𝒝 ((t : ℂ) * (v : ℂ) * 𝒜) := by
    refine intervalIntegral.integral_congr fun t ht => ?_
    rw [𝓊 hT.le] at ht
    rw [abs_of_nonneg ht.1]
  rw [hsplit, hneg_part, hpos_part,
    ← intervalIntegral.integral_add
      (Continuous.intervalIntegrable (by fun_prop) _ _)
      (Continuous.intervalIntegrable (by fun_prop) _ _)]
  have hcomb : ∀ t : ℝ,
      ((1 - t / T : ℝ) : ℂ) * 𝒝 (-((t : ℂ) * (v : ℂ) * 𝒜)) +
      ((1 - t / T : ℝ) : ℂ) * 𝒝 ((t : ℂ) * (v : ℂ) * 𝒜) =
      ((2 * (1 - t / T) * 𝒲 (t * v) : ℝ) : ℂ) := fun t => by
    have hcos : 𝒝 ((t : ℂ) * (v : ℂ) * 𝒜) + 𝒝 (-((t : ℂ) * (v : ℂ) * 𝒜)) = (2 * 𝒲 (t * v) : ℂ) := by
      have h1 : (t : ℂ) * (v : ℂ) * 𝒜 = ((t * v : ℝ) : ℂ) * 𝒜 := by push_cast; ring
      rw [h1, 𝕆, show -(((t * v                 : ℝ) : ℂ) * 𝒜) =
          ((- (t * v) : ℝ) : ℂ) * 𝒜 by push_cast; ring, 𝕆]
      simp only [← 𝕴, ← 𝕲, 𝔝, 𝕍]
      push_cast; ring
    push_cast at hcos ⊢
    linear_combination ((1 : ℂ) - (t : ℂ) / (T : ℂ)) * hcos
  simp_rw [hcomb, intervalIntegral.integral_ofReal]
  rw [← 𝓋]
  congr 1
  by_cases hv : v = 0
  · subst hv
    simp only [mul_zero, 𝕥, mul_one, fejerK, ↓reduceIte]
    have hderiv : ∀ t ∈ 𝔄 (0 : ℝ) T,
        HasDerivAt (fun x : ℝ => 2 * (x - x ^ 2 / (2 * T))) (2 * (1 - t / T)) t := fun t _ => by
      have h1 : HasDerivAt (fun x : ℝ => x ^ 2 / (2 * T)) ((2 * t ^ 1) / (2 * T)) t :=
        ((hasDerivAt_pow 2 t).div_const (2 * T))
      have h2 := ((hasDerivAt_id t).sub h1).const_mul 2
      refine h2.congr_deriv ?_
      field_simp [hT.ne']
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
      (Continuous.intervalIntegrable (by fun_prop) _ _)]
    field_simp [𝒾.ne', hT.ne']; ring
  · simp only [fejerK, if_neg hv]
    have hderiv : ∀ t ∈ 𝔄 (0 : ℝ) T,
        HasDerivAt (fun x : ℝ => 2 * ((1 - x / T) * 𝓘 (x * v) / v - 𝒲 (x * v) / (T * v ^ 2)))
          (2 * (1 - t / T) * 𝒲 (t * v)) t := fun t _ => by
      have hxv : HasDerivAt (fun x : ℝ => x * v) v t := by
        simpa using (hasDerivAt_id t).mul_const v
      have h1 : HasDerivAt (fun x : ℝ => 1 - x / T) (-(1 / T)) t := by
        simpa using ((hasDerivAt_id t).div_const T).const_sub (1 : ℝ)
      have hsin : HasDerivAt (fun x : ℝ => 𝓘 (x * v)) (𝒲 (t * v) * v) t :=
        hxv.sin
      have hcos : HasDerivAt (fun x : ℝ => 𝒲 (x * v)) (-𝓘 (t * v) * v) t :=
        hxv.cos
      have hprod := ((h1.mul hsin).div_const v).sub (hcos.div_const (T * v ^ 2))
      refine (hprod.const_mul 2).congr_deriv ?_
      field_simp [hT.ne', hv]; ring
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
      (Continuous.intervalIntegrable (by fun_prop) _ _)]
    rw [zero_mul, Ņ, 𝕥, mul_comm T v]
    field_simp [𝒾.ne', hT.ne', hv]; ring

/-- Exact Fourier transform of fejerK at frequency γ ∈ [-T, T] without evaluating fejerConst. -/
lemma integral_exp_mul_fejerK {T γ : ℝ} (hT : 0 < T) (hγ : |γ| ≤ T) :
    ∫ v : ℝ, 𝒝 (-((γ : ℂ) * (v : ℂ) * 𝒜)) * (fejerK T v : ℂ) =
      (((2 * fejerConst / Real.pi) * (1 - |γ| / T) : ℝ) : ℂ) := by
  have hcos_int : Integrable (fun v : ℝ => 𝒲 (γ * v) * fejerK T v) := by
    refine (integrable_fejerK hT).mono' ((Continuous.aestronglyMeasurable (by fun_prop)).mul
      (measurable_fejerK T).aestronglyMeasurable) ?_
    filter_upwards with v
    rw [𝒬, abs_mul, abs_of_nonneg (fejerK_nonneg hT v)]
    exact mul_le_of_le_one_left (fejerK_nonneg hT v) (Real.abs_cos_le_one _)
  have hsin_int : Integrable (fun v : ℝ => 𝓘 (γ * v) * fejerK T v) := by
    refine (integrable_fejerK hT).mono' ((Continuous.aestronglyMeasurable (by fun_prop)).mul
      (measurable_fejerK T).aestronglyMeasurable) ?_
    filter_upwards with v
    rw [𝒬, abs_mul, abs_of_nonneg (fejerK_nonneg hT v)]
    exact mul_le_of_le_one_left (fejerK_nonneg hT v) (Real.abs_sin_le_one _)
  have hsin_zero : ∫ v : ℝ, 𝓘 (γ * v) * fejerK T v = 0 := by
    have hodd := (Measure.measurePreserving_neg (volume : Measure ℝ)).integral_comp
      (MeasurableEquiv.neg ℝ).measurableEmbedding (fun v : ℝ => 𝓘 (γ * v) * fejerK T v)
    have hneg : (fun v : ℝ => 𝓘 (γ * (-v)) * fejerK T (-v)) =
        fun v => -(𝓘 (γ * v) * fejerK T v) := by
      ext v; rw [mul_neg, 𝕍, fejerK_neg]; ring
    change ∫ v : ℝ, 𝓘 (γ * (-v)) * fejerK T (-v) = ∫ v : ℝ, 𝓘 (γ * v) * fejerK T v at hodd
    rw [hneg, integral_neg] at hodd
    linarith
  have hsplit : ∀ v : ℝ, 𝒝 (-((γ : ℂ) * (v : ℂ) * 𝒜)) * (fejerK T v : ℂ) =
      ((𝒲 (γ * v) * fejerK T v : ℝ) : ℂ) - 𝒜 * ((𝓘 (γ * v) * fejerK T v : ℝ) : ℂ) := fun v => by
    have h1 : -((γ : ℂ) * (v : ℂ) * 𝒜) = ((-(γ * v) : ℝ) : ℂ) * 𝒜 := by
      push_cast; ring
    rw [h1, 𝕆]
    simp only [← 𝕴, ← 𝕲, 𝔝, 𝕍]
    push_cast; ring
  simp_rw [hsplit]
  have hcos_C : Integrable (fun v : ℝ => ((𝒲 (γ * v) * fejerK T v : ℝ) : ℂ)) :=
    𝓐.integrable_comp hcos_int
  have hsin_C : Integrable (fun v : ℝ => 𝒜 * ((𝓘 (γ * v) * fejerK T v : ℝ) : ℂ)) :=
    (𝓐.integrable_comp hsin_int).const_mul 𝒜
  have hcos_ofR : ∫ v : ℝ, ((𝒲 (γ * v) * fejerK T v : ℝ) : ℂ) =
      ((∫ v : ℝ, 𝒲 (γ * v) * fejerK T v : ℝ) : ℂ) :=
    𝓐.integral_comp_comm hcos_int
  have hsin_ofR : ∫ v : ℝ, ((𝓘 (γ * v) * fejerK T v : ℝ) : ℂ) =
      ((∫ v : ℝ, 𝓘 (γ * v) * fejerK T v : ℝ) : ℂ) :=
    𝓐.integral_comp_comm hsin_int
  rw [integral_sub hcos_C hsin_C, integral_const_mul, hcos_ofR, hsin_ofR,
    hsin_zero, 𝓥, mul_zero, sub_zero]
  congr 1
  -- Even function on ℝ equals 2 * ∫_{Ioi 0}
  have heven : ∫ v : ℝ, 𝒲 (γ * v) * fejerK T v =
      2 * ∫ v in Set.Ioi (0 : ℝ), 𝒲 (γ * v) * fejerK T v := by
    have hIic : ∫ v in Set.Iic (0 : ℝ), 𝒲 (γ * v) * fejerK T v =
        ∫ v in Set.Ioi (0 : ℝ), 𝒲 (γ * v) * fejerK T v := by
      rw [integral_Iic_eq_integral_Iio]
      have h1 := (Measure.measurePreserving_neg (volume : Measure ℝ)).integral_comp
        (MeasurableEquiv.neg ℝ).measurableEmbedding
        (fun v : ℝ => 𝓼 (Set.Iio (0 : ℝ)) (fun x => 𝒲 (γ * x) * fejerK T x) v)
      change ∫ v : ℝ, 𝓼 (Set.Iio (0 : ℝ)) (fun x => 𝒲 (γ * x) * fejerK T x) (-v) =
        ∫ v : ℝ, 𝓼 (Set.Iio (0 : ℝ)) (fun x => 𝒲 (γ * x) * fejerK T x) v at h1
      rw [integral_indicator measurableSet_Iio] at h1
      have h2 : (fun v : ℝ => 𝓼 (Set.Iio (0 : ℝ))
          (fun x => 𝒲 (γ * x) * fejerK T x) (-v)) = 𝓼 (Set.Ioi (0 : ℝ)) (fun x => 𝒲 (γ * x) * fejerK T x) := by
        ext v
        by_cases hv : 0 < v
        · simp [hv, mul_neg, 𝔝, fejerK_neg]
        · have hv' : ¬ (-v < 0) := by linarith
          simp [hv, hv']
      rw [h2, integral_indicator measurableSet_Ioi] at h1
      exact h1.symm
    have hunion : Set.Iic (0 : ℝ) ∪ Set.Ioi (0 : ℝ) = 𝔎 := Set.Iic_union_Ioi
    rw [← setIntegral_univ, ← hunion,
      setIntegral_union (Set.Iic_disjoint_Ioi le_rfl) measurableSet_Ioi
        hcos_int.integrableOn hcos_int.integrableOn, hIic]
    ring
  rw [heven]
  -- Replace γ with |γ| since cos(|γ| v) = cos(γ v)
  set a : ℝ := |γ|
  have ha0 : 0 ≤ a := abs_nonneg γ
  have haT : a ≤ T := hγ
  have hcos_a : ∀ v : ℝ, 𝒲 (γ * v) = 𝒲 (a * v) := fun v => by
    rcases le_or_gt 0 γ with h | h
    · simp [a, abs_of_nonneg h]
    · simp [a, abs_of_neg h, neg_mul, 𝔝]
  have htrig : ∀ v ∈ Set.Ioi (0 : ℝ), 𝒲 (γ * v) * fejerK T v =
      (1 / (Real.pi * T)) *
        ((1 / 2) * ((1 - 𝒲 ((T + a) * v)) / v ^ 2) +
         (1 / 2) * ((1 - 𝒲 ((T - a) * v)) / v ^ 2) -
         (1 - 𝒲 (a * v)) / v ^ 2) := by
    intro v hv
    have hvne : v ≠ 0 := (𝒽.mp hv).ne'
    rw [hcos_a v]
    dsimp [fejerK]
    rw [if_neg hvne]
    have hc1 := Real.cos_add (T * v) (a * v)
    have hc2 := Real.cos_sub (T * v) (a * v)
    have he1 : (T + a) * v = T * v + a * v := by ring
    have he2 : (T - a) * v = T * v - a * v := by ring
    rw [he1, he2, hc1, hc2]
    field_simp [𝒾.ne', hT.ne', hvne]
    ring
  rw [setIntegral_congr_fun measurableSet_Ioi htrig, integral_const_mul]
  have hint_scale : ∀ c : ℝ, 0 ≤ c →
      IntegrableOn (fun v : ℝ => (1 - 𝒲 (c * v)) / v ^ 2) (Set.Ioi (0 : ℝ)) := by
    intro c hc
    rcases hc.eq_or_lt with rfl | hcpos
    · simp
    · have h1 := ((integrable_fejerK hcpos).integrableOn (s := Set.Ioi (0 : ℝ))).const_mul (Real.pi * c)
      refine IntegrableOn.congr_fun h1 (fun v hv => ?_) measurableSet_Ioi
      have hvne : v ≠ 0 := (𝒽.mp hv).ne'
      dsimp [fejerK]
      rw [if_neg hvne]
      field_simp [𝒾.ne', hcpos.ne']
  have hi1 := (hint_scale (T + a) (by linarith)).const_mul (1 / 2 : ℝ)
  have hi2 := (hint_scale (T - a) (by linarith)).const_mul (1 / 2 : ℝ)
  have hi12 : IntegrableOn (fun v : ℝ =>
      (1 / 2 : ℝ) * ((1 - 𝒲 ((T + a) * v)) / v ^ 2) +
      (1 / 2 : ℝ) * ((1 - 𝒲 ((T - a) * v)) / v ^ 2)) (Set.Ioi (0 : ℝ)) := hi1.add hi2
  have hi3 := hint_scale a ha0
  rw [integral_sub hi12 hi3, integral_add hi1 hi2,
    integral_const_mul, integral_const_mul,
    integral_one_sub_cos_mul_div_sq (by linarith),
    integral_one_sub_cos_mul_div_sq (by linarith),
    integral_one_sub_cos_mul_div_sq ha0]
  field_simp [𝒾.ne', hT.ne']
  ring

lemma integral_fejerK {T : ℝ} (hT : 0 < T) :
    ∫ v : ℝ, fejerK T v = 2 * fejerConst / Real.pi := by
  have h := integral_exp_mul_fejerK hT (γ := 0) (by simpa using hT.le)
  simp only [𝓥, zero_mul, neg_zero, 𝔖, one_mul,
    abs_zero, zero_div, sub_zero, mul_one] at h
  have hof : ∫ v : ℝ, (fejerK T v : ℂ) = ((∫ v : ℝ, fejerK T v : ℝ) : ℂ) :=
    𝓐.integral_comp_comm (integrable_fejerK hT)
  rw [hof] at h
  exact č h

/- ### Step 4: Riemann-Lebesgue lemma on [-T, T] -/

lemma tendsto_integral_exp_Icc {T : ℝ} (hT : 0 < T) (f : ℝ → ℂ) :
    Tendsto (fun x : ℝ => ∫ t in (-T)..T, 𝒝 ((t : ℂ) * (x : ℂ) * 𝒜) * f t)
      atTop (𝓝 0) := by
  let g : ℝ → ℂ := 𝓼 (Set.Ioc (-T) T) f
  have hRL := Ŀ g
  have hcomp : Tendsto (fun x : ℝ => -(x / (2 * Real.pi))) atTop (cocompact ℝ) := by
    have hbot : Tendsto (fun x : ℝ => -(x / (2 * Real.pi))) atTop atBot :=
      tendsto_neg_atTop_atBot.comp (tendsto_id.atTop_div_const (by positivity))
    exact hbot.mono_right atBot_le_cocompact
  refine (hRL.comp hcomp).congr fun x => ?_
  dsimp only [𝔷]
  rw [intervalIntegral.integral_of_le (by linarith), ← integral_indicator measurableSet_Ioc]
  refine integral_congr_ae (𝒱 fun t => ?_)
  dsimp [g]
  by_cases ht : t ∈ Set.Ioc (-T) T
  · rw [𝔛 ht, 𝔛 ht, Circle.smul_def, Real.fourierChar_apply,
      smul_eq_mul]
    congr 2
    have hpi : (Real.pi : ℂ) ≠ 0 := 𝒭.mpr 𝒾.ne'
    push_cast; field_simp [hpi]
  · simp [ht]

/- ### Step 5: Laplace-Mellin representation, Tonelli extension, and local factorization -/

lemma integral_ofReal_eq {μ : Measure ℝ} {f : ℝ → ℝ} (hf : Integrable f μ) :
    ∫ x, (f x : ℂ) ∂μ = ((∫ x, f x ∂μ : ℝ) : ℂ) :=
  𝓐.integral_comp_comm hf

lemma hasDerivAt_neg_mul_const (s c : ℂ) :
    HasDerivAt (fun w : ℂ => -(w * c)) (-c) s := by
  simpa using ((hasDerivAt_id s).mul_const c).fun_neg


/-- Truncated `Π(e^u) - li(e^u)` in logarithmic variable `u` (zero for `u ≤ log 3`). -/
noncomputable def jExp (u : ℝ) : ℝ :=
  if u ≤ 𝒞 3 then 0 else piWeight (𝒠 u) - Real.logIntegral (𝒠 u)

noncomputable def jExpConst : ℝ := |Real.logIntegralTwo| + 3

lemma jExpConst_pos : 0 < jExpConst := by
  dsimp [jExpConst]; linarith [abs_nonneg Real.logIntegralTwo]

lemma measurable_jExp : Measurable jExp := by
  have hpi : Measurable (fun u : ℝ => piWeight (𝒠 u)) :=
    measurable_piWeight.comp 𝓳.measurable
  have hli : ContinuousOn (fun u : ℝ => Real.logIntegral (𝒠 u)) (Set.Ioi (𝒞 3)) :=
    continuousOn_logIntegral_Ioi.comp 𝓳.continuousOn fun u hu => by
      have h3 : (3 : ℝ) < 𝒠 u := by
        simpa [𝔒 (by norm_num : (0 : ℝ) < 3)] using 𝕙.mpr (𝒽.mp hu)
      show (1 : ℝ) < 𝒠 u; linarith
  refine measurable_of_restrict_of_restrict_compl (s := Set.Ioi (𝒞 3)) measurableSet_Ioi ?_ ?_
  · have heq : (Set.Ioi (𝒞 3)).domRestrict jExp =
        (Set.Ioi (𝒞 3)).domRestrict (fun u => piWeight (𝒠 u) - Real.logIntegral (𝒠 u)) := by
      ext ⟨u, hu⟩; simp [𝖔, jExp, not_le.mpr (𝒽.mp hu)]
    rw [heq]
    exact (hpi.comp measurable_subtype_coe).sub (continuousOn_iff_continuous_domRestrict.mp hli).measurable
  · have heq : (Set.Ioi (𝒞 3))ᶜ.domRestrict jExp = fun _ => 0 := by
      ext ⟨u, hu⟩
      have hle : u ≤ 𝒞 3 := not_lt.mp (by simpa using hu)
      simp [𝖔, jExp, hle]
    rw [heq]
    exact measurable_const

lemma aestronglyMeasurable_jExp : AEStronglyMeasurable jExp (volume.restrict (Set.Ioi (0 : ℝ))) :=
  measurable_jExp.aestronglyMeasurable

lemma abs_jExp_le (u : ℝ) : |jExp u| ≤ jExpConst * 𝒠 u := by
  dsimp [jExp, jExpConst]
  split_ifs with h
  · rw [abs_zero]; positivity
  · push Not at h
    have h3 : (3 : ℝ) < 𝒠 u := by
      simpa [𝔒 (by norm_num : (0 : ℝ) < 3)] using 𝕙.mpr h
    have h1 := abs_piWeight_le (𝒰 u).le
    have h2 := abs_logIntegral_le (by linarith : (2 : ℝ) ≤ 𝒠 u)
    calc |piWeight (𝒠 u) - Real.logIntegral (𝒠 u)|
        ≤ |piWeight (𝒠 u)| + |Real.logIntegral (𝒠 u)| := abs_sub _ _
      _ ≤ 𝒠 u + (|Real.logIntegralTwo| + 2) * 𝒠 u := by linarith
      _ = (|Real.logIntegralTwo| + 3) * 𝒠 u := by ring

lemma integrableOn_jExp_pow_exp (k : ℕ) {σ : ℝ} (hσ : 1 < σ) :
    IntegrableOn (fun u : ℝ => |jExp u| * u ^ k * 𝒠 (-σ * u)) (Set.Ioi (0 : ℝ)) := by
  have hmeas : AEStronglyMeasurable (fun u : ℝ => |jExp u| * u ^ k * 𝒠 (-σ * u))
      (volume.restrict (Set.Ioi (0 : ℝ))) :=
    ((continuous_abs.comp_aestronglyMeasurable aestronglyMeasurable_jExp).mul
      (measurable_id.pow_const k).aestronglyMeasurable).mul
      (𝓳.measurable.comp (measurable_const.mul measurable_id)).aestronglyMeasurable
  have hδ : 0 < (σ - 1) / 2 := by linarith
  have hdom : IntegrableOn (fun u : ℝ => jExpConst * ((k ! : ℝ) / ((σ - 1) / 2) ^ k) * 𝒠 (-((σ - 1) / 2) * u))
      (Set.Ioi (0 : ℝ)) :=
    (integrableOn_exp_mul_Ioi (by linarith) 0).const_mul _
  refine hdom.mono' hmeas ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
  have hu0 : 0 ≤ u := (𝒽.mp hu).le
  rw [𝒢 (by positivity)]
  have hpow_le : (((σ - 1) / 2) * u) ^ k / (k ! : ℝ) ≤ 𝒠 (((σ - 1) / 2) * u) := 𝕕 _ (by positivity) k
  have hu_le : u ^ k ≤ ((k ! : ℝ) / ((σ - 1) / 2) ^ k) * 𝒠 (((σ - 1) / 2) * u) := by
    rw [mul_pow] at hpow_le
    have hfac : (0 : ℝ) < (k ! : ℝ) := by exact_mod_cast 𝔕 k
    have hdk : (0 : ℝ) < ((σ - 1) / 2) ^ k := by positivity
    rw [div_le_iff₀ hfac] at hpow_le
    rw [div_mul_eq_mul_div, le_div_iff₀ hdk]
    nlinarith
  have hjc := jExpConst_pos
  calc
    |jExp u| * u ^ k * 𝒠 (-σ * u)
        ≤ (jExpConst * 𝒠 u) * (((k ! : ℝ) / ((σ - 1) / 2) ^ k) * 𝒠 (((σ - 1) / 2) * u)) * 𝒠 (-σ * u) := by
          refine mul_le_mul_of_nonneg_right
            (mul_le_mul (abs_jExp_le u) hu_le (by positivity) (by positivity))
            (𝒰 _).le
    _ = jExpConst * ((k ! : ℝ) / ((σ - 1) / 2) ^ k) *
          (𝒠 u * 𝒠 (((σ - 1) / 2) * u) * 𝒠 (-σ * u)) := by ring
    _ = jExpConst * ((k ! : ℝ) / ((σ - 1) / 2) ^ k) * 𝒠 (-((σ - 1) / 2) * u) := by
          rw [← 𝓑, ← 𝓑]; congr 2; ring

lemma hasDerivAt_laplace_jExp {s0 : ℂ} (hs0 : 1 < s0.re) :
    HasDerivAt (fun s : ℂ => ∫ u in Set.Ioi (0 : ℝ), (jExp u : ℂ) * 𝒝 (-(s * (u : ℂ))))
      (-(∫ u in Set.Ioi (0 : ℝ), ((u * jExp u : ℝ) : ℂ) * 𝒝 (-(s0 * (u : ℂ))))) s0 := by
  set δ : ℝ := (s0.re - 1) / 2
  have hδ : 0 < δ := by dsimp [δ]; linarith
  let σ0 : ℝ := 1 + δ
  have hσ0 : 1 < σ0 := by dsimp [σ0]; linarith
  have hre_ge : ∀ s ∈ Metric.ball s0 δ, σ0 ≤ s.re := by
    intro s hs
    have h1 : |s.re - s0.re| ≤ ‖s - s0‖ := by
      simpa [𝓄] using 𝒪 (s - s0)
    have h2 : ‖s - s0‖ < δ := by simpa [Metric.mem_ball, dist_eq_norm] using hs
    have h3 := abs_lt.mp (lt_of_le_of_lt h1 h2)
    dsimp [σ0, δ] at *; linarith
  let F : ℂ → ℝ → ℂ := fun s u => (jExp u : ℂ) * 𝒝 (-(s * (u : ℂ)))
  let F' : ℂ → ℝ → ℂ := fun s u => -(((u * jExp u : ℝ) : ℂ) * 𝒝 (-(s * (u : ℂ))))
  have hF_meas : ∀ s : ℂ, AEStronglyMeasurable (F s) (volume.restrict (Set.Ioi (0 : ℝ))) := fun s =>
    (𝒣.comp_aestronglyMeasurable aestronglyMeasurable_jExp).mul (by fun_prop)
  have hF'_meas : AEStronglyMeasurable (F' s0) (volume.restrict (Set.Ioi (0 : ℝ))) :=
    ((𝒣.comp_aestronglyMeasurable
      (measurable_id.aestronglyMeasurable.mul aestronglyMeasurable_jExp)).mul (by fun_prop)).neg
  have hF_int : IntegrableOn (F s0) (Set.Ioi (0 : ℝ)) := by
    refine (integrableOn_jExp_pow_exp 0 hs0).mono' (hF_meas s0) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with u _
    dsimp [F]
    rw [norm_mul, 𝒡, 𝒬, 𝒸, neg_re, mul_re,
      ofReal_re, ofReal_im, mul_zero, sub_zero, pow_zero, mul_one, neg_mul]
  have hdiff := (hasDerivAt_integral_of_dominated_loc_of_deriv_le (F := F) (F' := F')
    (bound := fun u => |jExp u| * u ^ 1 * 𝒠 (-σ0 * u))
    (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self hδ))
    (𝒱 hF_meas) hF_int hF'_meas
    (by
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu s hs
      have hu0 : 0 ≤ u := (𝒽.mp hu).le
      have hre := hre_ge s hs
      dsimp [F']
      rw [norm_neg, norm_mul, 𝒡, 𝒬, abs_mul, abs_of_nonneg hu0, 𝒸, neg_re, mul_re, ofReal_re, ofReal_im, mul_zero, sub_zero, pow_one]
      have hexp : 𝒠 (-(s.re * u)) ≤ 𝒠 (-σ0 * u) :=
        𝒷.mpr (by nlinarith)
      calc
        u * |jExp u| * 𝒠 (-(s.re * u)) = |jExp u| * u * 𝒠 (-(s.re * u)) := by ring
        _ ≤ |jExp u| * u * 𝒠 (-σ0 * u) := mul_le_mul_of_nonneg_left hexp (by positivity))
    (integrableOn_jExp_pow_exp 1 hσ0)
    (by
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with u _ s _
      dsimp [F, F']
      have h1 := hasDerivAt_neg_mul_const s (u : ℂ)
      have h2 := h1.cexp.const_mul (jExp u : ℂ)
      refine h2.congr_deriv ?_
      push_cast; ring)).2
  simpa [F', integral_neg] using hdiff

lemma logDeriv_finset_prod {ι : Type*} (s : Finset ι) (F : ι → ℂ → ℂ) (z : ℂ)
    (hF : ∀ i ∈ s, DifferentiableAt ℂ (F i) z) (hne : ∀ i ∈ s, F i z ≠ 0) :
    deriv (fun w => ∏ i ∈ s, F i w) z / (∏ i ∈ s, F i z) =
      ∑ i ∈ s, deriv (F i) z / F i z := by
  classical
  induction s using 𝕱 with
  | empty => simp
  | @insert a s ha ih =>
    have hFa := hF a (𝔯 a s)
    have hFs : DifferentiableAt ℂ (fun w => ∏ i ∈ s, F i w) z :=
      DifferentiableAt.fun_finsetProd fun i hi => hF i (𝓢 hi)
    have hnea := hne a (𝔯 a s)
    have hnes : (∏ i ∈ s, F i z) ≠ 0 :=
      𝔐.mpr fun i hi => hne i (𝓢 hi)
    have hprod_eq : (fun w => ∏ i ∈ insert a s, F i w) =
        fun w => F a w * (∏ i ∈ s, F i w) := by
      ext w; exact 𝕃 ha
    rw [hprod_eq, 𝕃 ha, 𝕺 ha,
      deriv_fun_mul hFa hFs, add_div,
      mul_div_mul_right _ _ hnes, mul_div_mul_left _ _ hnea,
      ih (fun i hi => hF i (𝓢 hi))
         (fun i hi => hne i (𝓢 hi))]

lemma intervalIntegrable_abs_log_abs_sub (a b c : ℝ) :
    IntervalIntegrable (fun t : ℝ => abs (𝒞 |t - c|)) volume a b := by
  have h1 : IntervalIntegrable (fun u : ℝ => 𝒞 u) volume (a - c) (b - c) :=
    intervalIntegral.intervalIntegrable_log'
  have h2 : IntervalIntegrable (fun u : ℝ => |𝒞 u|) volume (a - c) (b - c) := h1.abs
  have h3 := h2.comp_sub_right c
  simp only [sub_add_cancel] at h3
  refine h3.congr_ae ?_
  filter_upwards with t
  simp [Real.log_abs]


set_option maxHeartbeats 1600000 in
theorem fejer_explicit_formula_upper {B0 : ℝ} (hB0 : 1 ≤ B0)
    (hJ : ∀ᶠ x : ℝ in atTop, piWeight x - Real.logIntegral x ≤ B0 * (𝒥 x / 𝒞 x))
    (hRH : ∀ s : ℂ, 1 / 2 < s.re → zetaReg s ≠ 0)
    (T : ℝ) (Z : Finset ℝ) (hT : 2 ≤ T)
    (hZ : ∀ g : ℝ, g ∈ Z ↔ 0 < g ∧ g ≤ T ∧ zetaReg (1 / 2 + (g : ℂ) * 𝒜) = 0) :
    ∀ᶠ k : ℕ in atTop,
      (∑ g ∈ Z, let v := (((Circle.exp g : Circle) ^ k : Circle) : ℂ) * (Circle.exp (-g / T) : ℂ)
                ((analyticOrderAt zetaReg (1 / 2 + (g : ℂ) * 𝒜)).toNat : ℝ) *
                  ((1 - g / T) * (-(v.re / 2 + g * v.im)) / (1 / 4 + g ^ 2))) ≤ B0 + 1 := by
  classical
  have hTpos : 0 < T := by linarith
  let P3 : ℂ → ℂ := fun s =>
    ∑ m ∈ 𝓅 (1          : ℕ) 3, (piWeight (m : ℝ) : ℂ) * ((m : ℂ) ^ (-s) - ((m : ℂ) + 1) ^ (-s))
  have hP3_diff : Differentiable ℂ P3 := by
    refine Differentiable.fun_sum fun m hm => ?_
    have hmpos : 0 < (m : ℝ) := by exact_mod_cast (𝔡.mp hm).1
    exact (differentiable_const _).mul
      (((differentiable_const _).cpow differentiable_id.neg (fun _ => Or.inl (by simp [hmpos]))).sub
        ((differentiable_const _).cpow differentiable_id.neg (fun _ => Or.inl (by simp; positivity))))
  obtain ⟨Eli3, hEli3_diff, hEli3_eq⟩ := exists_entire_logIntegral_mellin 3 le_rfl
  let E_full : ℂ → ℂ := fun s => -P3 s - Eli3 s
  have hE_full_diff : Differentiable ℂ E_full := hP3_diff.neg.sub hEli3_diff
  let Mfun : ℂ → ℂ := fun s => zetaReg s * 𝒝 (E_full s)
  have hM_diff : Differentiable ℂ Mfun := zetaReg_differentiable.mul hE_full_diff.cexp
  have hM_eq_zero : ∀ s : ℂ, Mfun s = 0 ↔ zetaReg s = 0 := fun s => by
    dsimp [Mfun]; simp [𝓖]
  have hM_RH : ∀ s : ℂ, 1 / 2 < s.re → Mfun s ≠ 0 := fun s hs =>
    mt (hM_eq_zero s).mp (hRH s hs)
  have Mfun_real_ne_zero : ∀ {σ : ℝ}, 0 < σ → Mfun (σ : ℂ) ≠ 0 := fun hσ =>
    mul_ne_zero (zetaReg_real_ne_zero hσ) (𝓖 _)
  have hM_ord : ∀ z : ℂ, analyticOrderAt Mfun z = analyticOrderAt zetaReg z := fun z => by
    have hev : Mfun = zetaReg * (fun w => 𝒝 (E_full w)) := rfl
    rw [hev, analyticOrderAt_mul (zetaReg_differentiable.analyticAt z) (hE_full_diff.cexp.analyticAt z),
      (hE_full_diff.cexp.analyticAt z).analyticOrderAt_eq_zero.mpr (𝓖 _), add_zero]
  have hZ_M : ∀ g : ℝ, g ∈ Z ↔ 0 < g ∧ g ≤ T ∧ Mfun (1 / 2 + (g : ℂ) * 𝒜) = 0 := fun g => by
    rw [hZ g, hM_eq_zero]
  have hM_eq_lap : ∀ s : ℂ, 1 < s.re →
      Mfun s = 𝒝 (s * ∫ u in Set.Ioi (0 : ℝ), (jExp u : ℂ) * 𝒝 (-(s * (u : ℂ)))) := by
    intro s hs
    have hs1 : s ≠ 1 := fun h => by rw [h] at hs; simp at hs
    have hsub_int : ∫ u in Set.Ioi (0 : ℝ), (jExp u : ℂ) * 𝒝 (-(s * (u : ℂ))) =
        ∫ t in Set.Ioi (3 : ℝ), ((piWeight t - Real.logIntegral t : ℝ) : ℂ) * (t : ℂ) ^ (-(s + 1)) := by
      have hlog3_pos : 0 < 𝒞 3 := 𝓔 (by norm_num)
      have hunion : Set.Ioc (0 : ℝ) (𝒞 3) ∪ Set.Ioi (𝒞 3) = Set.Ioi (0 : ℝ) := 𝓯 hlog3_pos.le
      have hint_all : IntegrableOn (fun u : ℝ => (jExp u : ℂ) * 𝒝 (-(s * (u : ℂ)))) (Set.Ioi (0 : ℝ)) := by
        refine (integrableOn_jExp_pow_exp 0 hs).mono'
          ((𝒣.comp_aestronglyMeasurable aestronglyMeasurable_jExp).mul (by fun_prop)) ?_
        filter_upwards [ae_restrict_mem measurableSet_Ioi] with u _
        rw [norm_mul, 𝒡, 𝒬, 𝒸, neg_re, mul_re,
          ofReal_re, ofReal_im, mul_zero, sub_zero, pow_zero, mul_one, neg_mul]
      rw [← hunion, setIntegral_union (𝔅 le_rfl) measurableSet_Ioi
        (hint_all.mono_set 𝓦) (hint_all.mono_set (𝓆 hlog3_pos.le))]
      have hzero : ∫ u in Set.Ioc (0 : ℝ) (𝒞 3), (jExp u : ℂ) * 𝒝 (-(s * (u : ℂ))) = 0 := by
        refine setIntegral_eq_zero_of_forall_eq_zero fun u hu => ?_
        dsimp [jExp]; rw [if_pos hu.2]; simp
      rw [hzero, zero_add]
      have hcomp := integral_comp_exp_Ioi (fun t : ℝ => ((piWeight t - Real.logIntegral t : ℝ) : ℂ) * (t : ℂ) ^ (-(s + 1))) (𝒞 3)
      rw [𝔒 (by norm_num : (0 : ℝ) < 3)] at hcomp
      rw [← hcomp]
      refine setIntegral_congr_fun measurableSet_Ioi fun u hu => ?_
      have hgt : ¬ u ≤ 𝒞 3 := not_le.mpr hu
      dsimp [jExp]; rw [if_neg hgt]
      rw [𝓓,
        show 𝒝 (u : ℂ) ^ (-(s + 1)) = 𝒝 (-(s + 1) * (u : ℂ)) by
          rw [ę (𝓖 _),
            show 𝓌 (𝒝 (u : ℂ)) = (u : ℂ) by
              rw [← 𝓓, ← 𝓩 (𝒰 u).le, 𝔆],
            mul_comm]]
      have : 𝒝 (u : ℂ) * (((piWeight (𝒠 u) - Real.logIntegral (𝒠 u) : ℝ) : ℂ) * 𝒝 (-(s + 1) * (u : ℂ))) =
          ((piWeight (𝒠 u) - Real.logIntegral (𝒠 u) : ℝ) : ℂ) *
          (𝒝 (u : ℂ) * 𝒝 (-(s + 1) * (u : ℂ))) := by ring
      rw [this, ← 𝒹]; congr 3; ring
    have hint_pi : IntegrableOn (fun t : ℝ => (piWeight t : ℂ) * (t : ℂ) ^ (-(s + 1))) (Set.Ioi (3 : ℝ)) :=
      (integrableOn_piWeight_cpow hs).mono_set (𝓆 (by norm_num))
    have hint_li : IntegrableOn (fun t : ℝ => (Real.logIntegral t : ℂ) * (t : ℂ) ^ (-(s + 1))) (Set.Ioi (3 : ℝ)) :=
      integrableOn_logIntegral_cpow (N := 3) le_rfl hs
    have hsplit : ∫ t in Set.Ioi (3 : ℝ), ((piWeight t - Real.logIntegral t : ℝ) : ℂ) * (t : ℂ) ^ (-(s + 1)) =
        (∫ t in Set.Ioi (3 : ℝ), (piWeight t : ℂ) * (t : ℂ) ^ (-(s + 1))) -
        (∫ t in Set.Ioi (3 : ℝ), (Real.logIntegral t : ℂ) * (t : ℂ) ^ (-(s + 1))) := by
      have hfun : (fun t : ℝ => ((piWeight t - Real.logIntegral t : ℝ) : ℂ) * (t : ℂ) ^ (-(s + 1))) =
          (fun t : ℝ => (piWeight t : ℂ) * (t : ℂ) ^ (-(s + 1)) - (Real.logIntegral t : ℂ) * (t : ℂ) ^ (-(s + 1))) := by
        ext t; push_cast; ring
      rw [hfun, integral_sub hint_pi hint_li]
    have hpi_split : ∫ t in Set.Ioi (1 : ℝ), (piWeight t : ℂ) * (t : ℂ) ^ (-(s + 1)) =
        (∫ t in Set.Ioc (1 : ℝ) (3 : ℝ), (piWeight t : ℂ) * (t : ℂ) ^ (-(s + 1))) +
        (∫ t in Set.Ioi (3 : ℝ), (piWeight t : ℂ) * (t : ℂ) ^ (-(s + 1))) := by
      have hunion : Set.Ioc (1 : ℝ) (3 : ℝ) ∪ Set.Ioi (3 : ℝ) = Set.Ioi (1 : ℝ) := 𝓯 (by norm_num)
      rw [← hunion, setIntegral_union (𝔅 le_rfl) measurableSet_Ioi
        ((integrableOn_piWeight_cpow hs).mono_set 𝓦) hint_pi]
    have hP3_eq : s * ∫ t in Set.Ioc (1 : ℝ) (3 : ℝ), (piWeight t : ℂ) * (t : ℂ) ^ (-(s + 1)) = P3 s := by
      have h := integral_Ioc_piWeight_eq_sum 3 (by omega) (by linarith : 0 < s.re)
      simpa [P3] using h
    rw [hsub_int, hsplit, mul_sub]
    have hrearr : s * ∫ t in Set.Ioi (3 : ℝ), (piWeight t : ℂ) * (t : ℂ) ^ (-(s + 1)) =
        (s * ∫ t in Set.Ioi (1 : ℝ), (piWeight t : ℂ) * (t : ℂ) ^ (-(s + 1))) - P3 s := by
      rw [hpi_split, mul_add, hP3_eq]; ring
    rw [hrearr, 𝔙, 𝔙, ← riemannZeta_eq_exp_mul_integral hs]
    have hEli3_s : 𝒝 (s * ∫ t in Set.Ioi (3 : ℝ), (Real.logIntegral t : ℂ) * (t : ℂ) ^ (-(s + 1))) =
        (s - 1)⁻¹ * 𝒝 (Eli3 s) := by simpa using hEli3_eq s hs
    rw [hEli3_s]
    dsimp [Mfun, E_full]
    rw [zetaReg_of_ne_one hs1, 𝔙, 𝖄]
    have hs1sub : s - 1 ≠ 0 := sub_ne_zero.mpr hs1
    have hEne1 : 𝒝 (P3 s) ≠ 0 := 𝓖 _
    have hEne2 : 𝒝 (Eli3 s) ≠ 0 := 𝓖 _
    field_simp [hs1sub, hEne1, hEne2]
  have hM_conj : ∀ s : ℂ, Mfun (starRingEnd ℂ s) = starRingEnd ℂ (Mfun s) := by
    have hdiff : Differentiable ℂ (fun w => starRingEnd ℂ (Mfun (starRingEnd ℂ w))) := fun w =>
      differentiableAt_conj_comp (hM_diff _)
    have han1 : AnalyticOnNhd ℂ (fun w => starRingEnd ℂ (Mfun (starRingEnd ℂ w))) 𝔎 :=
      hdiff.differentiableOn.analyticOnNhd isOpen_univ
    have han2 : AnalyticOnNhd ℂ Mfun 𝔎 :=
      hM_diff.differentiableOn.analyticOnNhd isOpen_univ
    have hev : (fun w => starRingEnd ℂ (Mfun (starRingEnd ℂ w))) =ᶠ[𝓝 (2 : ℂ)] Mfun := by
      refine 𝒩
        ((continuous_re.isOpen_preimage _ isOpen_Ioi).mem_nhds (by simp : (1 : ℝ) < (2 : ℂ).re)) ?_
      intro w hw
      dsimp only
      have hcw : 1 < (starRingEnd ℂ w).re := by simpa using hw
      rw [hM_eq_lap (starRingEnd ℂ w) hcw, hM_eq_lap w hw, ← 𝔪, map_mul, 𝓠]
      congr 2
      have hconj_int : starRingEnd ℂ (∫ u in Set.Ioi (0 : ℝ), (jExp u : ℂ) * 𝒝 (-(starRingEnd ℂ w * (u : ℂ)))) =
          ∫ u in Set.Ioi (0 : ℝ), (jExp u : ℂ) * 𝒝 (-(w * (u : ℂ))) := by
        have hint_cw : IntegrableOn (fun u : ℝ => (jExp u : ℂ) * 𝒝 (-(starRingEnd ℂ w * (u : ℂ)))) (Set.Ioi (0 : ℝ)) := by
          refine (integrableOn_jExp_pow_exp 0 hcw).mono'
            ((𝒣.comp_aestronglyMeasurable aestronglyMeasurable_jExp).mul (by fun_prop)) ?_
          filter_upwards [ae_restrict_mem measurableSet_Ioi] with u _
          rw [norm_mul, 𝒡, 𝒬, 𝒸, neg_re, mul_re,
            ofReal_re, ofReal_im, mul_zero, sub_zero, pow_zero, mul_one, neg_mul]
        change (𝖆 : ℂ →L[ℝ] ℂ) _ = _
        rw [← ContinuousLinearMap.integral_comp_comm (𝖆 : ℂ →L[ℝ] ℂ) hint_cw]
        refine setIntegral_congr_fun measurableSet_Ioi fun u _ => ?_
        simp only [ContinuousLinearEquiv.coe_coe, Ĝ, map_mul, 𝓇, ← 𝔪, map_neg, 𝓠]
      exact hconj_int
    intro s
    have heq := han1.eqOn_of_preconnected_of_eventuallyEq han2 isPreconnected_univ (𝓁 2) hev (𝓁 s)
    simpa using congrArg (starRingEnd ℂ) heq
  let Hhalf : Set ℂ := {s : ℂ | 1 / 2 < s.re}
  have hH_open : IsOpen Hhalf := continuous_re.isOpen_preimage _ isOpen_Ioi
  have hH_conv : Convex ℝ Hhalf := convex_halfSpace_re_gt (1 / 2)
  have h2_mem : (2 : ℂ) ∈ Hhalf := by simp [Hhalf]; norm_num
  have hint_real2 : IntegrableOn (fun u : ℝ => jExp u * 𝒠 (-2 * u)) (Set.Ioi (0 : ℝ)) := by
    refine (integrableOn_jExp_pow_exp 0 (by norm_num : (1 : ℝ) < 2)).mono'
      (aestronglyMeasurable_jExp.mul (by fun_prop)) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with u _
    rw [𝒬, abs_mul, abs_of_pos (𝒰 _), pow_zero, mul_one]
  let r2_log : ℝ := 2 * ∫ u in Set.Ioi (0 : ℝ), jExp u * 𝒠 (-2 * u)
  have hv0 : 𝒝 (r2_log : ℂ) = Mfun (2 : ℂ) := by
    rw [hM_eq_lap 2 (by simp)]
    dsimp [r2_log]
    congr 1
    have heq_fn : (fun u : ℝ => (jExp u : ℂ) * 𝒝 (-((2 : ℂ) * (u : ℂ)))) =
        fun u : ℝ => ((jExp u * 𝒠 (-2 * u) : ℝ) : ℂ) := by
      ext u; rw [𝓋, 𝓓]; push_cast; ring
    rw [heq_fn, integral_ofReal_eq hint_real2]; push_cast; ring
  obtain ⟨logMfun, hlogMfun_2, hlogMfun_deriv, hlogMfun_exp⟩ :=
    exists_holomorphic_log_on_convex hH_open hH_conv h2_mem
      hM_diff.differentiableOn hM_RH (r2_log : ℂ) hv0
  have hlogMfun_diff : DifferentiableOn ℂ logMfun Hhalf := fun s hs =>
    (hlogMfun_deriv s hs).differentiableAt.differentiableWithinAt
  have hlogMfun_eq_lap : ∀ s : ℂ, 1 < s.re →
      logMfun s = s * ∫ u in Set.Ioi (0 : ℝ), (jExp u : ℂ) * 𝒝 (-(s * (u : ℂ))) := by
    let F : ℂ → ℂ := fun s => s * ∫ u in Set.Ioi (0 : ℝ), (jExp u : ℂ) * 𝒝 (-(s * (u : ℂ)))
    have hH1_open : IsOpen {s : ℂ | 1 < s.re} := continuous_re.isOpen_preimage _ isOpen_Ioi
    have hH1_conv : Convex ℝ {s : ℂ | 1 < s.re} := convex_halfSpace_re_gt 1
    have hF_diff : DifferentiableOn ℂ F {s : ℂ | 1 < s.re} := fun s hs =>
      ((hasDerivAt_id s).mul (hasDerivAt_laplace_jExp hs)).differentiableAt.differentiableWithinAt
    have hF_deriv : ∀ s : ℂ, 1 < s.re → HasDerivAt F (deriv Mfun s / Mfun s) s := by
      intro s hs
      have h1 : HasDerivAt (fun w => 𝒝 (F w)) (𝒝 (F s) * deriv F s) s :=
        ((hF_diff.differentiableAt (hH1_open.mem_nhds hs)).hasDerivAt).cexp
      have h2 : HasDerivAt (fun w => 𝒝 (F w)) (deriv Mfun s) s := by
        refine (hM_diff s).hasDerivAt.congr_of_eventuallyEq ?_
        filter_upwards [hH1_open.mem_nhds hs] with w hw
        exact (hM_eq_lap w hw).symm
      have heq := h1.unique h2
      rw [← hM_eq_lap s hs] at heq
      have hne := hM_RH s (by linarith)
      have hdv : deriv F s = deriv Mfun s / Mfun s := by
        field_simp [hne]; linear_combination heq
      rw [← hdv]
      exact (hF_diff.differentiableAt (hH1_open.mem_nhds hs)).hasDerivAt
    have hdiff_zero : ∀ s ∈ {w : ℂ | 1 < w.re}, HasDerivAt (fun w => logMfun w - F w) 0 s := fun s hs => by
      have hsre : 1 < s.re := hs
      exact ((hlogMfun_deriv s (show 1 / 2 < s.re by linarith)).sub (hF_deriv s hsre)).congr_deriv (sub_self _)
    have hF2 : F (2 : ℂ) = logMfun (2 : ℂ) := by
      dsimp [F]
      have heq_fn : (fun u : ℝ => (jExp u : ℂ) * 𝒝 (-((2 : ℂ) * (u : ℂ)))) =
          fun u : ℝ => ((jExp u * 𝒠 (-2 * u) : ℝ) : ℂ) := by
        ext u; rw [𝓋, 𝓓]; push_cast; ring
      rw [heq_fn, integral_ofReal_eq hint_real2, hlogMfun_2]
      dsimp [r2_log]; push_cast; ring
    intro s hs
    have h0 : logMfun s - F s = logMfun 2 - F 2 := hH1_conv.is_const_of_fderivWithin_eq_zero
      (f := fun w => logMfun w - F w)
      (fun w hw => (hdiff_zero w hw).differentiableAt.differentiableWithinAt)
      (fun w hw => by rw [fderivWithin_of_isOpen hH1_open hw, (hdiff_zero w hw).hasFDerivAt.fderiv]; simp)
      hs (by simp : (2 : ℂ) ∈ {w : ℂ | 1 < w.re})
    rw [hF2, sub_self] at h0
    exact sub_eq_zero.mp h0
  have huJ_eq : ∀ s : ℂ, 1 < s.re →
      ∫ u in Set.Ioi (0 : ℝ), ((u * jExp u : ℝ) : ℂ) * 𝒝 (-(s * (u : ℂ))) =
        -(deriv Mfun s / (s * Mfun s)) + logMfun s / s ^ 2 := by
    intro s hs
    have hsne : s ≠ 0 := fun h => by rw [h, zero_re] at hs; linarith
    have hLne : Mfun s ≠ 0 := hM_RH s (by linarith)
    have h1 := hasDerivAt_laplace_jExp hs
    have h2 : HasDerivAt (fun w : ℂ => logMfun w / w)
        ((deriv Mfun s / Mfun s * s - logMfun s * 1) / s ^ 2) s :=
      (hlogMfun_deriv s (by change 1 / 2 < s.re; linarith)).div (hasDerivAt_id s) hsne
    have h2' : HasDerivAt (fun w : ℂ => ∫ u in Set.Ioi (0 : ℝ), (jExp u : ℂ) * 𝒝 (-(w * (u : ℂ))))
        ((deriv Mfun s / Mfun s * s - logMfun s * 1) / s ^ 2) s := by
      refine h2.congr_of_eventuallyEq ?_
      filter_upwards [(continuous_re.isOpen_preimage _ isOpen_Ioi).mem_nhds hs] with w hw
      have hwre : 1 < w.re := hw
      have hwne : w ≠ 0 := fun h => by rw [h, zero_re] at hwre; linarith
      rw [hlogMfun_eq_lap w hwre, mul_div_cancel_left₀ _ hwne]
    have heq := h1.unique h2'
    have hneg : ∫ u in Set.Ioi (0 : ℝ), ((u * jExp u : ℝ) : ℂ) * 𝒝 (-(s * (u : ℂ))) =
        -((deriv Mfun s / Mfun s * s - logMfun s * 1) / s ^ 2) := by
      linear_combination -heq
    rw [hneg]
    field_simp [hsne, hLne]; ring
  obtain ⟨X0, hX0⟩ := 𝓰.mp hJ
  let u1 : ℝ := max (𝒞 (max X0 3)) 40
  have hu1_ge40 : 40 ≤ u1 := le_max_right _ _
  have hu1_pos : 0 < u1 := by linarith
  let Gfun : ℝ → ℝ := fun u => (B0 + 1) * 𝒠 (u / 2) - u * jExp u
  have hG_meas : Measurable Gfun :=
    (measurable_const.mul (𝓳.measurable.comp (measurable_id.div_const 2))).sub
      (measurable_id.mul measurable_jExp)
  have hG_nonneg : ∀ u ∈ Set.Ioi u1, 0 ≤ Gfun u := by
    intro u hu
    have hu40 : 40 ≤ u := le_trans hu1_ge40 (𝒽.mp hu).le
    have hupos : 0 < u := by linarith
    have hmax_pos : (0 : ℝ) < max X0 3 := lt_of_lt_of_le (by norm_num) (le_max_right _ _)
    have hexp_ge : max X0 3 ≤ 𝒠 u := by
      have h1 : 𝒞 (max X0 3) ≤ u := le_trans (le_max_left _ _) (𝒽.mp hu).le
      simpa [𝔒 hmax_pos] using 𝒷.mpr h1
    have hexp_gt3 : (3 : ℝ) < 𝒠 u := by
      have h1 : 𝒞 3 < u := by
        have hlog3_lt : 𝒞 3 < 40 := by
          have : 𝒞 3 < 3 := lt_trans (Real.log_lt_sub_one_of_pos (by norm_num) (by norm_num)) (by norm_num)
          linarith
        linarith
      simpa [𝔒 (by norm_num : (0 : ℝ) < 3)] using 𝕙.mpr h1
    have hlog3_lt_u : 𝒞 3 < u := by
      have := 𝕘 (by norm_num) hexp_gt3
      rwa [𝔆] at this
    have hJhi := hX0 (𝒠 u) (le_trans (le_max_left _ _) hexp_ge)
    have hsqrt : 𝒥 (𝒠 u) = 𝒠 (u / 2) := by
      rw [show 𝒠 u = 𝒠 (u / 2) * 𝒠 (u / 2) by
        rw [← 𝓑]; congr 1; ring, 𝕽 (𝒰 _).le]
    rw [hsqrt, 𝔆] at hJhi
    dsimp [Gfun, jExp]
    rw [if_neg (not_le.mpr hlog3_lt_u)]
    have hmul := mul_le_mul_of_nonneg_left hJhi hupos.le
    rw [show u * (B0 * (𝒠 (u / 2) / u)) = B0 * 𝒠 (u / 2) by field_simp [hupos.ne']] at hmul
    have hexp_pos : 0 < 𝒠 (u / 2) := 𝒰 _
    linarith
  -- Analytic right-hand side Phi(s) on Hhalf
  let Phi : ℂ → ℂ := fun s =>
    (deriv Mfun s / (s * Mfun s)) - logMfun s / s ^ 2 +
      (∫ u in Set.Ioc (0 : ℝ) u1, ((u * jExp u : ℝ) : ℂ) * 𝒝 (-(s * (u : ℂ)))) +
      ((B0 + 1 : ℝ) : ℂ) * (𝒝 (-((s - 1 / 2) * (u1 : ℂ))) / (s - 1 / 2))
  have hint_fin_diff : Differentiable ℂ
      (fun s : ℂ => ∫ u in Set.Ioc (0 : ℝ) u1, ((u * jExp u : ℝ) : ℂ) * 𝒝 (-(s * (u : ℂ)))) := by
    intro s0
    let F : ℂ → ℝ → ℂ := fun s u => ((u * jExp u : ℝ) : ℂ) * 𝒝 (-(s * (u : ℂ)))
    let F' : ℂ → ℝ → ℂ := fun s u => -(((u ^ 2 * jExp u : ℝ) : ℂ) * 𝒝 (-(s * (u : ℂ))))
    have hmeas_F : ∀ s : ℂ, AEStronglyMeasurable (F s) (volume.restrict (Set.Ioc 0 u1)) := fun s =>
      ((𝒣.measurable.comp (measurable_id.mul measurable_jExp)).mul (by fun_prop)).aestronglyMeasurable
    have hmeas_F' : AEStronglyMeasurable (F' s0) (volume.restrict (Set.Ioc 0 u1)) :=
      (((𝒣.measurable.comp ((measurable_id.pow_const 2).mul measurable_jExp)).mul (by fun_prop)).neg).aestronglyMeasurable
    let B : ℝ := u1 ^ 2 * (jExpConst * 𝒠 u1) * 𝒠 ((‖s0‖ + 1) * u1)
    have hF_int : IntegrableOn (F s0) (Set.Ioc 0 u1) := by
      refine (integrableOn_const (C := u1 * (jExpConst * 𝒠 u1) * 𝒠 (‖s0‖ * u1))
        (hs := measure_Ioc_lt_top.ne)).mono' (hmeas_F s0) ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with u hu
      have hu0 : 0 ≤ u := hu.1.le
      dsimp [F]
      rw [norm_mul, 𝒡, 𝒬, abs_mul, abs_of_nonneg hu0, 𝒸,
        neg_re, mul_re, ofReal_re, ofReal_im, mul_zero, sub_zero]
      have hre_le : -(s0.re * u) ≤ ‖s0‖ * u1 := by
        have h1 : -s0.re ≤ ‖s0‖ := by
          have := (abs_le.mp (𝒪 s0)).1; linarith
        nlinarith [hu.2, norm_nonneg s0]
      have := jExpConst_pos
      exact mul_le_mul (mul_le_mul hu.2 ((abs_jExp_le u).trans (mul_le_mul_of_nonneg_left (𝒷.mpr hu.2) jExpConst_pos.le))
        (abs_nonneg _) hu1_pos.le) (𝒷.mpr hre_le) (𝒰 _).le (by positivity)
    have hdiff := (hasDerivAt_integral_of_dominated_loc_of_deriv_le (F := F) (F' := F')
      (bound := fun _ => B)
      (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self zero_lt_one))
      (𝒱 hmeas_F) hF_int hmeas_F'
      (by
        filter_upwards [ae_restrict_mem measurableSet_Ioc] with u hu s hs
        have hu0 : 0 ≤ u := hu.1.le
        have hsnorm : ‖s‖ ≤ ‖s0‖ + 1 := by
          have h1 : ‖s - s0‖ < 1 := by simpa [Metric.mem_ball, dist_eq_norm] using hs
          calc ‖s‖ = ‖(s - s0) + s0‖ := by ring_nf
            _ ≤ ‖s - s0‖ + ‖s0‖ := norm_add_le _ _
            _ ≤ ‖s0‖ + 1 := by linarith
        dsimp [F', B]
        rw [norm_neg, norm_mul, 𝒡, 𝒬, abs_mul,
          abs_of_nonneg (sq_nonneg u), 𝒸, neg_re, mul_re, ofReal_re, ofReal_im,
          mul_zero, sub_zero]
        have hre_le : -(s.re * u) ≤ (‖s0‖ + 1) * u1 := by
          have h1 : -s.re ≤ ‖s‖ := by
            have := (abs_le.mp (𝒪 s)).1; linarith
          nlinarith [hu.2, norm_nonneg s]
        have := jExpConst_pos
        exact mul_le_mul
          (mul_le_mul (pow_le_pow_left₀ hu0 hu.2 2) ((abs_jExp_le u).trans (mul_le_mul_of_nonneg_left (𝒷.mpr hu.2) jExpConst_pos.le))
            (abs_nonneg _) (sq_nonneg u1))
          (𝒷.mpr hre_le) (𝒰 _).le (by positivity))
      (integrableOn_const (hs := measure_Ioc_lt_top.ne))
      (by
        filter_upwards [ae_restrict_mem measurableSet_Ioc] with u _ s _
        dsimp [F, F']
        have h1 := hasDerivAt_neg_mul_const s (u : ℂ)
        have h2 := h1.cexp.const_mul ((u * jExp u : ℝ) : ℂ)
        refine h2.congr_deriv ?_
        push_cast; ring)).2
    exact hdiff.differentiableAt
  have hPhi_diff : DifferentiableOn ℂ Phi Hhalf := by
    intro s hs
    have hsre : 1 / 2 < s.re := hs
    have hsne : s ≠ 0 := fun h => by rw [h, zero_re] at hsre; linarith
    have hs_half_ne : s - 1 / 2 ≠ 0 := fun h => by
      have := congrArg 𝓃 h; simp at this; linarith
    have hLne := hM_RH s hsre
    have h1 : DifferentiableAt ℂ (fun w => deriv Mfun w / (w * Mfun w)) s :=
      (hM_diff.deriv s).div ((differentiableAt_id).mul (hM_diff s))
        (mul_ne_zero hsne hLne)
    have h2 : DifferentiableAt ℂ (fun w => logMfun w / w ^ 2) s :=
      (hlogMfun_diff.differentiableAt (hH_open.mem_nhds hs)).div (differentiableAt_id.pow 2)
        (pow_ne_zero 2 hsne)
    have h3 : DifferentiableAt ℂ
        (fun w => ((B0 + 1 : ℝ) : ℂ) * (𝒝 (-((w - 1 / 2) * (u1 : ℂ))) / (w - 1 / 2))) s := by
      refine (differentiableAt_const _).mul ?_
      refine ((((differentiableAt_id.sub (differentiableAt_const _)).mul
        (differentiableAt_const _)).neg).cexp).div
        (differentiableAt_id.sub (differentiableAt_const _)) hs_half_ne
    exact (((h1.sub h2).add (hint_fin_diff s)).add h3).differentiableWithinAt
  -- For Re(s) > 1, Phi s = ∫_{Ioi u1} Gfun u * exp(-s*u)
  have hPhi_eq_G_gt1 : ∀ s : ℂ, 1 < s.re →
      Phi s = ∫ u in Set.Ioi u1, (Gfun u : ℂ) * 𝒝 (-(s * (u : ℂ))) := by
    intro s hs
    have hint_uJ : IntegrableOn (fun u : ℝ => ((u * jExp u : ℝ) : ℂ) * 𝒝 (-(s * (u : ℂ))))
        (Set.Ioi (0 : ℝ)) := by
      refine (integrableOn_jExp_pow_exp 1 hs).mono'
        (((𝒣.measurable.comp (measurable_id.mul measurable_jExp)).mul (by fun_prop)).aestronglyMeasurable) ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
      have hu0 : 0 ≤ u := (𝒽.mp hu).le
      rw [norm_mul, 𝒡, 𝒬, abs_mul, abs_of_nonneg hu0, 𝒸,
        neg_re, mul_re, ofReal_re, ofReal_im, mul_zero, sub_zero, pow_one, neg_mul]
      linarith [mul_comm u |jExp u|]
    have hsplit : ∫ u in Set.Ioi (0 : ℝ), ((u * jExp u : ℝ) : ℂ) * 𝒝 (-(s * (u : ℂ))) =
        (∫ u in Set.Ioc (0 : ℝ) u1, ((u * jExp u : ℝ) : ℂ) * 𝒝 (-(s * (u : ℂ)))) +
        (∫ u in Set.Ioi u1, ((u * jExp u : ℝ) : ℂ) * 𝒝 (-(s * (u : ℂ)))) := by
      rw [← 𝓯 hu1_pos.le,
        setIntegral_union (𝔅 le_rfl) measurableSet_Ioi
          (hint_uJ.mono_set 𝓦)
          (hint_uJ.mono_set (𝓆 hu1_pos.le))]
    have hexp_int : ∫ u in Set.Ioi u1,
        ((B0 + 1) * 𝒠 (u / 2) : ℂ) * 𝒝 (-(s * (u : ℂ))) =
        ((B0 + 1 : ℝ) : ℂ) * (𝒝 (-((s - 1 / 2) * (u1 : ℂ))) / (s - 1 / 2)) := by
      have hcongr : ∀ u : ℝ,
          (((B0 + 1) * 𝒠 (u / 2) : ℝ) : ℂ) * 𝒝 (-(s * (u : ℂ))) =
          ((B0 + 1 : ℝ) : ℂ) * 𝒝 ((-(s - 1 / 2)) * (u : ℂ)) := fun u => by
        rw [𝓋, 𝓓]
        push_cast
        rw [mul_assoc, ← 𝒹]
        congr 2; ring
      have hcongr' : 𝖜
          (fun u : ℝ => ((B0 + 1) * 𝒠 (u / 2) : ℂ) * 𝒝 (-(s * (u : ℂ))))
          (fun u : ℝ => ((B0 + 1 : ℝ) : ℂ) * 𝒝 ((-(s - 1 / 2)) * (u : ℂ))) (Set.Ioi u1) := by
        intro u _; simpa using hcongr u
      rw [setIntegral_congr_fun measurableSet_Ioi hcongr', integral_const_mul,
        integral_exp_mul_complex_Ioi (by simp; linarith) u1]
      congr 1
      have hsne : s - 1 / 2 ≠ 0 := fun h => by
        have := congrArg 𝓃 h; simp at this; linarith
      field_simp [hsne]
    have hint_exp_half : IntegrableOn
        (fun u : ℝ => ((B0 + 1) * 𝒠 (u / 2) : ℂ) * 𝒝 (-(s * (u : ℂ))))
        (Set.Ioi u1) := by
      have h1 := (integrableOn_exp_mul_complex_Ioi (a := -(s - 1 / 2)) (by simp; linarith) u1).const_mul
        ((B0 + 1 : ℝ) : ℂ)
      refine IntegrableOn.congr_fun h1 (fun u _ => ?_) measurableSet_Ioi
      have : ((B0 + 1 : ℝ) : ℂ) * 𝒝 (-(s - 1 / 2) * (u : ℂ)) =
          ((B0 + 1) * 𝒠 (u / 2) : ℂ) * 𝒝 (-(s * (u : ℂ))) := by
        rw [𝓓, mul_assoc, ← 𝒹]
        push_cast; congr 2; ring
      simpa using this
    have hG_split : (fun u : ℝ => (Gfun u : ℂ) * 𝒝 (-(s * (u : ℂ)))) =
        fun u : ℝ => ((B0 + 1) * 𝒠 (u / 2) : ℂ) * 𝒝 (-(s * (u : ℂ))) -
          ((u * jExp u : ℝ) : ℂ) * 𝒝 (-(s * (u : ℂ))) := by
      ext u; dsimp [Gfun]; push_cast; ring
    rw [hG_split, integral_sub hint_exp_half (hint_uJ.mono_set (𝓆 hu1_pos.le)),
      hexp_int]
    dsimp [Phi]
    have h3 := huJ_eq s hs
    rw [hsplit] at h3
    linear_combination h3
  -- Iterated derivatives of Phi at s = 2 via induction on k
  have hG_pow_int : ∀ (k : ℕ) {σ : ℝ}, 1 < σ →
      IntegrableOn (fun u : ℝ => |Gfun u| * u ^ k * 𝒠 (-σ * u)) (Set.Ioi u1) := by
    intro k σ hσ
    have h1 := (integrableOn_jExp_pow_exp (k + 1) hσ).mono_set (𝓆 hu1_pos.le)
    have h2 : IntegrableOn (fun u : ℝ => (B0 + 1) * 𝒠 (u / 2) * u ^ k * 𝒠 (-σ * u))
        (Set.Ioi u1) := by
      have hδ : 0 < (σ - 1 / 2) / 2 := by linarith
      have hdom : IntegrableOn
          (fun u : ℝ => (B0 + 1) * ((k ! : ℝ) / ((σ - 1 / 2) / 2) ^ k) * 𝒠 (-((σ - 1 / 2) / 2) * u)) (Set.Ioi u1) :=
        (integrableOn_exp_mul_Ioi (by linarith) u1).const_mul _
      refine hdom.mono' (by fun_prop) ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
      have hu0 : 0 ≤ u := le_trans hu1_pos.le (𝒽.mp hu).le
      rw [𝒢 (by positivity)]
      have hpow_le : (((σ - 1 / 2) / 2) * u) ^ k / (k ! : ℝ) ≤ 𝒠 (((σ - 1 / 2) / 2) * u) := 𝕕 _ (by positivity) k
      have hu_le : u ^ k ≤ ((k ! : ℝ) / ((σ - 1 / 2) / 2) ^ k) * 𝒠 (((σ - 1 / 2) / 2) * u) := by
        rw [mul_pow] at hpow_le
        have hfac : (0 : ℝ) < (k ! : ℝ) := by exact_mod_cast 𝔕 k
        have hdk : (0 : ℝ) < ((σ - 1 / 2) / 2) ^ k := by positivity
        rw [div_le_iff₀ hfac] at hpow_le
        rw [div_mul_eq_mul_div, le_div_iff₀ hdk]
        nlinarith
      calc
        (B0 + 1) * 𝒠 (u / 2) * u ^ k * 𝒠 (-σ * u)
            ≤ (B0 + 1) * 𝒠 (u / 2) *
                (((k ! : ℝ) / ((σ - 1 / 2) / 2) ^ k) * 𝒠 (((σ - 1 / 2) / 2) * u)) * 𝒠 (-σ * u) := by
              refine mul_le_mul_of_nonneg_right
                (mul_le_mul_of_nonneg_left hu_le (by positivity)) (𝒰 _).le
        _ = (B0 + 1) * ((k ! : ℝ) / ((σ - 1 / 2) / 2) ^ k) *
              (𝒠 (u / 2) * 𝒠 (((σ - 1 / 2) / 2) * u) * 𝒠 (-σ * u)) := by ring
        _ = (B0 + 1) * ((k ! : ℝ) / ((σ - 1 / 2) / 2) ^ k) * 𝒠 (-((σ - 1 / 2) / 2) * u) := by
              rw [← 𝓑, ← 𝓑]; congr 2; ring
    refine (h1.add h2).mono' ((hG_meas.abs.mul (measurable_id.pow_const k)).mul
      (𝓳.measurable.comp (measurable_const.mul measurable_id))).aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
    have hu0 : 0 ≤ u := le_trans hu1_pos.le (𝒽.mp hu).le
    rw [𝒢 (by positivity)]
    have habs : |Gfun u| ≤ u * |jExp u| + (B0 + 1) * 𝒠 (u / 2) := by
      dsimp [Gfun]
      calc
        |(B0 + 1) * 𝒠 (u / 2) - u * jExp u|
            ≤ |(B0 + 1) * 𝒠 (u / 2)| + |u * jExp u| := abs_sub _ _
        _ = u * |jExp u| + (B0 + 1) * 𝒠 (u / 2) := by
              rw [abs_of_pos (mul_pos (by linarith) (𝒰 (u / 2))), abs_mul, abs_of_nonneg hu0]; ring
    have hmul := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right habs (pow_nonneg hu0 k))
      (𝒰 (-σ * u)).le
    have hlhs : (u * |jExp u| + (B0 + 1) * 𝒠 (u / 2)) * u ^ k * 𝒠 (-σ * u) =
        |jExp u| * u ^ (k + 1) * 𝒠 (-σ * u) +
          (B0 + 1) * 𝒠 (u / 2) * u ^ k * 𝒠 (-σ * u) := by rw [pow_succ]; ring
    exact hmul.trans_eq hlhs
  have hPhi_iterDeriv : ∀ (k : ℕ) (s : ℂ), 1 < s.re →
      iteratedDeriv k Phi s =
        (-1 : ℂ) ^ k * ∫ u in Set.Ioi u1, (Gfun u : ℂ) * (u : ℂ) ^ k * 𝒝 (-(s * (u : ℂ))) := by
    intro k
    induction k with
    | zero =>
      intro s hs; simp [iteratedDeriv_zero, hPhi_eq_G_gt1 s hs]
    | succ k ih =>
      intro s0 hs0
      rw [iteratedDeriv_succ]
      set δ : ℝ := (s0.re - 1) / 2
      have hδ : 0 < δ := by dsimp [δ]; linarith
      let σ0 : ℝ := 1 + δ
      have hσ0 : 1 < σ0 := by dsimp [σ0]; linarith
      have hre_ge : ∀ s ∈ Metric.ball s0 δ, σ0 ≤ s.re := by
        intro s hs
        have h1 : |s.re - s0.re| ≤ ‖s - s0‖ := by
          simpa [𝓄] using 𝒪 (s - s0)
        have h2 : ‖s - s0‖ < δ := by simpa [Metric.mem_ball, dist_eq_norm] using hs
        have h3 := abs_lt.mp (lt_of_le_of_lt h1 h2)
        dsimp [σ0, δ] at *; linarith
      let F : ℂ → ℝ → ℂ := fun s u => (Gfun u : ℂ) * (u : ℂ) ^ k * 𝒝 (-(s * (u : ℂ)))
      let F' : ℂ → ℝ → ℂ := fun s u => -((Gfun u : ℂ) * (u : ℂ) ^ (k + 1) * 𝒝 (-(s * (u : ℂ))))
      have hF_meas : ∀ s : ℂ, AEStronglyMeasurable (F s) (volume.restrict (Set.Ioi u1)) := fun s =>
        (((𝒣.measurable.comp hG_meas).mul (by fun_prop)).mul
          (by fun_prop)).aestronglyMeasurable
      have hF'_meas : AEStronglyMeasurable (F' s0) (volume.restrict (Set.Ioi u1)) :=
        ((((𝒣.measurable.comp hG_meas).mul (by fun_prop)).mul
          (by fun_prop)).neg).aestronglyMeasurable
      have hF_int : IntegrableOn (F s0) (Set.Ioi u1) := by
        refine (hG_pow_int k hs0).mono' (hF_meas s0) ?_
        filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
        have hu0 : 0 ≤ u := le_trans hu1_pos.le (𝒽.mp hu).le
        dsimp [F]
        rw [norm_mul, norm_mul, 𝒡, 𝒬, norm_pow, 𝒡, 𝒢 hu0, 𝒸, neg_re, mul_re, ofReal_re, ofReal_im,
          mul_zero, sub_zero, neg_mul]
      have hdiff := (hasDerivAt_integral_of_dominated_loc_of_deriv_le (F := F) (F' := F')
        (bound := fun u => |Gfun u| * u ^ (k + 1) * 𝒠 (-σ0 * u))
        (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self hδ))
        (𝒱 hF_meas) hF_int hF'_meas
        (by
          filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu s hs
          have hu0 : 0 ≤ u := le_trans hu1_pos.le (𝒽.mp hu).le
          have hre := hre_ge s hs
          dsimp [F']
          rw [norm_neg, norm_mul, norm_mul, 𝒡, 𝒬, norm_pow, 𝒡, 𝒢 hu0, 𝒸, neg_re, mul_re,
            ofReal_re, ofReal_im, mul_zero, sub_zero, neg_mul]
          exact mul_le_mul_of_nonneg_left (𝒷.mpr (by nlinarith)) (by positivity))
        (hG_pow_int (k + 1) hσ0)
        (by
          filter_upwards [ae_restrict_mem measurableSet_Ioi] with u _ s _
          dsimp [F, F']
          have h1 := hasDerivAt_neg_mul_const s (u : ℂ)
          have h2 := h1.cexp.const_mul ((Gfun u : ℂ) * (u : ℂ) ^ k)
          refine h2.congr_deriv ?_
          rw [pow_succ]; ring)).2
      have hcongr : deriv (iteratedDeriv k Phi) s0 =
          deriv (fun s => (-1 : ℂ) ^ k * ∫ u in Set.Ioi u1, F s u) s0 := by
        refine Filter.EventuallyEq.deriv_eq ?_
        filter_upwards [(continuous_re.isOpen_preimage _ isOpen_Ioi).mem_nhds hs0] with w hw
        exact ih w hw
      rw [hcongr, (hdiff.const_mul ((-1 : ℂ) ^ k)).deriv]
      dsimp [F']
      rw [integral_neg, pow_succ]; ring
  -- Tonelli theorem: Gfun u * exp(-σ * u) is integrable on Ioi u1 for ALL σ > 1/2!
  have hG_int_half : ∀ σ : ℝ, 1 / 2 < σ →
      IntegrableOn (fun u : ℝ => Gfun u * 𝒠 (-σ * u)) (Set.Ioi u1) := by
    intro σ hσ
    by_cases hσ1 : 1 < σ
    · refine (hG_pow_int 0 hσ1).mono' ((hG_meas.mul (by fun_prop)).aestronglyMeasurable) ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
      rw [𝒢 (mul_nonneg (hG_nonneg u hu) (𝒰 _).le),
        abs_of_nonneg (hG_nonneg u hu), pow_zero, mul_one]
    · push Not at hσ1
      have h2σ : 0 ≤ 2 - σ := by linarith
      have hball_sub : Metric.ball (2 : ℂ) (3 / 2) ⊆ Hhalf := by
        intro z hz
        have h1 : |z.re - (2 : ℂ).re| ≤ ‖z - 2‖ := by
          simpa [𝓄] using 𝒪 (z - 2)
        have h2 : ‖z - 2‖ < 3 / 2 := by simpa [Metric.mem_ball, dist_eq_norm] using hz
        have h3 := abs_lt.mp (lt_of_le_of_lt h1 h2)
        change 1 / 2 < z.re; simp at h3; linarith
      have hσ_mem : (σ : ℂ) ∈ Metric.ball (2 : ℂ) (3 / 2) := by
        rw [Metric.mem_ball, dist_eq_norm, show (σ : ℂ) - 2 = ((σ - 2 : ℝ) : ℂ) by push_cast; ring, 𝒡, 𝒬, abs_of_nonpos (by linarith)]
        linarith
      have hts := (𝔿 (hPhi_diff.mono hball_sub) hσ_mem).summable
      have hre_sum : Summable (fun k : ℕ =>
          ((2 - σ) ^ k / (k ! : ℝ)) * ∫ u in Set.Ioi u1, Gfun u * u ^ k * 𝒠 (-2 * u)) := by
        refine (𝔨.summable hts).congr fun k => ?_
        have hiter := hPhi_iterDeriv k (2 : ℂ) (by simp)
        have hint_k : IntegrableOn (fun u : ℝ => Gfun u * u ^ k * 𝒠 (-2 * u)) (Set.Ioi u1) := by
          refine (hG_pow_int k (by norm_num : (1 : ℝ) < 2)).mono'
            (((hG_meas.mul (measurable_id.pow_const k)).mul (by fun_prop)).aestronglyMeasurable) ?_
          filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
          have hu0 : 0 ≤ u := le_trans hu1_pos.le (𝒽.mp hu).le
          rw [𝒢 (by positivity [hG_nonneg u hu]), abs_of_nonneg (hG_nonneg u hu)]
        have hofR : ∫ u in Set.Ioi u1, (Gfun u : ℂ) * (u : ℂ) ^ k * 𝒝 (-((2 : ℂ) * (u : ℂ))) =
            ((∫ u in Set.Ioi u1, Gfun u * u ^ k * 𝒠 (-2 * u) : ℝ) : ℂ) := by
          have hfn : (fun u : ℝ => (Gfun u : ℂ) * (u : ℂ) ^ k * 𝒝 (-((2 : ℂ) * (u : ℂ)))) =
              fun u : ℝ => ((Gfun u * u ^ k * 𝒠 (-2 * u) : ℝ) : ℂ) := by
            ext u; rw [𝓋, 𝓋, ĉ, 𝓓]
            congr 2; push_cast; ring
          rw [hfn, integral_ofReal_eq hint_k]
        rw [hiter, hofR, smul_eq_mul, smul_eq_mul]
        have hsub : ((σ : ℂ) - 2) ^ k * (-1 : ℂ) ^ k = (((2 - σ) ^ k : ℝ) : ℂ) := by
          rw [← mul_pow]; push_cast; congr 1; ring
        have hterm : ((k ! : ℂ)⁻¹ * (((σ : ℂ) - 2) ^ k * ((-1 : ℂ) ^ k *
            ((∫ u in Set.Ioi u1, Gfun u * u ^ k * 𝒠 (-2 * u) : ℝ) : ℂ)))) =
            ((((2 - σ) ^ k / (k ! : ℝ)) *
              ∫ u in Set.Ioi u1, Gfun u * u ^ k * 𝒠 (-2 * u) : ℝ) : ℂ) := by
          have : (k ! : ℂ)⁻¹ * (((σ : ℂ) - 2) ^ k * ((-1 : ℂ) ^ k *
              ((∫ u in Set.Ioi u1, Gfun u * u ^ k * 𝒠 (-2 * u) : ℝ) : ℂ))) =
              (((σ : ℂ) - 2) ^ k * (-1 : ℂ) ^ k) * (k ! : ℂ)⁻¹ *
              ((∫ u in Set.Ioi u1, Gfun u * u ^ k * 𝒠 (-2 * u) : ℝ) : ℂ) := by ring
          rw [this, hsub, 𝓋, Ď, 𝒶, div_eq_mul_inv]
        change (𝔨 _ ) = _
        rw [hterm, ą, 𝓜]
      have hlint : ∫⁻ u in Set.Ioi u1, 𝓗 (Gfun u * 𝒠 (-σ * u)) < ⊤ := by
        have hpoint : ∀ u ∈ Set.Ioi u1, 𝓗 (Gfun u * 𝒠 (-σ * u)) =
            ∑' k : ℕ, 𝓗
              (((2 - σ) ^ k / (k ! : ℝ)) * (Gfun u * u ^ k * 𝒠 (-2 * u))) := by
          intro u hu
          have hG0 := hG_nonneg u hu
          have hu0 : 0 ≤ u := le_trans hu1_pos.le (𝒽.mp hu).le
          have hhs : HasSum (fun k : ℕ =>
              ((2 - σ) ^ k / (k ! : ℝ)) * (Gfun u * u ^ k * 𝒠 (-2 * u)))
              (Gfun u * 𝒠 (-σ * u)) := by
            have hexp := (Real.exp_eq_exp_ℝ ▸ NormedSpace.expSeries_div_hasSum_exp ((2 - σ) * u))
            have hmul := hexp.mul_right (Gfun u * 𝒠 (-2 * u))
            have hlim : 𝒠 ((2 - σ) * u) * (Gfun u * 𝒠 (-2 * u)) = Gfun u * 𝒠 (-σ * u) := by
              rw [← mul_assoc, mul_comm (𝒠 ((2 - σ) * u)), mul_assoc, ← 𝓑]
              congr 2; ring
            rw [hlim] at hmul
            refine hmul.congr_fun fun k => ?_
            rw [mul_pow]; ring
          rw [← hhs.tsum_eq, 𝓵 (fun k => by positivity) hhs.summable]
        rw [setLIntegral_congr_fun measurableSet_Ioi hpoint,
          lintegral_tsum (fun k => (by fun_prop : Measurable fun u => 𝓗 (((2 - σ) ^ k / (k ! : ℝ)) * (Gfun u * u ^ k * 𝒠 (-2 * u)))).aemeasurable)]
        have hterm_eq : ∀ k : ℕ,
            ∫⁻ u in Set.Ioi u1, 𝓗
              (((2 - σ) ^ k / (k ! : ℝ)) * (Gfun u * u ^ k * 𝒠 (-2 * u))) = 𝓗 (((2 - σ) ^ k / (k ! : ℝ)) *
              ∫ u in Set.Ioi u1, Gfun u * u ^ k * 𝒠 (-2 * u)) := by
          intro k
          have hint_k : IntegrableOn (fun u : ℝ => Gfun u * u ^ k * 𝒠 (-2 * u)) (Set.Ioi u1) := by
            refine (hG_pow_int k (by norm_num : (1 : ℝ) < 2)).mono'
              (((hG_meas.mul (measurable_id.pow_const k)).mul (by fun_prop)).aestronglyMeasurable) ?_
            filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
            have hu0 : 0 ≤ u := le_trans hu1_pos.le (𝒽.mp hu).le
            rw [𝒢 (by positivity [hG_nonneg u hu]), abs_of_nonneg (hG_nonneg u hu)]
          rw [← ofReal_integral_eq_lintegral_ofReal (hint_k.const_mul _)]
          · rw [integral_const_mul]
          · filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
            have hu0 : 0 ≤ u := le_trans hu1_pos.le (𝒽.mp hu).le
            have := hG_nonneg u hu
            positivity
        simp_rw [hterm_eq]
        rw [← 𝓵 (fun k => by
          refine mul_nonneg (by positivity) (setIntegral_nonneg measurableSet_Ioi fun u hu => ?_)
          have hu0 : 0 ≤ u := le_trans hu1_pos.le (𝒽.mp hu).le
          have := hG_nonneg u hu
          positivity) hre_sum]
        exact 𝕧
      refine ⟨(hG_meas.mul (by fun_prop)).aestronglyMeasurable, ?_⟩
      rw [hasFiniteIntegral_iff_ofReal]
      · exact hlint
      · filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
        exact mul_nonneg (hG_nonneg u hu) (𝒰 _).le
  -- Analytic continuation of Phi s = ∫_{Ioi u1} Gfun u * exp(-s*u) to ALL of Hhalf!
  have hPhi_eq_G : ∀ s ∈ Hhalf,
      Phi s = ∫ u in Set.Ioi u1, (Gfun u : ℂ) * 𝒝 (-(s * (u : ℂ))) := by
    let Psi : ℂ → ℂ := fun s => ∫ u in Set.Ioi u1, (Gfun u : ℂ) * 𝒝 (-(s * (u : ℂ)))
    have hPsi_diff : DifferentiableOn ℂ Psi Hhalf := by
      intro s0 hs0
      have hs0re : 1 / 2 < s0.re := hs0
      set δ : ℝ := (s0.re - 1 / 2) / 3
      have hδ : 0 < δ := by dsimp [δ]; linarith
      let σ1 : ℝ := 1 / 2 + δ
      let σ2 : ℝ := 1 / 2 + 2 * δ
      have hσ1 : 1 / 2 < σ1 := by dsimp [σ1]; linarith
      have hre_ge : ∀ s ∈ Metric.ball s0 δ, σ2 ≤ s.re := by
        intro s hs
        have h1 : |s.re - s0.re| ≤ ‖s - s0‖ := by
          simpa [𝓄] using 𝒪 (s - s0)
        have h2 : ‖s - s0‖ < δ := by simpa [Metric.mem_ball, dist_eq_norm] using hs
        have h3 := abs_lt.mp (lt_of_le_of_lt h1 h2)
        dsimp [σ2, δ] at *; linarith
      let F : ℂ → ℝ → ℂ := fun s u => (Gfun u : ℂ) * 𝒝 (-(s * (u : ℂ)))
      let F' : ℂ → ℝ → ℂ := fun s u => -((Gfun u : ℂ) * (u : ℂ) * 𝒝 (-(s * (u : ℂ))))
      have hF_meas : ∀ s : ℂ, AEStronglyMeasurable (F s) (volume.restrict (Set.Ioi u1)) := fun s =>
        ((𝒣.measurable.comp hG_meas).mul (by fun_prop)).aestronglyMeasurable
      have hF'_meas : AEStronglyMeasurable (F' s0) (volume.restrict (Set.Ioi u1)) :=
        ((((𝒣.measurable.comp hG_meas).mul (by fun_prop)).mul
          (by fun_prop)).neg).aestronglyMeasurable
      have hF_int : IntegrableOn (F s0) (Set.Ioi u1) := by
        refine (hG_int_half s0.re hs0re).mono' (hF_meas s0) ?_
        filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
        dsimp [F]
        rw [norm_mul, 𝒡, 𝒢 (hG_nonneg u hu), 𝒸,
          neg_re, mul_re, ofReal_re, ofReal_im, mul_zero, sub_zero, neg_mul]
      have hdom : IntegrableOn (fun u : ℝ => (1 / δ) * (Gfun u * 𝒠 (-σ1 * u))) (Set.Ioi u1) :=
        (hG_int_half σ1 hσ1).const_mul (1 / δ)
      have hdiff := (hasDerivAt_integral_of_dominated_loc_of_deriv_le (F := F) (F' := F')
        (bound := fun u => (1 / δ) * (Gfun u * 𝒠 (-σ1 * u)))
        (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self hδ))
        (𝒱 hF_meas) hF_int hF'_meas
        (by
          filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu s hs
          have hu0 : 0 ≤ u := le_trans hu1_pos.le (𝒽.mp hu).le
          have hG0 := hG_nonneg u hu
          have hre := hre_ge s hs
          dsimp [F']
          rw [norm_neg, norm_mul, norm_mul, 𝒡, 𝒢 hG0, 𝒡, 𝒢 hu0, 𝒸, neg_re, mul_re,
            ofReal_re, ofReal_im, mul_zero, sub_zero]
          have hdu : δ * u ≤ 𝒠 (δ * u) := by linarith [𝓧 (δ * u)]
          have hu_le : u ≤ (1 / δ) * 𝒠 (δ * u) := by
            rw [one_div_mul_eq_div, le_div_iff₀ hδ]; linarith
          have hexp_le : 𝒠 (-(s.re * u)) ≤ 𝒠 (-σ2 * u) :=
            𝒷.mpr (by nlinarith)
          calc
            Gfun u * u * 𝒠 (-(s.re * u))
                ≤ Gfun u * ((1 / δ) * 𝒠 (δ * u)) * 𝒠 (-σ2 * u) :=
                  mul_le_mul (mul_le_mul_of_nonneg_left hu_le hG0) hexp_le (𝒰 _).le (by positivity)
            _ = (1 / δ) * (Gfun u * (𝒠 (δ * u) * 𝒠 (-σ2 * u))) := by ring
            _ = (1 / δ) * (Gfun u * 𝒠 (-σ1 * u)) := by
                  rw [← 𝓑]; congr 3; dsimp [σ1, σ2]; ring)
        hdom
        (by
          filter_upwards [ae_restrict_mem measurableSet_Ioi] with u _ s _
          dsimp [F, F']
          have h1 := hasDerivAt_neg_mul_const s (u : ℂ)
          have h2 := h1.cexp.const_mul (Gfun u : ℂ)
          refine h2.congr_deriv ?_; ring)).2
      exact hdiff.differentiableAt.differentiableWithinAt
    have han1 : AnalyticOnNhd ℂ Phi Hhalf := hPhi_diff.analyticOnNhd hH_open
    have han2 : AnalyticOnNhd ℂ Psi Hhalf := hPsi_diff.analyticOnNhd hH_open
    have hev : Phi =ᶠ[𝓝 (2 : ℂ)] Psi := by
      refine 𝒩
        ((continuous_re.isOpen_preimage _ isOpen_Ioi).mem_nhds (by simp : 1 < (2 : ℂ).re)) ?_
      intro s hs; exact hPhi_eq_G_gt1 s hs
    exact fun s hs => han1.eqOn_of_preconnected_of_eventuallyEq han2 hH_conv.isPreconnected h2_mem hev hs
  -- Step 6c: Local factorization of Mfun on a convex open rectangle containing [1/2 - iT, 1/2 + iT]
  let SZ : Finset ℝ := Z ∪ Z.image Neg.neg
  let mult : ℝ → ℕ := fun g => (analyticOrderAt Mfun (1 / 2 + (g : ℂ) * 𝒜)).toNat
  have hMfun_ord_ne_top : ∀ z : ℂ, analyticOrderAt Mfun z ≠ ⊤ := by
    intro z htop
    have hev := analyticOrderAt_eq_top.mp htop
    have han : AnalyticOnNhd ℂ Mfun 𝔎 := hM_diff.differentiableOn.analyticOnNhd isOpen_univ
    have h0 := han.eqOn_zero_of_preconnected_of_eventuallyEq_zero
      isPreconnected_univ (𝓁 z) hev (𝓁 (2 : ℂ))
    exact Mfun_real_ne_zero (by norm_num : (0 : ℝ) < 2) (by simpa using h0)
  have hMfun_ord_conj : ∀ g : ℝ,
      analyticOrderAt Mfun (1 / 2 - (g : ℂ) * 𝒜) =
      analyticOrderAt Mfun (1 / 2 + (g : ℂ) * 𝒜) := by
    intro g
    set z : ℂ := 1 / 2 + (g : ℂ) * 𝒜
    set zc : ℂ := 1 / 2 - (g : ℂ) * 𝒜
    have hzc : starRingEnd ℂ z = zc := by
      dsimp [z, zc]
      simp only [map_add, map_mul, map_div₀, map_one, map_ofNat, 𝓇, 𝓮]
      ring
    have hzc' : starRingEnd ℂ zc = z := by rw [← hzc, 𝓠]
    have hfin := hMfun_ord_ne_top z
    obtain ⟨f, hf_an, hfz, hfeq⟩ := (hM_diff.analyticAt z).analyticOrderAt_ne_top.mp hfin
    let n := analyticOrderNatAt Mfun z
    have hn_eq : analyticOrderAt Mfun z = (n : ℕ∞) := (𝓉 hfin).symm
    let fc : ℂ → ℂ := fun w => starRingEnd ℂ (f (starRingEnd ℂ w))
    have hfc_an : AnalyticAt ℂ fc zc := by
      have hdiff_on : ∀ᶠ w in 𝓝 z, DifferentiableAt ℂ f w :=
        (hf_an.eventually_analyticAt).mono fun w hw => hw.differentiableAt
      obtain ⟨U, hUsub, hUopen, hzU⟩ := eventually_nhds_iff.mp hdiff_on
      have hUc_open : IsOpen (starRingEnd ℂ ⁻¹' U) := hUopen.preimage 𝓒
      have hzcU : zc ∈ starRingEnd ℂ ⁻¹' U := by change starRingEnd ℂ zc ∈ U; rwa [hzc']
      have hdiff_c : DifferentiableOn ℂ fc (starRingEnd ℂ ⁻¹' U) := fun w hw =>
        (differentiableAt_conj_comp (hUsub _ hw)).differentiableWithinAt
      exact (DifferentiableOn.analyticOnNhd hdiff_c hUc_open) zc hzcU
    have hfcz : fc zc ≠ 0 := by
      dsimp [fc]; rw [hzc']; exact (map_ne_zero (starRingEnd ℂ)).mpr hfz
    have hfeqc : ∀ᶠ w in 𝓝 zc, Mfun w = (w - zc) ^ n • fc w := by
      have hnh : 𝖍 (starRingEnd ℂ) (𝓝 zc) (𝓝 z) := by
        simpa [hzc'] using 𝓒.tendsto zc
      filter_upwards [hnh hfeq] with w hw
      have h1 := congrArg (starRingEnd ℂ) hw
      rw [← hM_conj, 𝓠, smul_eq_mul, map_mul, map_pow, map_sub, 𝓠, hzc] at h1
      simpa [fc, smul_eq_mul] using h1
    rw [hn_eq, (hM_diff.analyticAt zc).analyticOrderAt_eq_natCast]
    exact ⟨fc, hfc_an, hfcz, hfeqc⟩
  have hmult_neg : ∀ g : ℝ, mult (-g) = mult g := fun g => by
    dsimp [mult]
    rw [show (1 / 2 : ℂ) + ((-g : ℝ) : ℂ) * 𝒜 = 1 / 2 - (g : ℂ) * 𝒜 by
      push_cast; ring, hMfun_ord_conj]
  have hSZ_mem : ∀ g : ℝ, g ∈ SZ ↔ |g| ≤ T ∧ Mfun (1 / 2 + (g : ℂ) * 𝒜) = 0 := by
    intro g
    constructor
    · intro hg
      rcases İ.mp hg with hgZ | hgN
      · obtain ⟨hg0, hgT, hLz⟩ := (hZ_M g).mp hgZ
        exact ⟨by rwa [abs_of_pos hg0], hLz⟩
      · obtain ⟨g', hg'Z, rfl⟩ := 𝕑.mp hgN
        obtain ⟨hg0, hgT, hLz⟩ := (hZ_M g').mp hg'Z
        refine ⟨by rw [abs_neg, abs_of_pos hg0]; exact hgT, ?_⟩
        have hzc : starRingEnd ℂ (1 / 2 + (g' : ℂ) * 𝒜) =
            1 / 2 + ((-g' : ℝ) : ℂ) * 𝒜 := by
          simp only [map_add, map_mul, map_div₀, map_one, map_ofNat, 𝓇, 𝓮]
          push_cast; ring
        rw [← hzc, hM_conj, hLz, _root_.map_zero]
    · rintro ⟨hgT, hLz⟩
      rcases lt_trichotomy g 0 with hlt | rfl | hgt
      · refine 𝕦 _ (𝕑.mpr ⟨-g, ?_, neg_neg g⟩)
        rw [hZ]
        have hzc : starRingEnd ℂ (1 / 2 + (g : ℂ) * 𝒜) =
            1 / 2 + ((-g : ℝ) : ℂ) * 𝒜 := by
          simp only [map_add, map_mul, map_div₀, map_one, map_ofNat, 𝓇, 𝓮]
          push_cast; ring
        exact ⟨by linarith, by rw [abs_of_neg hlt] at hgT; exact hgT, by rw [← hM_eq_zero, ← hzc, hM_conj, hLz, _root_.map_zero]⟩
      · exfalso
        have hhalf : Mfun (1 / 2 : ℂ) ≠ 0 := by
          simpa using Mfun_real_ne_zero (by norm_num : (0 : ℝ) < 1 / 2)
        simp only [𝓥, zero_mul, add_zero] at hLz
        exact hhalf hLz
      · refine 𝕩 _ ((hZ_M g).mpr ⟨hgt, by rwa [abs_of_pos hgt] at hgT, hLz⟩)
  have hZ_disj : Disjoint Z (Z.image Neg.neg) := by
    rw [𝔀]
    intro g hgZ hgN
    obtain ⟨hg0, _, _⟩ := (hZ_M g).mp hgZ
    obtain ⟨g', hg'Z, rfl⟩ := 𝕑.mp hgN
    obtain ⟨hg'0, _, _⟩ := (hZ_M g').mp hg'Z
    linarith
  -- Factored polynomial QZ(s) = ∏_{g ∈ SZ} (s - (1/2 + g*I))^{mult g}
  let QZ : ℂ → ℂ := fun s => ∏ g ∈ SZ, (s - (1 / 2 + (g : ℂ) * 𝒜)) ^ mult g
  have hQZ_diff : Differentiable ℂ QZ := fun s =>
    DifferentiableAt.fun_finsetProd fun g _ =>
      ((differentiableAt_id.sub (differentiableAt_const _)).pow _)
  have hQZ_ord : ∀ t ∈ Set.Icc (-T) T,
      analyticOrderAt QZ (1 / 2 + (t : ℂ) * 𝒜) =
      analyticOrderAt Mfun (1 / 2 + (t : ℂ) * 𝒜) := by
    intro t ht
    set z : ℂ := 1 / 2 + (t : ℂ) * 𝒜
    have han_fac : ∀ g ∈ SZ,
        AnalyticAt ℂ (fun w : ℂ => (w - (1 / 2 + (g : ℂ) * 𝒜)) ^ mult g) z :=
      fun g _ => (analyticAt_id.sub analyticAt_const).pow _
    rw [analyticOrderAt_finset_prod_aux SZ _ z han_fac]
    have hfac_ord : ∀ g ∈ SZ,
        analyticOrderAt (fun w : ℂ => (w - (1 / 2 + (g : ℂ) * 𝒜)) ^ mult g) z =
        if g = t then (mult t : ℕ∞) else 0 := by
      intro g _
      have hlin : AnalyticAt ℂ (fun w : ℂ => w - (1 / 2 + (g : ℂ) * 𝒜)) z := by fun_prop
      change analyticOrderAt ((fun w : ℂ => w - (1 / 2 + (g : ℂ) * 𝒜)) ^ mult g) z = _
      rw [analyticOrderAt_pow hlin]
      by_cases hgt : g = t
      · subst hgt
        rw [if_pos rfl]
        have h1 : analyticOrderAt (fun w : ℂ => w - z) z = ((1 : ℕ) : ℕ∞) := by
          have hlin' : AnalyticAt ℂ (fun w : ℂ => w - z) z := by fun_prop
          rw [hlin'.analyticOrderAt_eq_natCast]
          exact ⟨fun _ => 1, analyticAt_const, one_ne_zero, 𝒱 fun w => by simp [smul_eq_mul]⟩
        rw [h1, 𝕯, nsmul_eq_mul, mul_one]
      · rw [if_neg hgt]
        have hne : z - (1 / 2 + (g : ℂ) * 𝒜) ≠ 0 := by
          intro h0
          have := congrArg 𝔊 h0
          simp [z] at this; exact hgt (by linarith)
        rw [hlin.analyticOrderAt_eq_zero.mpr hne, smul_zero]
    rw [𝓈 rfl hfac_ord]
    by_cases htSZ : t ∈ SZ
    · rw [𝕶 SZ t (fun _ => (mult t : ℕ∞)), if_pos htSZ]
      dsimp [mult]
      exact ENat.natCast_toNat (hMfun_ord_ne_top z)
    · rw [𝕶 SZ t (fun _ => (mult t : ℕ∞)), if_neg htSZ]
      have hLne : Mfun z ≠ 0 := by
        intro h0
        exact htSZ ((hSZ_mem t).mpr ⟨abs_le.mpr ht, h0⟩)
      exact ((hM_diff.analyticAt z).analyticOrderAt_eq_zero.mpr hLne).symm
  -- Local quotient Hreg near every point of K = {1/2 + t*I | t ∈ [-T, T]}
  let Kseg : Set ℂ := (fun t : ℝ => (1 / 2 : ℂ) + (t : ℂ) * 𝒜) '' Set.Icc (-T) T
  have hHreg_loc : ∀ z0 ∈ Kseg, ∃ U : Set ℂ, IsOpen U ∧ z0 ∈ U ∧
      ∃ q : ℂ → ℂ, DifferentiableOn ℂ q U ∧ ∀ z ∈ U, q z ≠ 0 ∧ Mfun z = QZ z * q z := by
    rintro z0 ⟨t, ht, rfl⟩
    set z0 : ℂ := 1 / 2 + (t : ℂ) * 𝒜
    have hord_eq := hQZ_ord t ht
    have hfinL := hMfun_ord_ne_top z0
    have hfinQ : analyticOrderAt QZ z0 ≠ ⊤ := hord_eq ▸ hfinL
    obtain ⟨f, hf_an, hfz, hfeq⟩ := (hM_diff.analyticAt z0).analyticOrderAt_ne_top.mp hfinL
    obtain ⟨g, hg_an, hgz, hgeq⟩ := (hQZ_diff.analyticAt z0).analyticOrderAt_ne_top.mp hfinQ
    have hneq_ord : analyticOrderNatAt QZ z0 = analyticOrderNatAt Mfun z0 := by
      have h1 := 𝓉 hfinQ
      have h2 := 𝓉 hfinL
      rw [hord_eq] at h1
      exact 𝖉 (h1.trans h2.symm)
    let q : ℂ → ℂ := fun z => f z / g z
    have hq_an : AnalyticAt ℂ q z0 := hf_an.div hg_an hgz
    have hq_ev : ∀ᶠ z in 𝓝 z0, DifferentiableAt ℂ q z ∧ q z ≠ 0 ∧ Mfun z = QZ z * q z := by
      filter_upwards [hq_an.eventually_analyticAt, hq_an.continuousAt.eventually_ne (div_ne_zero hfz hgz),
        hg_an.continuousAt.eventually_ne hgz, hfeq, hgeq] with z hqa hqnz hgnz hfz' hgz'
      refine ⟨hqa.differentiableAt, hqnz, ?_⟩
      rw [hfz', hgz', hneq_ord, smul_eq_mul, smul_eq_mul]
      dsimp [q]; field_simp [hgnz]
    obtain ⟨U, hUsub, hUopen, hz0U⟩ := eventually_nhds_iff.mp hq_ev
    exact ⟨U, hUopen, hz0U, q, fun z hz => (hUsub z hz).1.differentiableWithinAt,
      fun z hz => ⟨(hUsub z hz).2.1, (hUsub z hz).2.2⟩⟩
  -- Build global open neighborhood of Kseg and Hreg on it
  have hHreg_global : ∃ U : Set ℂ, IsOpen U ∧ Kseg ⊆ U ∧
      ∃ Hreg : ℂ → ℂ, DifferentiableOn ℂ Hreg U ∧ ∀ z ∈ U, Hreg z ≠ 0 ∧ Mfun z = QZ z * Hreg z := by
    have hU_each : ∀ z0 : Kseg, ∃ U : Set ℂ, IsOpen U ∧ (z0 : ℂ) ∈ U ∧
        ∃ q : ℂ → ℂ, DifferentiableOn ℂ q U ∧ ∀ z ∈ U, q z ≠ 0 ∧ Mfun z = QZ z * q z :=
      fun z0 => hHreg_loc z0.1 z0.2
    let Uc : Kseg → Set ℂ := fun z0 => (hU_each z0).choose
    let qc : Kseg → ℂ → ℂ := fun z0 => (hU_each z0).choose_spec.2.2.choose
    let U : Set ℂ := ⋃ z0 : Kseg, Uc z0
    have hUopen : IsOpen U := isOpen_iUnion fun z0 => (hU_each z0).choose_spec.1
    have hKsub : Kseg ⊆ U := fun z hz => 𝓫.mpr ⟨⟨z, hz⟩, (hU_each ⟨z, hz⟩).choose_spec.2.1⟩
    have hQ_nz_ev : ∀ z : ℂ, ∀ᶠ w in 𝓝[≠] z, QZ w ≠ 0 := by
      intro z
      have hanQ : AnalyticOnNhd ℂ QZ 𝔎 := hQZ_diff.differentiableOn.analyticOnNhd isOpen_univ
      by_contra hnot
      have hfreq : ∃ᶠ w in 𝓝[≠] z, QZ w = 0 := by simpa [𝔲] using hnot
      have h0 := hanQ.eqOn_zero_of_preconnected_of_frequently_eq_zero isPreconnected_univ
        (𝓁 z) hfreq (𝓁 (2                       : ℂ))
      have hQZ2 : QZ (2 : ℂ) ≠ 0 := 𝔐.mpr fun g _ => pow_ne_zero _ (by
        intro h; have := congrArg 𝓃 h; simp at this; norm_num at this)
      exact hQZ2 h0
    have hagree : ∀ (a b : Kseg) (z : ℂ), z ∈ Uc a → z ∈ Uc b → qc a z = qc b z := by
      intro a b z hza hzb
      have hUa := (hU_each a).choose_spec.1
      have hUb := (hU_each b).choose_spec.1
      have hqa := (hU_each a).choose_spec.2.2.choose_spec
      have hqb := (hU_each b).choose_spec.2.2.choose_spec
      have hev : ∀ᶠ w in 𝓝[≠] z, qc a w = qc b w := by
        filter_upwards [nhdsWithin_le_nhds ((hUa.inter hUb).mem_nhds ⟨hza, hzb⟩), hQ_nz_ev z] with w hw hQw
        exact mul_left_cancel₀ hQw ((hqa.2 w hw.1).2.symm.trans (hqb.2 w hw.2).2)
      have hca : ContinuousAt (qc a) z := (hqa.1.differentiableAt (hUa.mem_nhds hza)).continuousAt
      have hcb : ContinuousAt (qc b) z := (hqb.1.differentiableAt (hUb.mem_nhds hzb)).continuousAt
      exact tendsto_nhds_unique (hca.tendsto.mono_left nhdsWithin_le_nhds)
        ((hcb.tendsto.mono_left nhdsWithin_le_nhds).congr' (hev.mono fun _ h => h.symm))
    let Hreg : ℂ → ℂ := fun z => if hz : z ∈ U then qc (𝓫.mp hz).choose z else 1
    have hHreg_eq : ∀ (a : Kseg) (z : ℂ), z ∈ Uc a → Hreg z = qc a z := by
      intro a z hza
      have hzU : z ∈ U := 𝓫.mpr ⟨a, hza⟩
      simp only [Hreg, dif_pos hzU]
      exact hagree _ a z (𝓫.mp hzU).choose_spec hza
    refine ⟨U, hUopen, hKsub, Hreg, ?_, ?_⟩
    · intro z hz
      obtain ⟨a, hza⟩ := 𝓫.mp hz
      have hUa := (hU_each a).choose_spec.1
      have hqa := (hU_each a).choose_spec.2.2.choose_spec.1
      exact ((hqa.differentiableAt (hUa.mem_nhds hza)).congr_of_eventuallyEq
        (𝒩 (hUa.mem_nhds hza) (hHreg_eq a))).differentiableWithinAt
    · intro z hz
      obtain ⟨a, hza⟩ := 𝓫.mp hz
      rw [hHreg_eq a z hza]
      exact (hU_each a).choose_spec.2.2.choose_spec.2 z hza
  obtain ⟨Ureg, hUreg_open, hKseg_sub, Hreg, hHreg_diff, hHreg_spec⟩ := hHreg_global
  have hKseg_comp : IsCompact Kseg := isCompact_Icc.image (by fun_prop)
  obtain ⟨r_th, hr_th_pos, hthick_sub⟩ :=
    hKseg_comp.exists_thickening_subset_open hUreg_open hKseg_sub
  let δ : ℝ := min (1 / 4) (r_th / 2)
  have hδpos : 0 < δ := lt_min (by norm_num) (by linarith)
  have hδ_le : δ ≤ 1 / 4 := min_le_left _ _
  let Rect : Set ℂ := {s : ℂ | 1 / 2 - δ < s.re ∧ s.re < 1 / 2 + δ ∧ -(T + δ) < s.im ∧ s.im < T + δ}
  have hRect_sub : Rect ⊆ Ureg := by
    intro s hs
    refine hthick_sub ?_
    rw [Metric.mem_thickening_iff]
    let t0 : ℝ := max (-T) (min T s.im)
    have ht0 : t0 ∈ Set.Icc (-T) T := ⟨le_max_left _ _, max_le (by linarith) (min_le_left _ _)⟩
    refine ⟨1 / 2 + (t0 : ℂ) * 𝒜, ⟨t0, ht0, rfl⟩, ?_⟩
    have him : |s.im - t0| < δ := by
      dsimp [t0]
      rcases le_or_gt s.im (-T) with h1 | h1
      · rw [min_eq_right (by linarith), max_eq_left h1, abs_of_nonpos (by linarith)]; linarith [hs.2.2.1]
      · rcases le_or_gt s.im T with h2 | h2
        · rw [min_eq_right h2, max_eq_right h1.le, sub_self, abs_zero]; exact hδpos
        · rw [min_eq_left h2.le, max_eq_right (by linarith), abs_of_pos (by linarith)]; linarith [hs.2.2.2]
    have hre : |s.re - 1 / 2| < δ := abs_lt.mpr ⟨by linarith [hs.1], by linarith [hs.2.1]⟩
    have hdist : dist s (1 / 2 + (t0 : ℂ) * 𝒜) ≤ |s.re - 1 / 2| + |s.im - t0| := by
      rw [dist_eq_norm]
      have hdecomp : s - (1 / 2 + (t0 : ℂ) * 𝒜) =
          ((s.re - 1 / 2 : ℝ) : ℂ) + ((s.im - t0 : ℝ) : ℂ) * 𝒜 := 𝔋 (by simp) (by simp)
      rw [hdecomp]
      calc
        ‖((s.re - 1 / 2 : ℝ) : ℂ) + ((s.im - t0 : ℝ) : ℂ) * 𝒜‖
            ≤ ‖((s.re - 1 / 2 : ℝ) : ℂ)‖ + ‖((s.im - t0 : ℝ) : ℂ) * 𝒜‖ := norm_add_le _ _
        _ = |s.re - 1 / 2| + |s.im - t0| := by
              rw [𝒡, 𝒬, norm_mul, 𝓭, mul_one, 𝒡, 𝒬]
    have hδr : 2 * δ ≤ r_th := by have := min_le_right (1 / 4 : ℝ) (r_th / 2); linarith
    linarith
  have hRect_eq : Rect = {s : ℂ | 1 / 2 - δ < s.re} ∩ {s : ℂ | s.re < 1 / 2 + δ} ∩
      ({s : ℂ | -(T + δ) < s.im} ∩ {s : ℂ | s.im < T + δ}) := by ext s; simp [Rect]; tauto
  have hRect_open : IsOpen Rect := by
    rw [hRect_eq]
    exact ((continuous_re.isOpen_preimage _ isOpen_Ioi).inter
      (continuous_re.isOpen_preimage _ isOpen_Iio)).inter
      ((continuous_im.isOpen_preimage _ isOpen_Ioi).inter
        (continuous_im.isOpen_preimage _ isOpen_Iio))
  have hRect_conv : Convex ℝ Rect := by
    rw [hRect_eq]
    exact ((convex_halfSpace_re_gt _).inter (convex_halfSpace_re_lt _)).inter
      ((convex_halfSpace_im_gt _).inter (convex_halfSpace_im_lt _))
  have hRect_half_mem : (1 / 2 : ℂ) ∈ Rect := by
    refine ⟨by simp; linarith, by simp; linarith, by simp; linarith, by simp; linarith⟩
  have hHreg_half_ne : Hreg (1 / 2 : ℂ) ≠ 0 := (hHreg_spec _ (hRect_sub hRect_half_mem)).1
  obtain ⟨logH, _, hlogH_deriv, _⟩ := exists_holomorphic_log_on_convex hRect_open hRect_conv
    hRect_half_mem (hHreg_diff.mono hRect_sub) (fun z hz => (hHreg_spec z (hRect_sub hz)).1)
    (𝓌 (Hreg (1 / 2 : ℂ))) (𝕓 hHreg_half_ne)
  -- Express logMfun and -Mfun'/(s*Mfun) on Rect ∩ Hhalf
  have hM_RH_open : IsOpen (Rect ∩ Hhalf) := hRect_open.inter hH_open
  have hM_RH_conv : Convex ℝ (Rect ∩ Hhalf) := hRect_conv.inter hH_conv
  have hpt_mem : ((1 / 2 + δ / 2 : ℝ) : ℂ) ∈ Rect ∩ Hhalf := by
    refine ⟨⟨by simp; linarith, by simp; linarith, by simp; linarith, by simp; linarith⟩,
      show 1 / 2 < (((1 / 2 + δ / 2 : ℝ) : ℂ)).re by simp; linarith⟩
  have hlogDeriv_split : ∀ s ∈ Rect ∩ Hhalf,
      deriv Mfun s / Mfun s =
        (∑ g ∈ SZ, (mult g : ℂ) / (s - (1 / 2 + (g : ℂ) * 𝒜))) +
        deriv Hreg s / Hreg s := by
    intro s hs
    have hsU := hRect_sub hs.1
    have hsH : 1 / 2 < s.re := hs.2
    have hHne : Hreg s ≠ 0 := (hHreg_spec s hsU).1
    have hfac_ne : ∀ g ∈ SZ, s - (1 / 2 + (g : ℂ) * 𝒜) ≠ 0 := fun g _ h0 => by
      have := congrArg 𝓃 h0; simp at this; linarith
    have hQne : QZ s ≠ 0 := 𝔐.mpr fun g hg => pow_ne_zero _ (hfac_ne g hg)
    have hL_eq_ev : Mfun =ᶠ[𝓝 s] fun w => QZ w * Hreg w := 𝒩 (hUreg_open.mem_nhds hsU) fun w hw => (hHreg_spec w hw).2
    have hderiv_L : deriv Mfun s = deriv QZ s * Hreg s + QZ s * deriv Hreg s := by
      rw [hL_eq_ev.deriv_eq,
        deriv_fun_mul (hQZ_diff s) (hHreg_diff.differentiableAt (hUreg_open.mem_nhds hsU))]
    rw [hderiv_L, (hHreg_spec s hsU).2, add_div, mul_div_mul_right _ _ hHne,
      mul_div_mul_left _ _ hQne]
    congr 1
    rw [logDeriv_finset_prod SZ (fun g w => (w - (1 / 2 + (g : ℂ) * 𝒜)) ^ mult g) s
      (fun g _ => (differentiableAt_id.sub (differentiableAt_const _)).pow _)
      (fun g hg => pow_ne_zero _ (hfac_ne g hg))]
    refine 𝓈 rfl fun g hg => ?_
    have hd : HasDerivAt (fun w : ℂ => (w - (1 / 2 + (g : ℂ) * 𝒜)) ^ mult g)
        ((mult g : ℂ) * (s - (1 / 2 + (g : ℂ) * 𝒜)) ^ (mult g - 1)) s := by
      simpa using ((hasDerivAt_id s).sub_const (1 / 2 + (g : ℂ) * 𝒜)).fun_pow (mult g)
    rw [hd.deriv]
    rcases Nat.eq_zero_or_pos (mult g) with hm0 | hmpos
    · simp [hm0]
    · have hne := hfac_ne g hg
      have hpow : (s - (1 / 2 + (g : ℂ) * 𝒜)) ^ mult g =
          (s - (1 / 2 + (g : ℂ) * 𝒜)) ^ (mult g - 1) * (s - (1 / 2 + (g : ℂ) * 𝒜)) := by
        rw [← pow_succ, 𝕉 hmpos]
      rw [hpow, ← div_div, mul_div_cancel_right₀ _ (pow_ne_zero (mult g - 1) hne)]
  -- Constant c0 relating logMfun to ∑ mult g * log(s - ρ_g) + logH on Rect ∩ Hhalf
  let logSum : ℂ → ℂ := fun s => ∑ g ∈ SZ, (mult g : ℂ) * 𝓌 (s - (1 / 2 + (g : ℂ) * 𝒜))
  let c0 : ℂ := logMfun ((1 / 2 + δ / 2 : ℝ) : ℂ) - (logSum ((1 / 2 + δ / 2 : ℝ) : ℂ) + logH ((1 / 2 + δ / 2 : ℝ) : ℂ))
  have hlogMfun_split : ∀ s ∈ Rect ∩ Hhalf, logMfun s = logSum s + logH s + c0 := by
    have hdiff0 : ∀ s ∈ Rect ∩ Hhalf,
        HasDerivAt (fun w => logMfun w - (logSum w + logH w)) 0 s := by
      intro s hs
      have hlogSum_d : HasDerivAt logSum
          (∑ g ∈ SZ, (mult g : ℂ) / (s - (1 / 2 + (g : ℂ) * 𝒜))) s := by
        have hsum := HasDerivAt.fun_sum (u := SZ)
          (A := fun g w => (mult g : ℂ) * 𝓌 (w - (1 / 2 + (g : ℂ) * 𝒜)))
          (A' := fun g => (mult g : ℂ) / (s - (1 / 2 + (g : ℂ) * 𝒜))) (x := s) fun g _ => by
            have hre_pos : 0 < (s - (1 / 2 + (g : ℂ) * 𝒜)).re := by
              have : 1 / 2 < s.re := hs.2; simp; linarith
            have hd := ((hasDerivAt_id s).sub_const (1 / 2 + (g : ℂ) * 𝒜)).clog (Or.inl hre_pos)
            simpa [div_eq_mul_inv] using hd.const_mul (mult g : ℂ)
        exact hsum
      have h1 := (hlogMfun_deriv s hs.2).sub (hlogSum_d.add (hlogH_deriv s hs.1))
      rw [hlogDeriv_split s hs, sub_self] at h1
      exact h1
    intro s hs
    have hconst := hM_RH_conv.is_const_of_fderivWithin_eq_zero
      (f := fun w => logMfun w - (logSum w + logH w))
      (fun w hw => (hdiff0 w hw).differentiableAt.differentiableWithinAt)
      (fun w hw => by rw [fderivWithin_of_isOpen hM_RH_open hw, (hdiff0 w hw).hasFDerivAt.fderiv]; simp)
      hs hpt_mem
    dsimp [c0]; linear_combination hconst
  -- Smooth remainder R1 on Rect
  let R1 : ℂ → ℂ := fun s =>
    -(∑ g ∈ SZ, (mult g : ℂ) / ((1 / 2 + (g : ℂ) * 𝒜) * s)) + deriv Hreg s / (s * Hreg s)
  have hR1_cont : ContinuousOn R1 Rect := by
    have hne0 : ∀ s ∈ Rect, s ≠ 0 := fun s hs h0 => by
      have := hs.1; rw [h0, zero_re] at this; linarith
    have hHdiff : DifferentiableOn ℂ Hreg Rect := hHreg_diff.mono hRect_sub
    have h1 : ContinuousOn (fun s => ∑ g ∈ SZ, (mult g : ℂ) / ((1 / 2 + (g : ℂ) * 𝒜) * s)) Rect :=
      continuousOn_finsetSum SZ fun g _ =>
        continuousOn_const.div (continuousOn_const.mul continuousOn_id) fun s hs =>
          mul_ne_zero (fun h => by have := congrArg 𝓃 h; simp at this) (hne0 s hs)
    have h2 : ContinuousOn (fun s => deriv Hreg s / (s * Hreg s)) Rect :=
      (hHdiff.deriv hRect_open).continuousOn.div
        (continuousOn_id.mul hHdiff.continuousOn) fun s hs =>
          mul_ne_zero (hne0 s hs) (hHreg_spec s (hRect_sub hs)).1
    exact h1.neg.add h2
  have hpos_logDeriv_split : ∀ s ∈ Rect ∩ Hhalf,
      deriv Mfun s / (s * Mfun s) =
        (∑ g ∈ SZ, ((mult g : ℂ) / (1 / 2 + (g : ℂ) * 𝒜)) *
          (1 / (s - (1 / 2 + (g : ℂ) * 𝒜)))) + R1 s := by
    intro s hs
    have hsne : s ≠ 0 := fun h0 => by have : 1 / 2 < s.re := hs.2; rw [h0, zero_re] at this; linarith
    have hLne := hM_RH s hs.2
    have hld := hlogDeriv_split s hs
    rw [show deriv Mfun s / (s * Mfun s) = (deriv Mfun s / Mfun s) / s by field_simp [hsne, hLne],
      hld, add_div, 𝔟]
    dsimp [R1]
    have hpf : ∑ g ∈ SZ, (mult g : ℂ) / (s - (1 / 2 + (g : ℂ) * 𝒜)) / s =
        (∑ g ∈ SZ, ((mult g : ℂ) / (1 / 2 + (g : ℂ) * 𝒜)) *
          (1 / (s - (1 / 2 + (g : ℂ) * 𝒜)))) -
        (∑ g ∈ SZ, (mult g : ℂ) / ((1 / 2 + (g : ℂ) * 𝒜) * s)) := by
      rw [← 𝔭]
      refine 𝓈 rfl fun g _ => ?_
      set ρ : ℂ := 1 / 2 + (g : ℂ) * 𝒜
      have hρ : ρ ≠ 0 := fun h => by have := congrArg 𝓃 h; simp [ρ] at this
      have hsub : s - ρ ≠ 0 := fun h => by
        have h1 : s.re - 1 / 2 = 0 := by simpa [ρ] using congrArg 𝓃 h
        have h2 : 1 / 2 < s.re := hs.2
        linarith
      field_simp [hρ, hsub, hsne]; ring
    rw [hpf]
    have hHne : Hreg s ≠ 0 := (hHreg_spec s (hRect_sub hs.1)).1
    have hdivH : deriv Hreg s / Hreg s / s = deriv Hreg s / (s * Hreg s) := by
      field_simp [hsne, hHne]
    rw [hdivH]; ring
  -- Step 6d: Fejer convolution at fixed x > u1 + 1 and ε ∈ (0, δ/2], then ε ↓ 0!
  let fBdry : ℝ → ℂ := fun t =>
    R1 (1 / 2 + (t : ℂ) * 𝒜) -
      ((∑ g ∈ SZ, (mult g : ℂ) * 𝓌 (((t - g : ℝ) : ℂ) * 𝒜)) +
        logH (1 / 2 + (t : ℂ) * 𝒜) + c0) / (1 / 2 + (t : ℂ) * 𝒜) ^ 2
  let C_fin : ℝ := (2 / (Real.pi * T)) * (u1 * u1 * (jExpConst * 𝒠 u1))
  have hmain_x : ∀ x : ℝ, u1 + 1 < x →
      0 ≤ (∑ g ∈ SZ, (((mult g : ℂ) / (1 / 2 + (g : ℂ) * 𝒜)) * 𝒝 ((g : ℂ) * (x : ℂ) * 𝒜) *
              ∫ v in Set.Iio x, 𝒝 (-((g : ℂ) * (v : ℂ) * 𝒜)) * (fejerK T v : ℂ))).re +
          (((1 / (2 * Real.pi) : ℝ) : ℂ) *
            ∫ t in (-T)..T, 𝒝 ((t : ℂ) * (x : ℂ) * 𝒜) *
              (((1 - |t| / T : ℝ) : ℂ) * fBdry t)).re +
          C_fin / (x - u1) ^ 2 +
          (B0 + 1) * (2 * fejerConst / Real.pi) := by
    intro x hx
    -- Evaluate the Fejer integral along the sequence ε n = δ / (2 * (n + 1)) → 0
    let eps : ℕ → ℝ := fun n => δ / (2 * ((n : ℝ) + 1))
    have heps_pos : ∀ n : ℕ, 0 < eps n := fun n => by dsimp [eps]; positivity
    have heps_le : ∀ n : ℕ, eps n ≤ δ / 2 := fun n => by
      dsimp [eps]
      refine div_le_div_of_nonneg_left hδpos.le (by positivity) ?_
      have : (1 : ℝ) ≤ (n : ℝ) + 1 := by linarith [𝒳 (α := ℝ) n]
      linarith
    have heps_tend : Tendsto eps atTop (𝓝 0) := by
      have h1 : Tendsto (fun n : ℕ => ((n : ℝ) + 1)) atTop atTop :=
        tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds
      have h2 := tendsto_const_nhds (x := δ / 2) |>.div_atTop h1
      refine h2.congr fun n => ?_
      dsimp [eps]; rw [div_div]
    have hrect_mem : ∀ (n : ℕ) (t : ℝ), t ∈ Set.Icc (-T) T →
        (1 / 2 + (eps n : ℂ) + (t : ℂ) * 𝒜) ∈ Rect ∩ Hhalf := fun n t ht => by
      have he1 := heps_pos n
      have he2 := heps_le n
      refine ⟨⟨by simp; linarith, by simp; linarith, by simp; linarith [ht.1], by simp; linarith [ht.2]⟩,
        show 1 / 2 < (1 / 2 + (eps n : ℂ) + (t : ℂ) * 𝒜).re by simp; linarith⟩
    -- For each n, 0 ≤ Re((1/(2π)) ∫_{-T}^T (1 - |t|/T) e^{itx} Phi(1/2 + eps n + it) dt)
    have hnonneg_n : ∀ n : ℕ,
        0 ≤ (∑ g ∈ SZ, (((mult g : ℂ) / (1 / 2 + (g : ℂ) * 𝒜)) *
                ∫ u in Set.Ioi (0 : ℝ), 𝒝 (-((eps n : ℂ) * (u : ℂ)) + (g : ℂ) * (u : ℂ) * 𝒜) *
                    (fejerK T (x - u) : ℂ))).re +
            (((1 / (2 * Real.pi) : ℝ) : ℂ) *
              ∫ t in (-T)..T, ((1 - |t| / T : ℝ) : ℂ) * 𝒝 ((t : ℂ) * (x : ℂ) * 𝒜) *
                (R1 (1 / 2 + (eps n : ℂ) + (t : ℂ) * 𝒜) -
                  logMfun (1 / 2 + (eps n : ℂ) + (t : ℂ) * 𝒜) /
                    (1 / 2 + (eps n : ℂ) + (t : ℂ) * 𝒜) ^ 2)).re +
            C_fin / (x - u1) ^ 2 +
            (B0 + 1) * (2 * fejerConst / Real.pi) := by
      intro n
      set e : ℝ := eps n
      have hepos : 0 < e := heps_pos n
      -- Helper Fubini lemma: for f integrable on Set.Ioi a,
      -- (1/(2π)) ∫_{-T}^T (1 - |t|/T) e^{itx} (∫_{Ioi a} f u e^{-itu} du) dt = ∫_{Ioi a} f u K_T(x - u) du
      have hfubini : ∀ (S : Set ℝ) (hSm : MeasurableSet S) (f : ℝ → ℂ),
          IntegrableOn f S →
          ((1 / (2 * Real.pi) : ℝ) : ℂ) *
            ∫ t in (-T)..T, ((1 - |t| / T : ℝ) : ℂ) * 𝒝 ((t : ℂ) * (x : ℂ) * 𝒜) *
              (∫ u in S, f u * 𝒝 (-((t : ℂ) * (u : ℂ) * 𝒜))) =
          ∫ u in S, f u * (fejerK T (x - u) : ℂ) := by
        intro S hSm f hf
        rw [intervalIntegral.integral_of_le (by linarith)]
        have hmul_in : ∀ t : ℝ,
            ((1 - |t| / T : ℝ) : ℂ) * 𝒝 ((t : ℂ) * (x : ℂ) * 𝒜) *
              (∫ u in S, f u * 𝒝 (-((t : ℂ) * (u : ℂ) * 𝒜))) =
            ∫ u in S, f u * (((1 - |t| / T : ℝ) : ℂ) * 𝒝 ((t : ℂ) * ((x - u : ℝ) : ℂ) * 𝒜)) := fun t => by
          rw [← integral_const_mul]
          refine setIntegral_congr_fun hSm fun u _ => ?_
          have : ((1 - |t| / T : ℝ) : ℂ) * 𝒝 ((t : ℂ) * (x : ℂ) * 𝒜) *
              (f u * 𝒝 (-((t : ℂ) * (u : ℂ) * 𝒜))) =
              f u * (((1 - |t| / T : ℝ) : ℂ) *
                (𝒝 ((t : ℂ) * (x : ℂ) * 𝒜) * 𝒝 (-((t : ℂ) * (u : ℂ) * 𝒜)))) := by ring
          rw [this, ← 𝒹]; congr 3; push_cast; ring
        simp_rw [hmul_in]
        have hprod_int : Integrable (𝔓 fun (t u : ℝ) =>
            f u * (((1 - |t| / T : ℝ) : ℂ) * 𝒝 ((t : ℂ) * ((x - u : ℝ) : ℂ) * 𝒜)))
            ((volume.restrict (Set.Ioc (-T) T)).prod (volume.restrict S)) := by
          have hmeas_prod : AEStronglyMeasurable
              (𝔓 fun (t u : ℝ) =>
                f u * (((1 - |t| / T : ℝ) : ℂ) * 𝒝 ((t : ℂ) * ((x - u : ℝ) : ℂ) * 𝒜)))
              ((volume.restrict (Set.Ioc (-T) T)).prod (volume.restrict S)) := by
            have h1 : AEStronglyMeasurable (fun p : ℝ × ℝ => f p.2)
                ((volume.restrict (Set.Ioc (-T) T)).prod (volume.restrict S)) :=
              hf.aestronglyMeasurable.comp_snd
            have h2 : Continuous (fun p : ℝ × ℝ =>
                ((1 - |p.1| / T : ℝ) : ℂ) * 𝒝 ((p.1 : ℂ) * ((x - p.2 : ℝ) : ℂ) * 𝒜)) := by
              fun_prop
            exact h1.mul h2.aestronglyMeasurable
          have hdom_prod : Integrable (𝔓 fun (_t u : ℝ) => ‖f u‖)
              ((volume.restrict (Set.Ioc (-T) T)).prod (volume.restrict S)) := by
            have hfin_Ioc : volume (Set.Ioc (-T) T) < ⊤ := measure_Ioc_lt_top
            have hc1 : IntegrableOn (fun _ : ℝ => (1 : ℝ)) (Set.Ioc (-T) T) volume :=
              integrableOn_const (hs := hfin_Ioc.ne)
            exact (hc1.mul_prod hf.norm).congr (𝒱 fun p => by simp [𝔓])
          refine hdom_prod.mono' hmeas_prod ?_
          have hae : ∀ᵐ t ∂(volume.restrict (Set.Ioc (-T) T)), t ∈ Set.Ioc (-T) T :=
            ae_restrict_mem measurableSet_Ioc
          have hfst : ∀ᵐ p : ℝ × ℝ ∂((volume.restrict (Set.Ioc (-T) T)).prod (volume.restrict S)),
              p.1 ∈ Set.Ioc (-T) T :=
            Measure.quasiMeasurePreserving_fst.ae hae
          filter_upwards [hfst] with p hp
          dsimp [𝔓]
          rw [norm_mul, norm_mul, 𝒡, 𝒬,
            show (p.1 : ℂ) * ((x - p.2 : ℝ) : ℂ) * 𝒜 = ((p.1 * (x - p.2) : ℝ) : ℂ) * 𝒜 by
              push_cast; ring, 𝒵, mul_one]
          have hwt : |1 - |p.1| / T| ≤ 1 := by
            have habs : |p.1| ≤ T := abs_le.mpr ⟨hp.1.le, hp.2⟩
            have hdiv : |p.1| / T ≤ 1 := (div_le_one hTpos).mpr habs
            rw [abs_of_nonneg (by linarith)]
            linarith [div_nonneg (abs_nonneg p.1) hTpos.le]
          exact mul_le_of_le_one_right (norm_nonneg _) hwt
        rw [integral_integral_swap hprod_int, ← integral_const_mul]
        refine setIntegral_congr_fun hSm fun u _ => ?_
        rw [integral_const_mul, ← mul_assoc, mul_comm (((1 / (2 * Real.pi) : ℝ) : ℂ)), mul_assoc]
        congr 1
        rw [← intervalIntegral.integral_of_le (by linarith)]
        exact fourier_tent_eq_fejerK hTpos (x - u)
      -- 1. LHS via Gfun is non-negative real!
      have hG_int_e : IntegrableOn (fun u : ℝ => (Gfun u : ℂ) * 𝒝 (-(((1 / 2 + e : ℝ) : ℂ) * (u : ℂ))))
          (Set.Ioi u1) := by
        refine (hG_int_half (1 / 2 + e) (by linarith)).mono'
          (((𝒣.measurable.comp hG_meas).mul (by fun_prop)).aestronglyMeasurable) ?_
        filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
        rw [norm_mul, 𝒡, 𝒢 (hG_nonneg u hu),
          ← 𝓋, ← 𝕳, ← 𝓓, 𝒡, 𝒢 (𝒰 _).le, neg_mul]
      have hLHS_fub := hfubini (Set.Ioi u1) measurableSet_Ioi
        (fun u => (Gfun u : ℂ) * 𝒝 (-(((1 / 2 + e : ℝ) : ℂ) * (u : ℂ)))) hG_int_e
      have hLHS_eq_Phi : ((1 / (2 * Real.pi) : ℝ) : ℂ) *
          ∫ t in (-T)..T, ((1 - |t| / T : ℝ) : ℂ) * 𝒝 ((t : ℂ) * (x : ℂ) * 𝒜) *
            Phi (1 / 2 + (e : ℂ) + (t : ℂ) * 𝒜) =
          ∫ u in Set.Ioi u1, (Gfun u : ℂ) * 𝒝 (-(((1 / 2 + e : ℝ) : ℂ) * (u : ℂ))) *
            (fejerK T (x - u) : ℂ) := by
        rw [← hLHS_fub]
        congr 1
        refine intervalIntegral.integral_congr fun t _ => ?_
        rw [hPhi_eq_G _ (show 1 / 2 < (1 / 2 + (e : ℂ) + (t : ℂ) * 𝒜).re by simp; linarith)]
        congr 1
        refine setIntegral_congr_fun measurableSet_Ioi fun u _ => ?_
        rw [mul_assoc, ← 𝒹]; congr 2; push_cast; ring
      have hLHS_re_nonneg : 0 ≤ (((1 / (2 * Real.pi) : ℝ) : ℂ) *
          ∫ t in (-T)..T, ((1 - |t| / T : ℝ) : ℂ) * 𝒝 ((t : ℂ) * (x : ℂ) * 𝒜) *
            Phi (1 / 2 + (e : ℂ) + (t : ℂ) * 𝒜)).re := by
        rw [hLHS_eq_Phi]
        have hint_real : IntegrableOn (fun u : ℝ => Gfun u * 𝒠 (-(1 / 2 + e) * u) * fejerK T (x - u))
            (Set.Ioi u1) := by
          refine ((hG_int_half (1 / 2 + e) (by linarith)).mul_const (T / (2 * Real.pi))).mono'
            (((hG_meas.mul (by fun_prop)).mul
              ((measurable_fejerK T).comp (measurable_const.sub measurable_id))).aestronglyMeasurable) ?_
          filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
          have hG0 := hG_nonneg u hu
          have hK0 := fejerK_nonneg hTpos (x - u)
          rw [𝒢 (by positivity)]
          exact mul_le_mul_of_nonneg_left (fejerK_le_const hTpos (x - u)) (by positivity)
        have hfn : (fun u : ℝ => (Gfun u : ℂ) * 𝒝 (-(((1 / 2 + e : ℝ) : ℂ) * (u : ℂ))) *
            (fejerK T (x - u) : ℂ)) =
            fun u : ℝ => ((Gfun u * 𝒠 (-(1 / 2 + e) * u) * fejerK T (x - u) : ℝ) : ℂ) := by
          ext u
          rw [𝓋, 𝓋, 𝓓]
          congr 3; push_cast; ring
        rw [hfn, integral_ofReal_eq hint_real, 𝓜]
        exact setIntegral_nonneg measurableSet_Ioi fun u hu =>
          mul_nonneg (mul_nonneg (hG_nonneg u hu) (𝒰 _).le) (fejerK_nonneg hTpos _)
      -- 2. Decompose Phi(1/2 + e + t*I) on [-T, T] into 4 pieces and integrate each
      let wt : ℝ → ℂ := fun t => ((1 - |t| / T : ℝ) : ℂ) * 𝒝 ((t : ℂ) * (x : ℂ) * 𝒜)
      have hwt_cont : Continuous wt := by dsimp [wt]; fun_prop
      have hpiece_eq : ∀ t ∈ 𝔄 (-T) T,
          wt t * Phi (1 / 2 + (e : ℂ) + (t : ℂ) * 𝒜) =
          (∑ g ∈ SZ, ((mult g : ℂ) / (1 / 2 + (g : ℂ) * 𝒜)) *
              (wt t * (1 / ((e : ℂ) + ((t - g : ℝ) : ℂ) * 𝒜)))) +
          wt t * (R1 (1 / 2 + (e : ℂ) + (t : ℂ) * 𝒜) -
              logMfun (1 / 2 + (e : ℂ) + (t : ℂ) * 𝒜) /
                (1 / 2 + (e : ℂ) + (t : ℂ) * 𝒜) ^ 2) +
          wt t * (∫ u in Set.Ioc (0 : ℝ) u1, ((u * jExp u : ℝ) : ℂ) * 𝒝 (-((1 / 2 + (e : ℂ) + (t : ℂ) * 𝒜) * (u : ℂ)))) +
          ((B0 + 1 : ℝ) : ℂ) * (wt t * (𝒝 (-(((e : ℂ) + (t : ℂ) * 𝒜) * (u1 : ℂ))) /
              ((e : ℂ) + (t : ℂ) * 𝒜))) := by
        intro t ht
        rw [𝓊 (by linarith)] at ht
        have hmem := hrect_mem n t ht
        dsimp [Phi]
        rw [hpos_logDeriv_split _ hmem]
        have hsub1 : (1 / 2 : ℂ) + (e : ℂ) + (t : ℂ) * 𝒜 - 1 / 2 =
            (e : ℂ) + (t : ℂ) * 𝒜 := by ring
        rw [hsub1]
        have hsum_mul : wt t * ∑ g ∈ SZ, ((mult g : ℂ) / (1 / 2 + (g : ℂ) * 𝒜)) *
              (1 / (1 / 2 + (e : ℂ) + (t : ℂ) * 𝒜 - (1 / 2 + (g : ℂ) * 𝒜))) =
            ∑ g ∈ SZ, ((mult g : ℂ) / (1 / 2 + (g : ℂ) * 𝒜)) *
              (wt t * (1 / ((e : ℂ) + ((t - g : ℝ) : ℂ) * 𝒜))) := by
          rw [𝓿]
          refine 𝓈 rfl fun g _ => ?_
          have hsubg : 1 / 2 + (e : ℂ) + (t : ℂ) * 𝒜 - (1 / 2 + (g : ℂ) * 𝒜) =
              (e : ℂ) + ((t - g : ℝ) : ℂ) * 𝒜 := by push_cast; ring
          rw [hsubg]; ring
        linear_combination hsum_mul
      -- Integrability of each piece on [-T, T] (all are continuous on [-T, T] since e > 0!)
      have hi_pole : ∀ g ∈ SZ, IntervalIntegrable
          (fun t : ℝ => wt t * (1 / ((e : ℂ) + ((t - g : ℝ) : ℂ) * 𝒜))) volume (-T) T := by
        intro g _
        refine Continuous.intervalIntegrable ?_ (-T) T
        refine hwt_cont.mul (continuous_const.div (by fun_prop) fun t => ?_)
        intro h0; have := congrArg 𝓃 h0; simp at this; linarith
      have hi_poles : IntervalIntegrable
          (fun t : ℝ => ∑ g ∈ SZ, ((mult g : ℂ) / (1 / 2 + (g : ℂ) * 𝒜)) *
            (wt t * (1 / ((e : ℂ) + ((t - g : ℝ) : ℂ) * 𝒜)))) volume (-T) T := by
        have hsum_eq : (fun t : ℝ => ∑ g ∈ SZ, ((mult g : ℂ) / (1 / 2 + (g : ℂ) * 𝒜)) *
            (wt t * (1 / ((e : ℂ) + ((t - g : ℝ) : ℂ) * 𝒜)))) =
            ∑ g ∈ SZ, fun t : ℝ => ((mult g : ℂ) / (1 / 2 + (g : ℂ) * 𝒜)) *
              (wt t * (1 / ((e : ℂ) + ((t - g : ℝ) : ℂ) * 𝒜))) := by
          ext t; simp
        rw [hsum_eq]
        exact IntervalIntegrable.sum SZ fun g hg => (hi_pole g hg).const_mul _
      have hi_smooth : IntervalIntegrable
          (fun t : ℝ => wt t * (R1 (1 / 2 + (e : ℂ) + (t : ℂ) * 𝒜) -
            logMfun (1 / 2 + (e : ℂ) + (t : ℂ) * 𝒜) /
              (1 / 2 + (e : ℂ) + (t : ℂ) * 𝒜) ^ 2)) volume (-T) T := by
        refine ContinuousOn.intervalIntegrable_of_Icc (by linarith) ?_
        have hmap : ContinuousOn (fun t : ℝ => (1 / 2 : ℂ) + (e : ℂ) + (t : ℂ) * 𝒜) (Set.Icc (-T) T) := by
          fun_prop
        have hR1c : ContinuousOn (fun t : ℝ => R1 (1 / 2 + (e : ℂ) + (t : ℂ) * 𝒜)) (Set.Icc (-T) T) :=
          hR1_cont.comp hmap fun t ht => (hrect_mem n t ht).1
        have hlogc : ContinuousOn (fun t : ℝ => logMfun (1 / 2 + (e : ℂ) + (t : ℂ) * 𝒜)) (Set.Icc (-T) T) :=
          hlogMfun_diff.continuousOn.comp hmap fun t ht => (hrect_mem n t ht).2
        refine hwt_cont.continuousOn.mul (hR1c.sub (hlogc.div (hmap.pow 2) fun t _ h0 => ?_))
        have := congrArg 𝓃 (eq_zero_of_pow_eq_zero h0); simp at this; linarith
      have hi_fin : IntervalIntegrable
          (fun t : ℝ => wt t * (∫ u in Set.Ioc (0 : ℝ) u1, ((u * jExp u : ℝ) : ℂ) * 𝒝 (-((1 / 2 + (e : ℂ) + (t : ℂ) * 𝒜) * (u : ℂ))))) volume (-T) T :=
        Continuous.intervalIntegrable
          (hwt_cont.mul (hint_fin_diff.continuous.comp (by fun_prop))) (-T) T
      have hi_11 : IntervalIntegrable
          (fun t : ℝ => ((B0 + 1 : ℝ) : ℂ) * (wt t * (𝒝 (-(((e : ℂ) + (t : ℂ) * 𝒜) * (u1 : ℂ))) /
            ((e : ℂ) + (t : ℂ) * 𝒜)))) volume (-T) T := by
        refine (Continuous.intervalIntegrable ?_ (-T) T).const_mul _
        refine hwt_cont.mul ((by fun_prop : Continuous fun t : ℝ => 𝒝 (-(((e : ℂ) + (t : ℂ) * 𝒜) * (u1 : ℂ)))).div (by fun_prop) fun t h0 => ?_)
        have := congrArg 𝓃 h0; simp at this; linarith
      -- Evaluate each piece by Fubini!
      have hpole_eval : ∀ g ∈ SZ,
          ((1 / (2 * Real.pi) : ℝ) : ℂ) *
            ∫ t in (-T)..T, wt t * (1 / ((e : ℂ) + ((t - g : ℝ) : ℂ) * 𝒜)) =
          ∫ u in Set.Ioi (0 : ℝ), 𝒝 (-((e : ℂ) * (u : ℂ)) + (g : ℂ) * (u : ℂ) * 𝒜) * (fejerK T (x - u) : ℂ) := by
        intro g _
        have hint_g : IntegrableOn
            (fun u : ℝ => 𝒝 (-((e : ℂ) * (u : ℂ)) + (g : ℂ) * (u : ℂ) * 𝒜))
            (Set.Ioi (0 : ℝ)) := by
          refine (integrableOn_exp_mul_Ioi (a := -e) (by linarith) 0).mono' (by fun_prop) ?_
          filter_upwards with u
          rw [𝒸]; simp [neg_mul]
        rw [← hfubini (Set.Ioi 0) measurableSet_Ioi _ hint_g]
        congr 1
        refine intervalIntegral.integral_congr fun t _ => ?_
        congr 1
        have heq_exp : (fun u : ℝ => 𝒝 (-((e : ℂ) * (u : ℂ)) + (g : ℂ) * (u : ℂ) * 𝒜) * 𝒝 (-((t : ℂ) * (u : ℂ) * 𝒜))) =
            fun u : ℝ => 𝒝 ((-((e : ℂ) + ((t - g : ℝ) : ℂ) * 𝒜)) * (u : ℂ)) := by
          ext u; rw [← 𝒹]; congr 1; push_cast; ring
        rw [heq_exp, integral_exp_mul_complex_Ioi (by simp; linarith) 0]
        simp only [𝓥, mul_zero, 𝔖]
        have hne : (e : ℂ) + ((t - g : ℝ) : ℂ) * 𝒜 ≠ 0 := fun h => by
          have := congrArg 𝓃 h; simp at this; linarith
        field_simp [hne]
      have hfin_eval : ‖((1 / (2 * Real.pi) : ℝ) : ℂ) *
          ∫ t in (-T)..T, wt t * (∫ u in Set.Ioc (0 : ℝ) u1, ((u * jExp u : ℝ) : ℂ) * 𝒝 (-((1 / 2 + (e : ℂ) + (t : ℂ) * 𝒜) * (u : ℂ))))‖ ≤
          C_fin / (x - u1) ^ 2 := by
        have hint_fin_e : IntegrableOn
            (fun u : ℝ => ((u * jExp u : ℝ) : ℂ) * 𝒝 (-(((1 / 2 + e : ℝ) : ℂ) * (u : ℂ))))
            (Set.Ioc 0 u1) := by
          refine (integrableOn_const (C := u1 * (jExpConst * 𝒠 u1)) (hs := measure_Ioc_lt_top.ne)).mono'
            (((𝒣.measurable.comp (measurable_id.mul measurable_jExp)).mul (by fun_prop)).aestronglyMeasurable) ?_
          filter_upwards [ae_restrict_mem measurableSet_Ioc] with u hu
          have hu0 : 0 ≤ u := hu.1.le
          rw [norm_mul, 𝒡, 𝒬, abs_mul, abs_of_nonneg hu0, 𝒸, neg_re, mul_re]
          simp only [𝓜, 𝕅, mul_zero, sub_zero]
          have hexp1 : 𝒠 (-((1 / 2 + e) * u)) ≤ 1 := 𝓲.mpr (by nlinarith)
          have hmul1 : u * |jExp u| ≤ u1 * (jExpConst * 𝒠 u1) :=
            mul_le_mul hu.2 ((abs_jExp_le u).trans (mul_le_mul_of_nonneg_left (𝒷.mpr hu.2) jExpConst_pos.le)) (abs_nonneg _) hu1_pos.le
          exact (mul_le_of_le_one_right (by positivity) hexp1).trans hmul1
        have hfub_fin := hfubini (Set.Ioc 0 u1) measurableSet_Ioc _ hint_fin_e
        have heq_f : ((1 / (2 * Real.pi) : ℝ) : ℂ) *
            ∫ t in (-T)..T, wt t * (∫ u in Set.Ioc (0 : ℝ) u1, ((u * jExp u : ℝ) : ℂ) * 𝒝 (-((1 / 2 + (e : ℂ) + (t : ℂ) * 𝒜) * (u : ℂ)))) =
            ∫ u in Set.Ioc (0 : ℝ) u1, ((u * jExp u : ℝ) : ℂ) * 𝒝 (-(((1 / 2 + e : ℝ) : ℂ) * (u : ℂ))) * (fejerK T (x - u) : ℂ) := by
          rw [← hfub_fin]
          congr 1
          refine intervalIntegral.integral_congr fun t _ => ?_
          congr 1
          refine setIntegral_congr_fun measurableSet_Ioc fun u _ => ?_
          rw [mul_assoc, ← 𝒹]; congr 2; push_cast; ring
        rw [heq_f]
        calc
          ‖∫ u in Set.Ioc (0 : ℝ) u1, ((u * jExp u : ℝ) : ℂ) * 𝒝 (-(((1 / 2 + e : ℝ) : ℂ) * (u : ℂ))) * (fejerK T (x - u) : ℂ)‖
              ≤ ∫ u in Set.Ioc (0 : ℝ) u1, ‖((u * jExp u : ℝ) : ℂ) * 𝒝 (-(((1 / 2 + e : ℝ) : ℂ) * (u : ℂ))) * (fejerK T (x - u) : ℂ)‖ :=
                norm_integral_le_integral_norm _
          _ ≤ ∫ _u in Set.Ioc (0 : ℝ) u1, (u1 * (jExpConst * 𝒠 u1)) * (2 / (Real.pi * T * (x - u1) ^ 2)) := by
                refine setIntegral_mono_on
                  ((hint_fin_e.norm.mul_const (T / (2 * Real.pi))).mono'
                    ((hint_fin_e.aestronglyMeasurable.mul
                      ((𝒣.measurable.comp
                        ((measurable_fejerK T).comp (measurable_const.sub measurable_id))).aestronglyMeasurable)).norm)
                    (by
                      filter_upwards with u
                      rw [norm_norm, norm_mul, 𝒡, 𝒢 (fejerK_nonneg hTpos _)]
                      exact mul_le_mul_of_nonneg_left (fejerK_le_const hTpos _) (norm_nonneg _)))
                  (integrableOn_const (hs := measure_Ioc_lt_top.ne)) measurableSet_Ioc fun u hu => ?_
                have hu0 : 0 ≤ u := hu.1.le
                have hxu : x - u1 ≤ x - u := by linarith [hu.2]
                have hxu_pos : 0 < x - u1 := by linarith
                rw [norm_mul, norm_mul, 𝒡, 𝒬, abs_mul,
                  abs_of_nonneg hu0, 𝒸, neg_re, mul_re, 𝒡, 𝒢 (fejerK_nonneg hTpos _)]
                simp only [𝓜, 𝕅, mul_zero, sub_zero]
                have hexp1 : 𝒠 (-((1 / 2 + e) * u)) ≤ 1 := 𝓲.mpr (by nlinarith)
                have hmul1 : u * |jExp u| * 𝒠 (-((1 / 2 + e) * u)) ≤ u1 * (jExpConst * 𝒠 u1) := by
                  have h0 := mul_le_mul hu.2 ((abs_jExp_le u).trans (mul_le_mul_of_nonneg_left (𝒷.mpr hu.2) jExpConst_pos.le))
                    (abs_nonneg _) hu1_pos.le
                  exact (mul_le_of_le_one_right (by positivity) hexp1).trans h0
                have hK_le : fejerK T (x - u) ≤ 2 / (Real.pi * T * (x - u1) ^ 2) :=
                  (fejerK_le_tail hTpos (by linarith)).trans
                    (div_le_div_of_nonneg_left (by norm_num) (by positivity)
                      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hxu_pos.le hxu 2) (by positivity)))
                have := jExpConst_pos; exact mul_le_mul hmul1 hK_le (fejerK_nonneg hTpos _) (by positivity)
          _ = C_fin / (x - u1) ^ 2 := by
                rw [setIntegral_const, smul_eq_mul, Measure.real_def, 𝔴, sub_zero, 𝓹 hu1_pos.le]
                dsimp [C_fin]; field_simp [𝒾.ne', hTpos.ne']
      have h11_eval : (((1 / (2 * Real.pi) : ℝ) : ℂ) *
          ∫ t in (-T)..T, ((B0 + 1 : ℝ) : ℂ) * (wt t *
            (𝒝 (-(((e : ℂ) + (t : ℂ) * 𝒜) * (u1 : ℂ))) /
              ((e : ℂ) + (t : ℂ) * 𝒜)))).re ≤
          (B0 + 1) * (2 * fejerConst / Real.pi) := by
        have hint_e : IntegrableOn (fun u : ℝ => 𝒝 (-((e : ℂ) * (u : ℂ)))) (Set.Ioi u1) := by
          refine (integrableOn_exp_mul_Ioi (a := -e) (by linarith) u1).mono' (by fun_prop) ?_
          filter_upwards with u; rw [𝒸]; simp [neg_mul]
        have hfub_11 := hfubini (Set.Ioi u1) measurableSet_Ioi _ hint_e
        have heq_11 : ((1 / (2 * Real.pi) : ℝ) : ℂ) *
            ∫ t in (-T)..T, ((B0 + 1 : ℝ) : ℂ) * (wt t *
              (𝒝 (-(((e : ℂ) + (t : ℂ) * 𝒜) * (u1 : ℂ))) /
                ((e : ℂ) + (t : ℂ) * 𝒜))) =
            ((B0 + 1 : ℝ) : ℂ) * ∫ u in Set.Ioi u1, 𝒝 (-((e : ℂ) * (u : ℂ))) * (fejerK T (x - u) : ℂ) := by
          rw [intervalIntegral.integral_const_mul, ← mul_assoc, mul_comm (((1 / (2 * Real.pi) : ℝ) : ℂ)),
            mul_assoc, ← hfub_11]
          congr 2
          refine intervalIntegral.integral_congr fun t _ => ?_
          congr 1
          have heq_exp : (fun u : ℝ => 𝒝 (-((e : ℂ) * (u : ℂ))) * 𝒝 (-((t : ℂ) * (u : ℂ) * 𝒜))) =
              fun u : ℝ => 𝒝 ((-((e : ℂ) + (t : ℂ) * 𝒜)) * (u : ℂ)) := by
            ext u; rw [← 𝒹]; congr 1; ring
          rw [heq_exp, integral_exp_mul_complex_Ioi (by simp; linarith) u1]
          have hne : (e : ℂ) + (t : ℂ) * 𝒜 ≠ 0 := fun h => by
            have := congrArg 𝓃 h; simp at this; linarith
          field_simp [hne]
        rw [heq_11]
        have hint_re11 : IntegrableOn (fun u : ℝ => 𝒠 (-e * u) * fejerK T (x - u)) (Set.Ioi u1) := by
          refine ((integrable_fejerK hTpos).comp_sub_left x).integrableOn.mono'
            ((𝓳.measurable.comp (measurable_const.mul measurable_id)).mul
              ((measurable_fejerK T).comp (measurable_const.sub measurable_id))).aestronglyMeasurable ?_
          filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
          have hu0 : 0 ≤ u := le_trans hu1_pos.le (𝒽.mp hu).le
          rw [𝒢 (mul_nonneg (𝒰 _).le (fejerK_nonneg hTpos _))]
          exact mul_le_of_le_one_left (fejerK_nonneg hTpos _) (𝓲.mpr (by nlinarith))
        have hfn : (fun u : ℝ => 𝒝 (-((e : ℂ) * (u : ℂ))) * (fejerK T (x - u) : ℂ)) =
            fun u : ℝ => ((𝒠 (-e * u) * fejerK T (x - u) : ℝ) : ℂ) := by
          ext u; rw [𝓋, 𝓓]; congr 2; push_cast; ring
        rw [hfn, integral_ofReal_eq hint_re11]
        have hre_val : (((B0 + 1 : ℝ) : ℂ) * ((∫ u in Set.Ioi u1, 𝒠 (-e * u) * fejerK T (x - u) : ℝ) : ℂ)).re =
            (B0 + 1) * ∫ u in Set.Ioi u1, 𝒠 (-e * u) * fejerK T (x - u) := by
          simp
        rw [hre_val]
        refine mul_le_mul_of_nonneg_left ?_ (by linarith)
        calc
          ∫ u in Set.Ioi u1, 𝒠 (-e * u) * fejerK T (x - u)
              ≤ ∫ u in Set.Ioi u1, fejerK T (x - u) := by
                refine setIntegral_mono_on hint_re11
                  ((integrable_fejerK hTpos).comp_sub_left x).integrableOn measurableSet_Ioi fun u hu => ?_
                have hu0 : 0 ≤ u := le_trans hu1_pos.le (𝒽.mp hu).le
                exact mul_le_of_le_one_left (fejerK_nonneg hTpos _) (𝓲.mpr (by nlinarith))
          _ ≤ ∫ u : ℝ, fejerK T (x - u) :=
                setIntegral_le_integral ((integrable_fejerK hTpos).comp_sub_left x)
                  (𝒱 fun u => fejerK_nonneg hTpos _)
          _ = ∫ v : ℝ, fejerK T v := integral_sub_left_eq_self (fejerK T) volume x
          _ = 2 * fejerConst / Real.pi := integral_fejerK hTpos
      -- Combine all 4 pieces!
      have hdecomp : ((1 / (2 * Real.pi) : ℝ) : ℂ) *
          (∫ t in (-T)..T, wt t * Phi (1 / 2 + (e : ℂ) + (t : ℂ) * 𝒜)) =
          (∑ g ∈ SZ, ((mult g : ℂ) / (1 / 2 + (g : ℂ) * 𝒜)) *
              (∫ u in Set.Ioi (0 : ℝ), 𝒝 (-((e : ℂ) * (u : ℂ)) + (g : ℂ) * (u : ℂ) * 𝒜) * (fejerK T (x - u) : ℂ))) +
          ((1 / (2 * Real.pi) : ℝ) : ℂ) *
            (∫ t in (-T)..T, wt t * (R1 (1 / 2 + (e : ℂ) + (t : ℂ) * 𝒜) -
              logMfun (1 / 2 + (e : ℂ) + (t : ℂ) * 𝒜) /
                (1 / 2 + (e : ℂ) + (t : ℂ) * 𝒜) ^ 2)) +
          ((1 / (2 * Real.pi) : ℝ) : ℂ) *
            (∫ t in (-T)..T, wt t * (∫ u in Set.Ioc (0 : ℝ) u1, ((u * jExp u : ℝ) : ℂ) * 𝒝 (-((1 / 2 + (e : ℂ) + (t : ℂ) * 𝒜) * (u : ℂ))))) +
          ((1 / (2 * Real.pi) : ℝ) : ℂ) *
            (∫ t in (-T)..T, ((B0 + 1 : ℝ) : ℂ) * (wt t *
              (𝒝 (-(((e : ℂ) + (t : ℂ) * 𝒜) * (u1 : ℂ))) /
                ((e : ℂ) + (t : ℂ) * 𝒜)))) := by
        rw [intervalIntegral.integral_congr hpiece_eq,
          intervalIntegral.integral_add ((hi_poles.add hi_smooth).add hi_fin) hi_11,
          intervalIntegral.integral_add (hi_poles.add hi_smooth) hi_fin,
          intervalIntegral.integral_add hi_poles hi_smooth,
          intervalIntegral.integral_finsetSum fun g hg => (hi_pole g hg).const_mul _]
        have hpoles_simp : ((1 / (2 * Real.pi) : ℝ) : ℂ) *
            (∑ g ∈ SZ, ∫ t in (-T)..T, ((mult g : ℂ) / (1 / 2 + (g : ℂ) * 𝒜)) *
              (wt t * (1 / ((e : ℂ) + ((t - g : ℝ) : ℂ) * 𝒜)))) =
            ∑ g ∈ SZ, ((mult g : ℂ) / (1 / 2 + (g : ℂ) * 𝒜)) *
              ∫ u in Set.Ioi (0 : ℝ), 𝒝 (-((e : ℂ) * (u : ℂ)) + (g : ℂ) * (u : ℂ) * 𝒜) *
                  (fejerK T (x - u) : ℂ) := by
          rw [𝓿]
          refine 𝓈 rfl fun g hg => ?_
          rw [intervalIntegral.integral_const_mul, ← mul_assoc,
            mul_comm (((1 / (2 * Real.pi) : ℝ) : ℂ)), mul_assoc, hpole_eval g hg]
        rw [mul_add, mul_add, mul_add, hpoles_simp]
      rw [hdecomp] at hLHS_re_nonneg
      simp only [𝖊] at hLHS_re_nonneg
      have hfin_re : (((1 / (2 * Real.pi) : ℝ) : ℂ) *
          ∫ t in (-T)..T, wt t * (∫ u in Set.Ioc (0 : ℝ) u1, ((u * jExp u : ℝ) : ℂ) * 𝒝 (-((1 / 2 + (e : ℂ) + (t : ℂ) * 𝒜) * (u : ℂ))))).re ≤
          C_fin / (x - u1) ^ 2 := by
        have h1 := (abs_le.mp (𝒪 (((1 / (2 * Real.pi) : ℝ) : ℂ) *
          ∫ t in (-T)..T, wt t * (∫ u in Set.Ioc (0 : ℝ) u1, ((u * jExp u : ℝ) : ℂ) * 𝒝 (-((1 / 2 + (e : ℂ) + (t : ℂ) * 𝒜) * (u : ℂ))))))).2
        linarith [hfin_eval]
      dsimp only [wt] at hLHS_re_nonneg hfin_re h11_eval
      linarith
    -- Now take n → ∞ (eps n → 0) by Dominated Convergence on both the pole integrals and the smooth+log integral!
    have htend_poles : Tendsto (fun n : ℕ =>
        (∑ g ∈ SZ, (((mult g : ℂ) / (1 / 2 + (g : ℂ) * 𝒜)) *
          ∫ u in Set.Ioi (0 : ℝ), 𝒝 (-((eps n : ℂ) * (u : ℂ)) + (g : ℂ) * (u : ℂ) * 𝒜) *
              (fejerK T (x - u) : ℂ))).re) atTop
        (𝓝 (∑ g ∈ SZ, (((mult g : ℂ) / (1 / 2 + (g : ℂ) * 𝒜)) * 𝒝 ((g : ℂ) * (x : ℂ) * 𝒜) *
          ∫ v in Set.Iio x, 𝒝 (-((g : ℂ) * (v : ℂ) * 𝒜)) * (fejerK T v : ℂ))).re) := by
      simp_rw [𝔶]
      refine tendsto_finsetSum SZ fun g _ => ?_
      have ht_int : Tendsto (fun n : ℕ => ∫ u in Set.Ioi (0 : ℝ), 𝒝 (-((eps n : ℂ) * (u : ℂ)) + (g : ℂ) * (u : ℂ) * 𝒜) *
              (fejerK T (x - u) : ℂ)) atTop
          (𝓝 (∫ u in Set.Ioi (0 : ℝ), 𝒝 ((g : ℂ) * (u : ℂ) * 𝒜) * (fejerK T (x - u) : ℂ))) := by
        refine tendsto_integral_of_dominated_convergence (fun u => fejerK T (x - u))
          (fun n => (by fun_prop : Continuous fun u : ℝ => 𝒝 (-((eps n : ℂ) * (u : ℂ)) + (g : ℂ) * (u : ℂ) * 𝒜)).aestronglyMeasurable.mul
            ((𝒣.measurable.comp
              ((measurable_fejerK T).comp (measurable_const.sub measurable_id))).aestronglyMeasurable))
          ((integrable_fejerK hTpos).comp_sub_left x).integrableOn
          (fun n => by
            filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
            have hu0 : 0 ≤ u := (𝒽.mp hu).le
            rw [norm_mul, 𝒸, 𝒡, 𝒢 (fejerK_nonneg hTpos _)]
            have hre : (-((eps n : ℂ) * (u : ℂ)) + (g : ℂ) * (u : ℂ) * 𝒜).re = -(eps n * u) := by
              simp
            rw [hre]
            exact mul_le_of_le_one_left (fejerK_nonneg hTpos _) (𝓲.mpr (by nlinarith [heps_pos n])))
          (by
            filter_upwards with u
            have h1 : Tendsto (fun n : ℕ => -((eps n : ℂ) * (u : ℂ)) + (g : ℂ) * (u : ℂ) * 𝒜)
                atTop (𝓝 ((g : ℂ) * (u : ℂ) * 𝒜)) := by
              have hc : Tendsto (fun n : ℕ => (eps n : ℂ)) atTop (𝓝 (0 : ℂ)) := by
                simpa only [𝔑, 𝓥] using
                  (𝒣.tendsto 0).comp heps_tend
              simpa using (hc.mul_const (u : ℂ)).neg.add_const ((g : ℂ) * (u : ℂ) * 𝒜)
            exact ((𝕢.tendsto _).comp h1).mul_const _)
      -- Change variable v = x - u in the limit integral
      have hchg : ∫ u in Set.Ioi (0 : ℝ), 𝒝 ((g : ℂ) * (u : ℂ) * 𝒜) * (fejerK T (x - u) : ℂ) = 𝒝 ((g : ℂ) * (x : ℂ) * 𝒜) *
            ∫ v in Set.Iio x, 𝒝 (-((g : ℂ) * (v : ℂ) * 𝒜)) * (fejerK T v : ℂ) := by
        rw [← integral_const_mul, ← integral_indicator measurableSet_Ioi,
          ← integral_indicator measurableSet_Iio]
        have hsub := integral_sub_left_eq_self
          (fun v : ℝ => 𝓼 (Set.Iio x)
            (fun w => 𝒝 ((g : ℂ) * (x : ℂ) * 𝒜) *
              (𝒝 (-((g : ℂ) * (w : ℂ) * 𝒜)) * (fejerK T w : ℂ))) v) volume x
        rw [← hsub]
        refine integral_congr_ae (𝒱 fun u => ?_)
        dsimp only
        by_cases hu : 0 < u
        · have hu' : u ∈ Set.Ioi (0 : ℝ) := hu
          have hxu' : x - u ∈ Set.Iio x := by change x - u < x; linarith
          rw [𝔛 hu', 𝔛 hxu', ← mul_assoc, ← 𝒹]
          congr 2; push_cast; ring
        · have hu' : u ∉ Set.Ioi (0 : ℝ) := hu
          have hxu' : x - u ∉ Set.Iio x := by change ¬ (x - u < x); linarith
          rw [𝕬 hu', 𝕬 hxu']
      rw [hchg] at ht_int
      have hmul := ht_int.const_mul ((mult g : ℂ) / (1 / 2 + (g : ℂ) * 𝒜))
      have hre_t := (𝓺.tendsto _).comp hmul
      simpa only [𝔑, mul_assoc] using hre_t
    have htend_smooth : Tendsto (fun n : ℕ =>
        (((1 / (2 * Real.pi) : ℝ) : ℂ) *
          ∫ t in (-T)..T, ((1 - |t| / T : ℝ) : ℂ) * 𝒝 ((t : ℂ) * (x : ℂ) * 𝒜) *
            (R1 (1 / 2 + (eps n : ℂ) + (t : ℂ) * 𝒜) -
              logMfun (1 / 2 + (eps n : ℂ) + (t : ℂ) * 𝒜) /
                (1 / 2 + (eps n : ℂ) + (t : ℂ) * 𝒜) ^ 2)).re) atTop
        (𝓝 ((((1 / (2 * Real.pi) : ℝ) : ℂ) *
          ∫ t in (-T)..T, 𝒝 ((t : ℂ) * (x : ℂ) * 𝒜) *
            (((1 - |t| / T : ℝ) : ℂ) * fBdry t)).re)) := by
      -- Uniform bound on compact box Kbox = [1/2, 1/2 + δ/2] × [-T, T] ⊆ Rect
      let Kbox : Set ℂ := (fun p : ℝ × ℝ => (1 / 2 + p.1 : ℂ) + (p.2 : ℂ) * 𝒜) ''
        (Set.Icc (0 : ℝ) (δ / 2) ×ˢ Set.Icc (-T) T)
      have hKbox_sub : Kbox ⊆ Rect := by
        rintro _ ⟨⟨a, t⟩, ⟨ha, ht⟩, rfl⟩
        refine ⟨by simp; linarith [ha.1], by simp; linarith [ha.2],
          by simp; linarith [ht.1], by simp; linarith [ht.2]⟩
      have hKbox_comp : IsCompact Kbox :=
        (isCompact_Icc.prod isCompact_Icc).image (by fun_prop)
      obtain ⟨MR1, hMR1⟩ := hKbox_comp.exists_bound_of_continuousOn (hR1_cont.mono hKbox_sub)
      have hlogH_diff : DifferentiableOn ℂ logH Rect :=
        fun z hz => (hlogH_deriv z hz).differentiableAt.differentiableWithinAt
      have hlogH_cont : ContinuousOn logH Rect := hlogH_diff.continuousOn
      obtain ⟨MlogH, hMlogH⟩ := hKbox_comp.exists_bound_of_continuousOn (hlogH_cont.mono hKbox_sub)
      let Mdom : ℝ := 2 * T + δ + 1
      have hMdom1 : 1 ≤ Mdom := by dsimp [Mdom]; linarith
      let bound_t : ℝ → ℝ := fun t =>
        max 0 MR1 + 4 * ((∑ g ∈ SZ, (mult g : ℝ) * (abs (𝒞 |t - g|) + 𝒞 (2 * Mdom) + Real.pi)) +
          max 0 MlogH + ‖c0‖)
      have hbound_int : IntegrableOn bound_t (Set.Ioc (-T) T) := by
        rw [← intervalIntegrable_iff_integrableOn_Ioc_of_le (by linarith)]
        have hsum_int : IntervalIntegrable
            (fun t : ℝ => ∑ g ∈ SZ, (mult g : ℝ) * (abs (𝒞 |t - g|) + 𝒞 (2 * Mdom) + Real.pi))
            volume (-T) T := by
          have hsum_eq : (fun t : ℝ => ∑ g ∈ SZ, (mult g : ℝ) * (abs (𝒞 |t - g|) + 𝒞 (2 * Mdom) + Real.pi)) =
              ∑ g ∈ SZ, fun t : ℝ => (mult g : ℝ) * (abs (𝒞 |t - g|) + 𝒞 (2 * Mdom) + Real.pi) := by
            ext t; simp
          rw [hsum_eq]
          refine IntervalIntegrable.sum SZ fun g _ => ?_
          exact (((intervalIntegrable_abs_log_abs_sub (-T) T g).add intervalIntegrable_const).add
            intervalIntegrable_const).const_mul (mult g : ℝ)
        exact intervalIntegrable_const.add (((hsum_int.add intervalIntegrable_const).add
          intervalIntegrable_const).const_mul 4)
      have ht_int : Tendsto (fun n : ℕ => ∫ t in Set.Ioc (-T) T,
            ((1 - |t| / T : ℝ) : ℂ) * 𝒝 ((t : ℂ) * (x : ℂ) * 𝒜) *
              (R1 (1 / 2 + (eps n : ℂ) + (t : ℂ) * 𝒜) -
                logMfun (1 / 2 + (eps n : ℂ) + (t : ℂ) * 𝒜) /
                  (1 / 2 + (eps n : ℂ) + (t : ℂ) * 𝒜) ^ 2)) atTop
          (𝓝 (∫ t in Set.Ioc (-T) T, 𝒝 ((t : ℂ) * (x : ℂ) * 𝒜) *
            (((1 - |t| / T : ℝ) : ℂ) * fBdry t))) := by
        refine tendsto_integral_of_dominated_convergence bound_t (fun n => ?_) hbound_int (fun n => ?_) ?_
        · have hmap : ContinuousOn (fun t : ℝ => (1 / 2 : ℂ) + (eps n : ℂ) + (t : ℂ) * 𝒜)
              (Set.Icc (-T) T) := by fun_prop
          have hc : ContinuousOn (fun t : ℝ =>
              ((1 - |t| / T : ℝ) : ℂ) * 𝒝 ((t : ℂ) * (x : ℂ) * 𝒜) *
                (R1 (1 / 2 + (eps n : ℂ) + (t : ℂ) * 𝒜) -
                  logMfun (1 / 2 + (eps n : ℂ) + (t : ℂ) * 𝒜) /
                    (1 / 2 + (eps n : ℂ) + (t : ℂ) * 𝒜) ^ 2)) (Set.Icc (-T) T) := by
            refine (Continuous.continuousOn (by fun_prop)).mul
              ((hR1_cont.comp hmap fun t ht => (hrect_mem n t ht).1).sub
                ((hlogMfun_diff.continuousOn.comp hmap fun t ht => (hrect_mem n t ht).2).div
                  (hmap.pow 2) fun t _ h0 => by
                    have := congrArg 𝓃 (eq_zero_of_pow_eq_zero h0); simp at this; linarith [heps_pos n]))
          exact (hc.mono 𝓛).aestronglyMeasurable measurableSet_Ioc
        · have hfin_ae : ∀ᵐ t ∂(volume.restrict (Set.Ioc (-T) T)), t ∉ (SZ : Set ℝ) := by
            rw [ae_iff]
            have hsub : {t : ℝ | ¬ t ∉ (SZ : Set ℝ)} ⊆ (SZ : Set ℝ) := fun t ht => by simpa using ht
            exact measure_mono_null hsub (SZ.finite_toSet.measure_zero _)
          filter_upwards [ae_restrict_mem measurableSet_Ioc, hfin_ae] with t ht hnotSZ
          have htIcc : t ∈ Set.Icc (-T) T := 𝓛 ht
          have hmem := hrect_mem n t htIcc
          have hmemK : (1 / 2 + (eps n : ℂ) + (t : ℂ) * 𝒜) ∈ Kbox :=
            ⟨(eps n, t), ⟨⟨(heps_pos n).le, heps_le n⟩, htIcc⟩, by push_cast; ring⟩
          rw [norm_mul, norm_mul, 𝒡, 𝒬,
            show (t : ℂ) * (x : ℂ) * 𝒜 = ((t * x : ℝ) : ℂ) * 𝒜 by push_cast; ring, 𝒵, mul_one]
          have hwt1 : |1 - |t| / T| ≤ 1 := by
            have habs : |t| ≤ T := abs_le.mpr htIcc
            have hdiv : |t| / T ≤ 1 := (div_le_one hTpos).mpr habs
            rw [abs_of_nonneg (by linarith)]
            linarith [div_nonneg (abs_nonneg t) hTpos.le]
          refine (mul_le_of_le_one_left (norm_nonneg _) hwt1).trans ?_
          refine (norm_sub_le _ _).trans (add_le_add
            ((hMR1 _ hmemK).trans (le_max_right _ _)) ?_)
          rw [norm_div, norm_pow]
          have hden : (1 / 2 : ℝ) ≤ ‖(1 / 2 : ℂ) + (eps n : ℂ) + (t : ℂ) * 𝒜‖ := by
            have h1 := 𝒪 ((1 / 2 : ℂ) + (eps n : ℂ) + (t : ℂ) * 𝒜)
            simp at h1; rw [abs_of_pos (by linarith [heps_pos n])] at h1; linarith [heps_pos n]
          have hden2 : (1 / 4 : ℝ) ≤ ‖(1 / 2 : ℂ) + (eps n : ℂ) + (t : ℂ) * 𝒜‖ ^ 2 := by
            nlinarith
          have hdiv4 : ‖logMfun (1 / 2 + (eps n : ℂ) + (t : ℂ) * 𝒜)‖ /
              ‖(1 / 2 : ℂ) + (eps n : ℂ) + (t : ℂ) * 𝒜‖ ^ 2 ≤
              4 * ‖logMfun (1 / 2 + (eps n : ℂ) + (t : ℂ) * 𝒜)‖ := by
            rw [div_le_iff₀ (by positivity)]
            nlinarith [norm_nonneg (logMfun (1 / 2 + (eps n : ℂ) + (t : ℂ) * 𝒜))]
          refine hdiv4.trans (mul_le_mul_of_nonneg_left ?_ (by norm_num))
          rw [hlogMfun_split _ hmem]
          refine (norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans (add_le_add ?_
            ((hMlogH _ hmemK).trans (le_max_right _ _)))) le_rfl)
          dsimp [logSum]
          refine (norm_sum_le SZ _).trans (𝓂 fun g hg => ?_)
          rw [norm_mul, 𝓙]
          refine mul_le_mul_of_nonneg_left ?_ (𝒳 _)
          have hsub : 1 / 2 + (eps n : ℂ) + (t : ℂ) * 𝒜 - (1 / 2 + (g : ℂ) * 𝒜) =
              (eps n : ℂ) + ((t - g : ℝ) : ℂ) * 𝒜 := by push_cast; ring
          rw [hsub]
          have htne : t - g ≠ 0 := fun h0 => hnotSZ (by rw [sub_eq_zero.mp h0]; exact hg)
          have htg_le : |t - g| ≤ Mdom := by
            have h1 : |t| ≤ T := abs_le.mpr htIcc
            have h2 : |g| ≤ T := ((hSZ_mem g).mp hg).1
            dsimp [Mdom]; linarith [abs_sub t g]
          have heM : eps n ≤ Mdom := by dsimp [Mdom]; linarith [heps_le n]
          -- Note: norm_complex_log_le_of_re_pos needs u ≠ 0 inside; prove directly here!
          set z : ℂ := (eps n : ℂ) + ((t - g : ℝ) : ℂ) * 𝒜
          have hzpos : 0 < ‖z‖ := by
            have h1 : |z.re| ≤ ‖z‖ := 𝒪 z
            have hzre : z.re = eps n := by simp [z]
            rw [hzre, abs_of_pos (heps_pos n)] at h1
            linarith [heps_pos n]
          have hz_ge : |t - g| ≤ ‖z‖ := by simpa [z] using ğ z
          have hz_le : ‖z‖ ≤ 2 * Mdom := by
            calc
              ‖z‖ ≤ ‖(eps n : ℂ)‖ + ‖((t - g : ℝ) : ℂ) * 𝒜‖ := norm_add_le _ _
              _ = eps n + |t - g| := by
                    rw [𝒡, 𝒢 (heps_pos n).le, norm_mul, 𝓭, mul_one, 𝒡, 𝒬]
              _ ≤ 2 * Mdom := by linarith
          have hlog_abs : |𝒞 ‖z‖| ≤ abs (𝒞 |t - g|) + 𝒞 (2 * Mdom) := by
            have hlog2M : 0 ≤ 𝒞 (2 * Mdom) := 𝒺 (by linarith)
            by_cases h1 : 1 ≤ ‖z‖
            · rw [abs_of_nonneg (𝒺 h1)]
              linarith [𝓍 hzpos hz_le, abs_nonneg (𝒞 |t - g|)]
            · push Not at h1
              rw [abs_of_nonpos (Real.log_nonpos hzpos.le h1.le)]
              have hle := 𝓍 (abs_pos.mpr htne) hz_ge
              linarith [neg_le_abs (𝒞 |t - g|)]
          have hdef : 𝓌 z = (𝒞 ‖z‖ : ℂ) + (𝕏 z : ℂ) * 𝒜 := 𝔋 (by simp [Ĕ]) (by simp [ĕ])
          rw [hdef]
          calc
            ‖(𝒞 ‖z‖ : ℂ) + (𝕏 z : ℂ) * 𝒜‖
                ≤ ‖(𝒞 ‖z‖ : ℂ)‖ + ‖(𝕏 z : ℂ) * 𝒜‖ := norm_add_le _ _
            _ = |𝒞 ‖z‖| + |𝕏 z| := by
                  rw [𝒡, 𝒬, norm_mul, 𝓭, mul_one, 𝒡, 𝒬]
            _ ≤ abs (𝒞 |t - g|) + 𝒞 (2 * Mdom) + Real.pi := by
                  linarith [Ġ z]
        · have hfin_ae : ∀ᵐ t ∂(volume.restrict (Set.Ioc (-T) T)), t ∉ (SZ : Set ℝ) := by
            rw [ae_iff]
            have hsub : {t : ℝ | ¬ t ∉ (SZ : Set ℝ)} ⊆ (SZ : Set ℝ) := fun t ht => by simpa using ht
            exact measure_mono_null hsub (SZ.finite_toSet.measure_zero _)
          filter_upwards [ae_restrict_mem measurableSet_Ioc, hfin_ae] with t ht hnotSZ
          have htIcc : t ∈ Set.Icc (-T) T := 𝓛 ht
          have hbase_mem : (1 / 2 + (t : ℂ) * 𝒜) ∈ Rect :=
            ⟨by simp; linarith, by simp; linarith, by simp; linarith [htIcc.1], by simp; linarith [htIcc.2]⟩
          have hz_tend : Tendsto (fun n : ℕ => (1 / 2 : ℂ) + (eps n : ℂ) + (t : ℂ) * 𝒜)
              atTop (𝓝 (1 / 2 + (t : ℂ) * 𝒜)) := by
            have hc : Tendsto (fun n : ℕ => (eps n : ℂ)) atTop (𝓝 (0 : ℂ)) := by
              simpa only [𝔑, 𝓥] using
                (𝒣.tendsto 0).comp heps_tend
            simpa using (hc.const_add (1 / 2 : ℂ)).add_const ((t : ℂ) * 𝒜)
          have hR1_tend : Tendsto (fun n : ℕ => R1 (1 / 2 + (eps n : ℂ) + (t : ℂ) * 𝒜))
              atTop (𝓝 (R1 (1 / 2 + (t : ℂ) * 𝒜))) :=
            (hR1_cont.continuousAt (hRect_open.mem_nhds hbase_mem)).tendsto.comp hz_tend
          have hlogH_tend : Tendsto (fun n : ℕ => logH (1 / 2 + (eps n : ℂ) + (t : ℂ) * 𝒜))
              atTop (𝓝 (logH (1 / 2 + (t : ℂ) * 𝒜))) :=
            (hlogH_cont.continuousAt (hRect_open.mem_nhds hbase_mem)).tendsto.comp hz_tend
          have hlogSum_tend : Tendsto (fun n : ℕ => logSum (1 / 2 + (eps n : ℂ) + (t : ℂ) * 𝒜))
              atTop (𝓝 (∑ g ∈ SZ, (mult g : ℂ) * 𝓌 (((t - g : ℝ) : ℂ) * 𝒜))) := by
            refine tendsto_finsetSum SZ fun g hg => ?_
            have htne : t - g ≠ 0 := fun h0 => hnotSZ (by rw [sub_eq_zero.mp h0]; exact hg)
            have hslit : (((t - g : ℝ) : ℂ) * 𝒜) ∈ Ă :=
              Or.inr (by simpa using htne)
            have harg_t : Tendsto (fun n : ℕ =>
                (1 / 2 : ℂ) + (eps n : ℂ) + (t : ℂ) * 𝒜 - (1 / 2 + (g : ℂ) * 𝒜))
                atTop (𝓝 (((t - g : ℝ) : ℂ) * 𝒜)) := by
              have hc : Tendsto (fun n : ℕ => (eps n : ℂ)) atTop (𝓝 (0 : ℂ)) := by
                simpa only [𝔑, 𝓥] using
                  (𝒣.tendsto 0).comp heps_tend
              have h0 : (0 : ℂ) + ((t - g : ℝ) : ℂ) * 𝒜 = ((t - g : ℝ) : ℂ) * 𝒜 := zero_add _
              rw [← h0]
              exact (hc.add_const (((t - g : ℝ) : ℂ) * 𝒜)).congr fun n => by push_cast; ring
            exact (((hasDerivAt_id (((t - g : ℝ) : ℂ) * 𝒜)).clog hslit).continuousAt.tendsto.comp harg_t).const_mul _
          have hlogMfun_tend : Tendsto (fun n : ℕ => logMfun (1 / 2 + (eps n : ℂ) + (t : ℂ) * 𝒜))
              atTop (𝓝 ((∑ g ∈ SZ, (mult g : ℂ) * 𝓌 (((t - g : ℝ) : ℂ) * 𝒜)) +
                logH (1 / 2 + (t : ℂ) * 𝒜) + c0)) := by
            refine ((hlogSum_tend.add hlogH_tend).add_const c0).congr fun n => ?_
            exact (hlogMfun_split _ (hrect_mem n t htIcc)).symm
          have hden_ne : (1 / 2 + (t : ℂ) * 𝒜) ^ 2 ≠ 0 := pow_ne_zero 2 (fun h => by
            have := congrArg 𝓃 h; simp at this)
          have htot := (hR1_tend.sub (hlogMfun_tend.div (hz_tend.pow 2) hden_ne)).const_mul
            (((1 - |t| / T : ℝ) : ℂ) * 𝒝 ((t : ℂ) * (x : ℂ) * 𝒜))
          refine htot.trans ?_
          dsimp [fBdry]; ring_nf; exact le_rfl
      simp_rw [intervalIntegral.integral_of_le (by linarith : -T ≤ T)]
      exact (𝓺.tendsto _).comp (ht_int.const_mul _)
    -- Apply ge_of_tendsto to pass to the limit n → ∞!
    have htend_rhs := ((htend_poles.add htend_smooth).add_const (C_fin / (x - u1) ^ 2)).add_const
      ((B0 + 1) * (2 * fejerConst / Real.pi))
    exact ge_of_tendsto htend_rhs (𝒱 hnonneg_n)
  -- Step 6e: Take x = k - 1/T → ∞!
  have hx_tend : Tendsto (fun k : ℕ => (k : ℝ) - 1 / T) atTop atTop := by
    have h1 : Tendsto (fun k : ℕ => (k : ℝ) + (-(1 / T))) atTop atTop :=
      tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds
    exact h1.congr fun k => by ring
  have hRL_tend : Tendsto (fun k : ℕ =>
      (((1 / (2 * Real.pi) : ℝ) : ℂ) *
        ∫ t in (-T)..T, 𝒝 ((t : ℂ) * (((k : ℝ) - 1 / T : ℝ) : ℂ) * 𝒜) *
          (((1 - |t| / T : ℝ) : ℂ) * fBdry t)).re) atTop (𝓝 0) := by
    have h1 := (tendsto_integral_exp_Icc hTpos (fun t => ((1 - |t| / T : ℝ) : ℂ) * fBdry t)).comp hx_tend
    have h2 := (𝓺.tendsto ((((1 / (2 * Real.pi) : ℝ) : ℂ) * 0))).comp
      (h1.const_mul (((1 / (2 * Real.pi) : ℝ) : ℂ)))
    simpa only [𝔑, mul_zero, 𝖂] using h2
  have hfin_tend : Tendsto (fun k : ℕ => C_fin / (((k : ℝ) - 1 / T) - u1) ^ 2) atTop (𝓝 0) := by
    have h1 : Tendsto (fun k : ℕ => (((k : ℝ) - 1 / T) - u1) ^ 2) atTop atTop := by
      have hlin : Tendsto (fun k : ℕ => ((k : ℝ) - 1 / T) - u1) atTop atTop := by
        have h0 := hx_tend.atTop_add (tendsto_const_nhds (x := -u1))
        exact h0.congr fun k => by ring
      exact (tendsto_pow_atTop (by norm_num : 2 ≠ 0)).comp hlin
    exact tendsto_const_nhds.div_atTop h1
  have htail_tend : Tendsto (fun k : ℕ =>
      (∑ g ∈ SZ, (((mult g : ℂ) / (1 / 2 + (g : ℂ) * 𝒜)) * 𝒝 ((g : ℂ) * (((k : ℝ) - 1 / T : ℝ) : ℂ) * 𝒜) *
        ∫ v in Set.Ici ((k : ℝ) - 1 / T), 𝒝 (-((g : ℂ) * (v : ℂ) * 𝒜)) * (fejerK T v : ℂ))).re) atTop (𝓝 0) := by
    have hsum0 : (0 : ℝ) = ∑ _g ∈ SZ, (0 : ℝ) := by simp
    rw [hsum0]
    simp_rw [𝔶]
    refine tendsto_finsetSum SZ fun g _ => ?_
    have hnorm0 : Tendsto (fun k : ℕ =>
        ‖((mult g : ℂ) / (1 / 2 + (g : ℂ) * 𝒜)) * 𝒝 ((g : ℂ) * (((k : ℝ) - 1 / T : ℝ) : ℂ) * 𝒜) *
          ∫ v in Set.Ici ((k : ℝ) - 1 / T), 𝒝 (-((g : ℂ) * (v : ℂ) * 𝒜)) * (fejerK T v : ℂ)‖) atTop (𝓝 0) := by
      refine squeeze_zero_norm' (a := fun k : ℕ =>
          ‖(mult g : ℂ) / (1 / 2 + (g : ℂ) * 𝒜)‖ * (2 / (Real.pi * T * ((k : ℝ) - 1 / T)))) ?_ ?_
      · refine 𝓰.mpr ⟨2, fun k hk => ?_⟩
        set x : ℝ := (k : ℝ) - 1 / T
        have hxpos : 0 < x := by
          have hk2 : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
          have h1T : 1 / T ≤ 1 / 2 := one_div_le_one_div_of_le (by norm_num) hT
          dsimp [x]; linarith
        rw [𝒢 (norm_nonneg _), norm_mul, norm_mul,
          show (g : ℂ) * (x : ℂ) * 𝒜 = ((g * x : ℝ) : ℂ) * 𝒜 by push_cast; ring, 𝒵, mul_one]
        refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
        rw [integral_Ici_eq_integral_Ioi]
        calc
          ‖∫ v in Set.Ioi x, 𝒝 (-((g : ℂ) * (v : ℂ) * 𝒜)) * (fejerK T v : ℂ)‖
              ≤ ∫ v in Set.Ioi x, ‖𝒝 (-((g : ℂ) * (v : ℂ) * 𝒜)) * (fejerK T v : ℂ)‖ :=
                norm_integral_le_integral_norm _
          _ ≤ ∫ v in Set.Ioi x, (2 / (Real.pi * T)) * v ^ (-2 : ℝ) := by
                refine setIntegral_mono_on
                  (((integrable_fejerK hTpos).integrableOn).mono'
                    (((by fun_prop : Continuous fun v : ℝ => 𝒝 (-((g : ℂ) * (v : ℂ) * 𝒜))).aestronglyMeasurable.mul
                      ((𝒣.measurable.comp (measurable_fejerK T)).aestronglyMeasurable)).norm)
                    (by
                      filter_upwards with v
                      rw [norm_norm, norm_mul,
                        show -((g : ℂ) * (v : ℂ) * 𝒜) = ((-(g * v) : ℝ) : ℂ) * 𝒜 by
                          push_cast; ring, 𝒵, one_mul, 𝒡, 𝒢 (fejerK_nonneg hTpos _)]))
                  ((integrableOn_Ioi_rpow_of_lt (by norm_num) hxpos).const_mul _) measurableSet_Ioi fun v hv => ?_
                have hvpos : 0 < v := hxpos.trans hv
                rw [norm_mul,
                  show -((g : ℂ) * (v : ℂ) * 𝒜) = ((-(g * v) : ℝ) : ℂ) * 𝒜 by
                    push_cast; ring, 𝒵, one_mul, 𝒡, 𝒢 (fejerK_nonneg hTpos _)]
                calc
                  fejerK T v ≤ 2 / (Real.pi * T * v ^ 2) := fejerK_le_tail hTpos hvpos.ne'
                  _ = (2 / (Real.pi * T)) * v ^ (-2 : ℝ) := by
                        rw [show (-2 : ℝ) = -((2 : ℕ) : ℝ) by norm_num, 𝔫 hvpos.le, 𝔩]; ring
          _ = 2 / (Real.pi * T * x) := by
                rw [integral_const_mul, integral_Ioi_rpow_of_lt (by norm_num) hxpos]
                rw [show (-2 : ℝ) + 1 = -1 by norm_num, ň]
                field_simp [𝒾.ne', hTpos.ne', hxpos.ne']
      · have hlin : Tendsto (fun k : ℕ => Real.pi * T * ((k : ℝ) - 1 / T)) atTop atTop :=
          hx_tend.const_mul_atTop (by positivity)
        simpa using (tendsto_const_nhds (x := (2 : ℝ)) |>.div_atTop hlin).const_mul
          ‖(mult g : ℂ) / (1 / 2 + (g : ℂ) * 𝒜)‖
    exact squeeze_zero_norm (fun k => 𝒪 _) hnorm0
  let errK : ℕ → ℝ := fun k =>
    -(∑ g ∈ SZ, (((mult g : ℂ) / (1 / 2 + (g : ℂ) * 𝒜)) * 𝒝 ((g : ℂ) * (((k : ℝ) - 1 / T : ℝ) : ℂ) * 𝒜) *
      ∫ v in Set.Ici ((k : ℝ) - 1 / T), 𝒝 (-((g : ℂ) * (v : ℂ) * 𝒜)) * (fejerK T v : ℂ))).re +
    (((1 / (2 * Real.pi) : ℝ) : ℂ) *
      ∫ t in (-T)..T, 𝒝 ((t : ℂ) * (((k : ℝ) - 1 / T : ℝ) : ℂ) * 𝒜) *
        (((1 - |t| / T : ℝ) : ℂ) * fBdry t)).re +
    C_fin / (((k : ℝ) - 1 / T) - u1) ^ 2
  have herr_tend : Tendsto errK atTop (𝓝 0) := by
    simpa [errK] using (htail_tend.neg.add hRL_tend).add hfin_tend
  have hC4_pos : 0 < 4 * fejerConst / Real.pi := by
    have := fejerConst_pos; positivity
  have hC2_pos : 0 < 2 * fejerConst / Real.pi := by
    have := fejerConst_pos; positivity
  have herr_small : ∀ᶠ k : ℕ in atTop, errK k ≤ 2 * fejerConst / Real.pi := by
    obtain ⟨N, hN⟩ := (Metric.tendsto_atTop.mp herr_tend) (2 * fejerConst / Real.pi) hC2_pos
    refine 𝓰.mpr ⟨N, fun k hk => ?_⟩
    have h1 := hN k hk
    rw [𝕎, sub_zero] at h1
    linarith [(abs_lt.mp h1).2]
  have hk_big : ∀ᶠ k : ℕ in atTop, u1 + 1 < (k : ℝ) - 1 / T := by
    refine 𝓰.mpr ⟨⌈u1 + 2⌉₊, fun k hk => ?_⟩
    have h1 : u1 + 2 ≤ (k : ℝ) := le_trans (𝓸 _) (by exact_mod_cast hk)
    have h1T : 1 / T ≤ 1 / 2 := one_div_le_one_div_of_le (by norm_num) hT
    linarith
  filter_upwards [herr_small, hk_big] with k hk_err hk_x
  set x : ℝ := (k : ℝ) - 1 / T
  have hineq := hmain_x x hk_x
  have hsplit_pole : (∑ g ∈ SZ, (((mult g : ℂ) / (1 / 2 + (g : ℂ) * 𝒜)) * 𝒝 ((g : ℂ) * (x : ℂ) * 𝒜) *
      ∫ v in Set.Iio x, 𝒝 (-((g : ℂ) * (v : ℂ) * 𝒜)) * (fejerK T v : ℂ))).re =
      (∑ g ∈ SZ, (((mult g : ℂ) / (1 / 2 + (g : ℂ) * 𝒜)) * 𝒝 ((g : ℂ) * (x : ℂ) * 𝒜) *
        (((2 * fejerConst / Real.pi) * (1 - |g| / T) : ℝ) : ℂ))).re -
      (∑ g ∈ SZ, (((mult g : ℂ) / (1 / 2 + (g : ℂ) * 𝒜)) * 𝒝 ((g : ℂ) * (x : ℂ) * 𝒜) *
        ∫ v in Set.Ici x, 𝒝 (-((g : ℂ) * (v : ℂ) * 𝒜)) * (fejerK T v : ℂ))).re := by
    simp_rw [𝔶]
    rw [← 𝔭]
    refine 𝓈 rfl fun g hg => ?_
    have hint_g : Integrable (fun v : ℝ => 𝒝 (-((g : ℂ) * (v : ℂ) * 𝒜)) * (fejerK T v : ℂ)) := by
      refine (integrable_fejerK hTpos).mono'
        ((by fun_prop : Continuous fun v : ℝ => 𝒝 (-((g : ℂ) * (v : ℂ) * 𝒜))).aestronglyMeasurable.mul
          (𝒣.measurable.comp (measurable_fejerK T)).aestronglyMeasurable) ?_
      filter_upwards with v
      rw [norm_mul,
        show -((g : ℂ) * (v : ℂ) * 𝒜) = ((-(g * v) : ℝ) : ℂ) * 𝒜 by push_cast; ring, 𝒵, one_mul, 𝒡, 𝒢 (fejerK_nonneg hTpos _)]
    have hadd : (∫ v in Set.Iio x, 𝒝 (-((g : ℂ) * (v : ℂ) * 𝒜)) * (fejerK T v : ℂ)) +
        (∫ v in Set.Ici x, 𝒝 (-((g : ℂ) * (v : ℂ) * 𝒜)) * (fejerK T v : ℂ)) =
        (((2 * fejerConst / Real.pi) * (1 - |g| / T) : ℝ) : ℂ) := by
      rw [← setIntegral_union (Set.Iio_disjoint_Ici le_rfl) measurableSet_Ici hint_g.integrableOn hint_g.integrableOn,
        Set.Iio_union_Ici, setIntegral_univ, integral_exp_mul_fejerK hTpos ((hSZ_mem g).mp hg).1]
    have hsub : ∫ v in Set.Iio x, 𝒝 (-((g : ℂ) * (v : ℂ) * 𝒜)) * (fejerK T v : ℂ) =
        (((2 * fejerConst / Real.pi) * (1 - |g| / T) : ℝ) : ℂ) -
        ∫ v in Set.Ici x, 𝒝 (-((g : ℂ) * (v : ℂ) * 𝒜)) * (fejerK T v : ℂ) := by
      linear_combination hadd
    rw [hsub, mul_sub, 𝓄]
  have hpair_sum : (∑ g ∈ SZ, (((mult g : ℂ) / (1 / 2 + (g : ℂ) * 𝒜)) * 𝒝 ((g : ℂ) * (x : ℂ) * 𝒜) *
      (((2 * fejerConst / Real.pi) * (1 - |g| / T) : ℝ) : ℂ))).re =
      -((4 * fejerConst / Real.pi) *
        ∑ g ∈ Z, let v := (((Circle.exp g : Circle) ^ k : Circle) : ℂ) * (Circle.exp (-g / T) : ℂ)
          ((analyticOrderAt Mfun (1 / 2 + (g : ℂ) * 𝒜)).toNat : ℝ) *
            ((1 - g / T) * (-(v.re / 2 + g * v.im)) / (1 / 4 + g ^ 2))) := by
    dsimp only [SZ]
    rw [𝔶, 𝖀 hZ_disj, Ĩ (fun a _ b _ h => neg_injective h),
      ← Ī, 𝓿, ← 𝔮]
    refine 𝓈 rfl fun g hg => ?_
    have hg0 : 0 < g := ((hZ_M g).mp hg).1
    have hv_eq : (((Circle.exp g : Circle) ^ k : Circle) : ℂ) * (Circle.exp (-g / T) : ℂ) = 𝒝 ((g : ℂ) * (x : ℂ) * 𝒜) := by
      have hpow_c : ∀ n : ℕ, (((Circle.exp g : Circle) ^ n : Circle) : ℂ) = ((Circle.exp g : ℂ)) ^ n := by
        intro n
        induction n with
        | zero => simp
        | succ m ih => rw [pow_succ, pow_succ, Circle.coe_mul, ih]
      rw [hpow_c k, Circle.coe_exp, Circle.coe_exp, ← 𝔚, ← 𝒹]
      congr 1; dsimp [x]; push_cast; ring
    have hterm_re : (((mult g : ℂ) / (1 / 2 + (g : ℂ) * 𝒜)) * 𝒝 ((g : ℂ) * (x : ℂ) * 𝒜) *
        (((2 * fejerConst / Real.pi) * (1 - |g| / T) : ℝ) : ℂ)).re =
        (2 * fejerConst / Real.pi) * ((mult g : ℝ) *
          ((1 - g / T) * ((𝒝 ((g : ℂ) * (x : ℂ) * 𝒜)).re / 2 +
            g * (𝒝 ((g : ℂ) * (x : ℂ) * 𝒜)).im) / (1 / 4 + g ^ 2))) := by
      rw [abs_of_pos hg0]
      have hdiv_eq : (1 : ℂ) / (1 / 2 + (g : ℂ) * 𝒜) =
          (((1 / 2 : ℝ) : ℂ) - (g : ℂ) * 𝒜) / (((1 / 4 + g ^ 2 : ℝ) : ℂ)) := by
        have h1 : (1 / 2 : ℂ) + (g : ℂ) * 𝒜 ≠ 0 := fun h => by
          have := congrArg 𝓃 h; simp at this
        have h2 : ((1 / 4 + g ^ 2 : ℝ) : ℂ) ≠ 0 := 𝒭.mpr (by positivity)
        rw [div_eq_div_iff h1 h2]
        push_cast
        linear_combination (g : ℂ) ^ 2 * 𝕡
      have hrew : ((mult g : ℂ) / (1 / 2 + (g : ℂ) * 𝒜)) * 𝒝 ((g : ℂ) * (x : ℂ) * 𝒜) *
          (((2 * fejerConst / Real.pi) * (1 - g / T) : ℝ) : ℂ) =
          (((2 * fejerConst / Real.pi) * (mult g : ℝ) * (1 - g / T) / (1 / 4 + g ^ 2) : ℝ) : ℂ) *
            ((((1 / 2 : ℝ) : ℂ) - (g : ℂ) * 𝒜) * 𝒝 ((g : ℂ) * (x : ℂ) * 𝒜)) := by
        rw [div_eq_mul_inv, (one_div (1 / 2 + (g : ℂ) * 𝒜)).symm, hdiv_eq]
        push_cast; ring
      rw [hrew, Ą]
      simp only [đ, 𝓄, 𝓜, Ē, ā, 𝕅, ġ, ģ]
      ring
    have hneg_re : (((mult (-g) : ℂ) / (1 / 2 + ((-g : ℝ) : ℂ) * 𝒜)) * 𝒝 (((-g : ℝ) : ℂ) * (x : ℂ) * 𝒜) *
        (((2 * fejerConst / Real.pi) * (1 - |-g| / T) : ℝ) : ℂ)).re =
        (((mult g : ℂ) / (1 / 2 + (g : ℂ) * 𝒜)) * 𝒝 ((g : ℂ) * (x : ℂ) * 𝒜) *
          (((2 * fejerConst / Real.pi) * (1 - |g| / T) : ℝ) : ℂ)).re := by
      have hconj : starRingEnd ℂ (((mult g : ℂ) / (1 / 2 + (g : ℂ) * 𝒜)) * 𝒝 ((g : ℂ) * (x : ℂ) * 𝒜) *
          (((2 * fejerConst / Real.pi) * (1 - |g| / T) : ℝ) : ℂ)) =
          ((mult (-g) : ℂ) / (1 / 2 + ((-g : ℝ) : ℂ) * 𝒜)) * 𝒝 (((-g : ℝ) : ℂ) * (x : ℂ) * 𝒜) *
          (((2 * fejerConst / Real.pi) * (1 - |-g| / T) : ℝ) : ℂ) := by
        rw [hmult_neg g, abs_neg]
        simp only [map_mul, map_div₀, map_natCast, map_add, map_one, map_ofNat, 𝓇, 𝓮, ← 𝔪]
        push_cast; ring
      rw [← hconj, ě]
    rw [hneg_re, hterm_re, hv_eq]
    dsimp [mult]; ring
  rw [hsplit_pole, hpair_sum] at hineq
  have hS_le : (4 * fejerConst / Real.pi) *
      (∑ g ∈ Z, let v := (((Circle.exp g : Circle) ^ k : Circle) : ℂ) * (Circle.exp (-g / T) : ℂ)
        ((analyticOrderAt Mfun (1 / 2 + (g : ℂ) * 𝒜)).toNat : ℝ) *
          ((1 - g / T) * (-(v.re / 2 + g * v.im)) / (1 / 4 + g ^ 2))) ≤
      (4 * fejerConst / Real.pi) * (B0 + 1) := by
    have h41 : (B0 + 1) * (2 * fejerConst / Real.pi) + 2 * fejerConst / Real.pi ≤
        (4 * fejerConst / Real.pi) * (B0 + 1) := by
      have := fejerConst_pos
      have := 𝒾
      have hle : (2 * B0 + 4) * (fejerConst / Real.pi) ≤ (4 * B0 + 4) * (fejerConst / Real.pi) :=
        mul_le_mul_of_nonneg_right (by linarith) (by positivity)
      have he1 : (B0 + 1) * (2 * fejerConst / Real.pi) + 2 * fejerConst / Real.pi =
          (2 * B0 + 4) * (fejerConst / Real.pi) := by ring
      have he2 : (4 * fejerConst / Real.pi) * (B0 + 1) = (4 * B0 + 4) * (fejerConst / Real.pi) := by ring
      linarith
    dsimp [errK] at hk_err
    linarith
  have hS_final := le_of_mul_le_mul_left hS_le hC4_pos
  refine le_trans ?_ hS_final
  refine le_of_eq (𝓈 rfl fun g _ => ?_)
  dsimp only
  rw [hM_ord]

/- ### Part D: Compact-group recurrence and final contradiction -/

lemma trig_bounds_upper {g T : ℝ} (hg : 0 < g) (hT : 0 < T) (hle : g ≤ T) :
    0 ≤ (1 - g / T) * (g * 𝓘 (g / T)) / (1 / 4 + g ^ 2) ∧
    (1 - g / T) * (𝒲 (g / T) / 2) / (1 / 4 + g ^ 2) ≤ (1 / 2) / (1 / 4 + g ^ 2) ∧
    (1 ≤ g → g ≤ T / 2 →
      1 / (8 * T) ≤ (1 - g / T) * (g * 𝓘 (g / T)) / (1 / 4 + g ^ 2)) := by
  have h0 : 0 ≤ g / T := div_nonneg hg.le hT.le
  have h1 : g / T ≤ 1 := (div_le_one hT).mpr hle
  have hp : g / T ≤ Real.pi / 2 := by linarith [𝔇]
  have hcos_le1 : 𝒲 (g / T) ≤ 1 := 𝔵 _
  have hcos_nn : 0 ≤ 𝒲 (g / T) :=
    Real.cos_nonneg_of_mem_Icc ⟨by linarith [𝒾], hp⟩
  have hsin : (g / T) / 2 ≤ 𝓘 (g / T) := by
    have hcoef : (1 : ℝ) / 2 ≤ 2 / Real.pi :=
      (le_div_iff₀ 𝒾).mpr (by linarith [Real.pi_lt_four])
    exact (show (g / T) / 2 ≤ 2 / Real.pi * (g / T) by
      nlinarith [mul_le_mul_of_nonneg_right hcoef h0]).trans (Real.mul_le_sin h0 hp)
  have hden : 0 < (1 : ℝ) / 4 + g ^ 2 := by positivity
  refine ⟨div_nonneg (mul_nonneg (by linarith) (mul_nonneg hg.le (by linarith))) hden.le, ?_, ?_⟩
  · refine div_le_div_of_nonneg_right ?_ hden.le
    have h1g : 1 - g / T ≤ 1 := by linarith
    have h1g_nn : 0 ≤ 1 - g / T := by linarith
    nlinarith
  · intro hg1 hhalf
    apply (le_div_iff₀ hden).mpr
    calc
      1 / (8 * T) * (1 / 4 + g ^ 2) ≤ (1 / 2) * (g * ((g / T) / 2)) := by
        field_simp
        nlinarith [sq_nonneg (g - 1)]
      _ ≤ (1 - g / T) * (g * 𝓘 (g / T)) := by
        apply mul_le_mul _ _ (by positivity) (by linarith)
        · have ht : g / T ≤ 1 / 2 := (div_le_iff₀ hT).mpr (by linarith)
          linarith
        · exact mul_le_mul_of_nonneg_left hsin hg.le


end SkewesH1Proof

private theorem skewes_R2_H1_orig :
    ∀ B X : ℝ, ∃ x ≥ max 2 X,
      Real.logIntegral x + B * (𝒥 x / 𝒞 x) <
        (∑ k ∈ 𝓷 0 ⌊x⌋₊, 𝒯 k / 𝒞 (k : ℝ)) := by
  classical
  intro B X
  by_contra hn
  let B0 : ℝ := max 1 B
  have hB0 : 1 ≤ B0 := le_max_left 1 B
  have hup : ∀ᶠ x : ℝ in ļ,
      SkewesH1Proof.piWeight x - Real.logIntegral x ≤ B0 * (𝒥 x / 𝒞 x) := by
    filter_upwards [Ļ (max 2 X)] with x hx
    have hle : SkewesH1Proof.piWeight x ≤ Real.logIntegral x + B * (𝒥 x / 𝒞 x) :=
      le_of_not_gt fun hgt => hn ⟨x, hx, hgt⟩
    have hx2 : (2 : ℝ) ≤ x := le_trans (le_max_left 2 X) hx
    have hfac_nn : 0 ≤ 𝒥 x / 𝒞 x :=
      div_nonneg (𝓚 x) (𝒺 (by linarith))
    have hB_le : B * (𝒥 x / 𝒞 x) ≤ B0 * (𝒥 x / 𝒞 x) :=
      mul_le_mul_of_nonneg_right (le_max_right 1 B) hfac_nn
    linarith
  have hRH := SkewesH1Proof.landau_zero_free_upper hB0 hup
  obtain ⟨C0, hC0_nn, hC0⟩ := SkewesH1Proof.sum_inv_sq_zeros_bounded
  let M : ℝ := 8 * (C0 / 2 + B0 + 10)
  have hM_pos : 0 < M := by dsimp [M]; linarith
  obtain ⟨T, Z, hT, hZ, hmass⟩ := SkewesH1Proof.critical_line_zero_count_param M hM_pos hRH
  have hTpos : 0 < T := by linarith
  let w (g : ℝ) : ℝ :=
    ((analyticOrderAt SkewesH1Proof.zetaReg (1 / 2 + (g : ℂ) * 𝒜)).toNat : ℝ)
  let C : Finset ℝ := Z.filter (fun g => 1 ≤ g ∧ g ≤ T / 2)
  let termPos (g : ℝ) : ℝ := (1 - g / T) * (g * 𝓘 (g / T)) / (1 / 4 + g ^ 2)
  let termNeg (g : ℝ) : ℝ := (1 - g / T) * (𝒲 (g / T) / 2) / (1 / 4 + g ^ 2)
  have hpos_lower : C0 / 2 + B0 + 10 < ∑ g ∈ Z, w g * termPos g := by
    have hbound : (∑ g ∈ C, w g) / (8 * T) ≤ ∑ g ∈ C, w g * termPos g := by
      rw [𝔟]
      refine 𝓂 fun g hg => ?_
      obtain ⟨hgZ, hg1, hg2⟩ := 𝒻.mp hg
      obtain ⟨hg0, hgle, _⟩ := (hZ g).mp hgZ
      have hh := (SkewesH1Proof.trig_bounds_upper hg0 hTpos hgle).2.2 hg1 hg2
      simpa only [termPos, div_eq_mul_inv, one_mul] using
        mul_le_mul_of_nonneg_left hh (show 0 ≤ w g by dsimp [w]; positivity)
    have hinc : ∑ g ∈ C, w g * termPos g ≤ ∑ g ∈ Z, w g * termPos g := by
      refine 𝓣 (𝕭 _ _) fun g hg _ => ?_
      obtain ⟨hg0, hgle, _⟩ := (hZ g).mp hg
      exact mul_nonneg (by dsimp [w]; positivity)
        (SkewesH1Proof.trig_bounds_upper hg0 hTpos hgle).1
    have hlt : C0 / 2 + B0 + 10 < (∑ g ∈ C, w g) / (8 * T) :=
      (lt_div_iff₀ (by positivity)).mpr (by dsimp [M, C, w] at hmass ⊢; linarith)
    exact lt_of_lt_of_le hlt (hbound.trans hinc)
  have hneg_upper : ∑ g ∈ Z, w g * termNeg g ≤ C0 / 2 := by
    calc
      ∑ g ∈ Z, w g * termNeg g
          ≤ ∑ g ∈ Z, w g * ((1 / 2) / (1 / 4 + g ^ 2)) := by
            refine 𝓂 fun g hg => ?_
            obtain ⟨hg0, hgle, _⟩ := (hZ g).mp hg
            exact mul_le_mul_of_nonneg_left
              (SkewesH1Proof.trig_bounds_upper hg0 hTpos hgle).2.1
              (by dsimp [w]; positivity)
      _ = (1 / 2) * ∑ g ∈ Z, w g / (1 / 4 + g ^ 2) := by
            rw [𝓿]
            refine 𝓈 rfl fun g _ => by ring
      _ ≤ (1 / 2) * C0 := mul_le_mul_of_nonneg_left (hC0 T Z hT hZ) (by norm_num)
      _ = C0 / 2 := by ring
  let phase (z : ℝ → Circle) : ℝ :=
    ∑ g ∈ Z, let v := (z g : ℂ) * (Circle.exp (-g / T) : ℂ)
      w g * ((1 - g / T) * (-(v.re / 2 + g * v.im)) / (1 / 4 + g ^ 2))
  have hc : Continuous phase := by dsimp only [phase]; fun_prop
  have atOne : B0 + 1 < phase 1 := by
    have heq : phase 1 = (∑ g ∈ Z, w g * termPos g) - (∑ g ∈ Z, w g * termNeg g) := by
      dsimp only [phase, termPos, termNeg]
      rw [← 𝔭]
      refine 𝓈 rfl fun g _ => ?_
      have hr : (Circle.exp (-g / T) : ℂ).re = 𝒲 (g / T) := by
        rw [Circle.coe_exp, Ė, neg_div, 𝔝]
      have hi : (Circle.exp (-g / T) : ℂ).im = -𝓘 (g / T) := by
        rw [Circle.coe_exp, ė, neg_div, 𝕍]
      simp only [Pi.one_apply, Circle.coe_one, one_mul, hr, hi]
      ring
    rw [heq]
    linarith
  let a (g : ℝ) : Circle := Circle.exp g
  have hrec := mapClusterPt_one_atTop_pow a
  have hnear : {z : ℝ → Circle | B0 + 1 < phase z} ∈ nhds 1 :=
    hc.continuousAt.eventually (lt_mem_nhds atOne)
  have often := (mapClusterPt_iff_frequently.mp hrec) _ hnear
  have tail := SkewesH1Proof.fejer_explicit_formula_upper hB0 hup hRH T Z hT hZ
  obtain ⟨k, hlo, hhi⟩ := (often.and_eventually tail).exists
  exact (not_lt_of_ge hhi) hlo


-- Adapted for step SkewesNumber.littlewood_pi_minus_li_infinite_sign_changes.R1.H1.R1.H1
-- from proofs/SkewesNumber.littlewood_pi_minus_li_infinite_sign_changes.R2.H1.lean and R2.lean.
private theorem weighted_count_le_h1 :
    ∃ B : ℝ, ∀ x ≥ 2,
      (∑ k ∈ 𝓷 0 ⌊x⌋₊, 𝒯 k / 𝒞 (k : ℝ)) ≤
        (𝕒 ⌊x⌋₊ : ℝ) + B * (𝒥 x / 𝒞 x) := by
  obtain ⟨C, hC⟩ := Chebyshev.psi_sub_theta_le_mul_sqrt
  let D := max 0 C
  have hD (y : ℝ) : Chebyshev.psi y - Chebyshev.theta y ≤ D * 𝒥 y :=
    (hC y).trans (mul_le_mul_of_nonneg_right (le_max_right 0 C) (𝓚 y))
  have hlow_w (n : ℕ) :
      𝒯 n / 𝒞 (n : ℝ) ≤ 𝒯 n / 𝒞 2 := by
    rcases n with _ | _ | n
    · simp
    · simp
    · refine div_le_div_of_nonneg_left 𝓶 (𝓔 one_lt_two) ?_
      exact 𝓍 (by norm_num) (by exact_mod_cast Nat.le_add_left 2 n)
  refine ⟨4 * D / 𝒞 2 + 2 * D, fun x hx => ?_⟩
  have hx0 : 0 ≤ x := by linarith
  have hxlog : 0 < 𝒞 x := 𝓔 (by linarith)
  have h2log : 0 < 𝒞 2 := 𝓔 one_lt_two
  have hsqrt : 0 < 𝒥 x := 𝕣.2 (by linarith)
  let s := (𝓷 0 ⌊x⌋₊).filter (fun n : ℕ => ¬ n.Prime)
  let a := s.filter (fun n => n ≤ ⌊𝒥 x⌋₊)
  let b := s.filter (fun n => ¬ n ≤ ⌊𝒥 x⌋₊)
  have ha : a = (𝓷 0 ⌊𝒥 x⌋₊).filter (fun n : ℕ => ¬ n.Prime) := by
    have hf : ⌊𝒥 x⌋₊ ≤ ⌊x⌋₊ :=
      Nat.floor_mono (Ń.mpr ⟨hx0, by nlinarith⟩)
    ext n
    simp only [a, s, 𝒻, 𝕛]
    exact ⟨fun ⟨⟨hp, hn⟩, hb⟩ => ⟨⟨hp.1, hb⟩, hn⟩,
      fun ⟨⟨hp, hb⟩, hn⟩ => ⟨⟨⟨hp, hb.trans hf⟩, hn⟩, hb⟩⟩
  have hlow : ∑ n ∈ a, 𝒯 n / 𝒞 (n : ℝ) ≤
      D * 𝒥 (𝒥 x) / 𝒞 2 := by
    calc
      _ ≤ ∑ n ∈ a, 𝒯 n / 𝒞 2 := 𝓂 fun n _ => hlow_w n
      _ = (Chebyshev.psi (𝒥 x) - Chebyshev.theta (𝒥 x)) / 𝒞 2 := by
        rw [← 𝔟, ha, ← Chebyshev.psi_sub_theta_eq_sum_not_prime]
      _ ≤ _ := div_le_div_of_nonneg_right (hD _) h2log.le
  have hhigh : ∑ n ∈ b, 𝒯 n / 𝒞 (n : ℝ) ≤
      D * 𝒥 x / (𝒞 x / 2) := by
    calc
      _ ≤ ∑ n ∈ b, 𝒯 n / (𝒞 x / 2) := by
        apply 𝓂
        intro n hn
        have hlt : 𝒥 x < (n : ℝ) := by
          apply (Nat.floor_lt (𝓚 x)).mp
          exact Nat.lt_of_not_ge (𝒻.mp hn).2
        apply div_le_div_of_nonneg_left 𝓶 (by positivity)
        calc
          𝒞 x / 2 = 𝒞 (𝒥 x) := (𝖕 hx0).symm
          _ ≤ 𝒞 (n : ℝ) := 𝓍 hsqrt hlt.le
      _ ≤ ∑ n ∈ s, 𝒯 n / (𝒞 x / 2) := 𝓣 (𝕭 _ _)
          (fun n _ _ => div_nonneg 𝓶 (by positivity))
      _ = (Chebyshev.psi x - Chebyshev.theta x) / (𝒞 x / 2) := by
        rw [← 𝔟, Chebyshev.psi_sub_theta_eq_sum_not_prime]
      _ ≤ _ := div_le_div_of_nonneg_right (hD _) (by positivity)
  have hs : 𝒥 (𝒥 x) = x ^ (1 / 4 : ℝ) := by
    rw [𝓾, 𝓾, ← 𝕤 hx0]
    congr 1; norm_num
  have hproduct : 𝒥 (𝒥 x) * 𝒥 (𝒥 x) = 𝒥 x := by
    nlinarith [ń (𝓚 x)]
  have hsize : 𝒥 (𝒥 x) * 𝒞 x ≤ 4 * 𝒥 x := by
    have hlog := 𝕵 (x := x) (ε := 1 / 4) hx0 (by norm_num)
    rw [← hs] at hlog
    have hm := mul_le_mul_of_nonneg_left hlog (𝓚 (𝒥 x))
    calc
      _ ≤ 𝒥 (𝒥 x) * (𝒥 (𝒥 x) / (1 / 4)) := hm
      _ = _ := by linear_combination 4 * hproduct
  have hsmall : D * 𝒥 (𝒥 x) / 𝒞 2 ≤
      (4 * D / 𝒞 2) * (𝒥 x / 𝒞 x) := by
    have hD0 : 0 ≤ D := le_max_left _ _
    field_simp
    nlinarith [mul_le_mul_of_nonneg_left hsize hD0]
  have hdecomp :
      (∑ k ∈ 𝓷 0 ⌊x⌋₊, 𝒯 k / 𝒞 (k : ℝ)) =
        (𝕒 ⌊x⌋₊ : ℝ) + ∑ n ∈ s, 𝒯 n / 𝒞 (n : ℝ) := by
    rw [← 𝔾 (s := 𝓷 0 ⌊x⌋₊)
      (p := 𝖚) (f := fun n => 𝒯 n / 𝒞 (n : ℝ))]
    have hp : (𝓷 0 ⌊x⌋₊).filter 𝖚 = Nat.primesLE ⌊x⌋₊ := by
      ext n
      simp only [𝒻, 𝕛, 𝖏]
      exact ⟨fun ⟨⟨_, hb⟩, hn⟩ => ⟨hb, hn⟩, fun ⟨hb, hn⟩ => ⟨⟨hn.pos, hb⟩, hn⟩⟩
    rw [hp, 𝓈 rfl (g := fun _ => (1 : ℝ)) ?_, ĩ, nsmul_eq_mul, mul_one, Nat.primesLE_card_eq_primeCounting]
    intro n hn
    have hprime := (𝖏.mp hn).2
    rw [𝖎 hprime,
      div_self (𝓔 (by exact_mod_cast hprime.one_lt)).ne']
  rw [hdecomp]
  rw [← 𝔾 (s := s) (p := fun n => n ≤ ⌊𝒥 x⌋₊)]
  change (𝕒 ⌊x⌋₊ : ℝ) +
    ((∑ n ∈ a, 𝒯 n / 𝒞 (n : ℝ)) +
      (∑ n ∈ b, 𝒯 n / 𝒞 (n : ℝ))) ≤ _
  rw [add_mul]
  have hh : D * 𝒥 x / (𝒞 x / 2) = 2 * D * (𝒥 x / 𝒞 x) := by ring
  linarith [hlow.trans hsmall, hhigh.trans_eq hh]

theorem OMA.solution :
    OMA.R_SkewesNumber_littlewood_pi_minus_li_infinite_sign_changes_R1_H1_R1.H1 := by
  obtain ⟨B, hB⟩ := weighted_count_le_h1
  intro X
  obtain ⟨x, hx, hlt⟩ := skewes_R2_H1_orig (B + 1) (max X 256)
  have hx2 : 2 ≤ x := (le_max_left _ _).trans hx
  have hxX : X ≤ x := (le_max_left X 256).trans ((le_max_right _ _).trans hx)
  have hx256 : (256 : ℝ) ≤ x := (le_max_right X 256).trans ((le_max_right _ _).trans hx)
  have hx0 : 0 ≤ x := by linarith
  have hlog_pos : 0 < 𝒞 x := 𝓔 (by linarith)
  have hlog_le_sqrt : 𝒞 x ≤ 𝒥 x := by
    have h1 := 𝕵 (x := x) (ε := 1 / 4) hx0 (by norm_num)
    have hr4 : x ^ (1 / 4 : ℝ) = 𝒥 (𝒥 x) := by
      rw [𝓾, 𝓾, ← 𝕤 hx0]; congr 1; norm_num
    rw [hr4] at h1
    have h4le : (4 : ℝ) ≤ 𝒥 (𝒥 x) := by
      have hsq1 : (16 : ℝ) ≤ 𝒥 x := by
        rw [𝖗 (by norm_num) hx0]; linarith
      rw [𝖗 (by norm_num) (𝓚 x)]; linarith
    have hprod : 𝒥 (𝒥 x) * 𝒥 (𝒥 x) = 𝒥 x := 𝕾 (𝓚 x)
    nlinarith [𝓚 (𝒥 x)]
  have hratio_ge1 : (1 : ℝ) ≤ 𝒥 x / 𝒞 x :=
    (one_le_div hlog_pos).mpr hlog_le_sqrt
  have hle := hB x hx2
  refine ⟨x, hxX, ?_⟩
  linarith
