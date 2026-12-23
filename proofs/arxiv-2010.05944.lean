import OMAStatements.S_arxiv_2010_05944
open ArithmeticFunction renaming vonMangoldt → 𝒠,vonMangoldt_nonneg → 𝒴,moebius → 𝓘,zeta → 𝔲,zeta_apply → 𝖓,vonMangoldt_le_log → 𝖔,one_apply → 𝖕,natCoe_apply → 𝖖,mul_apply → 𝖗,moebius_eq_zero_of_not_squarefree → 𝖘,moebius_apply_of_squarefree → 𝖙,map_zero → 𝖚,coe_zeta_mul_moebius → 𝖛,LSeriesSummable_vonMangoldt → 𝖜
open Complex renaming I → 𝒞,exp → 𝒢,Gamma → 𝒥,norm_real → 𝒦,norm_cpow_eq_rpow_re_of_pos → 𝒷,norm_exp → 𝒸,log → 𝒺,continuous_ofReal → 𝒼,ofReal_ne_zero → 𝓃,continuous_re → 𝓉,sin → 𝓐,exp_add → 𝓙,ofReal_exp → 𝓛,slitPlane_ne_zero → 𝓡,mem_slitPlane_iff → 𝓢,norm_natCast → 𝓣,mul_re → 𝓧,differentiableAt_Gamma → 𝓩,hasDerivAt_log → 𝓬,slitPlane → 𝓰,cpow_eq_zero_iff → 𝓸,norm_ofNat → 𝓻,ext → 𝓼,norm_eq_one_of_pow_eq_one → 𝔁,ofRealCLM → 𝔃,differentiableOn_dslope → 𝔄,Gamma_ne_zero_of_re_pos → 𝔅,re_ofReal_mul → 𝔆,div_ofReal_re → 𝔇,integral_boundary_rect_eq_zero_of_differentiableOn → 𝔋,exp_neg → 𝔍,cpow_def_of_ne_zero → 𝔑,ofReal_log → 𝔒,norm_deriv_le_of_forall_mem_sphere_norm_le → 𝔓,norm_le_of_forall_mem_frontier_norm_le → 𝔙,ofReal_natCast → 𝔡,continuous_exp → 𝔢,norm_I → 𝔪,ofReal_mul → 𝔰,ofReal_cos → 𝔱,I_sq → 𝔵,ofReal_re → 𝔶,ofReal_im → 𝔷,norm_natCast_cpow_of_pos → 𝔹,Gamma_mul_Gamma_one_sub → 𝔺,exp_zero → 𝔾,re → 𝕍,re_sum → 𝕐,log_re → 𝕑,differentiable_exp → 𝕓,normSq_eq_norm_sq → 𝕖,normSq_add_mul_I → 𝕚,abs_re_le_norm → 𝕟,abs_im_le_norm → 𝕠,Gamma_add_one → 𝕨,cos → 𝕫,ofReal_tsum → 𝕳,ofReal_sum → 𝕷,ofReal_sin → 𝕸,ofReal_div → 𝕹,exp_mul_I → 𝕼,I_ne_zero → 𝕽,norm_def → 𝖅,mul_conj → 𝖆,exp_sub → 𝖉,log_im → 𝖌,add_re → 𝖍,taylorSeries_eq_on_ball' → ģ,sub_re → Ĥ,sin_zero → ĥ,sin_pi_sub → Ħ,sin_eq_zero_iff → ħ,sin_add_pi_div_two → Ĩ,real_smul → ĩ,reCLM → Ī,one_mem_slitPlane → ī,one_cpow → Ĭ,ofReal_zero → ĭ,ofReal_sub → Į,ofReal_pow → į,ofReal_one → İ,norm_le_abs_re_add_abs_im → ı,norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le → Ĳ,normSq → ĳ,log_exp → Ĵ,intCast_re → ĵ,im → Ķ,hasDerivAt_sin → ķ,exp_sum → ĸ,exp_log → Ĺ,exists_continuousOn_eqOn_exp_comp → ĺ,differentiableAt_exp → Ļ,deriv_exp → ļ,cpow_add → Ľ,borelCaratheodory_zero → ľ,arg_neg_eq_arg_sub_pi_of_im_pos → Ŀ,arg_neg_eq_arg_add_pi_of_im_neg → ŀ,I_re → Ł,I_im → ł,Gamma_one → Ń,Gamma_eq_integral → ń
open Complex.HadamardThreeLines renaming verticalClosedStrip → 𝓾,norm_le_interp_of_mem_verticalClosedStrip' → 𝕩
open ENNReal renaming toReal_ofReal → 𝕧
open Filter renaming univ_mem → 𝕊,eventually_of_mem → 𝕛
open Finset renaming range → 𝒯,sum_le_sum → 𝒰,sum_congr → 𝒶,mem_filter → 𝓀,mul_sum → 𝓌,sum_le_sum_of_subset_of_nonneg → 𝓍,mem_range → 𝓔,sum_range_succ → 𝓜,prod_le_prod → 𝓨,univ → 𝓫,sum_mul → 𝓳,prod_insert → 𝓽,prod_ne_zero_iff → 𝔀,Ico → 𝔌,induction_on → 𝔐,abs_sum_le_sum_abs → 𝔗,mem_erase → 𝔜,prod_mul_distrib → 𝔝,mem_powersetCard → 𝔞,mem_univ → 𝔣,sum_fiberwise_of_maps_to → 𝕀,sum_const → 𝕃,card_univ → 𝕄,Icc → 𝕔,sum_sub_distrib → 𝕤,sum_range_succ' → 𝕥,mem_insert_self → 𝕦,univ_eq_attach → 𝕭,sum_range_add → 𝕰,subset_insert → 𝕱,filter_subset → 𝕲,sum_coe_sort → 𝕶,prod_nonneg → 𝕻,sum_insert → 𝖃,sum_attach → 𝖄,sum_div → 𝖑,mem_Ico → 𝖒,le_sup → 𝖝,sum_union → Ņ,sum_subset → ņ,sum_range_sub' → Ň,sum_range_reflect → ň,sum_range_one → ŉ
open Finset.Subset renaming trans → 𝕕,refl → 𝕙,antisymm → Ē
open Fintype renaming card → 𝔏,sum_sigma → 𝔖,sum_prod_type → 𝕣,sum_bool → 𝖀,card_fin → 𝖁,card_coe → 𝖂,sum_pow → Ĝ,sum_equiv → ĝ,equivFinOfCardEq → Ğ,card_prod → ğ,card_perm → Ġ,card_ne_zero → ġ,bijective_iff_injective_and_card → Ģ
open Function renaming mem_support → 𝕢,Injective → Ě,Bijective → ě
open Function.locallyFinsuppWithin renaming apply_eq_zero_of_notMem → 𝓲
open MeasureTheory renaming integral_add_compl → 𝓹,integral_tsum_of_summable_integral_norm → 𝔈,setIntegral_const → 𝔬,integral_add → 𝔸,setIntegral_indicator → ċ,integral_finsetSum → Č,integral_Ioi_of_hasDerivAt_of_nonneg' → č,integral_Ici_eq_integral_Ioi → Ď,integral_Icc_eq_integral_Ioc → ď,integrable_finsetSum → Đ,Integrable → đ
open Nat renaming cast_nonneg → 𝒲,pos_of_ne_zero → 𝒾,cast_pos → 𝓁,cast_analyticOrderNatAt → 𝓊,floor → 𝓋,cast_ne_zero → 𝓖,cast_one → 𝓷,totient_prime → 𝔉,factorial_pos → 𝔊,le_succ → 𝔎,choose → 𝔘,divisorsAntidiagonal → 𝔟,cast_sum → 𝔧,cast_sub → 𝔨,totient_pos → 𝔫,cast_le → 𝔮,lt_floor_add_one → 𝔯,ModEq → 𝔳,floor_le → 𝕆,descFactorial_eq_prod_range → 𝕌,succ_ne_zero → 𝕏,lt_succ_iff → 𝕗,mem_divisorsAntidiagonal → 𝕘,sub_le → 𝕞,cast_zero → 𝕪,le_floor → 𝕴,factorial_ne_zero → 𝕺,ceil → 𝕿,sub_add_cancel → 𝖋,lt_succ_of_le → 𝖐,factorial → ć,succ_pos → Ĉ,cast_mul → ĉ,cast_add → Ċ,le_ceil → Ė
open Real renaming exp → 𝒜,log → 𝒝,exp_pos → 𝒡,exp_le_exp → 𝒣,exp_add → 𝒤,sqrt → 𝒧,norm_of_nonneg → 𝒨,pi_pos → 𝒩,rpow_le_rpow_of_exponent_le → 𝒪,pi_gt_three → 𝒬,exp_nat_mul → 𝒭,rpow_natCast → 𝒱,add_one_le_exp → 𝒳,norm_eq_abs → 𝒵,rpow_neg → 𝒹,rpow_def_of_pos → 𝒻,rpow_add → 𝒽,rpow_one → 𝒿,cos → 𝓂,one_le_exp → 𝓄,log_le_log → 𝓅,exp_one_lt_d9 → 𝓇,rpow_nonneg → 𝓈,GammaIntegral_convergent → 𝓎,exp_neg → 𝓑,rpow_le_rpow → 𝓒,Gamma_eq_integral → 𝓓,log_exp → 𝓗,rpow_le_one_of_one_le_of_nonpos → 𝓚,exp_log → 𝓥,rpow_pos_of_pos → 𝓦,sqrt_nonneg → 𝓪,exp_one_gt_d9 → 𝓭,pi_lt_four → 𝓮,log_nonneg → 𝓯,exp_zero → 𝓱,log_le_sub_one_of_pos → 𝓴,log_pos → 𝓵,sqrt_le_iff → 𝓶,exp_le_one_iff → 𝓺,Gamma → 𝔂,log_mul → 𝔔,sqrt_eq_rpow → 𝔚,rpow_mul → 𝔛,sq_sqrt → 𝔤,log_pow → 𝔥,summable_nat_rpow → 𝔦,log_lt_log → 𝔩,zero_rpow → 𝔭,pi_lt_d2 → 𝔴,sin → 𝕁,exp_mul → 𝕂,rpow_le_rpow_of_exponent_ge → 𝕅,rpow_le_one → 𝕉,one_rpow → 𝕡,tendsto_exp_atBot → 𝕯,le_sqrt_of_sq_le → 𝕵,log_two_lt_d9 → 𝖇,log_two_gt_d9 → 𝖈,rpow_neg_one → 𝖊,one_le_rpow → 𝖏,Gamma_one → 𝖟,rpow_sub → ā,mul_rpow → Ă,div_rpow → ă,log_div → Ą,exp_sub → ą,cos_neg → Ć
open Set renaming uIcc_of_le → 𝓆,uIcc → 𝓠,Iic_union_Ioc_eq_Iic → 𝓿,mem_univ → 𝔕,mem_ofPred_eq → 𝕇,disjoint_left → 𝕈,mem_preimage → 𝕎,MapsTo → 𝕝,Ioc_subset_Icc_self → 𝕮,univ → 𝕾,mem_compl_iff → 𝖎,uIoc_of_le → Ā,mem_Ioc → ē,mem_Iic → Ĕ,mem_Ici → ĕ
open Set.Finite renaming mem_toFinset → 𝕒
open ZMod renaming stdAddChar → 𝓏,isUnit_iff_coprime → 𝕬


open Filter Topology MeasureTheory Complex Real
open scoped FourierTransform

namespace Disproof2010

noncomputable def eta : ℝ → ℝ := fun t => 𝒜 (-Real.pi * t ^ 2)

private lemma fourier_eta (ξ : ℝ) :
    𝓕 (fun t : ℝ => (eta t : ℂ)) ξ = (eta ξ : ℂ) := by
  have h1 : (fun t : ℝ => (eta t : ℂ)) = fun t : ℝ => 𝒢 (-↑Real.pi * (t : ℂ) ^ 2) := by
    ext t; simp [eta, 𝓛]
  rw [h1]
  have h2 := congr_fun (fourier_gaussian_pi (b := (1 : ℂ)) (by simp)) ξ
  simpa [eta, 𝓛, neg_mul] using h2

private lemma exp_pi_sq_le (a : ℝ) (t : ℝ) :
    𝒜 (-Real.pi * t ^ 2) ≤ 𝒜 (a ^ 2 / (4 * Real.pi)) * 𝒜 (-a * |t|) := by
  rw [← 𝒤]
  apply 𝒣.mpr
  have hpi : 0 < Real.pi := 𝒩
  have hsq : 0 ≤ (2 * Real.pi * |t| - a) ^ 2 := sq_nonneg _
  have h1 : 0 ≤ (2 * Real.pi * |t| - a) ^ 2 / (4 * Real.pi) := div_nonneg hsq (by positivity)
  have h2 : (2 * Real.pi * |t| - a) ^ 2 / (4 * Real.pi) =
      Real.pi * t ^ 2 - a * |t| + a ^ 2 / (4 * Real.pi) := by
    rw [← sq_abs t]; field_simp; ring
  linarith

private lemma hasDerivAt_eta (t : ℝ) :
    HasDerivAt eta (-2 * Real.pi * t * eta t) t := by
  have h : HasDerivAt (fun x : ℝ => -Real.pi * x ^ 2) (-Real.pi * (2 * t)) t := by
    simpa using (hasDerivAt_pow 2 t).const_mul (-Real.pi)
  have he := h.exp
  change HasDerivAt (fun x => 𝒜 (-Real.pi * x ^ 2))
    (-2 * Real.pi * t * 𝒜 (-Real.pi * t ^ 2)) t
  convert he using 1
  ring

lemma eta_admissible :
    (∃ t : ℝ, eta t ≠ 0) ∧
    Differentiable ℝ eta ∧
    (∀ t : ℝ, eta (-t) = eta t) ∧
    đ eta ∧
    (∃ C : ℝ, ∀ t : ℝ,
      |eta t| ≤ C * 𝒜 (-(1 / 2 + (1 / 4 : ℝ)) * |t|) ∧
        |deriv eta t| ≤ C * 𝒜 (-(1 / 2 + (1 / 4 : ℝ)) * |t|)) ∧
    ∃ C : ℝ, ∀ ξ : ℝ,
      (𝓕 (fun t : ℝ => (eta t : ℂ)) ξ).im = 0 ∧
        0 ≤ (𝓕 (fun t : ℝ => (eta t : ℂ)) ξ).re ∧
        ‖𝓕 (fun t : ℝ => (eta t : ℂ)) ξ‖ ≤
          C * ((|ξ| + 1)⁻¹ * 𝒝 (|ξ| + 2) ^ (-(2 + (1 / 4 : ℝ)))) := by
  have heta_pos : ∀ x, 0 < eta x := fun x => 𝒡 _
  refine ⟨⟨0, ne_of_gt (heta_pos 0)⟩,
    fun t => (hasDerivAt_eta t).differentiableAt,
    fun t => by simp [eta],
    (integrable_exp_neg_mul_sq 𝒩).congr (Filter.Eventually.of_forall fun x => by
      simp [eta, neg_mul]),
    ?_, ?_⟩
  · refine ⟨(2 * Real.pi + 1) * 𝒜 ((7 / 4 : ℝ) ^ 2 / (4 * Real.pi)), fun t => ?_⟩
    have hbase : eta t ≤ 𝒜 ((7 / 4 : ℝ) ^ 2 / (4 * Real.pi)) * 𝒜 (-(7 / 4 : ℝ) * |t|) := exp_pi_sq_le (7 / 4) t
    have h74 : 𝒜 (-(7 / 4 : ℝ) * |t|) = 𝒜 (-|t|) * 𝒜 (-(1 / 2 + (1 / 4 : ℝ)) * |t|) := by
      rw [← 𝒤]; ring_nf
    have habs_le : |t| * 𝒜 (-|t|) ≤ 1 := by
      have h1 : |t| ≤ 𝒜 |t| := by linarith [𝒳 |t|]
      calc |t| * 𝒜 (-|t|) ≤ 𝒜 |t| * 𝒜 (-|t|) :=
            mul_le_mul_of_nonneg_right h1 (Real.exp_nonneg _)
        _ = 1 := by rw [← 𝒤, add_neg_cancel, 𝓱]
    have hexp_le : 𝒜 (-|t|) ≤ 1 := 𝓺.mpr (by linarith [abs_nonneg t])
    have hpi : 0 < Real.pi := 𝒩
    constructor
    · rw [abs_of_pos (heta_pos t)]
      calc eta t ≤ 𝒜 ((7 / 4 : ℝ) ^ 2 / (4 * Real.pi)) * 𝒜 (-(7 / 4 : ℝ) * |t|) := hbase
        _ = 𝒜 (-|t|) * (𝒜 ((7 / 4 : ℝ) ^ 2 / (4 * Real.pi)) * 𝒜 (-(1 / 2 + (1 / 4 : ℝ)) * |t|)) := by rw [h74]; ring
        _ ≤ (2 * Real.pi + 1) * (𝒜 ((7 / 4        : ℝ) ^ 2 / (4 * Real.pi)) * 𝒜 (-(1 / 2 + (1 / 4 : ℝ)) * |t|)) :=
            mul_le_mul_of_nonneg_right (by linarith) (by positivity)
        _ = (2 * Real.pi + 1) * 𝒜 ((7 / 4 : ℝ) ^ 2 / (4 * Real.pi)) * 𝒜 (-(1 / 2 + (1 / 4 : ℝ)) * |t|) := by ring
    · rw [(hasDerivAt_eta t).deriv, abs_mul, abs_mul, abs_of_pos (heta_pos t),
        show |-2 * Real.pi| = 2 * Real.pi by rw [abs_of_neg (by linarith)]; ring]
      calc 2 * Real.pi * |t| * eta t
          ≤ 2 * Real.pi * |t| * (𝒜 ((7 / 4 : ℝ) ^ 2 / (4 * Real.pi)) *
              (𝒜 (-|t|) * 𝒜 (-(1 / 2 + (1 / 4 : ℝ)) * |t|))) := by
            gcongr; rw [← h74]; exact hbase
        _ = (2 * Real.pi * (|t| * 𝒜 (-|t|))) *
              (𝒜 ((7 / 4 : ℝ) ^ 2 / (4 * Real.pi)) * 𝒜 (-(1 / 2 + (1 / 4 : ℝ)) * |t|)) := by ring
        _ ≤ (2 * Real.pi + 1) * (𝒜 ((7 / 4        : ℝ) ^ 2 / (4 * Real.pi)) * 𝒜 (-(1 / 2 + (1 / 4 : ℝ)) * |t|)) :=
            mul_le_mul_of_nonneg_right (by nlinarith) (by positivity)
        _ = (2 * Real.pi + 1) * 𝒜 ((7 / 4 : ℝ) ^ 2 / (4 * Real.pi)) * 𝒜 (-(1 / 2 + (1 / 4 : ℝ)) * |t|) := by ring
  · refine ⟨1000 * 𝒜 (4 ^ 2 / (4 * Real.pi)), fun ξ => ?_⟩
    rw [fourier_eta ξ]
    refine ⟨𝔷 _, by rw [𝔶]; exact (heta_pos ξ).le, ?_⟩
    rw [𝒦, 𝒨 (heta_pos ξ).le]
    have hbase : eta ξ ≤ 𝒜 (4 ^ 2 / (4 * Real.pi)) * 𝒜 (-4 * |ξ|) := exp_pi_sq_le 4 ξ
    have hu : 0 ≤ |ξ| := abs_nonneg ξ
    have hlog_pos : 0 < 𝒝 (|ξ| + 2) := 𝓵 (by linarith)
    have hlog_le : 𝒝 (|ξ| + 2) ≤ |ξ| + 2 := by
      linarith [𝓴 (show 0 < |ξ| + 2 by linarith)]
    have hrpow_le : 𝒝 (|ξ| + 2) ^ (2 + (1 / 4 : ℝ)) ≤ (|ξ| + 2) ^ (3 : ℕ) := by
      by_cases h1 : 𝒝 (|ξ| + 2) ≤ 1
      · calc 𝒝 (|ξ| + 2) ^ (2 + (1 / 4 : ℝ)) ≤ 1 := 𝕉 hlog_pos.le h1 (by norm_num)
          _ ≤ (|ξ| + 2) ^ (3 : ℕ) := by nlinarith [sq_nonneg |ξ|]
      · push Not at h1
        calc 𝒝 (|ξ| + 2) ^ (2 + (1 / 4        : ℝ))
            ≤ 𝒝 (|ξ| + 2) ^ (3 : ℝ) := 𝒪 h1.le (by norm_num)
          _ = 𝒝 (|ξ| + 2) ^ (3 : ℕ) := 𝒱 _ 3
          _ ≤ (|ξ| + 2) ^ (3 : ℕ) := by gcongr
    have hpoly : (|ξ| + 1) * (|ξ| + 2) ^ (3 : ℕ) ≤ 1000 * 𝒜 (4 * |ξ|) := by
      have he : |ξ| + 1 ≤ 𝒜 |ξ| := by linarith [𝒳 |ξ|]
      have he4 : (|ξ| + 1) ^ (4 : ℕ) ≤ 𝒜 (4 * |ξ|) := by
        calc (|ξ| + 1) ^ (4 : ℕ) ≤ (𝒜 |ξ|) ^ (4 : ℕ) := by gcongr
          _ = 𝒜 (4 * |ξ|) := by rw [← 𝒭]; ring_nf
      have h2 : |ξ| + 2 ≤ 2 * (|ξ| + 1) := by linarith
      calc (|ξ| + 1) * (|ξ| + 2) ^ (3 : ℕ) ≤ (|ξ| + 2) * (|ξ| + 2) ^ (3 : ℕ) := by gcongr; linarith
        _ = (|ξ| + 2) ^ (4 : ℕ) := by ring
        _ ≤ (2 * (|ξ| + 1)) ^ (4 : ℕ) := by gcongr
        _ = 16 * (|ξ| + 1) ^ (4 : ℕ) := by ring
        _ ≤ 1000 * 𝒜 (4 * |ξ|) := by linarith [𝒡 (4 * |ξ|)]
    have hprod : (|ξ| + 1) * 𝒝 (|ξ| + 2) ^ (2 + (1 / 4 : ℝ)) ≤ 1000 * 𝒜 (4 * |ξ|) :=
      le_trans (mul_le_mul_of_nonneg_left hrpow_le (by linarith)) hpoly
    have hinv : 𝒜 (-4 * |ξ|) ≤
        1000 * ((|ξ| + 1)⁻¹ * 𝒝 (|ξ| + 2) ^ (-(2 + (1 / 4 : ℝ)))) := by
      rw [𝒹 hlog_pos.le, show -4 * |ξ| = -(4 * |ξ|) by ring, 𝓑]
      have hp1 : 0 < (|ξ| + 1) * 𝒝 (|ξ| + 2) ^ (2 + (1 / 4 : ℝ)) :=
        mul_pos (by linarith) (𝓦 hlog_pos _)
      rw [← mul_inv, inv_le_iff_one_le_mul₀ (𝒡 _)]
      have : 1000 * ((|ξ| + 1) * 𝒝 (|ξ| + 2) ^ (2 + (1 / 4 : ℝ)))⁻¹ * 𝒜 (4 * |ξ|) =
          (1000 * 𝒜 (4 * |ξ|)) / ((|ξ| + 1) * 𝒝 (|ξ| + 2) ^ (2 + (1 / 4 : ℝ))) := by
        ring
      rw [this, one_le_div hp1]
      exact hprod
    calc eta ξ ≤ 𝒜 (4 ^ 2 / (4 * Real.pi)) * 𝒜 (-4 * |ξ|) := hbase
      _ ≤ 𝒜 (4 ^ 2 / (4 * Real.pi)) *
            (1000 * ((|ξ| + 1)⁻¹ * 𝒝 (|ξ| + 2) ^ (-(2 + (1 / 4 : ℝ))))) := by gcongr
      _ = 1000 * 𝒜 (4 ^ 2 / (4 * Real.pi)) *
            ((|ξ| + 1)⁻¹ * 𝒝 (|ξ| + 2) ^ (-(2 + (1 / 4        : ℝ)))) := by ring

lemma alpha_bounds : 0 < ∫ t : ℝ, eta t ^ 2 ∧ (∫ t : ℝ, eta t ^ 2) ≤ 1 := by
  have heq : (fun t : ℝ => eta t ^ 2) = fun t : ℝ => 𝒜 (-(2 * Real.pi) * t ^ 2) := by
    ext t; simp [eta, ← 𝒭]; ring_nf
  rw [heq, integral_gaussian (2 * Real.pi)]
  have hpi : 0 < Real.pi := 𝒩
  constructor
  · positivity
  · rw [Real.sqrt_le_one, div_le_one (by positivity)]
    linarith

noncomputable def fejerW (T u : ℝ) : ℝ := max 0 (1 - |u| / T) / T

lemma fejerW_nonneg {T : ℝ} (hT : 0 < T) (u : ℝ) : 0 ≤ fejerW T u :=
  div_nonneg (le_max_left _ _) hT.le

lemma fejerW_le {T : ℝ} (hT : 0 < T) (u : ℝ) : fejerW T u ≤ 1 / T := by
  unfold fejerW
  have : max 0 (1 - |u| / T) ≤ 1 := max_le (by norm_num) (by linarith [div_nonneg (abs_nonneg u) hT.le])
  exact div_le_div_of_nonneg_right this hT.le

lemma fejerW_fourier_nonneg {T : ℝ} (hT : 0 < T) (ξ : ℝ) :
    0 ≤ (∫ u in Set.Icc (-T) T, (fejerW T u : ℂ) * 𝒢 (𝒞 * ξ * u)).re ∧
    (ξ = 0 → (∫ u in Set.Icc (-T) T, (fejerW T u : ℂ) * 𝒢 (𝒞 * ξ * u)).re = 1) := by
  have hre : (∫ u in Set.Icc (-T) T, (fejerW T u : ℂ) * 𝒢 (𝒞 * ξ * u)).re =
      ∫ u in (-T)..T, (1 - |u| / T) / T * 𝓂 (ξ * u) := by
    have h1 : (∫ u in Set.Icc (-T) T, (fejerW T u : ℂ) * 𝒢 (𝒞 * ξ * u)).re =
        ∫ u in Set.Icc (-T) T, ((fejerW T u : ℂ) * 𝒢 (𝒞 * ξ * u)).re := by
      have hcont : Continuous (fun u : ℝ => (fejerW T u : ℂ) * 𝒢 (𝒞 * ξ * u)) := by
        unfold fejerW; fun_prop
      exact (integral_re (hcont.continuousOn.integrableOn_compact isCompact_Icc)).symm
    rw [h1, ď,
      ← intervalIntegral.integral_of_le (by linarith : -T ≤ T)]
    refine intervalIntegral.integral_congr (fun u hu => ?_)
    rw [𝓆 (by linarith : -T ≤ T)] at hu
    have habs : |u| ≤ T := abs_le.mpr hu
    have hmax : max 0 (1 - |u| / T) = 1 - |u| / T :=
      max_eq_right (by rw [sub_nonneg, div_le_one hT]; exact habs)
    have hexp : (𝒢 (𝒞 * ξ * u)).re = 𝓂 (ξ * u) := by
      have : 𝒞 * (ξ : ℂ) * (u : ℂ) = ((ξ * u : ℝ) : ℂ) * 𝒞 := by push_cast; ring
      rw [this, 𝕼, 𝖍, 𝓧, Ł, ł,
        ← 𝔱, ← 𝕸, 𝔶, 𝔷]
      ring
    rw [fejerW, hmax, 𝔆, hexp]
  rw [hre]
  have hsplit : ∫ u in (-T)..T, (1 - |u| / T) / T * 𝓂 (ξ * u) =
      2 * ∫ u in (0 : ℝ)..T, (1 - u / T) / T * 𝓂 (ξ * u) := by
    rw [← intervalIntegral.integral_add_adjacent_intervals
      (a := -T) (b := 0) (c := T)
      (by apply Continuous.intervalIntegrable; fun_prop)
      (by apply Continuous.intervalIntegrable; fun_prop)]
    have hleft : ∫ u in (-T)..(0 : ℝ), (1 - |u| / T) / T * 𝓂 (ξ * u) =
        ∫ u in (0 : ℝ)..T, (1 - |u| / T) / T * 𝓂 (ξ * u) := by
      have := intervalIntegral.integral_comp_neg (fun u => (1 - |u| / T) / T * 𝓂 (ξ * u))
        (a := 0) (b := T)
      simpa [abs_neg, Ć] using this.symm
    rw [hleft, ← two_mul]
    congr 1
    refine intervalIntegral.integral_congr (fun u hu => ?_)
    rw [𝓆 hT.le] at hu
    rw [abs_of_nonneg hu.1]
  rw [hsplit]
  by_cases hξ : ξ = 0
  · subst hξ
    have hval : 2 * ∫ u in (0 : ℝ)..T, (1 - u / T) / T * 𝓂 (0 * u) = 1 := by
      simp only [zero_mul, Real.cos_zero, mul_one]
      have hderiv : ∀ u ∈ 𝓠 (0 : ℝ) T,
          HasDerivAt (fun x => x / T - x ^ 2 / (2 * T ^ 2)) ((1 - u / T) / T) u := by
        intro u _
        have h1 : HasDerivAt (fun x => x / T) (1 / T) u := by simpa using (hasDerivAt_id u).div_const T
        have h2 : HasDerivAt (fun x => x ^ 2 / (2 * T ^ 2)) (2 * u / (2 * T ^ 2)) u := by
          simpa using (hasDerivAt_pow 2 u).div_const (2 * T ^ 2)
        exact (h1.sub h2).congr_deriv (by have hTne : T ≠ 0 := hT.ne'; field_simp [hTne])
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
        (by apply Continuous.intervalIntegrable; fun_prop)]
      have hTne : T ≠ 0 := hT.ne'
      field_simp [hTne]; ring
    exact ⟨by linarith, fun _ => hval⟩
  · refine ⟨?_, fun h => absurd h hξ⟩
    have hderiv : ∀ u ∈ 𝓠 (0 : ℝ) T,
        HasDerivAt (fun x => (1 - x / T) * 𝕁 (ξ * x) / (T * ξ) - 𝓂 (ξ * x) / (T ^ 2 * ξ ^ 2))
          ((1 - u / T) / T * 𝓂 (ξ * u)) u := by
      intro u _
      have h1 : HasDerivAt (fun x => 1 - x / T) (-1 / T) u := by
        simpa [neg_div] using ((hasDerivAt_id u).div_const T).const_sub 1
      have h2 : HasDerivAt (fun x => 𝕁 (ξ * x)) (𝓂 (ξ * u) * ξ) u := by
        simpa using ((hasDerivAt_id u).const_mul ξ).sin
      have h3 : HasDerivAt (fun x => 𝓂 (ξ * x)) (-𝕁 (ξ * u) * ξ) u := by
        simpa using ((hasDerivAt_id u).const_mul ξ).cos
      have h12 := (h1.mul h2).div_const (T * ξ)
      have h3d := h3.div_const (T ^ 2 * ξ ^ 2)
      have hsum := h12.sub h3d
      refine hsum.congr_deriv ?_
      have hTne : T ≠ 0 := ne_of_gt hT
      field_simp [hTne, hξ]; ring
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
      (by apply Continuous.intervalIntegrable; fun_prop)]
    have hval : 2 * (((1 - T / T) * 𝕁 (ξ * T) / (T * ξ) - 𝓂 (ξ * T) / (T ^ 2 * ξ ^ 2)) -
        ((1 - 0 / T) * 𝕁 (ξ * 0) / (T * ξ) - 𝓂 (ξ * 0) / (T ^ 2 * ξ ^ 2))) =
        2 * (1 - 𝓂 (ξ * T)) / (T ^ 2 * ξ ^ 2) := by
      have hTne : T ≠ 0 := ne_of_gt hT
      simp [div_self hTne]
      ring
    rw [hval]
    exact div_nonneg (by linarith [Real.cos_le_one (ξ * T)]) (by positivity)

lemma fejer_high_moment_lower {ι : Type*} [DecidableEq ι] (s : Finset ι)
    (c γ : ι → ℝ) (hc : ∀ i ∈ s, 0 ≤ c i)
    (s₀ : Finset ι) (hs₀ : s₀ ⊆ s) {c₀ : ℝ} (hc₀ : 0 ≤ c₀) (hc₀_le : ∀ i ∈ s₀, c₀ ≤ c i)
    (K : ℕ) {T : ℝ} (hT : 0 < T) :
    (𝔘 s₀.card K : ℝ) * ((2 * K).factorial : ℝ) * (c₀ / 2) ^ (2 * K) ≤
      ∫ u in Set.Icc (-T) T, fejerW T u * (∑ i ∈ s, c i * 𝓂 (γ i * u)) ^ (2 * K) := by
  let Idx := {i // i ∈ s} × Bool
  let a : Idx → ℝ := fun p => c p.1.1 / 2
  let ω : Idx → ℝ := fun p => if p.2 then γ p.1.1 else -γ p.1.1
  have ha : ∀ p : Idx, 0 ≤ a p := fun p => div_nonneg (hc p.1.1 p.1.2) zero_le_two
  have hexp : ∀ u : ℝ, ((∑ i ∈ s, c i * 𝓂 (γ i * u) : ℝ) : ℂ) ^ (2 * K) =
      ∑ f : Fin (2 * K) → Idx, ((∏ j, a (f j) : ℝ) : ℂ) * 𝒢 (𝒞 * ↑(∑ j, ω (f j)) * ↑u) := fun u => by
    have h1 : ((∑ i ∈ s, c i * 𝓂 (γ i * u) : ℝ) : ℂ) =
        ∑ p : Idx, (a p : ℂ) * 𝒢 (𝒞 * ↑(ω p) * ↑u) := by
      rw [𝕣, 𝕷, ← 𝕶 s]
      refine 𝒶 rfl fun i _ => ?_
      rw [𝖀, 𝔰, 𝔱, 𝕫]
      dsimp only [a, ω]; push_cast
      have e1 : (γ i.1 : ℂ) * ↑u * I = I * ↑(γ i.1) * ↑u := by ring
      have e2 : -((γ i.1 : ℂ) * ↑u) * I = I * -↑(γ i.1) * ↑u := by ring
      simp only [↓reduceIte, e1, e2]; ring
    rw [h1, Ĝ]
    refine 𝒶 rfl fun f _ => ?_
    rw [𝔝, ← ĸ]
    congr 1; · push_cast; rfl
    · congr 1; rw [𝕷, 𝓌, 𝓳]
  have hcont_f : Continuous (fejerW T) :=
    (continuous_const.max (continuous_const.sub (continuous_abs.div_const T))).div_const T
  have hint_term : ∀ ξ : ℝ, IntegrableOn
      (fun u : ℝ => (fejerW T u : ℂ) * 𝒢 (𝒞 * ↑ξ * ↑u)) (Set.Icc (-T) T) :=
    fun _ => ((𝒼.comp hcont_f).mul (𝔢.comp
      (continuous_const.mul 𝒼))).continuousOn.integrableOn_compact isCompact_Icc
  have hrhs : ∫ u in Set.Icc (-T) T, fejerW T u * (∑ i ∈ s, c i * 𝓂 (γ i * u)) ^ (2 * K) =
      ∑ f : Fin (2 * K) → Idx, (∏ j, a (f j)) *
        (∫ u in Set.Icc (-T) T, (fejerW T u : ℂ) * 𝒢 (𝒞 * ↑(∑ j, ω (f j)) * ↑u)).re := by
    have h1 : (∫ u in Set.Icc (-T) T, ((fejerW T u *
        (∑ i ∈ s, c i * 𝓂 (γ i * u)) ^ (2 * K) : ℝ) : ℂ)) =
        ((∫ u in Set.Icc (-T) T, fejerW T u *
          (∑ i ∈ s, c i * 𝓂 (γ i * u)) ^ (2 * K) : ℝ) : ℂ) := integral_ofReal
    have h2 : (∫ u in Set.Icc (-T) T, ((fejerW T u *
        (∑ i ∈ s, c i * 𝓂 (γ i * u)) ^ (2 * K) : ℝ) : ℂ)) =
        ∫ u in Set.Icc (-T) T, ∑ f : Fin (2 * K) → Idx, ((∏ j, a (f j) : ℝ) : ℂ) *
          ((fejerW T u : ℂ) * 𝒢 (𝒞 * ↑(∑ j, ω (f j)) * ↑u)) :=
      integral_congr_ae (ae_of_all _ fun u => by
        have hc1 : (((fejerW T u) * (∑ i ∈ s, c i * 𝓂 (γ i * u)) ^ (2 * K) : ℝ) : ℂ) =
          (fejerW T u : ℂ) * ((∑ i ∈ s, c i * 𝓂 (γ i * u) : ℝ) : ℂ) ^ (2 * K) :=
          (𝔰 _ _).trans (congrArg _ (į _ _))
        dsimp only; rw [hc1, hexp u, 𝓌]
        exact 𝒶 rfl fun f _ => by ring)
    have h3 := congrArg 𝕍 (h1.symm.trans h2)
    have his := Č (μ := volume.restrict (Set.Icc (-T) T)) (𝓫 : Finset (Fin (2 * K) → Idx)) (fun f _ => (hint_term (∑ j, ω (f j))).const_mul ((∏ j, a (f j) : ℝ) : ℂ))
    rw [ofReal_re, his, 𝕐] at h3
    exact h3.trans (𝒶 rfl fun f _ => by rw [integral_const_mul, 𝔆])
  rw [hrhs]
  rcases lt_or_ge s₀.card K with hlt | _
  · rw [Nat.choose_eq_zero_of_lt hlt, 𝕪, zero_mul, zero_mul]
    exact Finset.sum_nonneg fun f _ => mul_nonneg (𝕻 fun j _ => ha (f j))
      (fejerW_fourier_nonneg hT _).1
  let P := {t : Finset ι // t ∈ s₀.powersetCard K} × Equiv.Perm (Fin (2 * K))
  let emb_t : ∀ t : {t : Finset ι // t ∈ s₀.powersetCard K}, Fin K ≃ {x // x ∈ t.1} := fun t =>
    (Ğ (by rw [𝖂, (𝔞.mp t.2).2])).symm
  let splitF : Fin (2 * K) → Fin K × Bool := fun r =>
    if h : r.1 < K then (⟨r.1, h⟩, true) else (⟨r.1 - K, by omega⟩, false)
  have hsplit_bij : ě splitF := by
    refine (Ģ splitF).mpr ⟨fun r₁ r₂ h => ?_, by simp; ring⟩
    dsimp only [splitF] at h
    split_ifs at h with h1 h2 h2
    · exact Fin.ext (congrArg (fun p => p.1.1) h)
    · exact absurd (congrArg Prod.snd h) (by simp)
    · exact absurd (congrArg Prod.snd h) (by simp)
    · have hv : r₁.1 - K = r₂.1 - K := congrArg (fun p => p.1.1) h; exact Fin.ext (by omega)
  let mkF : P → (Fin (2 * K) → Idx) := fun p j =>
    let q := splitF (p.2 j)
    let x := emb_t p.1 q.1
    (⟨x.1, hs₀ ((𝔞.mp p.1.2).1 x.2)⟩, q.2)
  have hmk_inj : Ě mkF := by
    rintro ⟨t₁, σ₁⟩ ⟨t₂, σ₂⟩ h
    have hmem : ∀ (ta tb : {t : Finset ι // t ∈ s₀.powersetCard K})
        (σa σb : Equiv.Perm (Fin (2 * K))), mkF (ta, σa) = mkF (tb, σb) → ta.1 ⊆ tb.1 := by
      intro ta tb σa σb hab x hx
      obtain ⟨k, hk⟩ := (emb_t ta).surjective ⟨x, hx⟩
      obtain ⟨r, hr⟩ := hsplit_bij.2 (k, true)
      have hj := congrArg (fun p : Idx => p.1.1) (congrFun hab (σa.symm r))
      dsimp only [mkF] at hj; rw [Equiv.apply_symm_apply, hr, hk] at hj
      simpa only [← hj] using (emb_t tb (splitF (σb (σa.symm r))).1).2
    have ht : t₁ = t₂ := Subtype.ext (Ē (hmem t₁ t₂ σ₁ σ₂ h) (hmem t₂ t₁ σ₂ σ₁ h.symm))
    subst ht; refine Prod.ext rfl (Equiv.ext fun j => hsplit_bij.1 ?_)
    have hj := congrFun h j
    dsimp only [mkF] at hj
    have h1 : (emb_t t₁ (splitF (σ₁ j)).1).1 = (emb_t t₁ (splitF (σ₂ j)).1).1 :=
      congrArg (fun p : Idx => p.1.1) hj
    have h2 : (splitF (σ₁ j)).2 = (splitF (σ₂ j)).2 := congrArg (fun p : Idx => p.2) hj
    have hk : (splitF (σ₁ j)).1 = (splitF (σ₂ j)).1 :=
      (emb_t t₁).injective (Subtype.val_injective h1)
    exact Prod.ext hk h2
  have hterm : ∀ p : P, (c₀ / 2) ^ (2 * K) ≤ (∏ j, a (mkF p j)) *
      (∫ u in Set.Icc (-T) T, (fejerW T u : ℂ) * 𝒢 (𝒞 * ↑(∑ j, ω (mkF p j)) * ↑u)).re := by
    rintro ⟨t, σ⟩
    have hsum0 : ∑ j, ω (mkF (t, σ) j) = 0 := by
      let g1 : Fin K × Bool → ℝ := fun q => if q.2 then γ (emb_t t q.1).1 else -γ (emb_t t q.1).1
      have h1 : ∑ j, ω (mkF (t, σ) j) = ∑ r, g1 (splitF r) :=
        Equiv.sum_comp σ (fun r => g1 (splitF r))
      have h2 : ∑ r, g1 (splitF r) = ∑ q, g1 q :=
        Equiv.sum_comp (Equiv.ofBijective splitF hsplit_bij) g1
      rw [h1, h2, 𝕣]
      exact Finset.sum_eq_zero fun k _ => by rw [𝖀]; simp only [g1, ↓reduceIte, Bool.false_eq_true, add_neg_cancel]
    rw [(fejerW_fourier_nonneg hT _).2 hsum0, mul_one,
      show (c₀ / 2) ^ (2 * K) = ∏ _j : Fin (2 * K), (c₀ / 2) by rw [Finset.prod_const, 𝕄, 𝖁]]
    exact 𝓨 (fun _ _ => div_nonneg hc₀ zero_le_two) fun j _ =>
      div_le_div_of_nonneg_right (hc₀_le _ ((𝔞.mp t.2).1 (emb_t t (splitF (σ j)).1).2)) zero_le_two
  have hcardP : (𝔏 P : ℝ) = (s₀.card.choose K : ℝ) * ((2 * K).factorial : ℝ) := by
    rw [ğ, 𝖂, Finset.card_powersetCard, Ġ, 𝖁, ĉ]
  let term : (Fin (2 * K) → Idx) → ℝ := fun f => (∏ j, a (f j)) *
    (∫ u in Set.Icc (-T) T, (fejerW T u : ℂ) * 𝒢 (𝒞 * ↑(∑ j, ω (f j)) * ↑u)).re
  calc (s₀.card.choose K : ℝ) * ((2 * K).factorial : ℝ) * (c₀ / 2) ^ (2 * K)
      = ∑ _p : P, (c₀ / 2) ^ (2 * K) := by rw [𝕃, 𝕄, nsmul_eq_mul, hcardP]
    _ ≤ ∑ p : P, term (mkF p) := 𝒰 fun p _ => hterm p
    _ = ∑ f ∈ 𝓫.image mkF, term f := (Finset.sum_image fun _ _ _ _ h => hmk_inj h).symm
    _ ≤ ∑ f : Fin (2 * K) → Idx, term f := Finset.sum_le_univ_sum_of_nonneg fun f =>
          mul_nonneg (𝕻 fun j _ => ha (f j)) (fejerW_fourier_nonneg hT _).1

lemma hadamard_three_circles {G : ℂ → ℂ} (hG : Differentiable ℂ G)
    (s₁ : ℂ) {r₁ r₂ r₃ M₁ M₃ : ℝ} (hr₁ : 0 < r₁) (h12 : r₁ ≤ r₂) (h23 : r₂ ≤ r₃)
    (hr13 : r₁ < r₃) (hM₁ : 0 < M₁) (hM : M₁ ≤ M₃)
    (hb₁ : ∀ w : ℂ, ‖w - s₁‖ = r₁ → ‖G w‖ ≤ M₁)
    (hb₃ : ∀ w : ℂ, ‖w - s₁‖ = r₃ → ‖G w‖ ≤ M₃)
    {z : ℂ} (hz : ‖z - s₁‖ ≤ r₂) :
    let θ := (𝒝 r₃ - 𝒝 r₂) / (𝒝 r₃ - 𝒝 r₁)
    ‖G z‖ ≤ M₁ ^ θ * M₃ ^ (1 - θ) := by
  intro θ
  have hM₃ : 0 < M₃ := hM₁.trans_le hM
  have hul : 𝒝 r₁ < 𝒝 r₃ := 𝔩 hr₁ hr13
  by_cases hsmall : ‖z - s₁‖ ≤ r₁
  · have hz1 : ‖G z‖ ≤ M₁ := 𝔙
      Metric.isBounded_closedBall hG.diffContOnCl
      (fun w hw => by
        rw [frontier_closedBall s₁ hr₁.ne', Metric.mem_sphere, dist_eq_norm] at hw
        exact hb₁ w hw)
      (subset_closure (by rwa [Metric.mem_closedBall, dist_eq_norm]))
    have h1θ : 0 ≤ 1 - θ := by
      have : θ ≤ 1 := (div_le_one (sub_pos.mpr hul)).mpr
        (by linarith [𝓅 hr₁ h12])
      linarith
    refine hz1.trans ?_
    calc M₁ = M₁ ^ θ * M₁ ^ (1 - θ) := by rw [← 𝒽 hM₁]; simp
      _ ≤ M₁ ^ θ * M₃ ^ (1 - θ) := mul_le_mul_of_nonneg_left
          (𝓒 hM₁.le hM h1θ) (𝓈 hM₁.le _)
  · push Not at hsmall
    let f : ℂ → ℂ := fun ζ => G (s₁ + 𝒢 ζ)
    have hf : Differentiable ℂ f := fun ζ =>
      (hG _).comp ζ ((𝕓 ζ).const_add s₁)
    have hB : BddAbove ((norm ∘ f) ''
        𝓾 (𝒝 r₁) (𝒝 r₃)) := by
      obtain ⟨C, hC⟩ := (isCompact_closedBall s₁ r₃).bddAbove_image
        (continuous_norm.comp hG.continuous).continuousOn
      refine ⟨C, ?_⟩
      rintro _ ⟨ζ, hζ, rfl⟩
      exact hC ⟨s₁ + 𝒢 ζ, by
        rw [Metric.mem_closedBall, dist_eq_norm, add_sub_cancel_left, 𝒸]
        exact (𝒣.mpr hζ.2).trans (by rw [𝓥 (hr₁.trans hr13)]), rfl⟩
    have hnz : z - s₁ ≠ 0 := fun h0 => by simp [h0] at hsmall; linarith
    let ζ₀ : ℂ := 𝒺 (z - s₁)
    have hre₀ : ζ₀.re = 𝒝 ‖z - s₁‖ := 𝕑 (z - s₁)
    have hζ₀ : ζ₀ ∈ 𝓾 (𝒝 r₁) (𝒝 r₃) :=
      ⟨by rw [hre₀]; exact (𝔩 hr₁ hsmall).le,
       by rw [hre₀]; exact 𝓅 (hr₁.trans hsmall) (hz.trans h23)⟩
    have happ := 𝕩
      (a := M₁) (b := M₃) hul hζ₀ hf.diffContOnCl hB
      (fun ζ hζ => hb₁ _ (by
        rw [add_sub_cancel_left, 𝒸, 𝕎.mp hζ, 𝓥 hr₁]))
      (fun ζ hζ => hb₃ _ (by
        rw [add_sub_cancel_left, 𝒸, 𝕎.mp hζ, 𝓥 (hr₁.trans hr13)]))
    have hfz : f ζ₀ = G z := by simp [f, ζ₀, Ĺ hnz]
    rw [hfz, hre₀] at happ
    refine happ.trans ?_
    let t₁ := (𝒝 ‖z - s₁‖ - 𝒝 r₁) / (𝒝 r₃ - 𝒝 r₁)
    let t₂ := (𝒝 r₂ - 𝒝 r₁) / (𝒝 r₃ - 𝒝 r₁)
    have ht : t₁ ≤ t₂ := div_le_div_of_nonneg_right
      (sub_le_sub_right (𝓅 (hr₁.trans hsmall) hz) _) (sub_pos.mpr hul).le
    have hθ : 1 - θ = t₂ := by
      have hne : 𝒝 r₃ - 𝒝 r₁ ≠ 0 := (sub_pos.mpr hul).ne'
      dsimp [θ, t₂]; field_simp [hne]; ring
    have heq1 : M₁ ^ (1 - t₁) * M₃ ^ t₁ = M₁ * (M₃ / M₁) ^ t₁ := by
      rw [ă hM₃.le hM₁.le, ā hM₁, 𝒿]; field_simp
    have heq2 : M₁ ^ θ * M₃ ^ (1 - θ) = M₁ * (M₃ / M₁) ^ t₂ := by
      rw [hθ, show θ = 1 - t₂ by linarith, ă hM₃.le hM₁.le, ā hM₁, 𝒿]; field_simp
    change M₁ ^ (1 - t₁) * M₃ ^ t₁ ≤ M₁ ^ θ * M₃ ^ (1 - θ)
    rw [heq1, heq2]
    exact mul_le_mul_of_nonneg_left
      (𝒪 ((one_le_div hM₁).mpr hM) ht) hM₁.le

lemma cauchy_taylor_coeff_le {f : ℂ → ℂ} (hf : Differentiable ℂ f)
    (c : ℂ) {r M : ℝ} (hr : 0 < r) (hM : 0 ≤ M)
    (hb : ∀ w : ℂ, ‖w - c‖ = r → ‖f w‖ ≤ M) (k : ℕ) :
    ‖iteratedDeriv k f c‖ / (k.factorial : ℝ) ≤ M * r⁻¹ ^ k := by
  have h1 := Ĳ
    (n := k) hr hf.diffContOnCl (c := c) (C := M) (fun w hw => by
      rw [Metric.mem_sphere, dist_eq_norm] at hw; exact hb w hw)
  have _ := hM
  rw [div_le_iff₀ (𝓁.mpr (𝔊 k))]
  calc ‖iteratedDeriv k f c‖ ≤ (k.factorial : ℝ) * M / r ^ k := h1
    _ = M * r⁻¹ ^ k * (k.factorial : ℝ) := by rw [inv_pow]; ring

lemma taylor_ode_point_bound {P C H : ℂ → ℂ}
    (hP : Differentiable ℂ P) (hC : Differentiable ℂ C) (hH : Differentiable ℂ H)
    (hode : ∀ s, deriv P s = C s * P s + H s)
    {ρ₀ s₁ : ℂ} (hP₀ : P ρ₀ = 0)
    {δ R MC ε MP : ℝ} (hδ : 0 < δ) (hδ1 : δ ≤ 1) (hMC : 0 < MC) (hε : 0 ≤ ε) (hMP : 0 ≤ MP)
    (hR : ‖s₁ - ρ₀‖ < R)
    (hbC : ∀ w, ‖w - ρ₀‖ = δ → ‖C w‖ ≤ MC)
    (hbH : ∀ w, ‖w - ρ₀‖ = δ → ‖H w‖ ≤ ε)
    (hbP : ∀ w, ‖w - ρ₀‖ = R → ‖P w‖ ≤ MP)
    (K₀ : ℕ) :
    ‖P s₁‖ ≤ ((K₀ + 1 : ℝ) * (δ⁻¹ * (MC + 1)) ^ K₀ * max 1 (‖s₁ - ρ₀‖ ^ K₀)) * ε +
      MP * (‖s₁ - ρ₀‖ / R) ^ (K₀ + 1) / (1 - ‖s₁ - ρ₀‖ / R) := by
  have hRpos : 0 < R := (norm_nonneg _).trans_lt hR
  have hcoeff : ∀ k : ℕ, ‖iteratedDeriv k P ρ₀‖ / (k.factorial : ℝ) ≤
      δ⁻¹ ^ k * (MC + 1) ^ k * ε := by
    intro k
    induction k using Nat.strong_induction_on with
    | h k ih =>
      rcases k with _ | k
      · simp [hP₀, hε]
      have hrec : iteratedDeriv (k + 1) P ρ₀ =
          iteratedDeriv k (fun s => C s * P s + H s) ρ₀ := by
        rw [iteratedDeriv_succ', show deriv P = fun s => C s * P s + H s from funext hode]
      have hadd : iteratedDeriv k (fun s => C s * P s + H s) ρ₀ =
          iteratedDeriv k (fun s => C s * P s) ρ₀ + iteratedDeriv k H ρ₀ :=
        iteratedDeriv_add ((hC.mul hP).contDiff.contDiffAt) (hH.contDiff.contDiffAt)
      have hmul : iteratedDeriv k (fun s => C s * P s) ρ₀ =
          ∑ j ∈ 𝒯 (k + 1),
            (k.choose j : ℂ) * iteratedDeriv j C ρ₀ * iteratedDeriv (k - j) P ρ₀ := by
        have := iteratedDeriv_mul (n := k) (x := ρ₀)
          (hC.contDiff.contDiffAt) (hP.contDiff.contDiffAt)
        simpa [Pi.mul_def, mul_assoc] using this
      have hnorm : ‖iteratedDeriv (k + 1) P ρ₀‖ / (k.factorial : ℝ) ≤
          (∑ j ∈ 𝒯 (k + 1),
            (‖iteratedDeriv j C ρ₀‖ / (j.factorial : ℝ)) *
              (‖iteratedDeriv (k - j) P ρ₀‖ / ((k - j).factorial : ℝ))) +
          ‖iteratedDeriv k H ρ₀‖ / (k.factorial : ℝ) := by
        rw [hrec, hadd, hmul]
        have hfk : 0 < (k.factorial : ℝ) := 𝓁.mpr (𝔊 k)
        refine (div_le_div_of_nonneg_right (norm_add_le _ _) hfk.le).trans ?_
        rw [add_div]
        gcongr
        refine (div_le_div_of_nonneg_right (norm_sum_le _ _) hfk.le).trans ?_
        rw [𝖑]
        refine 𝒰 (fun j hj => ?_)
        have hjk : j ≤ k := 𝕗.mp (𝓔.mp hj)
        rw [norm_mul, norm_mul, 𝓣]
        have hch : (k.choose j : ℝ) / (k.factorial : ℝ) =
            1 / ((j.factorial : ℝ) * ((k - j).factorial : ℝ)) := by
          have := Nat.choose_mul_factorial_mul_factorial hjk
          have hcast : (k.choose j : ℝ) * (j.factorial : ℝ) * ((k - j).factorial : ℝ) =
              (k.factorial : ℝ) := by exact_mod_cast this
          have hfj : (j.factorial : ℝ) ≠ 0 := 𝓖.mpr (𝕺 j)
          have hfkj : ((k - j).factorial : ℝ) ≠ 0 :=
            𝓖.mpr (𝕺 (k - j))
          field_simp [hfk.ne', hfj, hfkj]
          linarith
        exact le_of_eq (by
          calc (k.choose j : ℝ) * ‖iteratedDeriv j C ρ₀‖ * ‖iteratedDeriv (k - j) P ρ₀‖ /
                (k.factorial : ℝ)
              = ((k.choose j : ℝ) / (k.factorial : ℝ)) *
                  (‖iteratedDeriv j C ρ₀‖ * ‖iteratedDeriv (k - j) P ρ₀‖) := by ring
            _ = (‖iteratedDeriv j C ρ₀‖ / (j.factorial : ℝ)) *
                  (‖iteratedDeriv (k - j) P ρ₀‖ / ((k - j).factorial : ℝ)) := by
                rw [hch]; ring)
      have hstep1 : ‖iteratedDeriv (k + 1) P ρ₀‖ / ((k + 1).factorial : ℝ) ≤
          ‖iteratedDeriv (k + 1) P ρ₀‖ / (k.factorial : ℝ) := by
        apply div_le_div_of_nonneg_left (norm_nonneg _)
          (𝓁.mpr (𝔊 k))
        exact_mod_cast Nat.factorial_le (𝔎 k)
      have hgeom : MC * (∑ j ∈ 𝒯 (k + 1), (MC + 1) ^ (k - j)) + 1 =
          (MC + 1) ^ (k + 1) := by
        have hrev := ň (fun m => (MC + 1) ^ m) (k + 1)
        simp only [Nat.add_sub_cancel] at hrev
        rw [hrev]
        have := geom_sum_mul (MC + 1) (k + 1)
        linarith
      have hδge1 : 1 ≤ δ⁻¹ := (one_le_inv₀ hδ).mpr hδ1
      refine hstep1.trans (hnorm.trans ?_)
      have hsum_le : (∑ j ∈ 𝒯 (k + 1),
            (‖iteratedDeriv j C ρ₀‖ / (j.factorial : ℝ)) *
              (‖iteratedDeriv (k - j) P ρ₀‖ / ((k - j).factorial : ℝ))) ≤
          δ⁻¹ ^ k * (MC * ∑ j ∈ 𝒯 (k + 1), (MC + 1) ^ (k - j)) * ε := by
        rw [𝓌, 𝓌, 𝓳]
        refine 𝒰 (fun j hj => ?_)
        have hjk : j ≤ k := 𝕗.mp (𝓔.mp hj)
        have hc := cauchy_taylor_coeff_le hC ρ₀ hδ hMC.le hbC j
        have hp := ih (k - j) (by omega)
        calc (‖iteratedDeriv j C ρ₀‖ / (j.factorial : ℝ)) *
              (‖iteratedDeriv (k - j) P ρ₀‖ / ((k - j).factorial : ℝ))
            ≤ (MC * δ⁻¹ ^ j) * (δ⁻¹ ^ (k - j) * (MC + 1) ^ (k - j) * ε) :=
              mul_le_mul hc hp (div_nonneg (norm_nonneg _) (𝒲 _)) (by positivity)
          _ = δ⁻¹ ^ (j + (k - j)) * (MC * (MC + 1) ^ (k - j)) * ε := by rw [pow_add]; ring
          _ = δ⁻¹ ^ k * (MC * (MC + 1) ^ (k - j)) * ε := by rw [Nat.add_sub_of_le hjk]
      have hh := cauchy_taylor_coeff_le hH ρ₀ hδ hε hbH k
      calc _ ≤ δ⁻¹ ^ k * (MC * ∑ j ∈ 𝒯 (k + 1), (MC + 1) ^ (k - j)) * ε +
            ε * δ⁻¹ ^ k := add_le_add hsum_le hh
        _ = δ⁻¹ ^ k * (MC + 1) ^ (k + 1) * ε := by rw [← hgeom]; ring
        _ ≤ δ⁻¹ ^ (k + 1) * (MC + 1) ^ (k + 1) * ε := by
            rw [pow_succ δ⁻¹]
            have : δ⁻¹ ^ k * 1 ≤ δ⁻¹ ^ k * δ⁻¹ :=
              mul_le_mul_of_nonneg_left hδge1 (by positivity)
            nlinarith [show 0 ≤ (MC + 1) ^ (k + 1) * ε by positivity]
  let cterm : ℕ → ℂ := fun k => ((k.factorial : ℂ)⁻¹ * iteratedDeriv k P ρ₀) * (s₁ - ρ₀) ^ k
  have htsum : ∑' k, cterm k = P s₁ := by
    have hps := ģ (c := ρ₀) (r := R)
      (z := s₁) (by rwa [Metric.mem_ball, dist_eq_norm]) hP.differentiableOn
    simpa [cterm, smul_eq_mul, mul_comm, mul_left_comm, mul_assoc] using hps
  let term : ℕ → ℝ := fun k => (‖iteratedDeriv k P ρ₀‖ / (k.factorial : ℝ)) * ‖s₁ - ρ₀‖ ^ k
  have hterm_eq : ∀ k, ‖cterm k‖ = term k := by
    intro k
    simp [cterm, term, norm_pow, div_eq_inv_mul]
  let q := ‖s₁ - ρ₀‖ / R
  have hq0 : 0 ≤ q := div_nonneg (norm_nonneg _) hRpos.le
  have hq1 : q < 1 := (div_lt_one hRpos).mpr hR
  have hterm_tail : ∀ k, term k ≤ MP * q ^ k := by
    intro k
    have hc := cauchy_taylor_coeff_le hP ρ₀ hRpos hMP hbP k
    calc term k ≤ (MP * R⁻¹ ^ k) * ‖s₁ - ρ₀‖ ^ k :=
          mul_le_mul_of_nonneg_right hc (pow_nonneg (norm_nonneg _) _)
      _ = MP * q ^ k := by simp [q, div_eq_mul_inv, mul_pow]; ring
  have hsumm : Summable term := Summable.of_nonneg_of_le
    (fun k => by dsimp [term]; positivity) hterm_tail
    ((summable_geometric_of_lt_one hq0 hq1).mul_left MP)
  have hsumm_c : Summable (fun k => ‖cterm k‖) := by simpa only [hterm_eq] using hsumm
  have hPnorm : ‖P s₁‖ ≤ ∑' k, term k := by
    rw [← htsum]
    simpa only [hterm_eq] using norm_tsum_le_tsum_norm hsumm_c
  rw [← hsumm.sum_add_tsum_nat_add (K₀ + 1)] at hPnorm
  refine hPnorm.trans (add_le_add ?_ ?_)
  · have hbase : 1 ≤ δ⁻¹ * (MC + 1) := by
      have h1 : 1 ≤ δ⁻¹ := (one_le_inv₀ hδ).mpr hδ1
      nlinarith
    calc ∑ k ∈ 𝒯 (K₀ + 1), term k
        ≤ ∑ _k ∈ 𝒯 (K₀ + 1),
            (δ⁻¹ * (MC + 1)) ^ K₀ * max 1 (‖s₁ - ρ₀‖ ^ K₀) * ε := by
          refine 𝒰 (fun k hk => ?_)
          have hkK : k ≤ K₀ := 𝕗.mp (𝓔.mp hk)
          have h1 : (δ⁻¹ * (MC + 1)) ^ k ≤ (δ⁻¹ * (MC + 1)) ^ K₀ :=
            pow_le_pow_right₀ hbase hkK
          have h2 : ‖s₁ - ρ₀‖ ^ k ≤ max 1 (‖s₁ - ρ₀‖ ^ K₀) := by
            by_cases hn : ‖s₁ - ρ₀‖ ≤ 1
            · exact (pow_le_one₀ (norm_nonneg _) hn).trans (le_max_left _ _)
            · push Not at hn
              exact (pow_le_pow_right₀ hn.le hkK).trans (le_max_right _ _)
          calc term k ≤ (δ⁻¹ ^ k * (MC + 1) ^ k * ε) * ‖s₁ - ρ₀‖ ^ k :=
                mul_le_mul_of_nonneg_right (hcoeff k) (pow_nonneg (norm_nonneg _) _)
            _ = ((δ⁻¹ * (MC + 1)) ^ k * ‖s₁ - ρ₀‖ ^ k) * ε := by rw [mul_pow]; ring
            _ ≤ ((δ⁻¹ * (MC + 1)) ^ K₀ * max 1 (‖s₁ - ρ₀‖ ^ K₀)) * ε :=
                mul_le_mul_of_nonneg_right (mul_le_mul h1 h2 (by positivity) (by positivity)) hε
      _ = ((K₀ + 1 : ℝ) * (δ⁻¹ * (MC + 1)) ^ K₀ * max 1 (‖s₁ - ρ₀‖ ^ K₀)) * ε := by
          simp [𝕃, nsmul_eq_mul]; ring
  · have hsub : Summable (fun m => MP * q ^ (m + (K₀ + 1))) :=
      ((summable_geometric_of_lt_one hq0 hq1).mul_left MP).comp_injective
        (add_left_injective (K₀ + 1))
    calc ∑' m, term (m + (K₀ + 1))
        ≤ ∑' m, MP * q ^ (m + (K₀ + 1)) :=
          Summable.tsum_le_tsum (fun m => hterm_tail _)
            (hsumm.comp_injective (add_left_injective (K₀ + 1))) hsub
      _ = ∑' m, (MP * q ^ (K₀ + 1)) * q ^ m := by
          congr 1; ext m; rw [pow_add]; ring
      _ = MP * q ^ (K₀ + 1) / (1 - q) := by
          rw [tsum_mul_left, tsum_geometric_of_lt_one hq0 hq1, div_eq_mul_inv]

lemma isPrimitive_of_prime_ne_one {q : ℕ} [NeZero q] (hq : q.Prime)
    {χ : DirichletCharacter ℂ q} (hχ : χ ≠ 1) : χ.IsPrimitive := by
  rw [DirichletCharacter.IsPrimitive]
  rcases hq.eq_one_or_self_of_dvd _ χ.conductor_dvd_level with h1 | hself
  · exfalso; exact hχ (DirichletCharacter.eq_one_iff_conductor_eq_one.mpr h1)
  · exact hself

open Classical in
lemma sum_nontriv_char_eq {q : ℕ} [NeZero q] (hq : 2 ≤ q) (m : ℕ) :
    ((1 : ℝ) / (q.totient : ℝ) : ℂ) *
      ∑ χ ∈ (𝓫 : Finset (DirichletCharacter ℂ q)).erase 1, χ m =
      (if 𝔳 q m 1 then (1 : ℂ) else 0) -
        (if m.Coprime q then (1 : ℂ) / (q.totient : ℝ) else 0) := by
  classical
  have htot_pos : 0 < (q.totient : ℝ) := 𝓁.mpr (𝔫.mpr (by omega))
  have htot_ne : ((q.totient : ℝ) : ℂ) ≠ 0 := 𝓃.mpr htot_pos.ne'
  have hadd := Finset.add_sum_erase (𝓫 : Finset (DirichletCharacter ℂ q))
    (fun χ => χ (m : ZMod q)) (𝔣 1)
  have hfull := DirichletCharacter.sum_characters_eq (R := ℂ) (n := q) (m : ZMod q)
  have hone : (1 : DirichletCharacter ℂ q) (m : ZMod q) = if m.Coprime q then 1 else 0 := by
    by_cases hc : m.Coprime q
    · rw [if_pos hc]
      exact MulChar.one_apply ((𝕬 m q).mpr hc)
    · rw [if_neg hc]
      exact MulChar.map_nonunit _ (fun hu => hc ((𝕬 m q).mp hu))
  have heq1 : ((m : ZMod q) = 1) ↔ 𝔳 q m 1 := by
    have : Fact (1 < q) := ⟨by omega⟩
    rw [← 𝓷 (R := ZMod q), ZMod.natCast_eq_natCast_iff]
  have hsum : ∑ χ ∈ (𝓫 : Finset (DirichletCharacter ℂ q)).erase 1, χ (m : ZMod q) =
      (if 𝔳 q m 1 then (q.totient : ℂ) else 0) - (if m.Coprime q then 1 else 0) := by
    rw [eq_sub_iff_add_eq', ← hone, hadd, hfull]
    by_cases hm : (m : ZMod q) = 1
    · rw [if_pos hm, if_pos (heq1.mp hm)]
    · rw [if_neg hm, if_neg (fun h => hm (heq1.mpr h))]
  rw [hsum]
  push_cast
  have hne : (q.totient : ℂ) ≠ 0 := by exact_mod_cast htot_pos.ne'
  split_ifs <;> field_simp [hne] <;> ring

lemma norm_partial_sum_char_le {q : ℕ} [NeZero q] {χ : DirichletCharacter ℂ q} (hχ : χ ≠ 1)
    (n : ℕ) : ‖∑ k ∈ 𝕔 1 n, χ k‖ ≤ q := by
  have hper : ∀ a : ℕ, ∑ j ∈ 𝒯 q, χ (a + j : ℕ) = 0 := by
    intro a
    have h1 : ∑ j ∈ 𝒯 q, χ (a + j : ℕ) = ∑ x : ZMod q, χ ((a : ZMod q) + x) := by
      rcases q with _ | q'
      · exact absurd rfl (NeZero.ne 0)
      let e : Fin (q' + 1) ≃ ZMod (q' + 1) :=
        ⟨fun j => (j.1 : ZMod (q' + 1)), fun x => ⟨x.val, x.val_lt⟩,
          fun j => Fin.ext (ZMod.val_natCast_of_lt j.2), ZMod.natCast_zmod_val⟩
      simp_rw [Ċ]
      exact (Fin.sum_univ_eq_sum_range (fun j => χ ((a : ZMod (q' + 1)) + (j : ZMod (q' + 1))))
        (q' + 1)).symm.trans
        (ĝ e
          (fun j : Fin (q' + 1) => χ ((a : ZMod (q' + 1)) + (j.1 : ZMod (q' + 1))))
          (fun x : ZMod (q' + 1) => χ ((a : ZMod (q' + 1)) + x))
          (fun _ => rfl))
    rw [h1]
    have hcomp := Equiv.sum_comp (Equiv.addLeft (a : ZMod q)) (fun x => χ x)
    simp only [Equiv.coe_addLeft] at hcomp
    rw [hcomp]
    exact χ.sum_eq_zero_of_ne_one hχ
  have h0n : ∑ k ∈ 𝕔 1 n, χ k = (∑ k ∈ 𝒯 (n + 1), χ k) - χ 0 := by
    rw [Finset.range_eq_Ico, show 𝕔 1 n = 𝔌 1 (n + 1) from rfl]
    have := Finset.sum_eq_sum_Ico_succ_bot (Nat.zero_lt_succ n) (fun k => χ (k : ZMod q))
    rw [this]; simp
  have hdiv : ∀ m : ℕ, ∑ k ∈ 𝒯 m, χ k =
      ∑ j ∈ 𝒯 (m % q), χ (q * (m / q) + j : ℕ) := by
    intro m
    have hm : m = q * (m / q) + m % q := (Nat.div_add_mod m q).symm
    conv_lhs => rw [hm]
    rw [𝕰]
    suffices ∑ x ∈ 𝒯 (q * (m / q)), χ (x : ZMod q) = 0 by simp [this]
    induction (m / q) with
    | zero => simp
    | succ d ih =>
      rw [Nat.mul_succ, 𝕰, ih, zero_add]
      simpa using hper (q * d)
  have hχ0 : χ 0 = 0 := by
    have hq1 : q ≠ 1 := fun h => by subst h; exact hχ (DirichletCharacter.level_one' _ rfl)
    exact χ.map_zero' hq1
  rw [h0n, hχ0, sub_zero, hdiv (n + 1)]
  calc ‖∑ j ∈ 𝒯 ((n + 1) % q), χ (q * ((n + 1) / q) + j : ℕ)‖
      ≤ ∑ j ∈ 𝒯 ((n + 1) % q), ‖χ (q * ((n + 1) / q) + j : ℕ)‖ := norm_sum_le _ _
    _ ≤ ∑ _j ∈ 𝒯 ((n + 1) % q), (1 : ℝ) := 𝒰 (fun j _ => χ.norm_le_one _)
    _ = (((n + 1) % q : ℕ) : ℝ) := by simp
    _ ≤ (q : ℝ) := by
        exact_mod_cast (Nat.mod_lt (n + 1) (𝒾 (NeZero.ne q))).le

lemma LFunction_norm_le_of_re_pos {q : ℕ} [NeZero q] {χ : DirichletCharacter ℂ q} (hχ : χ ≠ 1)
    {s : ℂ} (hs : 0 < s.re) :
    ‖DirichletCharacter.LFunction χ s‖ ≤ (q : ℝ) * ‖s‖ / s.re := by
  let S : ℕ → ℂ := fun n => ∑ k ∈ 𝕔 1 n, χ k
  let g : ℂ → ℂ := fun z => z * ∑' n : ℕ, S (n + 1) *
    ∫ t in ((n + 1 : ℕ) : ℝ)..((n + 2 : ℕ) : ℝ), (t : ℂ) ^ (-z - 1)
  have hterm_eq : ∀ (z : ℂ) (n : ℕ), 0 < z.re →
      z * ∫ t in ((n + 1 : ℕ) : ℝ)..((n + 2 : ℕ) : ℝ), (t : ℂ) ^ (-z - 1) =
        ((n + 1 : ℕ) : ℂ) ^ (-z) - ((n + 2 : ℕ) : ℂ) ^ (-z) := by
    intro z n hz
    have hzne : z ≠ 0 := fun h => by simp [h] at hz
    have hd : ∀ t ∈ 𝓠 ((n + 1 : ℕ) : ℝ) ((n + 2 : ℕ) : ℝ),
        HasDerivAt (fun x : ℝ => -((x : ℂ) ^ (-z)) / z) ((t : ℂ) ^ (-z - 1)) t := by
      intro t ht
      rw [𝓆 (by exact_mod_cast 𝔎 (n + 1))] at ht
      have htpos : 0 < t := lt_of_lt_of_le (by positivity) ht.1
      have hslit : (t : ℂ) ∈ 𝓰 :=
        𝓢.mpr (Or.inl (by simpa using htpos))
      have h1 : HasDerivAt (fun x : ℝ => (x : ℂ) ^ (-z)) ((-z) * (t : ℂ) ^ (-z - 1)) t := by
        have h0 : HasDerivAt (fun x : ℝ => (x : ℂ)) 1 t := 𝔃.hasDerivAt (x := t)
        have hc : HasDerivAt (fun w : ℂ => w ^ (-z)) ((-z) * (t : ℂ) ^ (-z - 1)) (t : ℂ) := by
          simpa using (hasDerivAt_id (t : ℂ)).cpow_const hslit (c := -z)
        exact (HasDerivAt.comp (h₂ := fun w : ℂ => w ^ (-z)) (h := fun x : ℝ => (x : ℂ)) t
          hc h0).congr_deriv (by ring)
      exact (h1.neg.div_const z).congr_deriv (by field_simp [hzne])
    have hint : IntervalIntegrable (fun t : ℝ => (t : ℂ) ^ (-z - 1)) volume
        ((n + 1 : ℕ) : ℝ) ((n + 2 : ℕ) : ℝ) := by
      apply ContinuousOn.intervalIntegrable
      intro t ht
      rw [𝓆 (by exact_mod_cast 𝔎 (n + 1))] at ht
      have htpos : 0 < t := lt_of_lt_of_le (by positivity) ht.1
      exact (ContinuousAt.cpow 𝒼.continuousAt continuousAt_const
        (Or.inl (by simp [htpos]))).continuousWithinAt
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd hint]
    push_cast; field_simp [hzne]; ring
  have hterm_bound : ∀ {z : ℂ} {σ : ℝ}, 0 < σ → σ ≤ z.re → ∀ n : ℕ,
      ‖S (n + 1) * ∫ t in ((n + 1 : ℕ) : ℝ)..((n + 2 : ℕ) : ℝ), (t : ℂ) ^ (-z - 1)‖ ≤
        (q : ℝ) * ∫ t in ((n + 1 : ℕ) : ℝ)..((n + 2 : ℕ) : ℝ), t ^ (-σ - 1) := by
    intro z σ hσ hσz n
    rw [norm_mul]
    refine mul_le_mul (norm_partial_sum_char_le hχ (n + 1)) ?_ (norm_nonneg _) (𝒲 q)
    have hle : ((n + 1 : ℕ) : ℝ) ≤ ((n + 2 : ℕ) : ℝ) := by exact_mod_cast 𝔎 (n + 1)
    refine intervalIntegral.norm_integral_le_of_norm_le hle
      (ae_of_all _ fun t ht => ?_) ?_
    · have ht1 : 1 ≤ t := le_trans (by exact_mod_cast Ĉ n) ht.1.le
      have htpos : 0 < t := by linarith
      rw [𝒷 htpos]
      simp only [sub_re, neg_re, one_re]
      exact 𝒪 ht1 (by linarith)
    · apply ContinuousOn.intervalIntegrable
      intro t ht
      rw [𝓆 hle] at ht
      have htpos : 0 < t := lt_of_lt_of_le (by positivity) ht.1
      exact (ContinuousAt.rpow continuousAt_id continuousAt_const (Or.inl htpos.ne')).continuousWithinAt
  have hmaj_sum : ∀ {σ : ℝ}, 0 < σ →
      HasSum (fun n : ℕ => ∫ t in ((n + 1 : ℕ) : ℝ)..((n + 2 : ℕ) : ℝ), t ^ (-σ - 1)) (1 / σ) := by
    intro σ hσ
    have hval : ∀ n : ℕ, ∫ t in ((n + 1 : ℕ) : ℝ)..((n + 2 : ℕ) : ℝ), t ^ (-σ - 1) =
        ((n + 1 : ℕ) : ℝ) ^ (-σ) / σ - ((n + 2 : ℕ) : ℝ) ^ (-σ) / σ := by
      intro n
      have hle : ((n + 1 : ℕ) : ℝ) ≤ ((n + 2 : ℕ) : ℝ) := by exact_mod_cast 𝔎 (n + 1)
      have hd : ∀ t ∈ 𝓠 ((n + 1 : ℕ) : ℝ) ((n + 2 : ℕ) : ℝ),
          HasDerivAt (fun x : ℝ => -(x ^ (-σ)) / σ) (t ^ (-σ - 1)) t := by
        intro t ht
        rw [𝓆 hle] at ht
        have htpos : 0 < t := lt_of_lt_of_le (by positivity) ht.1
        refine ((Real.hasDerivAt_rpow_const (Or.inl htpos.ne')).neg.div_const σ).congr_deriv ?_
        field_simp [hσ.ne']
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd (by
        apply ContinuousOn.intervalIntegrable; intro t ht; rw [𝓆 hle] at ht
        exact (ContinuousAt.rpow continuousAt_id continuousAt_const
          (Or.inl (lt_of_lt_of_le (by positivity) ht.1).ne')).continuousWithinAt)]
      ring
    rw [hasSum_iff_tendsto_nat_of_nonneg (fun n => by
      apply intervalIntegral.integral_nonneg (by exact_mod_cast 𝔎 (n + 1))
      intro t ht; exact 𝓈 (le_trans (by positivity) ht.1) _)]
    have htel : ∀ N : ℕ, ∑ n ∈ 𝒯 N,
        (∫ t in ((n + 1 : ℕ) : ℝ)..((n + 2 : ℕ) : ℝ), t ^ (-σ - 1)) =
        ((1 : ℕ) : ℝ) ^ (-σ) / σ - ((N + 1 : ℕ) : ℝ) ^ (-σ) / σ := by
      intro N
      induction N with
      | zero => simp
      | succ N ih => rw [𝓜, ih, hval N]; ring
    simp_rw [htel, 𝓷, 𝕡]
    have htend : Tendsto (fun N : ℕ => ((N + 1 : ℕ) : ℝ) ^ (-σ) / σ) atTop (𝓝 0) := by
      simpa using ((tendsto_rpow_neg_atTop hσ).comp
        (tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1))).div_const σ
    simpa using tendsto_const_nhds.sub htend
  have hdiff : DifferentiableOn ℂ g {z : ℂ | 0 < z.re} := by
    intro z hz
    let σ := z.re / 2
    have hσ : 0 < σ := half_pos hz
    have hopen : IsOpen {w : ℂ | σ < w.re} := isOpen_lt continuous_const 𝓉
    have hsub : DifferentiableOn ℂ (fun w => ∑' n : ℕ, S (n + 1) *
        ∫ t in ((n + 1 : ℕ) : ℝ)..((n + 2 : ℕ) : ℝ), (t : ℂ) ^ (-w - 1)) {w : ℂ | σ < w.re} := by
      refine differentiableOn_tsum_of_summable_norm ((hmaj_sum hσ).summable.mul_left (q : ℝ))
        ?_ hopen (fun n w hw => hterm_bound hσ (le_of_lt hw) n)
      intro n w hw
      apply DifferentiableAt.differentiableWithinAt
      apply DifferentiableAt.const_mul

      have hwpos : 0 < w.re := hσ.trans hw
      have hwne : w ≠ 0 := fun h => by simp [h] at hwpos
      have heq_nhd : (fun u : ℂ => ∫ t in ((n + 1 : ℕ) : ℝ)..((n + 2 : ℕ) : ℝ), (t : ℂ) ^ (-u - 1))
          =ᶠ[𝓝 w] (fun u : ℂ => (((n + 1 : ℕ) : ℂ) ^ (-u) - ((n + 2 : ℕ) : ℂ) ^ (-u)) / u) := by
        filter_upwards [(isOpen_lt continuous_const 𝓉).mem_nhds hwpos] with u hu
        have hune : u ≠ 0 := fun h => by simp [h] at hu
        rw [eq_div_iff hune, mul_comm, hterm_eq u n hu]
      refine DifferentiableAt.congr_of_eventuallyEq ?_ heq_nhd
      have hd1 : DifferentiableAt ℂ (fun u : ℂ => ((n + 1 : ℕ) : ℂ) ^ (-u)) w :=
        differentiableAt_id.neg.const_cpow (Or.inl (𝓖.mpr (𝕏 n)))
      have hd2 : DifferentiableAt ℂ (fun u : ℂ => ((n + 2 : ℕ) : ℂ) ^ (-u)) w :=
        differentiableAt_id.neg.const_cpow (Or.inl (𝓖.mpr (𝕏 _)))
      exact (hd1.sub hd2).div differentiableAt_id hwne
    exact (differentiableAt_id.mul (hsub.differentiableAt
      (hopen.mem_nhds (show σ < z.re from half_lt_self hz)))).differentiableWithinAt
  have heq_gt1 : ∀ z : ℂ, 1 < z.re → DirichletCharacter.LFunction χ z = g z := by
    intro z hz
    have hz0 : 0 < z.re := by linarith
    rw [DirichletCharacter.LFunction_eq_LSeries χ hz]
    have hls := (DirichletCharacter.LSeriesSummable_of_one_lt_re χ hz).hasSum
    have hgz : HasSum (fun n : ℕ => S (n + 1) *
        (((n + 1 : ℕ) : ℂ) ^ (-z) - ((n + 2 : ℕ) : ℂ) ^ (-z))) (g z) := by
      have hs1 := (Summable.of_norm_bounded ((hmaj_sum hz0).summable.mul_left (q : ℝ))
        (fun n => hterm_bound hz0 le_rfl n)).hasSum.mul_left z
      refine hs1.congr_fun (fun n => ?_)
      rw [← hterm_eq z n hz0]; ring
    apply tendsto_nhds_unique hls.tendsto_sum_nat
    have hab : ∀ N : ℕ, ∑ n ∈ 𝒯 N, S (n + 1) *
        (((n + 1 : ℕ) : ℂ) ^ (-z) - ((n + 2 : ℕ) : ℂ) ^ (-z)) =
        (∑ k ∈ 𝒯 (N + 1), LSeries.term (fun m => χ m) z k) -
          S N * ((N + 1 : ℕ) : ℂ) ^ (-z) := by
      intro N
      induction N with
      | zero => simp [S, LSeries.term]
      | succ N ih =>
        rw [𝓜, ih, 𝓜 (f := LSeries.term _ z) (n := N + 1)]
        have hSN : S (N + 1) = S N + χ (N + 1 : ℕ) := by
          dsimp only [S]
          exact Finset.sum_Icc_succ_top (Ĉ N) (fun k => χ (k : ZMod q))
        have hlt : LSeries.term (fun m => χ m) z (N + 1) =
            χ (N + 1 : ℕ) * ((N + 1 : ℕ) : ℂ) ^ (-z) := by
          simp [LSeries.term, cpow_neg, div_eq_mul_inv]
        rw [hSN, hlt]; push_cast; ring
    have hrem : Tendsto (fun N : ℕ => S N * ((N + 1 : ℕ) : ℂ) ^ (-z)) atTop (𝓝 0) := by
      have hrb : Tendsto (fun N : ℕ => (q : ℝ) * ((N + 1 : ℕ) : ℝ) ^ (-z.re)) atTop (𝓝 ((q : ℝ) * 0)) :=
        ((tendsto_rpow_neg_atTop hz0).comp
          (tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1))).const_mul (q : ℝ)
      rw [mul_zero] at hrb
      refine squeeze_zero_norm (fun N => ?_) hrb
      rw [norm_mul, show ((N + 1 : ℕ) : ℂ) = (((N + 1 : ℕ) : ℝ) : ℂ) by push_cast; rfl, 𝒷 (by positivity)]
      simp only [neg_re]
      exact mul_le_mul_of_nonneg_right (norm_partial_sum_char_le hχ N) (by positivity)
    have h1 := hgz.tendsto_sum_nat.add hrem
    simp only [add_zero] at h1
    have h2 : (fun N : ℕ => ∑ k ∈ 𝒯 (N + 1), LSeries.term (fun m => χ m) z k) =
        fun N : ℕ => (∑ n ∈ 𝒯 N, S (n + 1) *
          (((n + 1 : ℕ) : ℂ) ^ (-z) - ((n + 2 : ℕ) : ℂ) ^ (-z))) +
          S N * ((N + 1 : ℕ) : ℂ) ^ (-z) := by
      ext N; rw [hab N]; ring
    rw [← h2] at h1
    exact (tendsto_add_atTop_iff_nat 1).mp h1
  have heq : DirichletCharacter.LFunction χ s = g s := by
    have hopen : IsOpen {z : ℂ | 0 < z.re} := isOpen_lt continuous_const 𝓉
    have hconn : IsPreconnected {z : ℂ | 0 < z.re} :=
      (convex_halfSpace_re_gt 0).isPreconnected
    have hanL : AnalyticOnNhd ℂ (DirichletCharacter.LFunction χ) {z : ℂ | 0 < z.re} :=
      (DirichletCharacter.differentiable_LFunction hχ).differentiableOn.analyticOnNhd hopen
    have hang : AnalyticOnNhd ℂ g {z : ℂ | 0 < z.re} := hdiff.analyticOnNhd hopen
    have h2mem : (2 : ℂ) ∈ {z : ℂ | 0 < z.re} := by simp
    have hev : DirichletCharacter.LFunction χ =ᶠ[𝓝 (2 : ℂ)] g := by
      filter_upwards [(isOpen_lt continuous_const 𝓉).mem_nhds
        (show (1 : ℝ) < (2 : ℂ).re by simp)] with z hz using heq_gt1 z hz
    exact hanL.eqOn_of_preconnected_of_eventuallyEq hang hconn h2mem hev hs
  rw [heq]
  dsimp only [g]
  rw [norm_mul, mul_comm (q : ℝ), mul_div_assoc]
  refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg s)
  have hsum_norm : Summable (fun n : ℕ =>
      ‖S (n + 1) * ∫ t in ((n + 1 : ℕ) : ℝ)..((n + 2 : ℕ) : ℝ), (t : ℂ) ^ (-s - 1)‖) :=
    Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (hterm_bound hs le_rfl)
      ((hmaj_sum hs).summable.mul_left (q : ℝ))
  calc ‖∑' n : ℕ, S (n + 1) * ∫ t in ((n + 1 : ℕ) : ℝ)..((n + 2 : ℕ) : ℝ), (t : ℂ) ^ (-s - 1)‖
      ≤ ∑' n : ℕ, ‖S (n + 1) * ∫ t in ((n + 1 : ℕ) : ℝ)..((n + 2 : ℕ) : ℝ), (t : ℂ) ^ (-s - 1)‖ :=
        norm_tsum_le_tsum_norm hsum_norm
    _ ≤ ∑' n : ℕ, (q : ℝ) * ∫ t in ((n + 1 : ℕ) : ℝ)..((n + 2 : ℕ) : ℝ), t ^ (-s.re - 1) :=
        Summable.tsum_le_tsum (hterm_bound hs le_rfl) hsum_norm
          ((hmaj_sum hs).summable.mul_left (q : ℝ))
    _ = (q : ℝ) / s.re := by rw [tsum_mul_left, (hmaj_sum hs).tsum_eq]; ring

private lemma tsum_nat_rpow_neg_le {σ : ℝ} (hσ : 1 < σ) :
    ∑' n : ℕ, (n : ℝ) ^ (-σ) ≤ 1 + 1 / (σ - 1) := by
  refine (𝔦.mpr (by linarith only [hσ])).tsum_le_of_sum_le fun F => ?_
  let N := F.sup id
  have hsub : F ⊆ 𝒯 (N + 2) := fun k hk =>
    𝓔.mpr (Nat.lt_of_le_of_lt (𝖝 (f := id) hk) (by omega))
  refine (𝓍 hsub fun _ _ _ => by positivity).trans ?_
  rw [𝕥 _ (N + 1), 𝕥 _ N, 𝕪, 𝔭 (by linarith only [hσ] : -σ ≠ 0), add_zero, 𝓷, 𝕡, add_comm _ (1 : ℝ)]
  refine add_le_add_right ?_ 1
  have hstep : ∀ k : ℕ, ((k + 1 + 1 : ℕ) : ℝ) ^ (-σ) ≤
      (((k + 1 : ℕ) : ℝ) ^ (-(σ - 1)) - ((k + 2 : ℕ) : ℝ) ^ (-(σ - 1))) / (σ - 1) := fun k => by
    have hk1 : 0 < ((k + 1 : ℕ) : ℝ) := by positivity
    have hmv : ∫ x in ((k + 1 : ℕ) : ℝ)..((k + 2 : ℕ) : ℝ), x ^ (-σ) =
        (((k + 2 : ℕ) : ℝ) ^ (-σ + 1) - ((k + 1 : ℕ) : ℝ) ^ (-σ + 1)) / (-σ + 1) :=
      integral_rpow (Or.inr ⟨by linarith only [hσ],
        fun h0 => by rw [𝓆 (by exact_mod_cast (by omega              : k + 1 ≤ k + 2))] at h0; linarith only [hk1, h0.1]⟩)
    have hc : IntervalIntegrable (fun x : ℝ => x ^ (-σ)) volume ((k + 1 : ℕ) : ℝ) ((k + 2 : ℕ) : ℝ) :=
      ContinuousOn.intervalIntegrable fun x hx => ContinuousAt.continuousWithinAt
        (Real.continuousAt_rpow_const _ _ (Or.inl (by
          rw [𝓆 (by exact_mod_cast (by omega : k + 1 ≤ k + 2))] at hx; linarith only [hk1, hx.1])))
    have hm := intervalIntegral.integral_mono_on (by exact_mod_cast (by omega : k + 1 ≤ k + 2))
      intervalIntegrable_const hc fun x hx => by
        have hxp : 0 < x := by linarith only [hk1, hx.1]
        change x ^ (-σ) ≥ ((k + 2 : ℕ) : ℝ) ^ (-σ)
        rw [𝒹 (by positivity             : (0 : ℝ) ≤ ((k + 2 : ℕ) : ℝ)), 𝒹 hxp.le]
        exact inv_anti₀ (𝓦 hxp _) (𝓒 hxp.le hx.2 (by linarith only [hσ]))
    rw [intervalIntegral.integral_const, show ((k + 2 : ℕ) : ℝ) - ((k + 1 : ℕ) : ℝ) = 1 by push_cast; ring, one_smul] at hm
    have hs1 : σ - 1 ≠ 0 := by linarith only [hσ]
    have hs2 : -(σ - 1) ≠ 0 := neg_ne_zero.mpr hs1
    exact hm.trans_eq (by rw [hmv, show -σ + 1 = -(σ - 1) by ring]; field_simp [hs1, hs2]; ring)
  calc ∑ k ∈ 𝒯 N, ((k + 1 + 1 : ℕ) : ℝ) ^ (-σ)
      ≤ ∑ k ∈ 𝒯 N, (((k + 1 : ℕ) : ℝ) ^ (-(σ - 1)) - ((k + 2 : ℕ) : ℝ) ^ (-(σ - 1))) / (σ - 1) := 𝒰 fun k _ => hstep k
    _ = ((1 : ℝ) - ((N + 1 : ℕ) : ℝ) ^ (-(σ - 1))) / (σ - 1) := by
        rw [← 𝖑]; congr 1
        simpa only [zero_add, 𝓷, 𝕡] using
          (Ň (fun k : ℕ => ((k + 1 : ℕ) : ℝ) ^ (-(σ - 1))) N)
    _ ≤ 1 / (σ - 1) := div_le_div_of_nonneg_right
        (by linarith only [show 0 ≤ ((N + 1 : ℕ) : ℝ) ^ (-(σ - 1)) by positivity]) (by linarith only [hσ])

lemma LFunction_norm_ge_of_one_lt_re {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    {s : ℂ} (hs : 1 < s.re) :
    (1 + 1 / (s.re - 1))⁻¹ ≤ ‖DirichletCharacter.LFunction χ s‖ := by
  have hL : DirichletCharacter.LFunction χ s = LSeries (fun n => (χ n : ℂ)) s :=
    DirichletCharacter.LFunction_eq_LSeries χ hs
  rw [hL]
  let f : ℕ → ℂ := fun n => χ n
  let g : ℕ → ℂ := fun n => (𝓘 n : ℂ) * χ n
  have hs0 : Summable (fun n : ℕ => (n : ℝ) ^ (-s.re)) := 𝔦.mpr (by linarith only [hs])
  have hfle : ∀ n : ℕ, ‖LSeries.term f s n‖ ≤ (n : ℝ) ^ (-s.re) := fun n => by
    rcases eq_or_ne n 0 with rfl | hn
    · simp [LSeries.term, 𝔭 (by linarith only [hs] : -s.re ≠ 0)]
    · rw [LSeries.term_of_ne_zero hn, norm_div, 𝔹 (𝒾 hn), 𝒹 (𝒲 n), ← one_div]
      exact div_le_div_of_nonneg_right (χ.norm_le_one n) (by positivity)
  have hgle : ∀ n : ℕ, ‖LSeries.term g s n‖ ≤ (n : ℝ) ^ (-s.re) := fun n => by
    rcases eq_or_ne n 0 with rfl | hn
    · simp [LSeries.term, 𝔭 (by linarith only [hs] : -s.re ≠ 0)]
    · rw [LSeries.term_of_ne_zero hn, norm_div, norm_mul, 𝔹 (𝒾 hn), 𝒹 (𝒲 n), ← one_div]
      refine div_le_div_of_nonneg_right (mul_le_one₀ ?_ (norm_nonneg _) (χ.norm_le_one n)) (by positivity)
      by_cases hsq : Squarefree n
      · rw [𝖙 hsq, Int.cast_pow, Int.cast_neg, Int.cast_one, norm_pow, norm_neg, norm_one, one_pow]
      · rw [𝖘 hsq]; simp
  have hsf : LSeriesSummable f s := hs0.of_norm_bounded hfle
  have hsg : LSeriesSummable g s := hs0.of_norm_bounded hgle
  have hmul : LSeries (LSeries.convolution f g) s = LSeries f s * LSeries g s :=
    LSeries_convolution' hsf hsg
  have hconv : LSeries.convolution f g = fun n => if n = 1 then 1 else 0 := by
    ext n; rw [LSeries.convolution_def]
    rcases eq_or_ne n 0 with rfl | hn0
    · simp
    have hsum : ∑ p ∈ 𝔟 n, f p.1 * g p.2 =
        χ n * (((∑ p ∈ 𝔟 n, 𝓘 p.2 : ℤ)) : ℂ) := by
      rw [Int.cast_sum, 𝓌]; refine 𝒶 rfl fun p hp => ?_
      dsimp only [f, g]; have hmp : p.1 * p.2 = n := (𝕘.mp hp).1
      rw [← hmp, ĉ, map_mul]; ring
    have hz : (∑ p ∈ 𝔟 n, 𝓘 p.2 : ℤ) =
        ((𝔲 : ArithmeticFunction ℤ) * 𝓘) n := by
      rw [𝖗]
      refine 𝒶 rfl fun p hp => ?_
      have hmp : p.1 * p.2 = n := (𝕘.mp hp).1
      have hp1 : p.1 ≠ 0 := left_ne_zero_of_mul (by rwa [hmp])
      simp [𝖖, 𝖓, hp1]
    have hzm : ((𝔲 : ArithmeticFunction ℤ) * 𝓘) n =
        (1 : ArithmeticFunction ℤ) n :=
      congrArg (fun F : ArithmeticFunction ℤ => F n) 𝖛
    dsimp only; rw [hsum, hz, hzm, 𝖕]
    by_cases h1 : n = 1
    · subst h1; simp
    · simp [h1]
  have hone : LSeries f s * LSeries g s = 1 := by
    rw [← hmul, hconv]; unfold LSeries; rw [tsum_eq_single 1]
    · simp [LSeries.term]
    · intro n hn; by_cases hn0 : n = 0 <;> simp [LSeries.term, hn, hn0]
  have hgbd : ‖LSeries g s‖ ≤ 1 + 1 / (s.re - 1) := by
    have h1 : ‖∑' n, LSeries.term g s n‖ ≤ ∑' n, ‖LSeries.term g s n‖ := norm_tsum_le_tsum_norm hsg.norm
    have h2 : ∑' n, ‖LSeries.term g s n‖ ≤ ∑' n : ℕ, (n : ℝ) ^ (-s.re) := hsg.norm.tsum_le_tsum hgle hs0
    exact h1.trans (h2.trans (tsum_nat_rpow_neg_le hs))
  have hden : 0 < 1 + 1 / (s.re - 1) := by
    have hsr : 0 < s.re - 1 := sub_pos.mpr hs
    positivity
  refine (inv_le_iff_one_le_mul₀ hden).mpr ?_
  calc (1 : ℝ) = ‖LSeries f s * LSeries g s‖ := by rw [hone, norm_one]
    _ = ‖LSeries f s‖ * ‖LSeries g s‖ := norm_mul _ _
    _ ≤ ‖LSeries f s‖ * (1 + 1 / (s.re - 1)) := mul_le_mul_of_nonneg_left hgbd (norm_nonneg _)

lemma norm_Gamma_le_of_re_mem {z : ℂ} (h1 : 1 / 16 ≤ z.re) (h2 : z.re ≤ 8) :
    ‖𝒥 z‖ ≤ 6000 := by
  have hz : 0 < z.re := by linarith
  have hle : ‖𝒥 z‖ ≤ 𝔂 z.re := by
    rw [ń hz, 𝓓 hz]
    refine (norm_integral_le_integral_norm _).trans (le_of_eq ?_)
    refine setIntegral_congr_fun measurableSet_Ioi (fun t ht => ?_)
    have htp : 0 < t := ht
    rw [norm_mul, 𝒦, 𝒨 (𝒡 _).le, 𝒷 htp]
    simp [mul_comm]
  refine hle.trans ?_
  have hG18 : ∀ x : ℝ, 1 ≤ x → x ≤ 8 → 𝔂 x ≤ 5041 := by
    intro x hx1 hx8
    have hi1 : IntegrableOn (fun t : ℝ => 𝒜 (-t)) (Set.Ioi 0) :=
      (𝓎 zero_lt_one).congr_fun
        (fun t (ht : 0 < t) => by simp) measurableSet_Ioi
    have hi8 : IntegrableOn (fun t : ℝ => 𝒜 (-t) * t ^ (7 : ℕ)) (Set.Ioi 0) :=
      (𝓎 (show (0 : ℝ) < 8 by norm_num)).congr_fun
        (fun t (_ : 0 < t) => by
          show 𝒜 (-t) * t ^ ((8 : ℝ) - 1) = 𝒜 (-t) * t ^ (7 : ℕ)
          rw [show (8 : ℝ) - 1 = ((7 : ℕ) : ℝ) by norm_num, 𝒱]) measurableSet_Ioi
    rw [𝓓 (by linarith : 0 < x)]
    calc ∫ t in Set.Ioi (0 : ℝ), 𝒜 (-t) * t ^ (x - 1)
        ≤ ∫ t in Set.Ioi (0 : ℝ), (𝒜 (-t) + 𝒜 (-t) * t ^ (7 : ℕ)) := by
          refine setIntegral_mono_on (𝓎 (by linarith))
            (hi1.add hi8) measurableSet_Ioi (fun t (ht : 0 < t) => ?_)
          by_cases ht1 : t ≤ 1
          · have hle1 : t ^ (x - 1) ≤ 1 := 𝕉 ht.le ht1 (by linarith)
            have h1' : 𝒜 (-t) * t ^ (x - 1) ≤ 𝒜 (-t) * 1 :=
              mul_le_mul_of_nonneg_left hle1 (𝒡 _).le
            linarith [show 0 ≤ 𝒜 (-t) * t ^ (7 : ℕ) by positivity]
          · push Not at ht1
            have hle7 : t ^ (x - 1) ≤ t ^ (7 : ℕ) := by
              rw [← 𝒱]
              exact 𝒪 ht1.le (by push_cast; linarith)
            have h1' : 𝒜 (-t) * t ^ (x - 1) ≤ 𝒜 (-t) * t ^ (7 : ℕ) :=
              mul_le_mul_of_nonneg_left hle7 (𝒡 _).le
            linarith [𝒡 (-t)]
      _ = 𝔂 1 + 𝔂 8 := by
          rw [𝔸 hi1 hi8, 𝓓 zero_lt_one, 𝓓 (by norm_num)]
          congr 1
          · exact setIntegral_congr_fun measurableSet_Ioi (fun t (_ : 0 < t) => by simp)
          · exact setIntegral_congr_fun measurableSet_Ioi (fun t (_ : 0 < t) => by
              rw [show (8 : ℝ) - 1 = ((7 : ℕ) : ℝ) by norm_num, 𝒱])
      _ = 5041 := by
          rw [𝖟, show (8 : ℝ) = (7 : ℕ) + 1 by norm_num,
            Real.Gamma_nat_eq_factorial, ć]; norm_num
  by_cases hlt1 : z.re < 1
  · have hrec : 𝔂 z.re = 𝔂 (z.re + 1) / z.re := by
      rw [Real.Gamma_add_one hz.ne']; field_simp [hz.ne']
    rw [hrec, div_le_iff₀ hz]
    have hi1 : IntegrableOn (fun t : ℝ => 𝒜 (-t)) (Set.Ioi 0) :=
      (𝓎 zero_lt_one).congr_fun
        (fun t (_ : 0 < t) => by simp) measurableSet_Ioi
    have hi2 : IntegrableOn (fun t : ℝ => 𝒜 (-t) * t) (Set.Ioi 0) :=
      (𝓎 (show (0 : ℝ) < 2 by norm_num)).congr_fun
        (fun t (_ : 0 < t) => by
          change 𝒜 (-t) * t ^ ((2 : ℝ) - 1) = _
          rw [show (2 : ℝ) - 1 = 1 by norm_num, 𝒿]) measurableSet_Ioi
    have hg : 𝔂 (z.re + 1) ≤ 2 := by
      rw [𝓓 (by linarith)]
      calc ∫ t in Set.Ioi (0 : ℝ), 𝒜 (-t) * t ^ (z.re + 1 - 1)
          ≤ ∫ t in Set.Ioi (0 : ℝ), (𝒜 (-t) + 𝒜 (-t) * t) := by
            refine setIntegral_mono_on (𝓎 (by linarith))
              (hi1.add hi2) measurableSet_Ioi (fun t (ht : 0 < t) => ?_)
            rw [add_sub_cancel_right]
            by_cases ht1 : t ≤ 1
            · have := 𝕉 ht.le ht1 hz.le
              nlinarith [𝒡 (-t)]
            · push Not at ht1
              have := (𝒪 ht1.le hlt1.le).trans_eq (𝒿 t)
              nlinarith [𝒡 (-t)]
        _ = 𝔂 1 + 𝔂 2 := by
            rw [𝔸 hi1 hi2, 𝓓 zero_lt_one, 𝓓 (by norm_num)]
            congr 1
            · exact setIntegral_congr_fun measurableSet_Ioi (fun t (_ : 0 < t) => by simp)
            · exact setIntegral_congr_fun measurableSet_Ioi (fun t (_ : 0 < t) => by
                rw [show (2 : ℝ) - 1 = 1 by norm_num, 𝒿])
        _ = 2 := by rw [𝖟, Real.Gamma_two]; norm_num
    linarith
  · push Not at hlt1
    exact (hG18 z.re hlt1 h2).trans (by norm_num)

lemma norm_Gamma_ge_of_re_mem {z : ℂ} (h1 : 1 / 8 ≤ z.re) (h2 : z.re ≤ 7 / 8) :
    (1 / 2000 : ℝ) * 𝒜 (-Real.pi * |z.im|) ≤ ‖𝒥 z‖ := by
  have hrefl := 𝔺 z
  have h1z : ‖𝒥 (1 - z)‖ ≤ 6000 :=
    norm_Gamma_le_of_re_mem (by simp; linarith) (by simp; linarith)
  have hsin : ‖𝓐 (↑Real.pi * z)‖ ≤ 𝒜 (Real.pi * |z.im|) := by
    rw [𝓐]
    have h1' : ‖𝒢 (-(↑Real.pi * z * 𝒞))‖ = 𝒜 (Real.pi * z.im) := by
      rw [𝒸]; congr 1; simp [mul_comm]
    have h2' : ‖𝒢 (↑Real.pi * z * 𝒞)‖ = 𝒜 (-Real.pi * z.im) := by
      rw [𝒸]; congr 1; simp [mul_comm]
    have he1 : 𝒜 (Real.pi * z.im) ≤ 𝒜 (Real.pi * |z.im|) :=
      𝒣.mpr (mul_le_mul_of_nonneg_left (le_abs_self _) 𝒩.le)
    have he2 : 𝒜 (-Real.pi * z.im) ≤ 𝒜 (Real.pi * |z.im|) :=
      𝒣.mpr (by
        rw [neg_mul, ← mul_neg]
        exact mul_le_mul_of_nonneg_left (neg_le_abs _) 𝒩.le)
    rw [norm_div, norm_mul, 𝔪, mul_one, 𝓻,
      show -(↑Real.pi * z) * 𝒞 = -(↑Real.pi * z * 𝒞) by ring]
    have hsub := norm_sub_le (𝒢 (-(↑Real.pi * z * 𝒞)))
      (𝒢 (↑Real.pi * z * 𝒞))
    rw [h1', h2'] at hsub
    linarith
  have hsin_pos : 0 < ‖𝓐 (↑Real.pi * z)‖ := by
    rw [norm_pos_iff]
    intro h0
    rw [ħ] at h0
    rcases h0 with ⟨k, hk⟩
    have hre := congr_arg 𝕍 hk
    simp only [𝓧, 𝔶, 𝔷, zero_mul, sub_zero, ĵ] at hre
    have hzeq : z.re = (k : ℝ) := mul_right_cancel₀ 𝒩.ne' (by linarith)
    have hk0 : (0 : ℤ) < k := by
      by_contra hle; push Not at hle
      have : (k : ℝ) ≤ 0 := by exact_mod_cast hle
      linarith
    have : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk0
    linarith
  have hprod : Real.pi * 𝒜 (-Real.pi * |z.im|) ≤ ‖𝒥 z‖ * 6000 := by
    calc Real.pi * 𝒜 (-Real.pi * |z.im|)
        = Real.pi / 𝒜 (Real.pi * |z.im|) := by
          rw [neg_mul, 𝓑, div_eq_mul_inv]
      _ ≤ Real.pi / ‖𝓐 (↑Real.pi * z)‖ :=
          div_le_div_of_nonneg_left 𝒩.le hsin_pos hsin
      _ = ‖(↑Real.pi : ℂ) / 𝓐 (↑Real.pi * z)‖ := by
          rw [norm_div, 𝒦, 𝒨 𝒩.le]
      _ = ‖𝒥 z‖ * ‖𝒥 (1 - z)‖ := by rw [← hrefl, norm_mul]
      _ ≤ ‖𝒥 z‖ * 6000 := mul_le_mul_of_nonneg_left h1z (norm_nonneg _)
  have hpi : (3 : ℝ) < Real.pi := 𝒬
  have hexp : 0 < 𝒜 (-Real.pi * |z.im|) := 𝒡 _
  nlinarith

lemma norm_Gamma_ge_strip {z : ℂ} (h1 : 1 / 8 ≤ z.re) (h2 : z.re ≤ 3) :
    (1 / 10 ^ 10 : ℝ) * 𝒜 (-Real.pi * |z.im|) ≤ ‖𝒥 z‖ := by
  have hsin_bd : ∀ w : ℂ, ‖𝓐 (↑Real.pi * w)‖ ≤ 𝒜 (Real.pi * |w.im|) := fun w => by
    rw [𝓐, norm_div, 𝓻, norm_mul, norm_I, mul_one]
    have hpm : ∀ s : ℝ, |s| = 1 →
        ‖𝒢 ((s : ℂ) * (↑Real.pi * w * I))‖ ≤ 𝒜 (Real.pi * |w.im|) := fun s hs => by
      rw [𝒸]; apply 𝒣.mpr
      have hr : ((s : ℂ) * (↑Real.pi * w * I)).re = -(s * w.im) * Real.pi := by
        simp [𝓧]; ring
      rw [hr, mul_comm]; refine mul_le_mul_of_nonneg_left ?_ 𝒩.le
      calc -(s * w.im) ≤ |s * w.im| := neg_le_abs _
        _ = |w.im| := by rw [abs_mul, hs, one_mul]
    have ha := hpm (-1) (by norm_num); have hb := hpm 1 (by norm_num)
    simp only [ofReal_neg, ofReal_one, neg_one_mul, one_mul] at ha hb
    rw [div_le_iff₀ zero_lt_two, show -(↑Real.pi * w) * I = -(↑Real.pi * w * I) by ring]
    exact (norm_sub_le _ _).trans (by linarith only [ha, hb])
  have hbase : ∀ w : ℂ, 1 / 8 ≤ w.re → w.re ≤ 5 / 4 →
      (1 / 1000000 : ℝ) * 𝒜 (-Real.pi * |w.im|) ≤ ‖𝒥 w‖ := fun w hw1 hw2 => by
    by_cases hw_eq1 : w = 1
    · subst hw_eq1; simp only [one_im, abs_zero, mul_zero, 𝓱, Ń, norm_one]; norm_num
    have h1w : 1 - w ≠ 0 := sub_ne_zero.mpr (Ne.symm hw_eq1)
    have h2w : ‖𝒥 (2 - w)‖ ≤ 6000 :=
      norm_Gamma_le_of_re_mem (by rw [sub_re]; norm_num; linarith only [hw2])
        (by rw [sub_re]; norm_num; linarith only [hw1])
    have hg2 : 𝒥 (2 - w) = (1 - w) * 𝒥 (1 - w) := by
      simpa only [show (1 : ℂ) - w + 1 = 2 - w by ring] using 𝕨 (1 - w) h1w
    have hid : 𝒥 w * 𝒥 (2 - w) * 𝓐 (↑Real.pi * w) =
        (1 - w) * ↑Real.pi := by
      have hr := 𝔺 w
      by_cases hs0 : 𝓐 (↑Real.pi * w) = 0
      · rw [hs0, div_zero] at hr
        exact absurd hr (mul_ne_zero (𝔅 (by linarith only [hw1]))
          (fun h0 => 𝔅 (by
          have h2r : (2 - w).re = 2 - w.re := by simp
          linarith only [h2r, hw2])
            (by rw [hg2, h0, mul_zero])))
      · rw [hg2, show 𝒥 w * ((1 - w) * 𝒥 (1 - w)) * 𝓐 (↑Real.pi * w) =
          (1 - w) * ((𝒥 w * 𝒥 (1 - w)) * 𝓐 (↑Real.pi * w)) by ring,
          hr, div_mul_cancel₀ _ hs0]
    have hsb : ‖𝓐 (↑Real.pi * w)‖ ≤ 40 * ‖1 - w‖ * 𝒜 (Real.pi * |w.im|) := by
      by_cases hb : ‖1 - w‖ ≤ 1 / 2
      · rw [← Ħ, show (↑Real.pi : ℂ) - ↑Real.pi * w = ↑Real.pi * (1 - w) by ring]
        have hd : ∀ u : ℂ, HasDerivAt (𝕜 := ℂ) (fun v : ℂ => 𝓐 ((Real.pi : ℂ) * v))
            (𝕫 ((Real.pi           : ℂ) * u) * (Real.pi : ℂ)) u := fun u => by
          have hlin : HasDerivAt (𝕜 := ℂ) (fun v : ℂ => (Real.pi : ℂ) * v)
              ((Real.pi : ℂ) * (1 : ℂ)) u :=
            HasDerivAt.const_mul (Real.pi : ℂ) (hasDerivAt_id (𝕜 := ℂ) u)
          rw [mul_one] at hlin
          exact HasDerivAt.comp (𝕜 := ℂ) u (ķ ((Real.pi : ℂ) * u)) hlin
        have hmv := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
          (f := fun u : ℂ => 𝓐 ((Real.pi : ℂ) * u)) (s := Metric.closedBall (0 : ℂ) (1 / 2))
          (f' := fun u => 𝕫 ((Real.pi : ℂ) * u) * (Real.pi : ℂ)) (C := 40)
          (fun u _ => (hd u).hasDerivWithinAt)
          (fun u hu => by
            rw [norm_mul, 𝒦, 𝒨 𝒩.le,
              ← Ĩ, show (↑Real.pi : ℂ) * u + ↑Real.pi / 2 = ↑Real.pi * (u + 1 / 2) by ring]
            have hnu : ‖u‖ ≤ 1 / 2 := by simpa only [Metric.mem_closedBall, dist_zero_right] using hu
            have hui : |(u + 1 / 2).im| ≤ 1 / 2 := by
              have hi : (u + 1 / 2).im = u.im := by simp
              rw [hi]; exact (𝕠 u).trans hnu
            calc ‖𝓐 (↑Real.pi * (u + 1 / 2))‖ * Real.pi
                ≤ 𝒜 2 * 4 := mul_le_mul
                  ((hsin_bd _).trans (𝒣.mpr (by nlinarith only [𝓮, 𝒩, hui])))
                  𝓮.le 𝒩.le (𝒡 _).le
              _ ≤ 40 := by rw [show (2 : ℝ) = 1 + 1 by norm_num, 𝒤]; nlinarith only [𝓇.le, 𝒡 1])
          (convex_closedBall 0 (1 / 2)) (Metric.mem_closedBall_self (by norm_num))
          (by simpa only [Metric.mem_closedBall, dist_zero_right] using hb)
        simp only [mul_zero, ĥ, sub_zero] at hmv
        exact hmv.trans (le_mul_of_one_le_right (by positivity)
          (𝓄 (mul_nonneg 𝒩.le (abs_nonneg w.im))))
      · push Not at hb
        exact (hsin_bd w).trans (by nlinarith only [hb, 𝒡 (Real.pi * |w.im|)])
    have hn := congrArg norm hid
    rw [norm_mul, norm_mul, norm_mul, 𝒦, 𝒨 𝒩.le] at hn
    have hmul : ‖1 - w‖ * Real.pi ≤ ‖𝒥 w‖ * 6000 * (40 * ‖1 - w‖ * 𝒜 (Real.pi * |w.im|)) := by
      rw [← hn]; exact mul_le_mul (mul_le_mul_of_nonneg_left h2w (norm_nonneg _)) hsb (norm_nonneg _) (by positivity)
    have hcancel : Real.pi ≤ ‖𝒥 w‖ * 240000 * 𝒜 (Real.pi * |w.im|) :=
      le_of_mul_le_mul_left (by linarith only [hmul]) (norm_pos_iff.mpr h1w)
    have hm2 := mul_le_mul_of_nonneg_right hcancel (𝒡 (-Real.pi * |w.im|)).le
    rw [mul_assoc (‖𝒥 w‖ * 240000), ← 𝒤, show Real.pi * |w.im| + -Real.pi * |w.im| = 0 by ring, 𝓱, mul_one] at hm2
    have h3 := mul_le_mul_of_nonneg_right 𝒬.le (𝒡 (-Real.pi * |w.im|)).le
    linarith only [hm2, h3, 𝒡 (-Real.pi * |w.im|)]
  have shift : ∀ w : ℂ, 9 / 8 ≤ w.re → (1 / 8) * ‖𝒥 (w - 1)‖ ≤ ‖𝒥 w‖ := fun w hw => by
    have hne : w - 1 ≠ 0 := fun h0 => by have := congrArg 𝕍 h0; simp at this; linarith only [hw, this]
    have hg := 𝕨 (w - 1) hne; rw [sub_add_cancel] at hg
    rw [hg, norm_mul]; refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
    have hr := 𝕟 (w - 1); simp only [sub_re, one_re] at hr
    linarith only [hw, le_abs_self (w.re - 1), hr]
  rw [show (1 / 10 ^ 10 : ℝ) = 1 / 10000000000 by norm_num]
  by_cases ha : z.re ≤ 5 / 4
  · linarith only [hbase z h1 ha, 𝒡 (-Real.pi * |z.im|)]
  · by_cases hb : z.re ≤ 9 / 4
    · have h0 := shift z (by linarith only [ha])
      have h1' := hbase (z - 1) (by simp; linarith only [ha]) (by simp; linarith only [hb])
      simp only [sub_im, one_im, sub_zero] at h1'
      linarith only [h0, h1', 𝒡 (-Real.pi * |z.im|)]
    · have h0 := shift z (by linarith only [hb])
      have h0' := shift (z - 1) (by simp; linarith only [hb])
      have h1' := hbase (z - 1 - 1) (by simp; linarith only [hb]) (by simp; linarith only [h2])
      simp only [sub_im, one_im, sub_zero] at h1'
      linarith only [h0, h0', h1', 𝒡 (-Real.pi * |z.im|)]

lemma norm_logDeriv_Gamma_le {z : ℂ} (h1 : 1 / 8 ≤ z.re) (h2 : z.re ≤ 3) :
    ‖logDeriv 𝒥 z‖ ≤ 10 ^ 15 * 𝒜 (Real.pi * |z.im|) := by
  have hd : ‖deriv 𝒥 z‖ ≤ 96000 := by
    have hdiff : DiffContOnCl ℂ 𝒥 (Metric.ball z (1 / 16)) := by
      refine DifferentiableOn.diffContOnCl ?_
      refine DifferentiableOn.mono (t := {w : ℂ | 0 < w.re}) (fun w (hw : 0 < w.re) =>
        (𝓩 w (fun m hm => by
          rw [hm] at hw; simp at hw; linarith [𝒲 (α := ℝ) m])).differentiableWithinAt)
        (fun w hw => ?_)
      rw [closure_ball z (by norm_num), Metric.mem_closedBall, dist_eq_norm] at hw
      have := abs_le.mp ((abs_re_le_norm (w - z)).trans hw)
      simp only [sub_re] at this; change 0 < w.re; linarith
    have hc := 𝔓
      (by norm_num : (0 : ℝ) < 1 / 16) hdiff (C := 6000) (fun w hw => by
        rw [Metric.mem_sphere, dist_eq_norm] at hw
        have := abs_le.mp ((abs_re_le_norm (w - z)).trans hw.le)
        simp only [sub_re] at this
        exact norm_Gamma_le_of_re_mem (by linarith) (by linarith))
    linarith
  have hlb := norm_Gamma_ge_strip h1 h2
  rw [logDeriv_apply, norm_div, div_le_iff₀ (lt_of_lt_of_le (by positivity) hlb)]
  have h1' : 𝒜 (Real.pi * |z.im|) * 𝒜 (-Real.pi * |z.im|) = 1 := by
    rw [← 𝒤]; ring_nf; exact 𝓱
  calc ‖deriv 𝒥 z‖ ≤ 96000 := hd
    _ = 10 ^ 15 * 𝒜 (Real.pi * |z.im|) *
          ((96000 / 10 ^ 15 : ℝ) * 𝒜 (-Real.pi * |z.im|)) := by
        linear_combination 96000 * h1'.symm
    _ ≤ 10 ^ 15 * 𝒜 (Real.pi * |z.im|) * ‖𝒥 z‖ :=
        mul_le_mul_of_nonneg_left (le_trans (mul_le_mul_of_nonneg_right (by norm_num)
          (𝒡 _).le) hlb) (by positivity)

set_option maxHeartbeats 400000 in
private lemma rect_boundary_inv_sub {a b y₁ y₂ : ℝ} {ρ : ℂ}
    (ha : a < ρ.re) (hb : ρ.re < b) (hy₁ : y₁ < ρ.im) (hy₂ : ρ.im < y₂) :
    (((∫ x : ℝ in a..b, (↑x + ↑y₁ * 𝒞 - ρ)⁻¹) -
        ∫ x : ℝ in a..b, (↑x + ↑y₂ * 𝒞 - ρ)⁻¹) + 𝒞 * ∫ y : ℝ in y₁..y₂, (↑b + ↑y * 𝒞 - ρ)⁻¹) - 𝒞 * ∫ y : ℝ in y₁..y₂, (↑a + ↑y * 𝒞 - ρ)⁻¹ =
    2 * ↑Real.pi * 𝒞 := by

  have hbot : ∫ x : ℝ in a..b, (↑x + ↑y₁ * 𝒞 - ρ)⁻¹ = 𝒺 (↑b + ↑y₁ * 𝒞 - ρ) - 𝒺 (↑a + ↑y₁ * 𝒞 - ρ) := by
    have hslit : ∀ x : ℝ, (↑x + ↑y₁ * 𝒞 - ρ : ℂ) ∈ 𝓰 := fun x =>
      𝓢.mpr (Or.inr (by simp; linarith))
    have hc : Continuous (fun x : ℝ => (↑x + ↑y₁ * 𝒞 - ρ : ℂ)⁻¹) :=
      Continuous.inv₀ ((𝒼.add continuous_const).sub continuous_const) (fun x => 𝓡 (hslit x))
    have hder : ∀ x ∈ 𝓠 a b,
        HasDerivAt (fun t : ℝ => 𝒺 (↑t + ↑y₁ * 𝒞 - ρ))
          ((↑x + ↑y₁ * 𝒞 - ρ)⁻¹) x := fun x _ => by
      have hd : HasDerivAt (fun t : ℝ => (↑t + ↑y₁ * 𝒞 - ρ : ℂ)) 1 x := by
        simpa using ((𝔃.hasDerivAt (x := x)).add_const (↑y₁ * 𝒞)).sub_const ρ
      exact (HasDerivAt.comp (h₂ := 𝒺)
        (h := fun t : ℝ => (↑t + ↑y₁ * 𝒞 - ρ : ℂ))
        x (𝓬 (hslit x)) hd).congr_deriv (mul_one _)
    exact intervalIntegral.integral_eq_sub_of_hasDerivAt hder (hc.intervalIntegrable a b)
  have htop : ∫ x : ℝ in a..b, (↑x + ↑y₂ * 𝒞 - ρ)⁻¹ = 𝒺 (↑b + ↑y₂ * 𝒞 - ρ) - 𝒺 (↑a + ↑y₂ * 𝒞 - ρ) := by
    have hslit : ∀ x : ℝ, (↑x + ↑y₂ * 𝒞 - ρ : ℂ) ∈ 𝓰 := fun x =>
      𝓢.mpr (Or.inr (by simp; linarith))
    have hc : Continuous (fun x : ℝ => (↑x + ↑y₂ * 𝒞 - ρ : ℂ)⁻¹) :=
      Continuous.inv₀ ((𝒼.add continuous_const).sub continuous_const) (fun x => 𝓡 (hslit x))
    have hder : ∀ x ∈ 𝓠 a b,
        HasDerivAt (fun t : ℝ => 𝒺 (↑t + ↑y₂ * 𝒞 - ρ))
          ((↑x + ↑y₂ * 𝒞 - ρ)⁻¹) x := fun x _ => by
      have hd : HasDerivAt (fun t : ℝ => (↑t + ↑y₂ * 𝒞 - ρ : ℂ)) 1 x := by
        simpa using ((𝔃.hasDerivAt (x := x)).add_const (↑y₂ * 𝒞)).sub_const ρ
      exact (HasDerivAt.comp (h₂ := 𝒺)
        (h := fun t : ℝ => (↑t + ↑y₂ * 𝒞 - ρ : ℂ))
        x (𝓬 (hslit x)) hd).congr_deriv (mul_one _)
    exact intervalIntegral.integral_eq_sub_of_hasDerivAt hder (hc.intervalIntegrable a b)
  have hright : 𝒞 * (∫ y : ℝ in y₁..y₂, (↑b + ↑y * 𝒞 - ρ)⁻¹) = 𝒺 (↑b + ↑y₂ * 𝒞 - ρ) - 𝒺 (↑b + ↑y₁ * 𝒞 - ρ) := by
    have hslit : ∀ y : ℝ, (↑b + ↑y * 𝒞 - ρ : ℂ) ∈ 𝓰 := fun y =>
      𝓢.mpr (Or.inl (by simp; linarith))
    rw [← intervalIntegral.integral_const_mul]
    have hc : Continuous (fun y : ℝ => 𝒞 * (↑b + ↑y * 𝒞 - ρ : ℂ)⁻¹) :=
      continuous_const.mul (Continuous.inv₀ ((continuous_const.add (𝒼.mul continuous_const)).sub continuous_const)
        (fun y => 𝓡 (hslit y)))
    have hder : ∀ y ∈ 𝓠 y₁ y₂,
        HasDerivAt (fun t : ℝ => 𝒺 (↑b + ↑t * 𝒞 - ρ))
          (𝒞 * (↑b + ↑y * 𝒞 - ρ)⁻¹) y := fun y _ => by
      have h0 : HasDerivAt (fun t : ℝ => (t : ℂ)) 1 y := 𝔃.hasDerivAt (x := y)
      have hd : HasDerivAt (fun t : ℝ => (↑b + ↑t * 𝒞 - ρ : ℂ)) 𝒞 y :=
        (((h0.mul_const 𝒞).const_add (b : ℂ)).sub_const ρ).congr_deriv (one_mul _)
      have hc0 := HasDerivAt.comp (h₂ := 𝒺)
        (h := fun t : ℝ => (↑b + ↑t * 𝒞 - ρ : ℂ))
        y (𝓬 (hslit y)) hd
      exact hc0.congr_deriv (by
        change (↑b + ↑y * 𝒞 - ρ)⁻¹ * 𝒞 = 𝒞 * (↑b + ↑y * 𝒞 - ρ)⁻¹
        rw [mul_comm])
    exact intervalIntegral.integral_eq_sub_of_hasDerivAt hder (hc.intervalIntegrable y₁ y₂)
  have hleft : 𝒞 * (∫ y : ℝ in y₁..y₂, (↑a + ↑y * 𝒞 - ρ)⁻¹) = 𝒺 (-(↑a + ↑y₂ * 𝒞 - ρ)) - 𝒺 (-(↑a + ↑y₁ * 𝒞 - ρ)) := by
    have hslit : ∀ y : ℝ, (-(↑a + ↑y * 𝒞 - ρ) : ℂ) ∈ 𝓰 := fun y =>
      𝓢.mpr (Or.inl (by simp; linarith))
    rw [← intervalIntegral.integral_const_mul]
    have hc : Continuous (fun y : ℝ => 𝒞 * (↑a + ↑y * 𝒞 - ρ : ℂ)⁻¹) :=
      continuous_const.mul (Continuous.inv₀ (by fun_prop)
        (fun y => neg_ne_zero.mp (𝓡 (hslit y))))
    have hder : ∀ y ∈ 𝓠 y₁ y₂,
        HasDerivAt (fun t : ℝ => 𝒺 (-(↑a + ↑t * 𝒞 - ρ)))
          (𝒞 * (↑a + ↑y * 𝒞 - ρ)⁻¹) y := fun y _ => by
      have hd : HasDerivAt (fun t : ℝ => (-(↑a + ↑t * 𝒞 - ρ) : ℂ)) (-𝒞) y :=
        ((((𝔃.hasDerivAt (x := y)).mul_const 𝒞).const_add
          (a : ℂ)).sub_const ρ).neg.congr_deriv (by simp)
      have hne : (↑a + ↑y * 𝒞 - ρ : ℂ) ≠ 0 :=
        neg_ne_zero.mp (𝓡 (hslit y))
      have hc0 := HasDerivAt.comp (h₂ := 𝒺)
        (h := fun t : ℝ => (-(↑a + ↑t * 𝒞 - ρ) : ℂ))
        y (𝓬 (hslit y)) hd
      exact hc0.congr_deriv (by
        change (-(↑a + ↑y * 𝒞 - ρ))⁻¹ * (-𝒞) = 𝒞 * (↑a + ↑y * 𝒞 - ρ)⁻¹
        rw [inv_neg, mul_neg, neg_mul, neg_neg, mul_comm])
    exact intervalIntegral.integral_eq_sub_of_hasDerivAt hder (hc.intervalIntegrable y₁ y₂)
  rw [hbot, htop, hright, hleft]
  have hlog_neg_pos : ∀ w : ℂ, 0 < w.im → 𝒺 (-w) = 𝒺 w - ↑Real.pi * 𝒞 := by
    intro w hw
    have harg : (-w).arg = w.arg - Real.pi := Ŀ hw
    apply 𝓼
    · simp [𝕑]
    · simp [𝖌, harg]
  have hlog_neg_neg : ∀ w : ℂ, w.im < 0 → 𝒺 (-w) = 𝒺 w + ↑Real.pi * 𝒞 := by
    intro w hw
    have harg : (-w).arg = w.arg + Real.pi := ŀ hw
    apply 𝓼
    · simp [𝕑]
    · simp [𝖌, harg]
  rw [hlog_neg_pos (↑a + ↑y₂ * 𝒞 - ρ) (by simp; linarith),
    hlog_neg_neg (↑a + ↑y₁ * 𝒞 - ρ) (by simp; linarith)]
  ring

lemma entire_factor_zeros {f : ℂ → ℂ} (hf : Differentiable ℂ f)
    {c₀ : ℂ} (hfc₀ : f c₀ ≠ 0) (K : Set ℂ) (hK : IsCompact K) :
    ∃ (Z : Finset ℂ) (m : ℂ → ℕ) (g : ℂ → ℂ),
      (∀ ρ, ρ ∈ Z ↔ ρ ∈ K ∧ f ρ = 0) ∧
      (∀ ρ ∈ Z, 1 ≤ m ρ ∧ (m ρ : ℕ∞) = analyticOrderAt f ρ) ∧
      Differentiable ℂ g ∧
      (∀ z ∈ K, g z ≠ 0) ∧
      (∀ z : ℂ, f z = g z * ∏ ρ ∈ Z, (z - ρ) ^ m ρ) := by
  have han : ∀ z, AnalyticAt ℂ f z := fun z => hf.analyticAt z
  have hord_ne_top : ∀ z, analyticOrderAt f z ≠ ⊤ := by
    intro z htop
    have han_on : AnalyticOnNhd ℂ f 𝕾 := fun w _ => han w
    have hzero := han_on.eqOn_zero_of_preconnected_of_eventuallyEq_zero
      isPreconnected_univ (𝔕 z) (analyticOrderAt_eq_top.mp htop) (𝔕 c₀)
    exact hfc₀ hzero
  have hfin : (K ∩ {z | f z = 0}).Finite := by
    by_contra hinf
    let e := Set.Infinite.natEmbedding _ hinf
    obtain ⟨z₀, _, φ, hφ, hlim⟩ := hK.tendsto_subseq (fun n => (e n).2.1)
    have hfreq : ∃ᶠ z in 𝓝[≠] z₀, f z = 0 := by
      rw [Filter.frequently_iff]
      intro U hU
      rw [mem_nhdsWithin] at hU
      rcases hU with ⟨V, hVopen, hz₀V, hVU⟩
      obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp (hlim.eventually (hVopen.mem_nhds hz₀V))
      by_cases h1 : ((e (φ N)).1 : ℂ) ≠ z₀
      · exact ⟨(e (φ N)).1, hVU ⟨hN N le_rfl, h1⟩, (e (φ N)).2.2⟩
      · push Not at h1
        have h2 : ((e (φ (N + 1))).1 : ℂ) ≠ z₀ := fun heq =>
          (Nat.ne_of_lt (hφ (Nat.lt_succ_self N))) (e.injective (Subtype.ext (h1.trans heq.symm)))
        exact ⟨(e (φ (N + 1))).1, hVU ⟨hN (N + 1) (𝔎 N), h2⟩, (e (φ (N + 1))).2.2⟩
    exact hord_ne_top z₀ (analyticOrderAt_eq_top.mpr
      ((han z₀).frequently_zero_iff_eventually_zero.mp hfreq))
  let Z : Finset ℂ := hfin.toFinset
  let m : ℂ → ℕ := fun ρ => analyticOrderNatAt f ρ
  have hm : ∀ ρ ∈ Z, 1 ≤ m ρ ∧ (m ρ : ℕ∞) = analyticOrderAt f ρ := by
    intro ρ hρ
    have hcast : (m ρ : ℕ∞) = analyticOrderAt f ρ := 𝓊 (hord_ne_top ρ)
    have hfρ : f ρ = 0 := (hfin.mem_toFinset.mp hρ).2
    have hne0 : analyticOrderAt f ρ ≠ 0 := by
      rwa [ne_eq, (han ρ).analyticOrderAt_eq_zero, not_not]
    have hm_pos : 1 ≤ m ρ := by
      rcases Nat.eq_zero_or_pos (m ρ) with h0 | hp
      · exfalso; apply hne0; rw [← hcast, h0]; rfl
      · exact hp
    exact ⟨hm_pos, hcast⟩

  have hdiv : ∀ S : Finset ℂ, S ⊆ Z →
      ∃ g : ℂ → ℂ, Differentiable ℂ g ∧ (∀ ρ ∈ S, g ρ ≠ 0) ∧
        ∀ z, f z = g z * ∏ ρ ∈ S, (z - ρ) ^ m ρ := by
    intro S
    induction S using 𝔐 with
    | empty => exact fun _ => ⟨f, hf, by simp, by simp⟩
    | @insert ρ S hρS ih =>
      intro hsub
      obtain ⟨g₀, hg₀, hnzS, hfac₀⟩ := ih (𝕕 (𝕱 ρ S) hsub)
      have hρZ : ρ ∈ Z := hsub (𝕦 ρ S)
      have hprod_nz : (∏ w ∈ S, (ρ - w) ^ m w) ≠ 0 :=
        𝔀.mpr (fun w hw =>
          pow_ne_zero _ (sub_ne_zero.mpr (fun heq => hρS (heq ▸ hw))))

      have hord_g₀ : analyticOrderAt g₀ ρ = (m ρ : ℕ∞) := by
        have hfeq : f = g₀ * (fun z => ∏ w ∈ S, (z - w) ^ m w) := funext hfac₀
        have hp_an : AnalyticAt ℂ (fun z => ∏ w ∈ S, (z - w) ^ m w) ρ := by
          have hd : Differentiable ℂ (fun z : ℂ => ∏ w ∈ S, (z - w) ^ m w) := by fun_prop
          exact hd.analyticAt ρ
        have hord_p : analyticOrderAt (fun z => ∏ w ∈ S, (z - w) ^ m w) ρ = 0 :=
          hp_an.analyticOrderAt_eq_zero.mpr hprod_nz
        have hmul_ord := analyticOrderAt_mul (hg₀.analyticAt ρ) hp_an
        rw [← hfeq, ← (hm ρ hρZ).2, hord_p, add_zero] at hmul_ord
        exact hmul_ord.symm

      have hextr : ∀ k : ℕ, ∀ h : ℂ → ℂ, Differentiable ℂ h →
          analyticOrderAt h ρ = (k : ℕ∞) →
          ∃ h₁ : ℂ → ℂ, Differentiable ℂ h₁ ∧ h₁ ρ ≠ 0 ∧ ∀ z, h z = h₁ z * (z - ρ) ^ k := by
        intro k
        induction k with
        | zero =>
          intro h hh hord
          refine ⟨h, hh, (hh.analyticAt ρ).analyticOrderAt_eq_zero.mp hord, fun z => by simp⟩
        | succ k ihk =>
          intro h hh hord
          have hh0 : h ρ = 0 := by
            by_contra hne
            have := (hh.analyticAt ρ).analyticOrderAt_eq_zero.mpr hne
            rw [hord] at this; exact ENat.natCast_inj.mp this |> 𝕏 k
          let d := dslope h ρ
          have hd : Differentiable ℂ d :=
            differentiableOn_univ.mp ((𝔄 (s := 𝕾)
              𝕊).mpr hh.differentiableOn)
          have hfac_d : ∀ z, h z = (z - ρ) * d z := fun z => by
            have := sub_smul_dslope h ρ z
            rw [hh0, sub_zero, smul_eq_mul] at this
            exact this.symm
          have hord_d : analyticOrderAt d ρ = (k : ℕ∞) := by
            have hheq : h = (fun z => (z - ρ) ^ 1) * d := by ext z; simp [hfac_d z]
            have hmul := analyticOrderAt_mul (f := fun z : ℂ => (z - ρ) ^ 1) (g := d)
              (by fun_prop) (hd.analyticAt ρ)
            have hlin : analyticOrderAt (fun z : ℂ => (z - ρ) ^ 1) ρ = (1 : ℕ∞) :=
              analyticOrderAt_centeredMonomial (𝕜 := ℂ) (z₀ := ρ) (n := 1)
            rw [← hheq, hord, hlin] at hmul
            have : (1 : ℕ∞) + analyticOrderAt d ρ = ((1 + k : ℕ) : ℕ∞) := by
              rw [add_comm 1 k]; exact hmul.symm
            have hdt : analyticOrderAt d ρ ≠ ⊤ := fun ht => by
              rw [ht, add_top] at this; exact ENat.natCast_ne_top _ this.symm
            set n : ℕ := analyticOrderNatAt d ρ
            have hn : (n : ℕ∞) = analyticOrderAt d ρ := 𝓊 hdt
            rw [← hn] at this
            have h1n : ((1 + n : ℕ) : ℕ∞) = ((1 + k : ℕ) : ℕ∞) := by
              simpa only [Ċ, 𝓷] using this
            exact hn.symm.trans (congr_arg Nat.cast (Nat.add_left_cancel (ENat.natCast_inj.mp h1n)))
          obtain ⟨h₁, hh₁, h₁nz, h₁fac⟩ := ihk d hd hord_d
          exact ⟨h₁, hh₁, h₁nz, fun z => by rw [hfac_d z, h₁fac z, pow_succ]; ring⟩
      obtain ⟨g₁, hg₁, hg₁nz, hg₁fac⟩ := hextr (m ρ) g₀ hg₀ hord_g₀
      refine ⟨g₁, hg₁, fun w hw => ?_, fun z => ?_⟩
      · rcases Finset.mem_insert.mp hw with rfl | hwS
        · exact hg₁nz
        · intro h0
          have := hg₁fac w
          rw [h0, zero_mul] at this
          exact hnzS w hwS this
      · rw [hfac₀ z, hg₁fac z, 𝓽 hρS]; ring
  obtain ⟨g, hg, hnzZ, hfac⟩ := hdiv Z (𝕙 Z)
  refine ⟨Z, m, g, fun ρ => by simp [Z], hm, hg, fun z hzK hgz => ?_, hfac⟩
  have hfz : f z = 0 := by rw [hfac z, hgz, zero_mul]
  exact hnzZ z (hfin.mem_toFinset.mpr ⟨hzK, hfz⟩) hgz

lemma rect_logDeriv_mul_eq {f φ : ℂ → ℂ} (hf : Differentiable ℂ f) (hφ : Differentiable ℂ φ)
    {c₀ : ℂ} (hfc₀ : f c₀ ≠ 0) {a b y₁ y₂ : ℝ} (hab : a < b) (hy : y₁ < y₂)
    (hbdy : ∀ z ∈ Set.Icc a b ×ℂ Set.Icc y₁ y₂,
      (z.re = a ∨ z.re = b ∨ z.im = y₁ ∨ z.im = y₂) → f z ≠ 0) :
    ∃ (Z : Finset ℂ),
      (∀ ρ, ρ ∈ Z ↔ ρ ∈ Set.Ioo a b ×ℂ Set.Ioo y₁ y₂ ∧ f ρ = 0) ∧
      (((∫ x : ℝ in a..b, logDeriv f (↑x + ↑y₁ * 𝒞) * φ (↑x + ↑y₁ * 𝒞)) -
          ∫ x : ℝ in a..b, logDeriv f (↑x + ↑y₂ * 𝒞) * φ (↑x + ↑y₂ * 𝒞)) + 𝒞 * ∫ y : ℝ in y₁..y₂,
            logDeriv f (↑b + ↑y * 𝒞) * φ (↑b + ↑y * 𝒞)) - 𝒞 * ∫ y : ℝ in y₁..y₂,
          logDeriv f (↑a + ↑y * 𝒞) * φ (↑a + ↑y * 𝒞) =
      (2 * ↑Real.pi * 𝒞) * ∑ ρ ∈ Z, (analyticOrderNatAt f ρ : ℂ) * φ ρ := by
  let R := Set.Icc a b ×ℂ Set.Icc y₁ y₂
  have hRcomp : IsCompact R := isCompact_Icc.reProdIm isCompact_Icc
  obtain ⟨Z, m, g, hZ, hm, hg, hgnz, hfac⟩ := entire_factor_zeros hf hfc₀ R hRcomp
  have hZopen : ∀ ρ, ρ ∈ Z ↔ ρ ∈ Set.Ioo a b ×ℂ Set.Ioo y₁ y₂ ∧ f ρ = 0 := by
    intro ρ; rw [hZ]
    constructor
    · rintro ⟨⟨⟨h1, h2⟩, ⟨h3, h4⟩⟩, hf0⟩
      refine ⟨⟨⟨lt_of_le_of_ne h1 (fun h => hbdy ρ ⟨⟨h1, h2⟩, ⟨h3, h4⟩⟩ (Or.inl h.symm) hf0),
        lt_of_le_of_ne h2 (fun h => hbdy ρ ⟨⟨h1, h2⟩, ⟨h3, h4⟩⟩ (Or.inr (Or.inl h)) hf0)⟩,
        ⟨lt_of_le_of_ne h3 (fun h => hbdy ρ ⟨⟨h1, h2⟩, ⟨h3, h4⟩⟩ (Or.inr (Or.inr (Or.inl h.symm))) hf0),
         lt_of_le_of_ne h4 (fun h => hbdy ρ ⟨⟨h1, h2⟩, ⟨h3, h4⟩⟩ (Or.inr (Or.inr (Or.inr h))) hf0)⟩⟩, hf0⟩
    · rintro ⟨⟨⟨h1, h2⟩, ⟨h3, h4⟩⟩, hf0⟩
      exact ⟨⟨⟨h1.le, h2.le⟩, ⟨h3.le, h4.le⟩⟩, hf0⟩
  have hm_eq : ∀ ρ ∈ Z, m ρ = analyticOrderNatAt f ρ := by
    intro ρ hρ
    have h1 := (hm ρ hρ).2
    rw [← 𝓊 (fun h => by rw [h] at h1; exact ENat.natCast_ne_top _ h1)] at h1
    exact ENat.natCast_inj.mp h1
  let B : (ℂ → ℂ) → ℂ := fun F =>
    (((∫ x : ℝ in a..b, F (↑x + ↑y₁ * 𝒞)) -
        ∫ x : ℝ in a..b, F (↑x + ↑y₂ * 𝒞)) + 𝒞 * ∫ y : ℝ in y₁..y₂, F (↑b + ↑y * 𝒞)) - 𝒞 * ∫ y : ℝ in y₁..y₂, F (↑a + ↑y * 𝒞)
  let Bdy : Set ℂ := {z ∈ R | z.re = a ∨ z.re = b ∨ z.im = y₁ ∨ z.im = y₂}
  have hlogd : ∀ z ∈ Bdy, logDeriv f z * φ z =
      logDeriv g z * φ z + ∑ ρ ∈ Z, (m ρ : ℂ) * (dslope φ ρ z + φ ρ * (z - ρ)⁻¹) := by
    intro z ⟨hzR, hzb⟩
    have hfz : f z ≠ 0 := hbdy z hzR hzb
    have hgz : g z ≠ 0 := hgnz z hzR
    have hznρ : ∀ ρ ∈ Z, z - ρ ≠ 0 := fun ρ hρ h0 => by
      rw [sub_eq_zero.mp h0] at hfz; exact hfz (hZopen ρ |>.mp hρ).2
    have hfeq : f = g * (fun w => ∏ ρ ∈ Z, (w - ρ) ^ m ρ) := funext hfac
    have hld_mul : logDeriv f z = logDeriv g z +
        logDeriv (fun w => ∏ ρ ∈ Z, (w - ρ) ^ m ρ) z := by
      rw [hfeq]
      exact logDeriv_mul z hgz
        (𝔀.mpr fun ρ hρ => pow_ne_zero _ (hznρ ρ hρ))
        (hg z) (by fun_prop)
    have hld_pr : logDeriv (fun w => ∏ ρ ∈ Z, (w - ρ) ^ m ρ) z =
        ∑ ρ ∈ Z, logDeriv (fun w => (w - ρ) ^ m ρ) z :=
      logDeriv_prod (s := Z) (x := z) (fun ρ hρ => pow_ne_zero _ (hznρ ρ hρ))
        (fun ρ _ => by fun_prop)
    rw [hld_mul, hld_pr]
    have hsum : ∑ ρ ∈ Z, logDeriv (fun w => (w - ρ) ^ m ρ) z =
        ∑ ρ ∈ Z, (m ρ : ℂ) * (z - ρ)⁻¹ := by
      refine 𝒶 rfl (fun ρ hρ => ?_)
      have hd : HasDerivAt (fun w : ℂ => (w - ρ) ^ m ρ)
          ((m ρ : ℂ) * (z - ρ) ^ (m ρ - 1) * 1) z :=
        HasDerivAt.pow ((hasDerivAt_id z).sub_const ρ) (m ρ)
      rw [logDeriv_apply, hd.deriv, mul_one]
      have hm1 : 1 ≤ m ρ := (hm ρ hρ).1
      have hpow : (z - ρ) ^ m ρ = (z - ρ) ^ (m ρ - 1) * (z - ρ) := by
        rw [← pow_succ, 𝖋 hm1]
      rw [hpow]
      have hne1 : (z - ρ) ^ (m ρ - 1) ≠ 0 := pow_ne_zero _ (hznρ ρ hρ)
      field_simp [hne1, hznρ ρ hρ]
    rw [hsum, add_mul, 𝓳]
    congr 1
    refine 𝒶 rfl (fun ρ hρ => ?_)
    have hds : dslope φ ρ z = (φ z - φ ρ) * (z - ρ)⁻¹ := by
      rw [dslope_of_ne _ (sub_ne_zero.mp (hznρ ρ hρ)), slope_def_field, div_eq_mul_inv]
    rw [hds]; field_simp [hznρ ρ hρ]; ring
  have hB_holo : ∀ F : ℂ → ℂ, DifferentiableOn ℂ F R → B F = 0 := by
    intro F hF
    have := 𝔋 F
      (↑a + ↑y₁ * 𝒞) (↑b + ↑y₂ * 𝒞)
      (by simpa [R, 𝓆 hab.le, 𝓆 hy.le] using hF)
    simpa [B, smul_eq_mul] using this
  have hB_add : ∀ F₁ F₂ : ℂ → ℂ, ContinuousOn F₁ Bdy → ContinuousOn F₂ Bdy →
      B (fun z => F₁ z + F₂ z) = B F₁ + B F₂ := by
    intro F₁ F₂ h1 h2
    have hmem1 : 𝕝 (fun x : ℝ => (↑x + ↑y₁ * 𝒞 : ℂ)) (𝓠 a b) Bdy :=
      fun x hx => by
        rw [𝓆 hab.le] at hx
        exact ⟨⟨by simpa using hx, by simp [hy.le]⟩, Or.inr (Or.inr (Or.inl (by simp)))⟩
    have hmem2 : 𝕝 (fun x : ℝ => (↑x + ↑y₂ * 𝒞 : ℂ)) (𝓠 a b) Bdy :=
      fun x hx => by
        rw [𝓆 hab.le] at hx
        exact ⟨⟨by simpa using hx, by simp [hy.le]⟩, Or.inr (Or.inr (Or.inr (by simp)))⟩
    have hmem3 : 𝕝 (fun y : ℝ => (↑b + ↑y * 𝒞 : ℂ)) (𝓠 y₁ y₂) Bdy :=
      fun y hy' => by
        rw [𝓆 hy.le] at hy'
        exact ⟨⟨by simp [hab.le], by simpa using hy'⟩, Or.inr (Or.inl (by simp))⟩
    have hmem4 : 𝕝 (fun y : ℝ => (↑a + ↑y * 𝒞 : ℂ)) (𝓠 y₁ y₂) Bdy :=
      fun y hy' => by
        rw [𝓆 hy.le] at hy'
        exact ⟨⟨by simp [hab.le], by simpa using hy'⟩, Or.inl (by simp)⟩
    have hc1 : ContinuousOn (fun x : ℝ => (↑x + ↑y₁ * 𝒞 : ℂ)) (𝓠 a b) := by fun_prop
    have hc2 : ContinuousOn (fun x : ℝ => (↑x + ↑y₂ * 𝒞 : ℂ)) (𝓠 a b) := by fun_prop
    have hc3 : ContinuousOn (fun y : ℝ => (↑b + ↑y * 𝒞 : ℂ)) (𝓠 y₁ y₂) := by fun_prop
    have hc4 : ContinuousOn (fun y : ℝ => (↑a + ↑y * 𝒞 : ℂ)) (𝓠 y₁ y₂) := by fun_prop
    have hi : ∀ G : ℂ → ℂ, ContinuousOn G Bdy →
        IntervalIntegrable (fun x : ℝ => G (↑x + ↑y₁ * 𝒞)) volume a b ∧
        IntervalIntegrable (fun x : ℝ => G (↑x + ↑y₂ * 𝒞)) volume a b ∧
        IntervalIntegrable (fun y : ℝ => G (↑b + ↑y * 𝒞)) volume y₁ y₂ ∧
        IntervalIntegrable (fun y : ℝ => G (↑a + ↑y * 𝒞)) volume y₁ y₂ := fun G hG =>
      ⟨(hG.comp hc1 hmem1).intervalIntegrable,
       (hG.comp hc2 hmem2).intervalIntegrable,
       (hG.comp hc3 hmem3).intervalIntegrable,
       (hG.comp hc4 hmem4).intervalIntegrable⟩
    obtain ⟨i11, i12, i13, i14⟩ := hi F₁ h1
    obtain ⟨i21, i22, i23, i24⟩ := hi F₂ h2
    dsimp only [B]
    rw [intervalIntegral.integral_add i11 i21, intervalIntegral.integral_add i12 i22,
      intervalIntegral.integral_add i13 i23, intervalIntegral.integral_add i14 i24]
    ring
  have hB_congr : ∀ F₁ F₂ : ℂ → ℂ, (∀ z ∈ Bdy, F₁ z = F₂ z) → B F₁ = B F₂ := by
    intro F₁ F₂ heq
    have he1 : ∫ x : ℝ in a..b, F₁ (↑x + ↑y₁ * 𝒞) =
        ∫ x : ℝ in a..b, F₂ (↑x + ↑y₁ * 𝒞) :=
      intervalIntegral.integral_congr fun x hx => heq _
        ⟨⟨by simpa [hab.le] using hx, by simp [hy.le]⟩, Or.inr (Or.inr (Or.inl (by simp)))⟩
    have he2 : ∫ x : ℝ in a..b, F₁ (↑x + ↑y₂ * 𝒞) =
        ∫ x : ℝ in a..b, F₂ (↑x + ↑y₂ * 𝒞) :=
      intervalIntegral.integral_congr fun x hx => heq _
        ⟨⟨by simpa [hab.le] using hx, by simp [hy.le]⟩, Or.inr (Or.inr (Or.inr (by simp)))⟩
    have he3 : ∫ y : ℝ in y₁..y₂, F₁ (↑b + ↑y * 𝒞) =
        ∫ y : ℝ in y₁..y₂, F₂ (↑b + ↑y * 𝒞) :=
      intervalIntegral.integral_congr fun y hy' => heq _
        ⟨⟨by simp [hab.le], by simpa [hy.le] using hy'⟩, Or.inr (Or.inl (by simp))⟩
    have he4 : ∫ y : ℝ in y₁..y₂, F₁ (↑a + ↑y * 𝒞) =
        ∫ y : ℝ in y₁..y₂, F₂ (↑a + ↑y * 𝒞) :=
      intervalIntegral.integral_congr fun y hy' => heq _
        ⟨⟨by simp [hab.le], by simpa [hy.le] using hy'⟩, Or.inl (by simp)⟩
    dsimp only [B]; rw [he1, he2, he3, he4]
  have hB_cmul : ∀ (c : ℂ) (F : ℂ → ℂ), B (fun z => c * F z) = c * B F := by
    intro c F; dsimp only [B]
    simp only [intervalIntegral.integral_const_mul]; ring
  have hg_diff : DifferentiableOn ℂ (fun z => logDeriv g z * φ z) R := by
    intro z hz
    simp only [logDeriv_apply]
    exact (((hg.deriv z).div (hg z) (hgnz z hz)).mul (hφ z)).differentiableWithinAt
  have hterm_cont : ∀ ρ ∈ Z, ContinuousOn
      (fun z => (m ρ : ℂ) * (dslope φ ρ z + φ ρ * (z - ρ)⁻¹)) Bdy := by
    intro ρ hρ
    have hd : Differentiable ℂ (dslope φ ρ) :=
      differentiableOn_univ.mp ((𝔄 𝕊).mpr
        hφ.differentiableOn)
    refine continuousOn_const.mul (hd.continuous.continuousOn.add (continuousOn_const.mul ?_))
    refine ContinuousOn.inv₀ (by fun_prop) (fun z ⟨hzR, hzb⟩ h0 => ?_)
    have := hbdy z hzR hzb
    rw [sub_eq_zero.mp h0] at this
    exact this (hZopen ρ |>.mp hρ).2
  have hB_sum : ∀ S : Finset ℂ, S ⊆ Z →
      B (fun z => ∑ ρ ∈ S, (m ρ : ℂ) * (dslope φ ρ z + φ ρ * (z - ρ)⁻¹)) =
        (2 * ↑Real.pi * 𝒞) * ∑ ρ ∈ S, (m ρ : ℂ) * φ ρ := by
    intro S
    induction S using 𝔐 with
    | empty => intro _; simp [B]
    | @insert ρ S hρS ih =>
      intro hsub
      have hρZ : ρ ∈ Z := hsub (𝕦 ρ S)
      have hSZ : S ⊆ Z := 𝕕 (𝕱 ρ S) hsub
      have hfn : (fun z => ∑ w ∈ insert ρ S, (m w : ℂ) * (dslope φ w z + φ w * (z - w)⁻¹)) =
          fun z => (m ρ : ℂ) * (dslope φ ρ z + φ ρ * (z - ρ)⁻¹) +
            ∑ w ∈ S, (m w : ℂ) * (dslope φ w z + φ w * (z - w)⁻¹) := by
        ext z; exact 𝖃 hρS
      rw [hfn, hB_add _ _ (hterm_cont ρ hρZ)
        (continuousOn_finsetSum S (fun w hw => hterm_cont w (hSZ hw))),
        ih hSZ, 𝖃 hρS,
        hB_cmul (m ρ : ℂ) (fun z => dslope φ ρ z + φ ρ * (z - ρ)⁻¹)]
      have hd : Differentiable ℂ (dslope φ ρ) :=
        differentiableOn_univ.mp ((𝔄 𝕊).mpr
          hφ.differentiableOn)
      have hinv_cont : ContinuousOn (fun z => φ ρ * (z - ρ)⁻¹) Bdy :=
        continuousOn_const.mul (ContinuousOn.inv₀ (by fun_prop) (fun z ⟨hzR, hzb⟩ h0 => by
          have := hbdy z hzR hzb; rw [sub_eq_zero.mp h0] at this
          exact this (hZopen ρ |>.mp hρZ).2))
      rw [hB_add _ _ hd.continuous.continuousOn hinv_cont,
        hB_holo _ hd.differentiableOn, zero_add, hB_cmul (φ ρ) (fun z => (z - ρ)⁻¹)]
      rcases (hZopen ρ).mp hρZ with ⟨⟨⟨h1, h2⟩, ⟨h3, h4⟩⟩, _⟩
      have hrect : B (fun z => (z - ρ)⁻¹) = 2 * ↑Real.pi * 𝒞 :=
        rect_boundary_inv_sub h1 h2 h3 h4
      rw [hrect]; ring
  refine ⟨Z, hZopen, ?_⟩
  change B (fun z => logDeriv f z * φ z) = _
  rw [hB_congr _ _ hlogd,
    hB_add _ _ (hg_diff.continuousOn.mono (fun z hz => hz.1))
      (continuousOn_finsetSum Z hterm_cont),
    hB_holo _ hg_diff, zero_add, hB_sum Z (𝕙 Z)]
  congr 1
  exact 𝒶 rfl (fun ρ hρ => by rw [hm_eq ρ hρ])

private lemma logDeriv_ball_le {g : ℂ → ℂ} (hg : Differentiable ℂ g)
    {c : ℂ} {B : ℝ} (hB : 0 < B) (hgnz : ∀ z ∈ Metric.closedBall c 4, g z ≠ 0)
    (hbd : ∀ z ∈ Metric.closedBall c 4, 𝒝 (‖g z‖ / ‖g c‖) ≤ B) :
    ∀ z : ℂ, ‖z - c‖ ≤ 3 → ‖logDeriv g z‖ ≤ 28 * B := by
  have hc4 : c ∈ Metric.ball c 4 := Metric.mem_ball_self (by norm_num)
  have hgc : g c ≠ 0 := hgnz c (Metric.ball_subset_closedBall hc4)
  have hsc : IsSimplyConnected (Metric.ball c 4) :=
    have : ContractibleSpace (Metric.ball c 4) :=
      (convex_ball c 4).contractibleSpace ⟨c, hc4⟩
    SimplyConnectedSpace.ofContractible _
  obtain ⟨L, hLcont, hLexp⟩ := ĺ
    hsc Metric.isOpen_ball (hg.div_const (g c)).continuous.continuousOn
    (by rintro ⟨z, hz, h0⟩; exact div_ne_zero (hgnz z (Metric.ball_subset_closedBall hz)) hgc h0)
  let h : ℂ → ℂ := fun z => L z - L c
  have hhexp : ∀ z ∈ Metric.ball c 4, 𝒢 (h z) = g z / g c := fun z hz => by
    have h1 : 𝒢 (L z) = g z / g c := hLexp hz
    have h2 : 𝒢 (L c) = g c / g c := hLexp hc4
    dsimp only [h]; rw [𝖉, h1, h2, div_self hgc, div_one]
  have hh_deriv : ∀ z ∈ Metric.ball c 4, HasDerivAt h (logDeriv g z) z := fun z hz => by
    have hgz : g z ≠ 0 := hgnz z (Metric.ball_subset_closedBall hz)
    have hcont : ContinuousAt h z :=
      (hLcont.continuousAt (Metric.isOpen_ball.mem_nhds hz)).sub continuousAt_const
    have hloc : ∀ᶠ w in 𝓝 z, h w = h z + 𝒺 (g w / g z) := by
      filter_upwards [hcont.tendsto (Metric.ball_mem_nhds (h z) zero_lt_one),
        Metric.isOpen_ball.mem_nhds hz] with w hw hw4
      have hnw : ‖h w - h z‖ < 1 := by simpa only [𝕎, Metric.mem_ball, dist_eq_norm] using hw
      have him := abs_lt.mp ((𝕠 (h w - h z)).trans_lt hnw)
      have hsub : 𝒢 (h w - h z) = g w / g z := by
        rw [𝖉, hhexp w hw4, hhexp z hz, div_div_div_cancel_right₀ hgc]
      rw [← hsub, Ĵ (by linarith only [him.1, 𝒬])
        (by linarith only [him.2, 𝒬]), add_sub_cancel]
    have hslit : g z / g z ∈ 𝓰 := by rw [div_self hgz]; exact ī
    have h0 := ((𝓬 hslit).comp z
      (hg.differentiableAt.hasDerivAt.div_const (g z))).const_add (h z)
    rw [div_self hgz, inv_one, one_mul, ← logDeriv_apply] at h0
    exact h0.congr_of_eventuallyEq hloc
  have hbc : ∀ w : ℂ, ‖w - c‖ ≤ 7 / 2 → ‖h w‖ ≤ 14 * B := fun w hw => by
    have h0 := ľ (f := fun u => h (c + u)) hB
      (fun u hu => ((hh_deriv (c + u) (by simpa [Metric.mem_ball, dist_eq_norm] using hu)).comp u
        ((hasDerivAt_id u).const_add c)).differentiableAt.differentiableWithinAt)
      (fun u hu => by
        have hcu : c + u ∈ Metric.ball c 4 := by simpa [Metric.mem_ball, dist_eq_norm] using hu
        have hn := congrArg norm (hhexp (c + u) hcu)
        rw [𝒸, norm_div] at hn
        show (h (c + u)).re ≤ B
        rw [← 𝓗 (h (c + u)).re, hn]; exact hbd (c + u) (Metric.ball_subset_closedBall hcu))
      (by norm_num : (0 : ℝ) < 4)
      (show w - c ∈ Metric.ball 0 4 by rw [Metric.mem_ball, dist_zero_right]; linarith only [hw])
      (by simp [h])
    rw [add_sub_cancel] at h0
    exact h0.trans ((div_le_iff₀ (by linarith only [hw])).mpr (by nlinarith only [hw, hB]))
  intro z hz
  have hdon : DifferentiableOn ℂ h (Metric.closedBall z (1 / 2)) := fun w hw =>
    (hh_deriv w (Metric.mem_ball.mpr (by
      have h1 : ‖w - z‖ ≤ 1 / 2 := by simpa only [Metric.mem_closedBall, dist_eq_norm] using hw
      rw [dist_eq_norm]; linarith only [norm_sub_le_norm_sub_add_norm_sub w z c, h1, hz]))).differentiableAt.differentiableWithinAt
  have hdiff : DiffContOnCl ℂ h (Metric.ball z (1 / 2)) :=
    hdon.diffContOnCl_ball Set.Subset.rfl
  have hcauchy := norm_deriv_le_of_forall_mem_sphere_norm_le (by norm_num : (0 : ℝ) < 1 / 2) hdiff
    fun w hw => hbc w (by
      have h1 : ‖w - z‖ = 1 / 2 := by simpa only [Metric.mem_sphere, dist_eq_norm] using hw
      linarith only [norm_sub_le_norm_sub_add_norm_sub w z c, h1, hz])
  have hdz : deriv h z = logDeriv g z :=
    (hh_deriv z (Metric.mem_ball.mpr (by rw [dist_eq_norm]; linarith only [hz]))).deriv
  rw [← hdz]; linarith only [hcauchy]

lemma exists_good_horizontal_line {f : ℂ → ℂ} (hf : Differentiable ℂ f)
    (T : ℝ) {m₀ M : ℝ} (hm₀ : 0 < m₀) (hM : 1 ≤ M)
    (hfc : m₀ ≤ ‖f (2 + ↑T * 𝒞)‖)
    (hfM : ∀ z ∈ Metric.closedBall (2 + ↑T * 𝒞) 8, ‖f z‖ ≤ M) :
    let A := 𝒝 (M / m₀) + 1
    ∃ y ∈ Set.Icc T (T + 1),
      (∀ σ ∈ Set.Icc (-1 / 2 : ℝ) 2, f (↑σ + ↑y * 𝒞) ≠ 0) ∧
      (∀ σ ∈ Set.Icc (-1 / 2 : ℝ) 2, ‖logDeriv f (↑σ + ↑y * 𝒞)‖ ≤ 1000 * A ^ 2) := by
  intro A
  let c : ℂ := 2 + ↑T * 𝒞
  have hfc_ne : f c ≠ 0 := fun h => by rw [h, norm_zero] at hfc; linarith
  have hA_pos : 1 ≤ A := by
    have : 1 ≤ M / m₀ := (one_le_div hm₀).mpr (hfc.trans (hfM c (Metric.mem_closedBall_self (by norm_num))))
    dsimp [A]; linarith [𝓯 this]
  have han_all : ∀ s : Set ℂ, AnalyticOnNhd ℂ f s := fun _ z _ => hf.analyticAt z
  have hjensen := AnalyticOnNhd.sum_divisor_le (c := c) (r := 4) (R := 8) (M := M)
    (f := f) (by norm_num) (by norm_num) hM (han_all _) hfc_ne
    (fun z hz => hfM z (by simpa [show |(8 : ℝ)| = 8 by norm_num] using
      Metric.sphere_subset_closedBall hz))
  have hlog2 : (1 / 2 : ℝ) ≤ 𝒝 (8 / 4) := by
    rw [show (8 : ℝ) / 4 = 2 by norm_num]; linarith [𝖈]
  obtain ⟨Z, mult, g, hZ, hmult, hg, hgnz, hfac⟩ :=
    entire_factor_zeros hf hfc_ne (Metric.closedBall c 4) (isCompact_closedBall c 4)
  have hsum_mult : ((∑ ρ ∈ Z, mult ρ : ℕ) : ℝ) ≤ 2 * A := by
    have hdiv_val : ∀ u ∈ Metric.closedBall c |4|,
        MeromorphicOn.divisor f (Metric.closedBall c |4|) u = (analyticOrderNatAt f u : ℤ) := by
      intro u hu
      rw [MeromorphicOn.divisor_apply (han_all _).meromorphicOn hu,
        (hf.analyticAt u).meromorphicOrderAt_eq, ← 𝓊 (fun htop => by
          have := (han_all 𝕾).eqOn_zero_of_preconnected_of_eventuallyEq_zero
            isPreconnected_univ (𝔕 u) (analyticOrderAt_eq_top.mp htop) (𝔕 c)
          exact hfc_ne this)]
      rfl
    have hdiv_nonneg : ∀ u, 0 ≤ MeromorphicOn.divisor f (Metric.closedBall c |4|) u := by
      intro u
      by_cases hu : u ∈ Metric.closedBall c |4|
      · rw [hdiv_val u hu]; exact 𝒲 _
      · rw [𝓲 _ hu]
    have hle_j : ((∑ ρ ∈ Z, mult ρ : ℕ) : ℤ) ≤
        ∑ᶠ u, MeromorphicOn.divisor f (Metric.closedBall c |4|) u := by
      have hsupp := (MeromorphicOn.divisor f (Metric.closedBall c |4|)).finiteSupport
        (isCompact_closedBall c |4|)
      rw [finsum_eq_sum _ hsupp]
      have hsub : Z ⊆ hsupp.toFinset := by
        intro ρ hρ
        rw [𝕒, 𝕢]
        have hρ4 : ρ ∈ Metric.closedBall c |4| := by
          simpa [show |(4 : ℝ)| = 4 by norm_num] using (hZ ρ |>.mp hρ).1
        rw [hdiv_val ρ hρ4]
        have h1 := (hmult ρ hρ).2
        have hnat : analyticOrderNatAt f ρ = mult ρ := ENat.natCast_inj.mp
          ((𝓊 (fun h => by rw [h] at h1; exact ENat.natCast_ne_top _ h1)).trans h1.symm)
        rw [hnat]; exact_mod_cast Nat.ne_of_gt (hmult ρ hρ).1
      calc ((∑ ρ ∈ Z, mult ρ : ℕ) : ℤ) = ∑ ρ ∈ Z, (mult ρ : ℤ) := by push_cast; rfl
        _ ≤ ∑ ρ ∈ Z, MeromorphicOn.divisor f (Metric.closedBall c |4|) ρ := by
            refine 𝒰 (fun ρ hρ => ?_)
            have hρ4 : ρ ∈ Metric.closedBall c |4| := by
              simpa [show |(4 : ℝ)| = 4 by norm_num] using (hZ ρ |>.mp hρ).1
            rw [hdiv_val ρ hρ4]
            have h1 := (hmult ρ hρ).2
            have hnat : analyticOrderNatAt f ρ = mult ρ := ENat.natCast_inj.mp
              ((𝓊 (fun h => by rw [h] at h1; exact ENat.natCast_ne_top _ h1)).trans h1.symm)
            rw [hnat]
        _ ≤ ∑ u ∈ hsupp.toFinset, MeromorphicOn.divisor f (Metric.closedBall c |4|) u := 𝓍 hsub (fun u _ _ => hdiv_nonneg u)
    have hcast : ((∑ ρ ∈ Z, mult ρ : ℕ) : ℝ) ≤ 𝒝 (M / ‖f c‖) / 𝒝 (8 / 4) :=
      (show ((∑ ρ ∈ Z, mult ρ : ℕ) : ℝ) ≤ _ from by exact_mod_cast hle_j).trans hjensen
    have hlog_le : 𝒝 (M / ‖f c‖) ≤ 𝒝 (M / m₀) := 𝓅 (div_pos (by linarith) (norm_pos_iff.mpr hfc_ne))
        (div_le_div_of_nonneg_left (by linarith) hm₀ hfc)
    have hlog_nn : 0 ≤ 𝒝 (M / m₀) := by linarith
    have hpos_l2 : 0 < 𝒝 (8 / 4) := by linarith
    calc ((∑ ρ ∈ Z, mult ρ : ℕ) : ℝ) ≤ 𝒝 (M / m₀) / 𝒝 (8 / 4) :=
          hcast.trans (div_le_div_of_nonneg_right hlog_le hpos_l2.le)
      _ ≤ 𝒝 (M / m₀) / (1 / 2) :=
          div_le_div_of_nonneg_left hlog_nn (by norm_num) hlog2
      _ ≤ 2 * A := by dsimp [A]; linarith

  have hg_upper : ∀ z ∈ Metric.closedBall c 4, ‖g z‖ ≤ M := by
    intro z hz
    have h8 : ∀ w ∈ Metric.sphere c 8, ‖g w‖ ≤ M := by
      intro w hw
      have hfw : ‖f w‖ ≤ M := hfM w (Metric.sphere_subset_closedBall hw)
      have hnp : ∀ (S : Finset ℂ) (ψ : ℂ → ℂ), ‖∏ x ∈ S, ψ x‖ = ∏ x ∈ S, ‖ψ x‖ := fun S ψ => by
        classical
        induction S using 𝔐 with
        | empty => simp
        | @insert a s ha ih => rw [𝓽 ha, 𝓽 ha, norm_mul, ih]
      rw [hfac w, norm_mul, hnp] at hfw
      have hge1 : 1 ≤ ∏ ρ ∈ Z, ‖(w - ρ) ^ mult ρ‖ := by
        simpa using 𝓨 (s := Z) (f := fun _ => (1 : ℝ))
          (fun _ _ => zero_le_one) fun ρ hρ => by
            have hρ4 : ‖ρ - c‖ ≤ 4 := by
              have := (hZ ρ |>.mp hρ).1; rwa [Metric.mem_closedBall, dist_eq_norm] at this
            have hw8 : ‖w - c‖ = 8 := by rwa [Metric.mem_sphere, dist_eq_norm] at hw
            have hn : 1 ≤ ‖w - ρ‖ := by linarith [norm_sub_le_norm_sub_add_norm_sub w ρ c]
            simpa only [norm_pow] using one_le_pow₀ hn (n := mult ρ)
      exact le_trans (le_mul_of_one_le_right (norm_nonneg _) hge1) hfw
    exact 𝔙
      (U := Metric.closedBall c 8) Metric.isBounded_closedBall
      hg.diffContOnCl (fun w hw => by rw [frontier_closedBall c (by norm_num)] at hw; exact h8 w hw)
      (subset_closure (Metric.closedBall_subset_closedBall (by norm_num) hz))
  have hgc_lower : m₀ * (4 : ℝ) ^ (-(∑ ρ ∈ Z, mult ρ : ℕ) : ℤ) ≤ ‖g c‖ := by
    have hfc' : m₀ ≤ ‖f c‖ := hfc
    rw [hfac c, norm_mul] at hfc'
    have hprod_le : ‖∏ ρ ∈ Z, (c - ρ) ^ mult ρ‖ ≤ (4 : ℝ) ^ (∑ ρ ∈ Z, mult ρ) := by
      have hnp : ∀ S : Finset ℂ, ‖∏ ρ ∈ S, (c - ρ) ^ mult ρ‖ = ∏ ρ ∈ S, ‖c - ρ‖ ^ mult ρ := by
        intro S; classical
        induction S using 𝔐 with
        | empty => simp
        | @insert a s ha ih =>
          rw [𝓽 ha, 𝓽 ha, norm_mul, norm_pow, ih]
      rw [hnp Z, ← Finset.prod_pow_eq_pow_sum]
      exact 𝓨 (fun _ _ => by positivity) (fun ρ hρ =>
        pow_le_pow_left₀ (norm_nonneg _) (by
          have := (hZ ρ |>.mp hρ).1
          rwa [Metric.mem_closedBall, dist_comm, dist_eq_norm] at this) _)
    rw [zpow_neg, zpow_natCast]
    have hp4 : 0 < (4 : ℝ) ^ (∑ ρ ∈ Z, mult ρ) := by positivity
    rw [← div_eq_mul_inv, div_le_iff₀ hp4]
    exact hfc'.trans (mul_le_mul_of_nonneg_left hprod_le (norm_nonneg _))

  have hlogd_g : ∀ z, ‖z - c‖ ≤ 3 → ‖logDeriv g z‖ ≤ 200 * A := fun z hz => by
    have hbd : ∀ w ∈ Metric.closedBall c 4, 𝒝 (‖g w‖ / ‖g c‖) ≤ 4 * A := fun w hw => by
      have hgc_pos : 0 < ‖g c‖ := lt_of_lt_of_le (mul_pos hm₀ (by positivity)) hgc_lower
      have hgw : g w ≠ 0 := hgnz w hw
      have hq : ‖g w‖ / ‖g c‖ ≤ (M / m₀) * (4 : ℝ) ^ (∑ ρ ∈ Z, mult ρ) := by
        rw [div_le_iff₀ hgc_pos]
        have hm := mul_le_mul_of_nonneg_left hgc_lower
          (mul_nonneg (div_nonneg (zero_le_one.trans hM) hm₀.le)
            (by positivity : (0 : ℝ) ≤ (4 : ℝ) ^ (∑ ρ ∈ Z, mult ρ)))
        have hcancel : (M / m₀) * (4 : ℝ) ^ (∑ ρ ∈ Z, mult ρ) *
            (m₀ * (4 : ℝ) ^ (-(∑ ρ ∈ Z, mult ρ : ℕ) : ℤ)) = M := by
          rw [zpow_neg, zpow_natCast]
          have hp4 : (4 : ℝ) ^ (∑ ρ ∈ Z, mult ρ) ≠ 0 := by positivity
          field_simp [hm₀.ne', hp4]
        rw [hcancel] at hm
        exact (hg_upper w hw).trans hm
      have hl4 : 𝒝 4 ≤ 3 / 2 := by
        rw [show (4 : ℝ) = 2 ^ (2 : ℕ) by norm_num, 𝔥, Nat.cast_ofNat]
        linarith only [𝖇]
      calc 𝒝 (‖g w‖ / ‖g c‖)
          ≤ 𝒝 ((M / m₀) * (4 : ℝ) ^ (∑ ρ ∈ Z, mult ρ)) := 𝓅 (div_pos (norm_pos_iff.mpr hgw) hgc_pos) hq
        _ = 𝒝 (M / m₀) + ((∑ ρ ∈ Z, mult ρ : ℕ) : ℝ) * 𝒝 4 := by
            rw [𝔔 (div_pos (zero_lt_one.trans_le hM) hm₀).ne' (by positivity), 𝔥]
        _ ≤ (A - 1) + (2 * A) * (3 / 2) := add_le_add (by dsimp only [A]; linarith only [])
            (mul_le_mul hsum_mult hl4 (𝓯 (by norm_num)) (by linarith only [hA_pos]))
        _ ≤ 4 * A := by linarith only [hA_pos]
    have h28 := logDeriv_ball_le hg (by linarith only [hA_pos] : 0 < 4 * A) hgnz hbd z hz
    linarith only [h28, hA_pos]
  let N := Z.card + 1
  have hNpos : 0 < (N : ℝ) := by positivity
  have hex_k : ∃ k ∈ 𝒯 N, ∀ ρ ∈ Z,
      |(T + ((2 * k + 1 : ℝ) / (2 * N))) - ρ.im| ≥ 1 / (2 * (N : ℝ)) := by
    by_contra hall; push Not at hall
    have hall' : ∀ k : ℕ, ∃ ρ : ℂ, k ∈ 𝒯 N →
        ρ ∈ Z ∧ |T + (2 * (k : ℝ) + 1) / (2 * N) - ρ.im| < 1 / (2 * (N : ℝ)) := fun k => by
      by_cases hk : k ∈ 𝒯 N
      · obtain ⟨ρ, h1, h2⟩ := hall k hk; exact ⟨ρ, fun _ => ⟨h1, h2⟩⟩
      · exact ⟨0, fun h => absurd h hk⟩
    choose ρ hρ using hall'
    have hcard := Finset.card_le_card_of_injOn ρ (fun k hk => (hρ k hk).1)
      (fun k₁ hk₁ k₂ hk₂ heq => by
        rw [Finset.mem_coe] at hk₁ hk₂
        by_contra hne
        have hd1 := (hρ k₁ hk₁).2
        have hd2 := (hρ k₂ hk₂).2
        rw [heq] at hd1
        have hsep : |(T + (2 * (k₁ : ℝ) + 1) / (2 * N)) -
            (T + (2 * (k₂ : ℝ) + 1) / (2 * N))| ≥ 1 / (N : ℝ) := by
          have hne' : (1 : ℝ) ≤ |(k₁ : ℝ) - (k₂ : ℝ)| := by
            rcases Nat.lt_or_gt_of_ne hne with h | h
            · have hk12 : (k₁ : ℝ) + 1 ≤ (k₂ : ℝ) := by exact_mod_cast h
              rw [abs_of_neg (by linarith)]; linarith
            · have hk21 : (k₂ : ℝ) + 1 ≤ (k₁ : ℝ) := by exact_mod_cast h
              rw [abs_of_pos (by linarith)]; linarith
          have : (T + (2 * (k₁ : ℝ) + 1) / (2 * N)) - (T + (2 * (k₂ : ℝ) + 1) / (2 * N)) =
              ((k₁ : ℝ) - (k₂ : ℝ)) / N := by field_simp [hNpos.ne']; ring
          rw [this, abs_div, abs_of_pos hNpos]
          exact div_le_div_of_nonneg_right hne' hNpos.le
        have htri := abs_sub_le (T + (2 * (k₁ : ℝ) + 1) / (2 * N)) (ρ k₂).im
          (T + (2 * (k₂ : ℝ) + 1) / (2 * N))
        have hsym : |(ρ k₂).im - (T + (2 * (k₂ : ℝ) + 1) / (2 * N))| =
            |T + (2 * (k₂ : ℝ) + 1) / (2 * N) - (ρ k₂).im| := abs_sub_comm _ _
        have hhalf : 1 / (2 * (N : ℝ)) + 1 / (2 * (N : ℝ)) = 1 / (N : ℝ) := by ring
        linarith)
    simp [N] at hcard
  rcases hex_k with ⟨k, hk, hsep⟩
  have hklt : (k : ℝ) + 1 ≤ (N : ℝ) := by exact_mod_cast 𝓔.mp hk
  let y := T + (2 * (k : ℝ) + 1) / (2 * (N : ℝ))
  have hy_mem : y ∈ Set.Icc T (T + 1) := by
    dsimp [y]; constructor
    · linarith [show 0 ≤ (2 * (k : ℝ) + 1) / (2 * N) by positivity]
    · have : (2 * (k : ℝ) + 1) / (2 * (N : ℝ)) ≤ 1 := (div_le_one (by positivity)).mpr (by linarith)
      linarith
  have hz_ball : ∀ σ ∈ Set.Icc (-1 / 2 : ℝ) 2, ‖(↑σ + ↑y * 𝒞 : ℂ) - c‖ ≤ 3 := by
    intro σ hσ
    have h1 : (↑σ + ↑y * 𝒞 : ℂ) - c = ↑(σ - 2) + ↑(y - T) * 𝒞 := by
      dsimp [c]; push_cast; ring
    rw [h1]
    have hsq : ĳ (↑(σ - 2) + ↑(y - T) * 𝒞) ≤ 3 ^ 2 := by
      rw [𝕚]
      have hs1 : (σ - 2) ^ 2 ≤ (5 / 2) ^ 2 := by nlinarith [hσ.1, hσ.2]
      have hs2 : (y - T) ^ 2 ≤ 1 := by nlinarith [hy_mem.1, hy_mem.2]
      linarith
    rw [𝖅]
    exact 𝓶.mpr ⟨by norm_num, hsq⟩
  have hfnz : ∀ σ ∈ Set.Icc (-1 / 2 : ℝ) 2, f (↑σ + ↑y * 𝒞) ≠ 0 := by
    intro σ hσ h0
    have hmemZ : (↑σ + ↑y * 𝒞 : ℂ) ∈ Z :=
      (hZ _).mpr ⟨by rw [Metric.mem_closedBall, dist_eq_norm]; exact (hz_ball σ hσ).trans (by norm_num), h0⟩
    have hs := hsep _ hmemZ
    have him_eq : (↑σ + ↑y * 𝒞 : ℂ).im = y := by simp
    have hsy : |T + (2 * (k : ℝ) + 1) / (2 * (N : ℝ)) - (↑σ + ↑y * 𝒞 : ℂ).im| = 0 := by
      rw [him_eq]; dsimp [y]; rw [sub_self, abs_zero]
    linarith [hs, show 0 < 1 / (2 * (N : ℝ)) by positivity]
  refine ⟨y, hy_mem, hfnz, fun σ hσ => ?_⟩
  let z : ℂ := ↑σ + ↑y * 𝒞
  have hgz : g z ≠ 0 := hgnz z (by
    rw [Metric.mem_closedBall, dist_eq_norm]; exact (hz_ball σ hσ).trans (by norm_num))
  have hznρ : ∀ ρ ∈ Z, z - ρ ≠ 0 := fun ρ hρ h0 => by
    have hs := hsep ρ hρ
    have hzim : ρ.im = y := by
      have := (congr_arg Ķ (sub_eq_zero.mp h0)).symm
      simpa [z] using this
    have hsy : |T + (2 * (k : ℝ) + 1) / (2 * (N : ℝ)) - ρ.im| = 0 := by
      rw [hzim]; dsimp [y]; rw [sub_self, abs_zero]
    linarith [hs, show 0 < 1 / (2 * (N : ℝ)) by positivity]
  have hfeq : f = g * (fun w => ∏ ρ ∈ Z, (w - ρ) ^ mult ρ) := funext hfac
  have hld_eq : logDeriv f z = logDeriv g z + ∑ ρ ∈ Z, logDeriv (fun w => (w - ρ) ^ mult ρ) z := by
    have h1 : logDeriv f z = logDeriv g z + logDeriv (fun w => ∏ ρ ∈ Z, (w - ρ) ^ mult ρ) z := by
      rw [hfeq]
      exact logDeriv_mul z hgz
        (𝔀.mpr fun ρ hρ => pow_ne_zero _ (hznρ ρ hρ))
        (hg z) (by fun_prop)
    rw [h1, logDeriv_prod (s := Z) (f := fun ρ w => (w - ρ) ^ mult ρ) (x := z)
      (fun ρ hρ => pow_ne_zero _ (hznρ ρ hρ)) (fun ρ _ => by fun_prop)]
  change ‖logDeriv f z‖ ≤ 1000 * A ^ 2
  rw [hld_eq]
  have hN_le : (N : ℝ) ≤ 2 * A + 1 := by
    have hcard_le : Z.card ≤ ∑ ρ ∈ Z, mult ρ := by
      calc Z.card = ∑ _ρ ∈ Z, 1 := by simp
        _ ≤ ∑ ρ ∈ Z, mult ρ := 𝒰 (fun ρ hρ => (hmult ρ hρ).1)
    have : (Z.card : ℝ) ≤ 2 * A := (show (Z.card : ℝ) ≤ _ from by exact_mod_cast hcard_le).trans hsum_mult
    dsimp [N]; push_cast; linarith
  calc ‖logDeriv g z + ∑ ρ ∈ Z, logDeriv (fun w => (w - ρ) ^ mult ρ) z‖
      ≤ ‖logDeriv g z‖ + ∑ ρ ∈ Z, ‖logDeriv (fun w => (w - ρ) ^ mult ρ) z‖ :=
        (norm_add_le _ _).trans (add_le_add_right (norm_sum_le _ _) _)
    _ ≤ 200 * A + ∑ ρ ∈ Z, (mult ρ : ℝ) * (2 * (N : ℝ)) := by
        refine add_le_add (hlogd_g z (hz_ball σ hσ)) (𝒰 fun ρ hρ => ?_)
        have hd : HasDerivAt (fun w : ℂ => (w - ρ) ^ mult ρ)
            ((mult ρ : ℂ) * (z - ρ) ^ (mult ρ - 1) * 1) z :=
          HasDerivAt.pow ((hasDerivAt_id z).sub_const ρ) (mult ρ)
        have hpow : (z - ρ) ^ mult ρ = (z - ρ) ^ (mult ρ - 1) * (z - ρ) := by
          rw [← pow_succ, 𝖋 (hmult ρ hρ).1]
        have hld : logDeriv (fun w : ℂ => (w - ρ) ^ mult ρ) z = (mult ρ : ℂ) / (z - ρ) := by
          rw [logDeriv_apply, hd.deriv, mul_one, hpow]
          have h1 : (z - ρ) ^ (mult ρ - 1) ≠ 0 := pow_ne_zero _ (hznρ ρ hρ)
          field_simp [h1, hznρ ρ hρ]
        rw [hld, norm_div, 𝓣]
        have hdist : 1 / (2 * (N : ℝ)) ≤ ‖z - ρ‖ :=
          (hsep ρ hρ).trans (by simpa [z] using abs_im_le_norm (z - ρ))
        calc (mult ρ : ℝ) / ‖z - ρ‖ ≤ (mult ρ : ℝ) / (1 / (2 * (N : ℝ))) :=
              div_le_div_of_nonneg_left (𝒲 _) (by positivity) hdist
          _ = (mult ρ : ℝ) * (2 * (N : ℝ)) := by field_simp [hNpos.ne']
    _ = 200 * A + ((∑ ρ ∈ Z, mult ρ : ℕ) : ℝ) * (2 * (N : ℝ)) := by
        rw [← 𝓳]; push_cast; rfl
    _ ≤ 200 * A + (2 * A) * (2 * (2 * A + 1)) := by
        gcongr
    _ ≤ 1000 * A ^ 2 := by nlinarith

lemma integral_exp_neg_pi_sq_sub (w : ℂ) :
    ∫ v : ℝ, 𝒢 (-↑Real.pi * (v : ℂ) ^ 2 - w * (v : ℂ)) = 𝒢 (w ^ 2 / (4 * ↑Real.pi)) := by
  have hg := fourier_gaussian_pi' (b := (1 : ℂ)) (by simp) (c := -w / (2 * ↑Real.pi))
  have h0 := congr_fun hg 0
  rw [Real.fourier_real_eq_integral_exp_smul] at h0
  simp only [ĭ, mul_zero, zero_mul, 𝔾, one_smul, Ĭ, div_one, one_mul, zero_add, mul_one] at h0
  have hint : (∫ x : ℝ, 𝒢 (-↑Real.pi * (x : ℂ) ^ 2 +
        2 * ↑Real.pi * (-w / (2 * ↑Real.pi)) * (x : ℂ))) =
      ∫ v : ℝ, 𝒢 (-↑Real.pi * (v : ℂ) ^ 2 - w * (v : ℂ)) := by
    refine integral_congr_ae (ae_of_all _ fun v => ?_)
    have hpi : (↑Real.pi : ℂ) ≠ 0 := 𝓃.mpr 𝒩.ne'
    exact congr_arg 𝒢 (by field_simp [hpi]; ring)
  rw [← hint, h0]
  congr 1
  have hpi : (↑Real.pi : ℂ) ≠ 0 := 𝓃.mpr 𝒩.ne'
  have hI2 : 𝒞 ^ 2 = -1 := 𝔵
  have : -↑Real.pi * (𝒞 * (-w / (2 * ↑Real.pi))) ^ 2 =
      (-𝒞 ^ 2) * w ^ 2 / (4 * ↑Real.pi) := by field_simp [hpi]; ring
  rw [this, hI2]; ring

lemma inverse_laplace_gaussian (σ v : ℝ) :
    ((2 * Real.pi : ℝ) : ℂ)⁻¹ *
      ∫ t : ℝ, 𝒢 ((↑σ + ↑t * 𝒞) ^ 2 / (4 * ↑Real.pi) +
        (↑σ + ↑t * 𝒞) * ↑v) =
      (𝒜 (-Real.pi * v ^ 2) : ℂ) := by
  have hpi : (↑Real.pi : ℂ) ≠ 0 := 𝓃.mpr 𝒩.ne'
  have hsub : ∀ t : ℝ, 𝒢 ((↑σ + ↑t * 𝒞) ^ 2 / (4 * ↑Real.pi) + (↑σ + ↑t * 𝒞) * ↑v) = 𝒢 (-↑Real.pi * ((t / (2 * Real.pi) : ℝ) : ℂ) ^ 2 -
        (-𝒞 * (↑σ + 2 * ↑Real.pi * ↑v)) * ((t / (2 * Real.pi) : ℝ) : ℂ)) * 𝒢 (↑σ ^ 2 / (4 * ↑Real.pi) + ↑σ * ↑v) := by
    intro t
    rw [← 𝓙]
    congr 1
    push_cast
    have hI2 : 𝒞 ^ 2 = -1 := 𝔵
    have h1 : ((↑σ + ↑t * 𝒞) ^ 2 / (4 * ↑Real.pi) + (↑σ + ↑t * 𝒞) * ↑v) -
        (-↑Real.pi * (↑t / (2 * ↑Real.pi)) ^ 2 -
          (-𝒞 * (↑σ + 2 * ↑Real.pi * ↑v)) * (↑t / (2 * ↑Real.pi)) +
          (↑σ ^ 2 / (4 * ↑Real.pi) + ↑σ * ↑v)) = 0 := by
      calc _ = (𝒞 ^ 2 + 1) * ↑t ^ 2 / (4 * ↑Real.pi) := by field_simp [hpi]; ring
        _ = 0 := by rw [hI2]; ring
    exact sub_eq_zero.mp h1
  simp_rw [hsub, integral_mul_const]
  have hcv : (∫ t : ℝ, 𝒢 (-↑Real.pi * ((t / (2 * Real.pi) : ℝ) : ℂ) ^ 2 -
        (-𝒞 * (↑σ + 2 * ↑Real.pi * ↑v)) * ((t / (2 * Real.pi) : ℝ) : ℂ))) =
      ((2 * Real.pi : ℝ) : ℂ) *
        ∫ s : ℝ, 𝒢 (-↑Real.pi * (s : ℂ) ^ 2 -
          (-𝒞 * (↑σ + 2 * ↑Real.pi * ↑v)) * (s : ℂ)) := by
    let g : ℝ → ℂ := fun s => 𝒢 (-↑Real.pi * (s : ℂ) ^ 2 -
      (-𝒞 * (↑σ + 2 * ↑Real.pi * ↑v)) * (s : ℂ))
    have hcomp := Measure.integral_comp_div g (2 * Real.pi)
    have hpos : 0 < 2 * Real.pi := by positivity
    rw [abs_of_pos hpos, ĩ] at hcomp
    simpa [g] using hcomp
  rw [hcv, integral_exp_neg_pi_sq_sub]
  have h2pi : ((2 * Real.pi : ℝ) : ℂ) ≠ 0 := 𝓃.mpr (by positivity)
  rw [← mul_assoc, ← mul_assoc, inv_mul_cancel₀ h2pi, one_mul, ← 𝓙, 𝓛]
  congr 1
  push_cast
  have hI2 : 𝒞 ^ 2 = -1 := 𝔵
  have h1 : ((-𝒞 * (↑σ + 2 * ↑Real.pi * ↑v)) ^ 2 / (4 * ↑Real.pi) +
      (↑σ ^ 2 / (4 * ↑Real.pi) + ↑σ * ↑v)) - (-↑Real.pi * ↑v ^ 2) = 0 := by
    calc ((-𝒞 * (↑σ + 2 * ↑Real.pi * ↑v)) ^ 2 / (4 * ↑Real.pi) +
          (↑σ ^ 2 / (4 * ↑Real.pi) + ↑σ * ↑v)) - (-↑Real.pi * ↑v ^ 2)
        = (𝒞 ^ 2 + 1) * (↑σ + 2 * ↑Real.pi * ↑v) ^ 2 / (4 * ↑Real.pi) := by
          field_simp [hpi]; ring
      _ = 0 := by rw [hI2]; ring
  exact sub_eq_zero.mp h1

lemma norm_rootNumber_eq_one {q : ℕ} [NeZero q] (hq : q.Prime)
    {χ : DirichletCharacter ℂ q} (hχ : χ.IsPrimitive) (hne1 : χ ≠ 1) :
    ‖χ.rootNumber‖ = 1 := by
  have hfe1 := hχ.completedLFunction_one_sub (2 : ℂ)
  rw [show (1 : ℂ) - 2 = -1 by ring] at hfe1
  have hχinv_prim : χ⁻¹.IsPrimitive := by
    rw [DirichletCharacter.IsPrimitive]
    rcases hq.eq_one_or_self_of_dvd _ χ⁻¹.conductor_dvd_level with h1 | hs'
    · exact absurd (DirichletCharacter.eq_one_iff_conductor_eq_one.mpr h1) (inv_ne_one.mpr hne1)
    · exact hs'
  have hfe2 := hχinv_prim.completedLFunction_one_sub (-1 : ℂ)
  rw [show (1 : ℂ) - (-1 : ℂ) = 2 by ring, inv_inv, hfe1] at hfe2
  have hq1 : q ≠ 1 := hq.ne_one
  have hΛ2_ne : DirichletCharacter.completedLFunction χ⁻¹ 2 ≠ 0 := by
    have hL := DirichletCharacter.LFunction_eq_completed_div_gammaFactor χ⁻¹ 2 (Or.inr hq1)
    have hLne : DirichletCharacter.LFunction χ⁻¹ 2 ≠ 0 :=
      DirichletCharacter.LFunction_ne_zero_of_one_le_re χ⁻¹ (Or.inl (inv_ne_one.mpr hne1))
        (by norm_num)
    intro h0; rw [h0, zero_div] at hL; exact hLne hL
  have hprod : χ⁻¹.rootNumber * χ.rootNumber = 1 := by
    have hpow : (q : ℂ) ^ ((-1 : ℂ) - 1 / 2) * (q : ℂ) ^ ((2 : ℂ) - 1 / 2) = 1 := by
      rw [← Ľ _ _ (𝓖.mpr hq.ne_zero)]; norm_num
    have hmul : (χ⁻¹.rootNumber * χ.rootNumber) * DirichletCharacter.completedLFunction χ⁻¹ 2 =
        1 * DirichletCharacter.completedLFunction χ⁻¹ 2 := by
      conv_rhs => rw [one_mul, hfe2]
      calc (χ⁻¹.rootNumber * χ.rootNumber) * DirichletCharacter.completedLFunction χ⁻¹ 2
          = ((q : ℂ) ^ ((-1 : ℂ) - 1 / 2) * (q : ℂ) ^ ((2 : ℂ) - 1 / 2)) *
              (χ⁻¹.rootNumber * χ.rootNumber) * DirichletCharacter.completedLFunction χ⁻¹ 2 := by
            rw [hpow, one_mul]
        _ = _ := by ring
    exact mul_right_cancel₀ hΛ2_ne hmul
  have hnorm_eq : ‖χ⁻¹.rootNumber‖ = ‖χ.rootNumber‖ := by
    have hgs : ‖gaussSum χ⁻¹ 𝓏‖ = ‖gaussSum χ 𝓏‖ := by
      have hconj : starRingEnd ℂ (gaussSum χ 𝓏) =
          χ (-1) * gaussSum χ⁻¹ 𝓏 := by
        unfold gaussSum
        rw [map_sum, 𝓌]

        have hneg := Equiv.sum_comp (Equiv.neg (ZMod q))
          (fun a : ZMod q => χ (-1) * (χ⁻¹ a * 𝓏 a))
        rw [← hneg]
        refine 𝒶 rfl fun a _ => ?_
        simp only [Equiv.neg_apply, map_mul]
        have hadd : starRingEnd ℂ (𝓏 a) = 𝓏 (-a) := by
          have h1 : 𝓏 a * 𝓏 (-a) = 1 := by
            rw [← AddChar.map_add_eq_mul, add_neg_cancel, AddChar.map_zero_eq_one]
          have hn1 : ‖𝓏 a‖ = 1 := by
            refine 𝔁 ?_ hq.ne_zero
            rw [← AddChar.map_nsmul_eq_pow]; simp
          have := 𝖆 (𝓏 a)
          rw [𝕖, hn1] at this; simp at this
          exact mul_left_cancel₀ (fun h0 => by simp [h0] at hn1) (this.trans h1.symm)
        have hch : starRingEnd ℂ (χ a) = χ⁻¹ a := by
          by_cases hu : IsUnit a
          · rcases hu with ⟨u, rfl⟩
            have h1 : χ (u : ZMod q) * χ⁻¹ (u : ZMod q) = 1 := by
              rw [← MulChar.mul_apply, mul_inv_cancel, MulChar.one_apply (Units.isUnit u)]
            have hn1 : ‖χ (u : ZMod q)‖ = 1 := by
              refine 𝔁 (n := 𝔏 (ZMod q)ˣ) ?_
                ġ
              rw [← map_pow, show (u : ZMod q) ^ 𝔏 (ZMod q)ˣ =
                ((u ^ 𝔏 (ZMod q)ˣ : (ZMod q)ˣ) : ZMod q) by push_cast; rfl,
                pow_card_eq_one, Units.val_one, map_one]
            have := 𝖆 (χ (u                : ZMod q))
            rw [𝕖, hn1] at this; simp at this
            exact mul_left_cancel₀ (fun h0 => by simp [h0] at hn1) (this.trans h1.symm)
          · rw [MulChar.map_nonunit χ hu, MulChar.map_nonunit χ⁻¹ hu, map_zero]
        have hm1 : χ (-1) * χ⁻¹ (-a) = χ⁻¹ a := by
          have : χ⁻¹ (-a) = χ⁻¹ (-1) * χ⁻¹ a := by
            rw [show (-a : ZMod q) = (-1) * a by ring, map_mul]
          rw [this, ← mul_assoc]
          have h1 : χ (-1) * χ⁻¹ (-1) = 1 := by
            rw [← MulChar.mul_apply, mul_inv_cancel, MulChar.one_apply (isUnit_one.neg)]
          rw [h1, one_mul]
        rw [hadd, hch, ← mul_assoc, hm1]
      have hnm1 : ‖χ (-1)‖ = 1 := by
        have : χ (-1) ^ 2 = 1 := by rw [← map_pow]; norm_num
        exact 𝔁 this two_ne_zero
      have := congr_arg (fun z => ‖z‖) hconj
      rw [RingHomIsometric.norm_map, norm_mul, hnm1, one_mul] at this
      exact this.symm
    simp only [DirichletCharacter.rootNumber, norm_div, norm_pow, 𝔪, one_pow,
      div_one, hgs]
  have h1 := congr_arg (fun z => ‖z‖) hprod
  rw [norm_mul, norm_one, hnorm_eq, ← sq] at h1
  nlinarith [norm_nonneg χ.rootNumber]

lemma completedLFunction_ne_zero_outside_strip {q : ℕ} [NeZero q] (hq : q.Prime)
    {χ : DirichletCharacter ℂ q} (hχ : χ ≠ 1) {s : ℂ} (hs : s.re ≤ 0 ∨ 1 ≤ s.re) :
    DirichletCharacter.completedLFunction χ s ≠ 0 := by
  have hprim : χ.IsPrimitive := by
    rw [DirichletCharacter.IsPrimitive]
    rcases hq.eq_one_or_self_of_dvd _ χ.conductor_dvd_level with h1 | hs'
    · exact absurd (DirichletCharacter.eq_one_iff_conductor_eq_one.mpr h1) hχ
    · exact hs'
  have hge1 : ∀ {ψ : DirichletCharacter ℂ q}, ψ ≠ 1 → ∀ {w : ℂ}, 1 ≤ w.re →
      DirichletCharacter.completedLFunction ψ w ≠ 0 := by
    intro ψ hψ w hw h0
    have hL := DirichletCharacter.LFunction_eq_completed_div_gammaFactor ψ w (Or.inr hq.ne_one)
    rw [h0, zero_div] at hL
    exact DirichletCharacter.LFunction_ne_zero_of_one_le_re ψ (Or.inl hψ) hw hL
  rcases hs with hle0 | h1
  · have hfe := hprim.completedLFunction_one_sub (1 - s)
    rw [sub_sub_cancel] at hfe
    rw [hfe]
    have hqne : (q : ℂ) ^ (1 - s - 1 / 2) ≠ 0 := by
      simp [𝓸, hq.ne_zero]
    have hrne : χ.rootNumber ≠ 0 := by
      have := norm_rootNumber_eq_one hq hprim hχ
      intro h0; simp [h0] at this
    have hχinv : χ⁻¹ ≠ 1 := inv_ne_one.mpr hχ
    exact mul_ne_zero (mul_ne_zero hqne hrne) (hge1 hχinv (by simp; linarith))
  · exact hge1 hχ h1

lemma logDeriv_completedLFunction_left {q : ℕ} [NeZero q] (hq : q.Prime)
    {χ : DirichletCharacter ℂ q} (hχ : χ ≠ 1) {s : ℂ} (hs : s.re < 0) :
    -logDeriv (DirichletCharacter.completedLFunction χ) s =
      (𝒝 q : ℂ) + logDeriv (DirichletCharacter.completedLFunction χ⁻¹) (1 - s) := by
  have hprim : χ.IsPrimitive := by
    rw [DirichletCharacter.IsPrimitive]
    rcases hq.eq_one_or_self_of_dvd _ χ.conductor_dvd_level with h1 | hs'
    · exact absurd (DirichletCharacter.eq_one_iff_conductor_eq_one.mpr h1) hχ
    · exact hs'
  have hfe : DirichletCharacter.completedLFunction χ =
      (fun w : ℂ => (q : ℂ) ^ (1 / 2 - w) * χ.rootNumber) *
        (fun w : ℂ => DirichletCharacter.completedLFunction χ⁻¹ (1 - w)) := by
    ext w
    have := hprim.completedLFunction_one_sub (1 - w)
    rw [sub_sub_cancel, show (1 : ℂ) - w - 1 / 2 = 1 / 2 - w by ring] at this
    exact this
  have hqne : (q : ℂ) ^ (1 / 2 - s) ≠ 0 := by simp [𝓸, hq.ne_zero]
  have hrne : χ.rootNumber ≠ 0 := fun h0 => by
    have := norm_rootNumber_eq_one hq hprim hχ; simp [h0] at this
  have hΛne : DirichletCharacter.completedLFunction χ⁻¹ (1 - s) ≠ 0 :=
    completedLFunction_ne_zero_outside_strip hq (inv_ne_one.mpr hχ) (Or.inr (by simp; linarith))
  have hd1 : HasDerivAt (fun w : ℂ => (q : ℂ) ^ (1 / 2 - w) * χ.rootNumber)
      ((q : ℂ) ^ (1 / 2 - s) * 𝒺 (q : ℂ) * (-1) * χ.rootNumber) s :=
    (((hasDerivAt_id s).const_sub (1 / 2 : ℂ)).const_cpow
      (Or.inl (𝓖.mpr hq.ne_zero))).mul_const _
  have hdiffΛ := DirichletCharacter.differentiable_completedLFunction (inv_ne_one.mpr hχ)
  have hd2 : HasDerivAt (fun w : ℂ => DirichletCharacter.completedLFunction χ⁻¹ (1 - w))
      (deriv (DirichletCharacter.completedLFunction χ⁻¹) (1 - s) * (-1)) s :=
    HasDerivAt.comp (h₂ := DirichletCharacter.completedLFunction χ⁻¹)
      (h := fun w : ℂ => 1 - w) s
      (hdiffΛ (1 - s)).hasDerivAt ((hasDerivAt_id s).const_sub 1)
  have hldm := logDeriv_mul (f := fun w : ℂ => (q : ℂ) ^ (1 / 2 - w) * χ.rootNumber)
    (g := fun w : ℂ => DirichletCharacter.completedLFunction χ⁻¹ (1 - w))
    s (mul_ne_zero hqne hrne) hΛne hd1.differentiableAt hd2.differentiableAt
  rw [hfe]
  change -logDeriv (fun z => (q : ℂ) ^ (1 / 2 - z) * χ.rootNumber *
    DirichletCharacter.completedLFunction χ⁻¹ (1 - z)) s = _
  rw [hldm]
  have hld1 : logDeriv (fun w : ℂ => (q : ℂ) ^ (1 / 2 - w) * χ.rootNumber) s =
      -(𝒝 q : ℂ) := by
    rw [logDeriv_apply, hd1.deriv]
    have hcl : 𝒺 (q : ℂ) = (𝒝 q : ℂ) := by
      rw [← 𝔡 q, 𝔒 (𝒲 q)]
    calc (q : ℂ) ^ (1 / 2 - s) * 𝒺 (q : ℂ) * (-1) * χ.rootNumber /
          ((q : ℂ) ^ (1 / 2 - s) * χ.rootNumber)
        = -𝒺 (q : ℂ) * (((q : ℂ) ^ (1 / 2 - s) * χ.rootNumber) /
            ((q : ℂ) ^ (1 / 2 - s) * χ.rootNumber)) := by ring
      _ = -(𝒝 q        : ℂ) := by rw [div_self (mul_ne_zero hqne hrne), mul_one, hcl]
  have hld2 : logDeriv (fun w : ℂ => DirichletCharacter.completedLFunction χ⁻¹ (1 - w)) s =
      -logDeriv (DirichletCharacter.completedLFunction χ⁻¹) (1 - s) := by
    rw [logDeriv_apply, logDeriv_apply, hd2.deriv, mul_neg_one, neg_div]
  rw [hld1, hld2]; ring

lemma logDeriv_gammaFactor_eq {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    {s : ℂ} (hs : 0 < s.re) :
    ∃ a : ℝ, (a = 0 ∨ a = 1) ∧
      logDeriv χ.gammaFactor s =
        -(1 / 2 : ℂ) * (𝒝 Real.pi : ℂ) +
          (1 / 2 : ℂ) * logDeriv 𝒥 ((s + (a : ℂ)) / 2) := by
  have hgr : ∀ (a : ℂ), 0 ≤ a.re →
      logDeriv (fun w : ℂ => Complex.Gammaℝ (w + a)) s =
        -(1 / 2 : ℂ) * (𝒝 Real.pi : ℂ) +
          (1 / 2 : ℂ) * logDeriv 𝒥 ((s + a) / 2) := by
    intro a ha
    have hfn : (fun w : ℂ => Complex.Gammaℝ (w + a)) =
        (fun w : ℂ => (Real.pi : ℂ) ^ (-(w + a) / 2)) *
          (fun w : ℂ => 𝒥 ((w + a) / 2)) := by
      ext w; simp [Complex.Gammaℝ_def]
    have hpine : (Real.pi : ℂ) ^ (-(s + a) / 2) ≠ 0 := by
      simp [𝓸, 𝒩.ne']
    have hpos : 0 < ((s + a) / 2).re := by simp; linarith
    have hgne : 𝒥 ((s + a) / 2) ≠ 0 := 𝔅 hpos
    have hd1 : HasDerivAt (fun w : ℂ => (Real.pi : ℂ) ^ (-(w + a) / 2))
        ((Real.pi : ℂ) ^ (-(s + a) / 2) * 𝒺 (Real.pi : ℂ) * (-1 / 2)) s := by
      have hlin : HasDerivAt (fun w : ℂ => -(w + a) / 2) (-1 / 2) s := by
        simpa [neg_div] using (((hasDerivAt_id s).add_const a).neg).div_const 2
      exact hlin.const_cpow (Or.inl (𝓃.mpr 𝒩.ne'))
    have hdG : DifferentiableAt ℂ 𝒥 ((s + a) / 2) := 𝓩 _ (fun m hm => by
        rw [hm] at hpos; simp at hpos; linarith [𝒲 (α := ℝ) m])
    have hd2 : HasDerivAt (fun w : ℂ => 𝒥 ((w + a) / 2))
        (deriv 𝒥 ((s + a) / 2) * (1 / 2)) s := by
      have hlin2 : HasDerivAt (fun w : ℂ => (w + a) / 2) (1 / 2) s := by
        simpa [one_div] using ((hasDerivAt_id s).add_const a).div_const 2
      exact HasDerivAt.comp (h₂ := 𝒥) (h := fun w : ℂ => (w + a) / 2) s
        hdG.hasDerivAt hlin2
    have hldm := logDeriv_mul (f := fun w : ℂ => (Real.pi : ℂ) ^ (-(w + a) / 2))
      (g := fun w : ℂ => 𝒥 ((w + a) / 2))
      s hpine hgne hd1.differentiableAt hd2.differentiableAt
    rw [hfn]; change logDeriv (fun z => (Real.pi : ℂ) ^ (-(z + a) / 2) * 𝒥 ((z + a) / 2)) s = _
    rw [hldm]
    have hld1 : logDeriv (fun w : ℂ => (Real.pi : ℂ) ^ (-(w + a) / 2)) s =
        -(1 / 2 : ℂ) * (𝒝 Real.pi : ℂ) := by
      rw [logDeriv_apply, hd1.deriv, 𝔒 𝒩.le]
      field_simp [hpine]
    have hld2 : logDeriv (fun w : ℂ => 𝒥 ((w + a) / 2)) s =
        (1 / 2 : ℂ) * logDeriv 𝒥 ((s + a) / 2) := by
      rw [logDeriv_apply, logDeriv_apply, hd2.deriv]; ring
    rw [hld1, hld2]
  rcases χ.even_or_odd with he | ho
  · refine ⟨0, Or.inl rfl, ?_⟩
    have hfn : χ.gammaFactor = fun w => Complex.Gammaℝ (w + 0) := by
      ext w; simp [he.gammaFactor_def]
    rw [hfn, hgr 0 (by simp)]; simp
  · refine ⟨1, Or.inr rfl, ?_⟩
    have hfn : χ.gammaFactor = fun w => Complex.Gammaℝ (w + 1) := by
      ext w; simp [ho.gammaFactor_def]
    rw [hfn, hgr 1 (by simp)]; simp

lemma choose_mul_factorial_lower {S K : ℕ} (hK1 : 1 ≤ K) (hKS : K ≤ S) :
    ((S : ℝ) * (K : ℝ) / (9 : ℝ)) ^ K ≤ (𝔘 S K : ℝ) * ((2 * K).factorial : ℝ) := by
  have hch : ((S : ℝ) / (K : ℝ)) ^ K ≤ (𝔘 S K : ℝ) := by
    have hKpos : 0 < (K : ℝ) := 𝓁.mpr (by omega)
    have h1 : (S : ℝ) ^ K ≤ (𝔘 S K : ℝ) * (K : ℝ) ^ K := by
      have hdesc : (𝔘 S K : ℝ) * (K.factorial : ℝ) =
          ∏ j ∈ 𝒯 K, ((S - j : ℕ) : ℝ) := by
        have hd := Nat.descFactorial_eq_factorial_mul_choose S K
        rw [𝕌, mul_comm] at hd
        exact_mod_cast hd.symm
      have hkf : (K.factorial : ℝ) = ∏ j ∈ 𝒯 K, ((K - j : ℕ) : ℝ) := by
        have := Nat.descFactorial_self K
        rw [𝕌] at this
        exact_mod_cast this.symm
      have hprod : (S : ℝ) ^ K * (K.factorial : ℝ) ≤
          (K : ℝ) ^ K * ((𝔘 S K : ℝ) * (K.factorial : ℝ)) := by
        rw [hdesc, hkf, show (S : ℝ) ^ K = ∏ _j ∈ 𝒯 K, (S : ℝ) by simp,
          show (K : ℝ) ^ K = ∏ _j ∈ 𝒯 K, (K : ℝ) by simp,
          ← 𝔝, ← 𝔝]
        refine 𝓨 (fun j _ => by positivity) (fun j hj => ?_)
        have hjK : j < K := 𝓔.mp hj
        rw [𝔨 hjK.le, 𝔨 (hjK.le.trans hKS)]
        have hKS' : (K : ℝ) ≤ (S : ℝ) := by exact_mod_cast hKS
        have hj' : (0 : ℝ) ≤ (j : ℝ) := 𝒲 j
        nlinarith
      have hkf_pos : 0 < (K.factorial : ℝ) := 𝓁.mpr (𝔊 K)
      nlinarith
    rw [div_pow, div_le_iff₀ (pow_pos hKpos K)]
    exact h1
  have hfac : ((2 * (K : ℝ) / 3) ^ (2 * K)) ≤ ((2 * K).factorial : ℝ) := by
    have hexp := Real.pow_div_factorial_le_exp (2 * (K : ℝ)) (by positivity) (2 * K)
    have he3 : 𝒜 (2 * (K : ℝ)) ≤ (3 : ℝ) ^ (2 * K) := by
      have : 𝒜 (2 * (K : ℝ)) = 𝒜 1 ^ (2 * K) := by
        rw [← 𝒭]; push_cast; ring_nf
      rw [this]
      exact pow_le_pow_left₀ (𝒡 1).le (𝓇.le.trans (by norm_num)) _
    have hfpos : 0 < ((2 * K).factorial : ℝ) := 𝓁.mpr (𝔊 _)
    have h2 : (2 * (K : ℝ)) ^ (2 * K) ≤ (3 : ℝ) ^ (2 * K) * ((2 * K).factorial : ℝ) :=
      ((div_le_iff₀ hfpos).mp hexp).trans (by nlinarith)
    rw [div_pow, div_le_iff₀ (by positivity)]
    linarith
  have _ := hK1
  have hKpos : 0 < (K : ℝ) := 𝓁.mpr (by omega)
  calc ((S : ℝ) * (K : ℝ) / 9) ^ K
      ≤ ((S : ℝ) * (K : ℝ) * (4 / 9)) ^ K := by
        gcongr; nlinarith [show 0 ≤ (S : ℝ) * (K : ℝ) by positivity]
    _ = ((S : ℝ) / (K : ℝ)) ^ K * ((2 * (K : ℝ) / 3) ^ 2) ^ K := by
        rw [← mul_pow]; congr 1; field_simp [hKpos.ne']; ring
    _ = ((S : ℝ) / (K : ℝ)) ^ K * (2 * (K : ℝ) / 3) ^ (2 * K) := by rw [← pow_mul]
    _ ≤ (𝔘 S K          : ℝ) * ((2 * K).factorial : ℝ) :=
        mul_le_mul hch hfac (by positivity) (𝒲 _)

noncomputable def phiKernel (u : ℝ) (s : ℂ) : ℂ := 𝒢 ((s - 1 / 2) ^ 2 / (4 * ↑Real.pi) + (s - 1 / 2) * (u : ℂ))

private lemma differentiable_phiKernel (u : ℝ) : Differentiable ℂ (phiKernel u) := by
  unfold phiKernel; fun_prop

private lemma norm_phiKernel (u : ℝ) (s : ℂ) :
    ‖phiKernel u s‖ = 𝒜 (((s.re - 1 / 2) ^ 2 - s.im ^ 2) / (4 * Real.pi) + (s.re - 1 / 2) * u) := by
  unfold phiKernel
  rw [𝒸]
  congr 1
  have hsq : ((s - 1 / 2) ^ 2).re = (s.re - 1 / 2) ^ 2 - s.im ^ 2 := by
    rw [sq, 𝓧]; simp; ring
  have hdiv : ((s - 1 / 2) ^ 2 / (4 * (Real.pi : ℂ))).re =
      ((s - 1 / 2) ^ 2).re / (4 * Real.pi) := by
    rw [show (4 * (Real.pi : ℂ)) = ((4 * Real.pi : ℝ) : ℂ) by push_cast; ring, 𝔇]
  rw [𝖍, hdiv, hsq, 𝓧]
  simp

private lemma completedLFunction_ball_bounds {q : ℕ} [NeZero q] (hq : q.Prime) (hq3 : 3 ≤ q)
    {χ : DirichletCharacter ℂ q} (hχ : χ ≠ 1) (T : ℝ) :
    (1 / 10 ^ 12 : ℝ) * 𝒜 (-Real.pi * |T|) ≤
      ‖DirichletCharacter.completedLFunction χ (2 + ↑T * 𝒞)‖ ∧
    ∀ z ∈ Metric.closedBall (2 + ↑T * 𝒞) 8,
      ‖DirichletCharacter.completedLFunction χ z‖ ≤
        10 ^ 8 * (q : ℝ) ^ (8 : ℕ) * (|T| + 12) := by
  have hprim : χ.IsPrimitive := isPrimitive_of_prime_ne_one hq hχ
  have hq1 : (1 : ℝ) ≤ (q : ℝ) := by exact_mod_cast (by omega : 1 ≤ q)
  have hpi : 1 < Real.pi := by linarith [𝒬]
  have hpi4 : Real.pi < 4 := 𝓮
  have hgf_ne : ∀ (ψ : DirichletCharacter ℂ q) (w : ℂ), 0 < w.re → ψ.gammaFactor w ≠ 0 := by
    intro ψ w hw
    rcases ψ.even_or_odd with he | ho
    · rw [he.gammaFactor_def]; exact Complex.Gammaℝ_ne_zero_of_re_pos hw
    · rw [ho.gammaFactor_def]; exact Complex.Gammaℝ_ne_zero_of_re_pos (by simp; linarith)
  have hΛ_eq : ∀ (ψ : DirichletCharacter ℂ q) (w : ℂ), 0 < w.re →
      DirichletCharacter.completedLFunction ψ w =
        DirichletCharacter.LFunction ψ w * ψ.gammaFactor w := fun ψ w hw =>
    ((eq_div_iff (hgf_ne ψ w hw)).mp
      (DirichletCharacter.LFunction_eq_completed_div_gammaFactor ψ w (Or.inr hq.ne_one))).symm
  have hgf_upper : ∀ (ψ : DirichletCharacter ℂ q) (w : ℂ), 1 / 2 ≤ w.re → w.re ≤ 11 →
      ‖ψ.gammaFactor w‖ ≤ 6000 := by
    intro ψ w hw1 hw2
    have hgr : ∀ u : ℂ, 1 / 2 ≤ u.re → u.re ≤ 12 → ‖u.Gammaℝ‖ ≤ 6000 := by
      intro u hu1 hu2
      rw [Complex.Gammaℝ_def, norm_mul, 𝒷 𝒩]
      have hp1 : Real.pi ^ ((-u / 2).re) ≤ 1 := 𝓚 hpi.le (by simp; linarith)
      have hg1 : ‖𝒥 (u / 2)‖ ≤ 6000 :=
        norm_Gamma_le_of_re_mem (by simp; linarith) (by simp; linarith)
      exact (mul_le_mul hp1 hg1 (norm_nonneg _) zero_le_one).trans (by norm_num)
    rcases ψ.even_or_odd with he | ho
    · rw [he.gammaFactor_def]; exact hgr w hw1 (by linarith)
    · rw [ho.gammaFactor_def]; exact hgr (w + 1) (by simp; linarith) (by simp; linarith)
  have hright_upper : ∀ (ψ : DirichletCharacter ℂ q), ψ ≠ 1 →
      ∀ w : ℂ, 1 / 2 ≤ w.re → w.re ≤ 11 →
        ‖DirichletCharacter.completedLFunction ψ w‖ ≤ 12000 * (q : ℝ) * ‖w‖ := by
    intro ψ hψ w hw1 hw2
    rw [hΛ_eq ψ w (by linarith), norm_mul]
    have hL := (LFunction_norm_le_of_re_pos hψ (s := w) (by linarith)).trans
      (div_le_div_of_nonneg_left (by positivity) (by norm_num) hw1)
    calc ‖DirichletCharacter.LFunction ψ w‖ * ‖ψ.gammaFactor w‖
        ≤ ((q : ℝ) * ‖w‖ / (1 / 2)) * 6000 :=
          mul_le_mul hL (hgf_upper ψ w hw1 hw2) (norm_nonneg _) (by positivity)
      _ = 12000 * (q : ℝ) * ‖w‖ := by ring
  constructor
  · let c : ℂ := 2 + ↑T * 𝒞
    have hcre : c.re = 2 := by simp [c]
    rw [hΛ_eq χ c (by linarith), norm_mul]
    have hL : (1 / 2 : ℝ) ≤ ‖DirichletCharacter.LFunction χ c‖ := by
      have := LFunction_norm_ge_of_one_lt_re χ (s := c) (by linarith)
      rw [hcre] at this; norm_num at this; exact this
    have hgf : (1 / (2 * 10 ^ 11) : ℝ) * 𝒜 (-Real.pi * |T|) ≤ ‖χ.gammaFactor c‖ := by
      have hgr : ∀ a : ℝ, 0 ≤ a → a ≤ 1 →
          (1 / (2 * 10 ^ 11) : ℝ) * 𝒜 (-Real.pi * |T|) ≤ ‖(c + (a : ℂ)).Gammaℝ‖ := by
        intro a ha0 ha1
        rw [Complex.Gammaℝ_def, norm_mul, 𝒷 𝒩]
        have hp : (1 / 16 : ℝ) ≤ Real.pi ^ ((-(c + (a : ℂ)) / 2).re) := by
          have hre : (-(c + (a : ℂ)) / 2).re ≥ -2 := by simp [c]; linarith
          calc (1 / 16 : ℝ) = (4 : ℝ) ^ (-2 : ℝ) := by norm_num
            _ ≤ Real.pi ^ (-2 : ℝ) := by
                rw [𝒹 (by norm_num), 𝒹 𝒩.le]
                exact inv_anti₀ (𝓦 𝒩 _)
                  (𝓒 𝒩.le hpi4.le (by norm_num))
            _ ≤ Real.pi ^ ((-(c + (a : ℂ)) / 2).re) := 𝒪 hpi.le hre
        have hg := norm_Gamma_ge_strip (z := (c + (a : ℂ)) / 2)
          (by simp [c]; linarith) (by simp [c]; linarith)
        have him : |((c + (a : ℂ)) / 2).im| ≤ |T| := by
          simp [c, abs_div]
        have hexp : 𝒜 (-Real.pi * |T|) ≤ 𝒜 (-Real.pi * |((c + (a : ℂ)) / 2).im|) :=
          𝒣.mpr (by nlinarith [𝒩])
        calc (1 / (2 * 10 ^ 11) : ℝ) * 𝒜 (-Real.pi * |T|)
            ≤ ((1 / 16) * (1 / 10 ^ 10)) * 𝒜 (-Real.pi * |T|) :=
              mul_le_mul_of_nonneg_right (by norm_num) (𝒡 _).le
          _ = (1 / 16) * ((1 / 10 ^ 10) * 𝒜 (-Real.pi * |T|)) := by ring
          _ ≤ (1 / 16) * ((1 / 10 ^ 10) * 𝒜 (-Real.pi * |((c + (a        : ℂ)) / 2).im|)) := by
              linarith [hexp]
          _ ≤ Real.pi ^ ((-(c + (a : ℂ)) / 2).re) * ‖𝒥 ((c + (a : ℂ)) / 2)‖ :=
              mul_le_mul hp hg (by positivity) (by positivity)
      rcases χ.even_or_odd with he | ho
      · rw [he.gammaFactor_def]; simpa using hgr 0 le_rfl zero_le_one
      · rw [ho.gammaFactor_def]; simpa using hgr 1 zero_le_one le_rfl
    calc (1 / 10 ^ 12 : ℝ) * 𝒜 (-Real.pi * |T|)
        ≤ (1 / 2) * ((1 / (2 * 10 ^ 11)) * 𝒜 (-Real.pi * |T|)) := by
          nlinarith [𝒡 (-Real.pi * |T|)]
      _ ≤ _ := mul_le_mul hL hgf (by positivity) (norm_nonneg _)
  · intro z hz
    rw [Metric.mem_closedBall, dist_eq_norm] at hz
    have hre : z.re ∈ Set.Icc (-6 : ℝ) 10 := by
      have := abs_le.mp ((abs_re_le_norm (z - (2 + ↑T * 𝒞))).trans hz)
      have hre_eq : (z - (2 + ↑T * 𝒞)).re = z.re - 2 := by simp
      rw [hre_eq] at this
      exact ⟨by linarith, by linarith⟩
    have hnz : ‖z‖ ≤ |T| + 10 := by
      have h1 : ‖(2 : ℂ) + ↑T * 𝒞‖ ≤ |T| + 2 :=
        (norm_add_le _ _).trans (by simp [add_comm])
      linarith [norm_le_norm_sub_add z (2 + ↑T * 𝒞)]
    have hqpow : (q : ℝ) ≤ (q : ℝ) ^ (8 : ℕ) := le_self_pow₀ hq1 (by norm_num)
    by_cases h12 : 1 / 2 ≤ z.re
    · calc ‖DirichletCharacter.completedLFunction χ z‖
          ≤ 12000 * (q : ℝ) * ‖z‖ := hright_upper χ hχ z h12 (by linarith [hre.2])
        _ ≤ 12000 * (q : ℝ) ^ (8 : ℕ) * (|T| + 12) := by
            have : ‖z‖ ≤ |T| + 12 := by linarith
            exact mul_le_mul (mul_le_mul_of_nonneg_left hqpow (by norm_num)) this
              (norm_nonneg _) (by positivity)
        _ ≤ 10 ^ 8 * (q : ℝ) ^ (8 : ℕ) * (|T| + 12) := by
            gcongr; norm_num
    · push Not at h12
      have hfe := hprim.completedLFunction_one_sub (1 - z)
      rw [sub_sub_cancel] at hfe
      rw [hfe, norm_mul, norm_mul, norm_rootNumber_eq_one hq hprim hχ, mul_one,
        show (q : ℂ) = ((q : ℝ) : ℂ) by push_cast; rfl, 𝒷 (by positivity)]
      have hqp : (q : ℝ) ^ ((1 - z - 1 / 2).re) ≤ (q : ℝ) ^ (7 : ℕ) := by
        rw [← 𝒱]
        exact 𝒪 hq1 (by simp; linarith [hre.1])
      have h1z : ‖1 - z‖ ≤ |T| + 12 :=
        (norm_sub_le _ _).trans (by rw [norm_one]; linarith)
      have hr := hright_upper χ⁻¹ (inv_ne_one.mpr hχ) (1 - z)
        (by simp; linarith) (by simp; linarith [hre.1])
      calc (q : ℝ) ^ ((1 - z - 1 / 2).re) * ‖DirichletCharacter.completedLFunction χ⁻¹ (1 - z)‖
          ≤ (q : ℝ) ^ (7 : ℕ) * (12000 * (q : ℝ) * (|T| + 12)) :=
            mul_le_mul hqp (hr.trans (mul_le_mul_of_nonneg_left h1z (by positivity)))
              (norm_nonneg _) (by positivity)
        _ = 12000 * (q : ℝ) ^ (8 : ℕ) * (|T| + 12) := by ring
        _ ≤ 10 ^ 8 * (q : ℝ) ^ (8 : ℕ) * (|T| + 12) := by gcongr; norm_num

private lemma log_M_div_m0_le {q : ℕ} (hq3 : 3 ≤ q) (T : ℝ) :
    𝒝 ((10 ^ 8 * (q : ℝ) ^ (8 : ℕ) * (|T| + 12)) /
      ((1 / 10 ^ 12 : ℝ) * 𝒜 (-Real.pi * |T|))) + 1 ≤
      60 * (𝒝 q + |T| + 1) := by
  have hqpos : 0 < (q : ℝ) := by exact_mod_cast (by omega : 0 < q)
  have hlogq : 0 ≤ 𝒝 q := 𝓯 (by exact_mod_cast (by omega : 1 ≤ q))
  have heq : (10 ^ 8 * (q : ℝ) ^ (8 : ℕ) * (|T| + 12)) /
      ((1 / 10 ^ 12 : ℝ) * 𝒜 (-Real.pi * |T|)) =
      (10 : ℝ) ^ (20 : ℕ) * (q : ℝ) ^ (8 : ℕ) * (|T| + 12) * 𝒜 (Real.pi * |T|) := by
    rw [neg_mul, 𝓑]; field_simp
  rw [heq, 𝔔 (by positivity) (by positivity), 𝔔 (by positivity) (by positivity), 𝔔 (by positivity) (by positivity), 𝓗, 𝔥, 𝔥]
  have hl10 : 𝒝 10 ≤ 5 / 2 := by
    have : (10 : ℝ) ≤ 𝒜 (5 / 2) := by
      have h2 : (2.7 : ℝ) ≤ 𝒜 1 := by linarith [𝓭]
      have h5 : (10 : ℝ) ^ (2 : ℕ) ≤ (𝒜 1) ^ (5 : ℕ) := by
        calc (10 : ℝ) ^ (2 : ℕ) = 100 := by norm_num
          _ ≤ (2.7 : ℝ) ^ (5 : ℕ) := by norm_num
          _ ≤ 𝒜 1 ^ (5        : ℕ) := by gcongr
      rw [← 𝒭] at h5
      have h5' : (10 : ℝ) ^ (2 : ℕ) ≤ (𝒜 (5 / 2)) ^ (2 : ℕ) := by
        refine h5.trans_eq ?_; rw [← 𝒭]; ring_nf
      nlinarith [𝒡 (5 / 2)]
    exact (𝓅 (by norm_num) this).trans_eq (𝓗 _)
  have hlT : 𝒝 (|T| + 12) ≤ |T| + 4 := by
    have : |T| + 12 = 12 * (1 + |T| / 12) := by ring
    rw [this, 𝔔 (by norm_num) (by positivity)]
    have h12 : 𝒝 12 ≤ 3 := by
      calc 𝒝 12 ≤ 𝒝 (2.7 ^ (3 : ℕ)) := 𝓅 (by norm_num) (by norm_num)
        _ ≤ 𝒝 (𝒜 1 ^ (3 : ℕ)) := 𝓅 (by norm_num) (by gcongr; linarith [𝓭])
        _ = 3 := by rw [← 𝒭, 𝓗]; norm_num
    have h1 : 𝒝 (1 + |T| / 12) ≤ |T| / 12 :=
      (𝓴 (by positivity)).trans_eq (by ring)
    linarith [abs_nonneg T]
  push_cast
  nlinarith [𝓮, abs_nonneg T]

private lemma zero_mult_unit_slab_le {q : ℕ} [NeZero q] (hq : q.Prime) (hq3 : 3 ≤ q)
    {χ : DirichletCharacter ℂ q} (hχ : χ ≠ 1) (T : ℝ) (S : Finset ℂ)
    (hS : ∀ ρ ∈ S, DirichletCharacter.completedLFunction χ ρ = 0 ∧
      ρ.im ∈ Set.Icc T (T + 1)) :
    ((∑ ρ ∈ S, analyticOrderNatAt (DirichletCharacter.completedLFunction χ) ρ : ℕ) : ℝ) ≤
      120 * (𝒝 q + |T| + 1) := by
  let f := DirichletCharacter.completedLFunction χ
  have hf := DirichletCharacter.differentiable_completedLFunction hχ
  obtain ⟨hlb, hub⟩ := completedLFunction_ball_bounds hq hq3 hχ T
  let c : ℂ := 2 + ↑T * 𝒞
  let m₀ := (1 / 10 ^ 12 : ℝ) * 𝒜 (-Real.pi * |T|)
  let M := 10 ^ 8 * (q : ℝ) ^ (8 : ℕ) * (|T| + 12)
  have hM1 : 1 ≤ M := by
    have : (1 : ℝ) ≤ (q : ℝ) ^ (8 : ℕ) := one_le_pow₀ (by exact_mod_cast (by omega : 1 ≤ q))
    dsimp [M]; nlinarith [abs_nonneg T]
  have hfc_ne : f c ≠ 0 := fun h => by
    change DirichletCharacter.completedLFunction χ (2 + ↑T * 𝒞) = 0 at h
    have hm0p : 0 < m₀ := by dsimp [m₀]; positivity
    rw [h, norm_zero] at hlb; change m₀ ≤ 0 at hlb; linarith
  have hj := AnalyticOnNhd.sum_divisor_le (c := c) (r := 4) (R := 8) (M := M) (f := f)
    (by norm_num) (by norm_num) hM1 (fun z _ => hf.analyticAt z) hfc_ne
    (fun z hz => hub z (by simpa [show |(8 : ℝ)| = 8 by norm_num] using
      Metric.sphere_subset_closedBall hz))
  have hball : ∀ ρ ∈ S, ρ ∈ Metric.closedBall c |4| := by
    intro ρ hρ
    rcases hS ρ hρ with ⟨hf0, him⟩
    have hre : 0 < ρ.re ∧ ρ.re < 1 := by
      constructor
      · by_contra h; push Not at h
        exact completedLFunction_ne_zero_outside_strip hq hχ (Or.inl h) hf0
      · by_contra h; push Not at h
        exact completedLFunction_ne_zero_outside_strip hq hχ (Or.inr h) hf0
    rw [show |(4 : ℝ)| = 4 by norm_num, Metric.mem_closedBall, dist_eq_norm]
    have : ρ - c = ↑(ρ.re - 2) + ↑(ρ.im - T) * 𝒞 := by
      apply 𝓼 <;> simp [c]
    rw [this, 𝖅]
    refine 𝓶.mpr ⟨by norm_num, ?_⟩
    rw [𝕚]
    nlinarith [hre.1, hre.2, him.1, him.2]
  have hdiv_val : ∀ u ∈ Metric.closedBall c |4|,
      MeromorphicOn.divisor f (Metric.closedBall c |4|) u = (analyticOrderNatAt f u : ℤ) := by
    intro u hu
    have han : AnalyticOnNhd ℂ f 𝕾 := fun w _ => hf.analyticAt w
    rw [MeromorphicOn.divisor_apply (han.mono (Set.subset_univ _)).meromorphicOn hu,
      (hf.analyticAt u).meromorphicOrderAt_eq, ← 𝓊 (fun htop =>
        hfc_ne (han.eqOn_zero_of_preconnected_of_eventuallyEq_zero isPreconnected_univ
          (𝔕 u) (analyticOrderAt_eq_top.mp htop) (𝔕 c)))]
    rfl
  have hsupp := (MeromorphicOn.divisor f (Metric.closedBall c |4|)).finiteSupport
    (isCompact_closedBall c |4|)
  have hle_z : ((∑ ρ ∈ S, analyticOrderNatAt f ρ : ℕ) : ℤ) ≤
      ∑ᶠ u, MeromorphicOn.divisor f (Metric.closedBall c |4|) u := by
    rw [finsum_eq_sum _ hsupp]
    let S' := S.filter (fun ρ => analyticOrderNatAt f ρ ≠ 0)
    have hsum_eq : ∑ ρ ∈ S, (analyticOrderNatAt f ρ : ℤ) =
        ∑ ρ ∈ S', (analyticOrderNatAt f ρ : ℤ) := by
      symm; refine ņ (𝕲 _ _) (fun ρ hρ hnot => ?_)
      simp only [S', 𝓀, hρ, true_and, not_not] at hnot
      simp [hnot]
    have hsub : S' ⊆ hsupp.toFinset := by
      intro ρ hρ
      simp only [S', 𝓀] at hρ
      rw [𝕒, 𝕢, hdiv_val ρ (hball ρ hρ.1)]
      exact_mod_cast hρ.2
    rw [𝔧, hsum_eq]
    calc ∑ ρ ∈ S', (analyticOrderNatAt f ρ : ℤ)
        = ∑ ρ ∈ S', MeromorphicOn.divisor f (Metric.closedBall c |4|) ρ := 𝒶 rfl fun ρ hρ =>
            (hdiv_val ρ (hball ρ (𝓀.mp hρ).1)).symm
      _ ≤ ∑ u ∈ hsupp.toFinset, MeromorphicOn.divisor f (Metric.closedBall c |4|) u := 𝓍 hsub fun u _ _ => by
            by_cases hu : u ∈ Metric.closedBall c |4|
            · rw [hdiv_val u hu]; exact 𝒲 _
            · rw [𝓲 _ hu]
  have hA := log_M_div_m0_le hq3 T
  have hm0_pos : 0 < m₀ := by dsimp [m₀]; positivity
  have hlog_le : 𝒝 (M / ‖f c‖) ≤ 𝒝 (M / m₀) := 𝓅 (div_pos (by linarith) (norm_pos_iff.mpr hfc_ne))
      (div_le_div_of_nonneg_left (by linarith) hm0_pos hlb)
  have hlog_nn : 0 ≤ 𝒝 (M / m₀) := 𝓯 ((one_le_div hm0_pos).mpr
    (hlb.trans (hub c (Metric.mem_closedBall_self (by norm_num)))))
  have hl2 : (1 / 2 : ℝ) ≤ 𝒝 (8 / 4) := by
    rw [show (8 : ℝ) / 4 = 2 by norm_num]; linarith [𝖈]
  calc ((∑ ρ ∈ S, analyticOrderNatAt f ρ : ℕ) : ℝ)
      ≤ 𝒝 (M / ‖f c‖) / 𝒝 (8 / 4) :=
        (show ((∑ ρ ∈ S, analyticOrderNatAt f ρ : ℕ) : ℝ) ≤ _ from by exact_mod_cast hle_z).trans hj
    _ ≤ 𝒝 (M / m₀) / (1 / 2) :=
        (div_le_div_of_nonneg_right hlog_le (by linarith)).trans
          (div_le_div_of_nonneg_left hlog_nn (by norm_num) hl2)
    _ ≤ 120 * (𝒝 q + |T| + 1) := by change 𝒝 (M / m₀) + 1 ≤ _ at hA; linarith

noncomputable def psiChar {q : ℕ} (χ : DirichletCharacter ℂ q) (u : ℝ) : ℂ :=
  ∑' m : ℕ, (𝒠 m / 𝒧 m * eta (𝒝 m - u) : ℝ) * χ m

private lemma summable_vonMangoldt_rpow {σ : ℝ} (hσ : 1 < σ) :
    Summable (fun m : ℕ => if m = 0 then (0 : ℝ) else
      𝒠 m * (m : ℝ) ^ (-σ)) ∧
    (∑' m : ℕ, if m = 0 then (0 : ℝ) else
      𝒠 m * (m : ℝ) ^ (-σ)) ≤
      (∑' m : ℕ, if m = 0 then (0 : ℝ) else
        𝒠 m * (m : ℝ) ^ (-σ)) := by
  have hls := 𝖜 (s := (σ : ℂ)) (by simpa using hσ)
  refine ⟨hls.norm.congr fun m => ?_, le_rfl⟩
  rcases eq_or_ne m 0 with rfl | hm
  · simp [LSeries.term]
  · have hmp : 0 < (m : ℝ) := 𝓁.mpr (𝒾 hm)
    simp only [LSeries.term, if_neg hm]
    rw [norm_div, 𝒦, 𝒨 𝒴,
      show (m : ℂ) = ((m : ℝ) : ℂ) by push_cast; rfl, 𝒷 hmp, ofReal_re, div_eq_mul_inv, 𝒹 hmp.le]

noncomputable def cLambda : ℝ :=
  1 + ∑' m : ℕ, if m = 0 then (0 : ℝ) else 𝒠 m * (m : ℝ) ^ (-(5 / 4 : ℝ))

private lemma cLambda_pos : 1 ≤ cLambda := by
  unfold cLambda
  have : 0 ≤ ∑' m : ℕ, if m = 0 then (0 : ℝ) else
      𝒠 m * (m : ℝ) ^ (-(5 / 4 : ℝ)) :=
    tsum_nonneg fun m => by
      split_ifs
      · exact le_rfl
      · exact mul_nonneg 𝒴 (by positivity)
  linarith

private lemma vonMangoldt_eta_majorant (u : ℝ) (m : ℕ) :
    |𝒠 m / 𝒧 m * eta (𝒝 m - u)| ≤
      2 * 𝒜 ((3 / 4) * |u|) *
        (if m = 0 then 0 else 𝒠 m * (m : ℝ) ^ (-(5 / 4 : ℝ))) := by
  rcases eq_or_ne m 0 with rfl | hm
  · simp
  · simp only [if_neg hm]
    have hmpos : 0 < (m : ℝ) := 𝓁.mpr (𝒾 hm)
    have heta_nn : 0 ≤ eta (𝒝 m - u) := by unfold eta; positivity
    rw [abs_of_nonneg (mul_nonneg (div_nonneg 𝒴
      (𝓪 _)) heta_nn)]
    have hb : eta (𝒝 m - u) ≤ 𝒜 ((3 / 4 : ℝ) ^ 2 / (4 * Real.pi)) * 𝒜 (-(3 / 4 : ℝ) * |𝒝 m - u|) :=
      exp_pi_sq_le (3 / 4) (𝒝 m - u)
    have hc2 : 𝒜 ((3 / 4 : ℝ) ^ 2 / (4 * Real.pi)) ≤ 2 := by
      calc 𝒜 ((3 / 4 : ℝ) ^ 2 / (4 * Real.pi))
          ≤ 𝒜 (1 / 2) := 𝒣.mpr (by
            rw [div_le_iff₀ (by positivity)]; nlinarith [𝒬])
        _ ≤ 2 := by
            have h1 : 𝒜 (1 / 2) ^ (2 : ℕ) ≤ (2 : ℝ) ^ (2 : ℕ) := by
              rw [← 𝒭]; norm_num
              exact 𝓇.le.trans (by norm_num)
            nlinarith only [h1, 𝒡 (1 / 2)]
    have htri : -(3 / 4 : ℝ) * |𝒝 m - u| ≤ -(3 / 4) * 𝒝 m + (3 / 4) * |u| := by
      have : 𝒝 m - |u| ≤ |𝒝 m - u| := by
        have h1 := le_abs_self (𝒝 m - u)
        have h2 := le_abs_self u
        linarith
      linarith
    have hexp : 𝒜 (-(3 / 4 : ℝ) * |𝒝 m - u|) ≤
        (m : ℝ) ^ (-(3 / 4 : ℝ)) * 𝒜 ((3 / 4) * |u|) := by
      calc 𝒜 (-(3 / 4 : ℝ) * |𝒝 m - u|)
          ≤ 𝒜 (-(3 / 4) * 𝒝 m + (3 / 4) * |u|) := 𝒣.mpr htri
        _ = 𝒜 (𝒝 m * (-(3 / 4))) * 𝒜 ((3 / 4) * |u|) := by
            rw [𝒤]; ring_nf
        _ = (m : ℝ) ^ (-(3 / 4 : ℝ)) * 𝒜 ((3 / 4) * |u|) := by
            rw [← 𝒻 hmpos]
    have hsqrt : (𝒧 m)⁻¹ * (m : ℝ) ^ (-(3 / 4 : ℝ)) = (m : ℝ) ^ (-(5 / 4 : ℝ)) := by
      rw [𝔚, ← 𝒹 hmpos.le, ← 𝒽 hmpos]; norm_num
    calc 𝒠 m / 𝒧 m * eta (𝒝 m - u)
        ≤ 𝒠 m * (𝒧 m)⁻¹ *
            (2 * ((m : ℝ) ^ (-(3 / 4 : ℝ)) * 𝒜 ((3 / 4) * |u|))) := by
          rw [div_eq_mul_inv]
          refine mul_le_mul_of_nonneg_left ((hb.trans ?_)) (by positivity)
          exact mul_le_mul hc2 hexp (𝒡 _).le (by norm_num)
      _ = 2 * 𝒜 ((3 / 4) * |u|) *
            (𝒠 m * ((𝒧 m)⁻¹ * (m : ℝ) ^ (-(3 / 4 : ℝ)))) := by
          ring
      _ = _ := by rw [hsqrt]

private lemma norm_logDeriv_gammaFactor_le {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    {s : ℂ} (h1 : 1 / 4 ≤ s.re) (h2 : s.re ≤ 3) :
    ‖logDeriv χ.gammaFactor s‖ ≤ 10 ^ 16 * 𝒜 (Real.pi * |s.im|) := by
  obtain ⟨a, ha, heq⟩ := logDeriv_gammaFactor_eq χ (by linarith : 0 < s.re)
  rw [heq]
  have ha01 : 0 ≤ a ∧ a ≤ 1 := by rcases ha with rfl | rfl <;> constructor <;> norm_num
  have hG := norm_logDeriv_Gamma_le (z := (s + (a : ℂ)) / 2)
    (by simp; linarith) (by simp; linarith)
  have him : |((s + (a : ℂ)) / 2).im| ≤ |s.im| := by
    simp [abs_div]
  have hexp1 : 1 ≤ 𝒜 (Real.pi * |s.im|) := 𝓄 (by positivity)
  have hexp2 : 𝒜 (Real.pi * |((s + (a : ℂ)) / 2).im|) ≤ 𝒜 (Real.pi * |s.im|) :=
    𝒣.mpr (mul_le_mul_of_nonneg_left him 𝒩.le)
  have hlpi : |𝒝 Real.pi| ≤ 2 := by
    rw [abs_of_pos (𝓵 (by linarith [𝒬]))]
    have : Real.pi < 𝒜 2 := by
      have : (4 : ℝ) ≤ 𝒜 2 := by
        calc (4 : ℝ) ≤ (2.7 : ℝ) ^ (2 : ℕ) := by norm_num
          _ ≤ 𝒜 1 ^ (2        : ℕ) := by gcongr; linarith [𝓭]
          _ = 𝒜 2 := by rw [← 𝒭]; norm_num
      linarith [𝓮]
    exact (𝓅 𝒩 this.le).trans_eq (𝓗 2)
  have h1' : ‖-(1 / 2 : ℂ) * (𝒝 Real.pi : ℂ)‖ ≤ 1 := by
    rw [norm_mul, norm_neg, norm_div, norm_one, 𝓻, 𝒦, 𝒵]; linarith
  have h2' : ‖(1 / 2 : ℂ) * logDeriv 𝒥 ((s + (a : ℂ)) / 2)‖ ≤
      (10 ^ 15 / 2 : ℝ) * 𝒜 (Real.pi * |s.im|) := by
    rw [norm_mul, norm_div, norm_one, 𝓻]
    have := hG.trans (mul_le_mul_of_nonneg_left hexp2 (by norm_num))
    linarith
  exact (norm_add_le _ _).trans (by linarith)

private lemma gamma_vertical_shift_bound {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    (u : ℝ) (hu : 0 ≤ u) :
    ‖((2 * Real.pi : ℝ) : ℂ)⁻¹ *
      ∫ t : ℝ, logDeriv χ.gammaFactor (2 + ↑t * 𝒞) *
        phiKernel u (2 + ↑t * 𝒞)‖ ≤ 10 ^ 50 * 𝒜 (-u / 4) := by
  have hg_maj : ∀ σ ∈ Set.Icc (1 / 4 : ℝ) 2, ∀ t : ℝ,
      ‖logDeriv χ.gammaFactor (↑σ + ↑t * 𝒞) * phiKernel u (↑σ + ↑t * 𝒞)‖ ≤
        10 ^ 16 * 𝒜 (1 + (σ - 1 / 2) * u) * 𝒜 (Real.pi * |t| - t ^ 2 / (4 * Real.pi)) := by
    intro σ hσ t
    rw [norm_mul, norm_phiKernel]
    have h1 := norm_logDeriv_gammaFactor_le χ (s := ↑σ + ↑t * 𝒞)
      (by simp; linarith [hσ.1]) (by simp; linarith [hσ.2])
    simp only [add_re, ofReal_re, mul_re, I_re, mul_zero, ofReal_im, I_im, mul_one, sub_self,
      add_zero, add_im, mul_im, zero_add] at h1 ⊢
    have hsq : (σ - 1 / 2) ^ 2 / (4 * Real.pi) ≤ 1 := by
      rw [div_le_one (by positivity)]
      have : (σ - 1 / 2) ^ 2 ≤ (3 / 2) ^ 2 := by nlinarith [hσ.1, hσ.2]
      linarith [𝒬]
    calc _ ≤ (10 ^ 16 * 𝒜 (Real.pi * |t|)) * 𝒜 (1 - t ^ 2 / (4 * Real.pi) + (σ - 1 / 2) * u) :=
          mul_le_mul h1 (𝒣.mpr (by
            rw [sub_div]; linarith)) (by positivity) (by positivity)
      _ = _ := by simp only [mul_assoc, ← 𝒤]; congr 2; ring
  have hmaj_bound : ∀ t : ℝ, 𝒜 (Real.pi * |t| - t ^ 2 / (4 * Real.pi)) ≤ 𝒜 (2 * Real.pi ^ 3) * 𝒜 (-t ^ 2 / (8 * Real.pi)) := by
    intro t
    rw [← 𝒤]; apply 𝒣.mpr
    have hpi : 0 < Real.pi := 𝒩
    have hsq : 0 ≤ (|t| - 4 * Real.pi ^ 2) ^ 2 / (8 * Real.pi) := by positivity
    have hid : (|t| - 4 * Real.pi ^ 2) ^ 2 / (8 * Real.pi) =
        t ^ 2 / (8 * Real.pi) - Real.pi * |t| + 2 * Real.pi ^ 3 := by
      rw [← sq_abs t]; field_simp [hpi.ne']; ring
    have h48 : t ^ 2 / (4 * Real.pi) = 2 * (t ^ 2 / (8 * Real.pi)) := by ring
    have hn8 : -t ^ 2 / (8 * Real.pi) = -(t ^ 2 / (8 * Real.pi)) := by ring
    linarith
  have hint_maj : Integrable (fun t : ℝ => 𝒜 (Real.pi * |t| - t ^ 2 / (4 * Real.pi))) := by
    refine Integrable.mono'
      ((integrable_exp_neg_mul_sq (show 0 < 1 / (8 * Real.pi) by positivity)).const_mul
        (𝒜 (2 * Real.pi ^ 3)))
      (Continuous.aestronglyMeasurable (by fun_prop))
      (ae_of_all _ fun t => ?_)
    rw [𝒨 (𝒡 _).le]
    simpa [div_eq_mul_inv, mul_comm, mul_left_comm] using hmaj_bound t
  have hgf_diff : DifferentiableOn ℂ (fun s => logDeriv χ.gammaFactor s * phiKernel u s)
      {s : ℂ | 0 < s.re} := by
    have hgr_d : ∀ a : ℂ, 0 ≤ a.re →
        DifferentiableOn ℂ (fun s => Complex.Gammaℝ (s + a)) {s : ℂ | 0 < s.re} := by
      intro a ha s (hs : 0 < s.re)
      have hpos : 0 < ((s + a) / 2).re := by simp; linarith
      have hd1 : DifferentiableAt ℂ (fun w : ℂ => (Real.pi : ℂ) ^ (-(w + a) / 2)) s :=
        (((differentiableAt_id.add_const a).neg.div_const 2).const_cpow
          (Or.inl (𝓃.mpr 𝒩.ne')))
      have hd2 : DifferentiableAt ℂ (fun w : ℂ => 𝒥 ((w + a) / 2)) s :=
        (𝓩 _ (fun m hm => by
          rw [hm] at hpos; simp at hpos; linarith [𝒲 (α := ℝ) m])).comp s
          ((differentiableAt_id.add_const a).div_const 2)
      exact ((hd1.mul hd2).congr_of_eventuallyEq (Eventually.of_forall fun w =>
        (Complex.Gammaℝ_def (w + a)).symm)).differentiableWithinAt
    have hd_gf : DifferentiableOn ℂ χ.gammaFactor {s : ℂ | 0 < s.re} := by
      rcases χ.even_or_odd with he | ho
      · simpa [show χ.gammaFactor = Complex.Gammaℝ from funext he.gammaFactor_def]
          using hgr_d 0 (by simp)
      · simpa [show χ.gammaFactor = fun s => Complex.Gammaℝ (s + 1) from funext ho.gammaFactor_def]
          using hgr_d 1 (by simp)
    have hopen : IsOpen {s : ℂ | 0 < s.re} := isOpen_lt continuous_const 𝓉
    intro s (hs : 0 < s.re)
    have hnz : χ.gammaFactor s ≠ 0 := by
      rcases χ.even_or_odd with he | ho
      · rw [he.gammaFactor_def]; exact Complex.Gammaℝ_ne_zero_of_re_pos hs
      · rw [ho.gammaFactor_def]; exact Complex.Gammaℝ_ne_zero_of_re_pos (by simp; linarith)
    simp only [logDeriv_apply]
    exact ((((hd_gf.deriv hopen).differentiableAt (hopen.mem_nhds hs)).div
      (hd_gf.differentiableAt (hopen.mem_nhds hs)) hnz).mul
      (differentiable_phiKernel u s)).differentiableWithinAt
  have hshift : (∫ t : ℝ, logDeriv χ.gammaFactor (2 + ↑t * 𝒞) *
        phiKernel u (2 + ↑t * 𝒞)) =
      ∫ t : ℝ, logDeriv χ.gammaFactor ((1 / 4 : ℂ) + ↑t * 𝒞) *
        phiKernel u ((1 / 4 : ℂ) + ↑t * 𝒞) := by
    let F : ℂ → ℂ := fun s => logDeriv χ.gammaFactor s * phiKernel u s
    have hvi : ∀ σ ∈ Set.Icc (1 / 4 : ℝ) 2, Integrable (fun t : ℝ => F (↑σ + ↑t * 𝒞)) := by
      intro σ hσ
      refine Integrable.mono' (hint_maj.const_mul (10 ^ 16 * 𝒜 (1 + (σ - 1 / 2) * u)))
        (Continuous.aestronglyMeasurable ?_) (ae_of_all _ fun t => hg_maj σ hσ t)
      have hopen : IsOpen {s : ℂ | 0 < s.re} := isOpen_lt continuous_const 𝓉
      have hc0 : ContinuousOn F {s : ℂ | 0 < s.re} := hgf_diff.continuousOn
      have hc1 : Continuous (fun y : ℝ => (↑σ + ↑y * 𝒞 : ℂ)) := by fun_prop
      exact hc0.comp_continuous hc1 (fun t => by
        change 0 < (↑σ + ↑t * 𝒞         : ℂ).re; simp; linarith [hσ.1])
    have hrect : ∀ R : ℝ, 0 < R →
        𝒞 * (∫ t in (-R)..R, F (2 + ↑t * 𝒞)) - 𝒞 * (∫ t in (-R)..R, F ((1 / 4 : ℂ) + ↑t * 𝒞)) =
        (∫ x in (1 / 4 : ℝ)..2, F (↑x + ↑R * 𝒞)) -
          ∫ x in (1 / 4 : ℝ)..2, F (↑x + ↑(-R) * 𝒞) := by
      intro R hR
      have h := 𝔋 F
        ((1 / 4 : ℝ) + ↑(-R) * 𝒞) ((2 : ℝ) + ↑R * 𝒞)
        (hgf_diff.mono fun z hz => by
          have hz1 : z.re ∈ 𝓠 (((1 / 4 : ℝ) + ↑(-R) * 𝒞 : ℂ).re)
              (((2 : ℝ) + ↑R * 𝒞 : ℂ).re) := hz.1
          simp only [add_re, ofReal_re, mul_re, ofReal_im, I_re, mul_zero, I_im, mul_one, sub_self,
            add_zero, 𝓆 (by norm_num : (1 / 4 : ℝ) ≤ 2)] at hz1
          change 0 < z.re; linarith [hz1.1])
      have hre1 : ((1 / 4 : ℝ) + ↑(-R) * 𝒞 : ℂ).re = 1 / 4 := by simp
      have hre2 : ((2 : ℝ) + ↑R * 𝒞 : ℂ).re = 2 := by simp
      have him1 : ((1 / 4 : ℝ) + ↑(-R) * 𝒞 : ℂ).im = -R := by simp
      have him2 : ((2 : ℝ) + ↑R * 𝒞 : ℂ).im = R := by simp
      rw [hre1, hre2, him1, him2] at h
      simp only [smul_eq_mul, ofReal_ofNat, ofReal_div, ofReal_one] at h
      linear_combination h
    have hhoriz : ∀ sgn : ℝ, |sgn| = 1 →
        Tendsto (fun R : ℝ => ∫ x in (1 / 4 : ℝ)..2, F (↑x + ↑(sgn * R) * 𝒞))
          atTop (𝓝 0) := by
      intro sgn hsgn
      refine squeeze_zero_norm' (a := fun R => 2 * (10 ^ 16 * 𝒜 (1 + 2 * u)) *
          (𝒜 (2 * Real.pi ^ 3) * 𝒜 (-R ^ 2 / (8 * Real.pi))))
        (eventually_gt_atTop 0 |>.mono fun R (hR : 0 < R) => ?_) ?_
      · refine (intervalIntegral.norm_integral_le_of_norm_le_const
          (C := (10 ^ 16 * 𝒜 (1 + 2 * u)) *
            (𝒜 (2 * Real.pi ^ 3) * 𝒜 (-R ^ 2 / (8 * Real.pi))))
          (fun x hx => ?_)).trans ?_
        · rw [Ā (by norm_num)] at hx
          have hm := hg_maj x ⟨hx.1.le, hx.2⟩ (sgn * R)
          have habs : |sgn * R| = R := by rw [abs_mul, hsgn, one_mul, abs_of_pos hR]
          have hsq : (sgn * R) ^ 2 = R ^ 2 := by
            rw [mul_pow, ← sq_abs sgn, hsgn]; ring
          rw [habs, hsq] at hm
          have hmb : 𝒜 (Real.pi * R - R ^ 2 / (4 * Real.pi)) ≤ 𝒜 (2 * Real.pi ^ 3) * 𝒜 (-R ^ 2 / (8 * Real.pi)) := by
            simpa only [abs_of_pos hR] using hmaj_bound R
          refine hm.trans (mul_le_mul (mul_le_mul_of_nonneg_left
            (𝒣.mpr (by nlinarith only [hu, hx.2])) (by norm_num))
            hmb (𝒡 _).le (by positivity))
        · have h14 : |2 - (1 / 4 : ℝ)| ≤ 2 := by norm_num
          have hnn : 0 ≤ (10 ^ 16 * 𝒜 (1 + 2 * u)) *
              (𝒜 (2 * Real.pi ^ 3) * 𝒜 (-R ^ 2 / (8 * Real.pi))) := by positivity
          calc 10 ^ 16 * 𝒜 (1 + 2 * u) *
                (𝒜 (2 * Real.pi ^ 3) * 𝒜 (-R ^ 2 / (8 * Real.pi))) * |2 - 1 / 4|
              ≤ 10 ^ 16 * 𝒜 (1 + 2 * u) *
                (𝒜 (2 * Real.pi ^ 3) * 𝒜 (-R ^ 2 / (8 * Real.pi))) * 2 :=
                mul_le_mul_of_nonneg_left h14 hnn
            _ = 2 * (10 ^ 16 * 𝒜 (1 + 2 * u)) *
                (𝒜 (2 * Real.pi ^ 3) * 𝒜 (-R ^ 2 / (8 * Real.pi))) := by ring
      · have ht : Tendsto (fun R : ℝ => 𝒜 (-R ^ 2 / (8 * Real.pi))) atTop (𝓝 0) := by
          refine 𝕯.comp ?_
          have : (fun R : ℝ => -R ^ 2 / (8 * Real.pi)) =
              fun R : ℝ => -(1 / (8 * Real.pi)) * R ^ 2 := by ext R; ring
          rw [this]
          exact Tendsto.const_mul_atTop_of_neg (by
            have : 0 < 1 / (8 * Real.pi) := by positivity
            linarith) (tendsto_pow_atTop (by norm_num))
        simpa using (ht.const_mul (𝒜 (2 * Real.pi ^ 3))).const_mul
          (2 * (10 ^ 16 * 𝒜 (1 + 2 * u)))
    have hlhs : Tendsto (fun R : ℝ => 𝒞 * (∫ t : ℝ in -R..R, F (2 + ↑t * 𝒞)) - 𝒞 * (∫ t : ℝ in -R..R, F ((1 / 4 : ℂ) + ↑t * 𝒞))) atTop
        (𝓝 (𝒞 * (∫ t : ℝ, F (2 + ↑t * 𝒞)) - 𝒞 * (∫ t : ℝ, F ((1 / 4 : ℂ) + ↑t * 𝒞)))) := by
      have hraw := ((intervalIntegral_tendsto_integral (hvi 2 ⟨by norm_num, le_rfl⟩)
        tendsto_neg_atTop_atBot tendsto_id).const_mul 𝒞).sub
        ((intervalIntegral_tendsto_integral (hvi (1 / 4) ⟨le_rfl, by norm_num⟩)
          tendsto_neg_atTop_atBot tendsto_id).const_mul 𝒞)
      have hc2 : ((2 : ℝ) : ℂ) = 2 := by norm_num
      have hc4 : ((1 / 4 : ℝ) : ℂ) = 1 / 4 := by norm_num
      simpa only [id, hc2, hc4] using hraw
    have hrhs : Tendsto (fun R : ℝ => (∫ x in (1 / 4 : ℝ)..2, F (↑x + ↑R * 𝒞)) -
        ∫ x in (1 / 4 : ℝ)..2, F (↑x + ↑(-R) * 𝒞)) atTop (𝓝 0) := by
      have hp1 : Tendsto (fun R : ℝ => ∫ x in (1 / 4 : ℝ)..2, F (↑x + ↑R * 𝒞))
          atTop (𝓝 0) := by simpa using hhoriz 1 (by simp)
      have hm1 : Tendsto (fun R : ℝ => ∫ x in (1 / 4 : ℝ)..2, F (↑x + ↑(-R) * 𝒞))
          atTop (𝓝 0) := by simpa using hhoriz (-1) (by simp)
      simpa using hp1.sub hm1
    have heq0 : 𝒞 * (∫ t : ℝ, F (2 + ↑t * 𝒞)) - 𝒞 * (∫ t : ℝ, F ((1 / 4 : ℂ) + ↑t * 𝒞)) = 0 :=
      (tendsto_nhds_unique (hrhs.congr' ((eventually_gt_atTop 0).mono fun R hR =>
        (hrect R hR).symm)) hlhs).symm
    exact mul_left_cancel₀ 𝕽 (sub_eq_zero.mp heq0)
  rw [hshift, norm_mul, norm_inv, 𝒦, 𝒨 (by positivity)]
  have hint_val : ∫ t : ℝ, 𝒜 (Real.pi * |t| - t ^ 2 / (4 * Real.pi)) ≤ 𝒜 (2 * Real.pi ^ 3) * 𝒧 (8 * Real.pi ^ 2) := by
    calc ∫ t : ℝ, 𝒜 (Real.pi * |t| - t ^ 2 / (4 * Real.pi))
        ≤ ∫ t : ℝ, 𝒜 (2 * Real.pi ^ 3) * 𝒜 (-(1 / (8 * Real.pi)) * t ^ 2) :=
          integral_mono hint_maj
            ((integrable_exp_neg_mul_sq (by positivity)).const_mul _)
            (fun t => by simpa [neg_div, div_eq_mul_inv, mul_comm] using hmaj_bound t)
      _ = 𝒜 (2 * Real.pi ^ 3) * 𝒧 (Real.pi / (1 / (8 * Real.pi))) := by
          rw [integral_const_mul, integral_gaussian]
      _ = 𝒜 (2 * Real.pi ^ 3) * 𝒧 (8 * Real.pi ^ 2) := by
          congr 2; field_simp
  have hnum : (2 * Real.pi)⁻¹ * (10 ^ 16 * 𝒜 1 *
      (𝒜 (2 * Real.pi ^ 3) * 𝒧 (8 * Real.pi ^ 2))) ≤ 10 ^ 50 := by
    have hpi3 : Real.pi < 3.15 := 𝔴
    have h1 : 1 + 2 * Real.pi ^ 3 ≤ 64 := by nlinarith [𝒩, hpi3]
    have he64 : 𝒜 (1 + 2 * Real.pi ^ 3) ≤ 10 ^ 31 := by
      calc 𝒜 (1 + 2 * Real.pi ^ 3) ≤ 𝒜 64 := 𝒣.mpr h1
        _ ≤ 𝒜 70 := 𝒣.mpr (by norm_num)
        _ = (𝒜 7) ^ (10 : ℕ) := by rw [← 𝒭]; norm_num
        _ ≤ (10 ^ (3 : ℕ) * 1.2) ^ (10 : ℕ) := pow_le_pow_left₀ (𝒡 _).le (by
            rw [show (7 : ℝ) = (7 : ℕ) * 1 by norm_num, 𝒭]
            exact (pow_le_pow_left₀ (𝒡 _).le (𝓇.le.trans (by norm_num                             : (2.7182818286 : ℝ) ≤ 2.72)) 7).trans (by norm_num)) 10
        _ ≤ 10 ^ 31 := by norm_num
    have hsq : 𝒧 (8 * Real.pi ^ 2) ≤ 10 :=
      𝓶.mpr ⟨by norm_num, by nlinarith [𝒩, hpi3]⟩
    have h2pi : (2 * Real.pi)⁻¹ ≤ 1 / 6 := by
      rw [inv_le_iff_one_le_mul₀ (by positivity)]; linarith [𝒬]
    calc (2 * Real.pi)⁻¹ * (10 ^ 16 * 𝒜 1 *
          (𝒜 (2 * Real.pi ^ 3) * 𝒧 (8 * Real.pi ^ 2)))
        = (2 * Real.pi)⁻¹ * 10 ^ 16 * 𝒜 (1 + 2 * Real.pi ^ 3) * 𝒧 (8 * Real.pi ^ 2) := by rw [𝒤]; ring
      _ ≤ (1 / 6) * 10 ^ 16 * 10 ^ 31 * 10 := by gcongr
      _ ≤ 10 ^ 50 := by norm_num
  have hint_le : ‖∫ t : ℝ, logDeriv χ.gammaFactor ((1 / 4 : ℂ) + ↑t * 𝒞) *
        phiKernel u ((1 / 4 : ℂ) + ↑t * 𝒞)‖ ≤
      10 ^ 16 * 𝒜 (1 - u / 4) *
        (𝒜 (2 * Real.pi ^ 3) * 𝒧 (8 * Real.pi ^ 2)) := by
    refine (norm_integral_le_integral_norm _).trans ?_
    calc ∫ t : ℝ, ‖logDeriv χ.gammaFactor ((1 / 4 : ℂ) + ↑t * 𝒞) *
          phiKernel u ((1 / 4 : ℂ) + ↑t * 𝒞)‖
        ≤ ∫ t : ℝ, 10 ^ 16 * 𝒜 (1 + (1 / 4 - 1 / 2) * u) * 𝒜 (Real.pi * |t| - t ^ 2 / (4 * Real.pi)) := by
          refine integral_mono_of_nonneg (ae_of_all _ fun _ => norm_nonneg _)
            (hint_maj.const_mul _) (ae_of_all _ fun t => ?_)
          simpa using hg_maj (1 / 4) ⟨le_rfl, by norm_num⟩ t
      _ = 10 ^ 16 * 𝒜 (1 - u / 4) *
            ∫ t : ℝ, 𝒜 (Real.pi * |t| - t ^ 2 / (4 * Real.pi)) := by
          rw [integral_const_mul]; congr 2; ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hint_val (by positivity)
  have _ := hu
  exact (mul_le_mul_of_nonneg_left hint_le (by positivity)).trans (by
    rw [show (1 : ℝ) - u / 4 = 1 + (-u / 4) by ring, 𝒤]
    nlinarith [𝒡 (-u / 4)])

private lemma logDeriv_LFunction_eq {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    {s : ℂ} (hs : 1 < s.re) :
    -logDeriv (DirichletCharacter.LFunction χ) s =
      LSeries ((fun n : ℕ => χ n) * (fun n : ℕ => (𝒠 n : ℂ))) s := by
  have hopen : IsOpen {w : ℂ | 1 < w.re} := isOpen_lt continuous_const 𝓉
  have heq : DirichletCharacter.LFunction χ =ᶠ[𝓝 s] LSeries (fun n : ℕ => χ n) := 𝕛 (hopen.mem_nhds hs) fun w hw =>
      DirichletCharacter.LFunction_eq_LSeries χ hw
  rw [logDeriv_apply, heq.deriv_eq, DirichletCharacter.LFunction_eq_LSeries χ hs,
    ← neg_div, ← DirichletCharacter.LSeries_twist_vonMangoldt_eq χ hs]

private lemma norm_logDeriv_LFunction_le {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    {s : ℂ} (hs : 5 / 4 ≤ s.re) :
    ‖logDeriv (DirichletCharacter.LFunction χ) s‖ ≤ cLambda := by
  have h1 : 1 < s.re := by linarith
  have h2 : -logDeriv (DirichletCharacter.LFunction χ) s =
      LSeries ((fun n : ℕ => χ n) * (fun n : ℕ => (𝒠 n : ℂ))) s := logDeriv_LFunction_eq χ h1
  rw [← norm_neg, h2, LSeries]
  have hsum := (summable_vonMangoldt_rpow (show (1 : ℝ) < 5 / 4 by norm_num)).1
  have hterm : ∀ m : ℕ, ‖LSeries.term ((fun n : ℕ => χ n) * (fun n : ℕ => (𝒠 n : ℂ))) s m‖ ≤
      if m = 0 then (0 : ℝ) else 𝒠 m * (m : ℝ) ^ (-(5 / 4 : ℝ)) := by
    intro m
    rcases eq_or_ne m 0 with rfl | hm
    · simp [LSeries.term]
    · have hmp : 0 < (m : ℝ) := 𝓁.mpr (𝒾 hm)
      simp only [LSeries.term, if_neg hm, Pi.mul_apply]
      rw [norm_div, norm_mul, 𝒦, 𝒨 𝒴,
        show (m : ℂ) = ((m : ℝ) : ℂ) by push_cast; rfl, 𝒷 hmp, div_eq_mul_inv, ← 𝒹 hmp.le]
      have h1m : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast 𝒾 hm
      have hch : ‖χ m‖ ≤ 1 := χ.norm_le_one m
      have hrp : (m : ℝ) ^ (-s.re) ≤ (m : ℝ) ^ (-(5 / 4 : ℝ)) := 𝒪 h1m (by linarith)
      calc ‖χ m‖ * 𝒠 m * (m : ℝ) ^ (-s.re)
          ≤ 1 * 𝒠 m * (m : ℝ) ^ (-(5 / 4 : ℝ)) :=
            mul_le_mul (mul_le_mul_of_nonneg_right hch 𝒴)
              hrp (by positivity) (by positivity)
        _ = _ := by ring
  have hsn : Summable (fun m => ‖LSeries.term ((fun n : ℕ => χ n) * (fun n : ℕ => (𝒠 n : ℂ))) s m‖) :=
    Summable.of_nonneg_of_le (fun _ => norm_nonneg _) hterm hsum
  refine (norm_tsum_le_tsum_norm hsn).trans ((Summable.tsum_le_tsum hterm hsn hsum).trans ?_)
  unfold cLambda; linarith

private lemma logDeriv_completedLFunction_right {q : ℕ} [NeZero q] (hq : q.Prime)
    {χ : DirichletCharacter ℂ q} (hχ : χ ≠ 1) {s : ℂ} (hs : 1 ≤ s.re) :
    logDeriv (DirichletCharacter.completedLFunction χ) s =
      logDeriv (DirichletCharacter.LFunction χ) s + logDeriv χ.gammaFactor s := by
  have hgf_ne : ∀ w : ℂ, 0 < w.re → χ.gammaFactor w ≠ 0 := fun w hw => by
    rcases χ.even_or_odd with he | ho
    · rw [he.gammaFactor_def]; exact Complex.Gammaℝ_ne_zero_of_re_pos hw
    · rw [ho.gammaFactor_def]; exact Complex.Gammaℝ_ne_zero_of_re_pos (by simp; linarith)
  have hopen : IsOpen {w : ℂ | 0 < w.re} := isOpen_lt continuous_const 𝓉
  have hs0 : 0 < s.re := by linarith
  have heq : DirichletCharacter.completedLFunction χ =ᶠ[𝓝 s]
      DirichletCharacter.LFunction χ * χ.gammaFactor := 𝕛 (hopen.mem_nhds hs0) fun w hw =>
      ((eq_div_iff (hgf_ne w hw)).mp
        (DirichletCharacter.LFunction_eq_completed_div_gammaFactor χ w (Or.inr hq.ne_one))).symm
  have hld : logDeriv (DirichletCharacter.completedLFunction χ) s =
      logDeriv (DirichletCharacter.LFunction χ * χ.gammaFactor) s := by
    simp only [logDeriv_apply, heq.deriv_eq, heq.eq_of_nhds]
  have hd_gf : DifferentiableAt ℂ χ.gammaFactor s := by
    have hgr : ∀ a : ℂ, 0 ≤ a.re → DifferentiableAt ℂ (fun w => Complex.Gammaℝ (w + a)) s := by
      intro a ha
      have hpos : 0 < ((s + a) / 2).re := by simp; linarith
      have hd1 : DifferentiableAt ℂ (fun w : ℂ => (Real.pi : ℂ) ^ (-(w + a) / 2)) s :=
        (((differentiableAt_id.add_const a).neg.div_const 2).const_cpow
          (Or.inl (𝓃.mpr 𝒩.ne')))
      have hd2 : DifferentiableAt ℂ (fun w : ℂ => 𝒥 ((w + a) / 2)) s :=
        (𝓩 _ (fun m hm => by
          rw [hm] at hpos; simp at hpos; linarith [𝒲 (α := ℝ) m])).comp s
          ((differentiableAt_id.add_const a).div_const 2)
      exact (hd1.mul hd2).congr_of_eventuallyEq
        (Eventually.of_forall fun w => (Complex.Gammaℝ_def (w + a)).symm)
    rcases χ.even_or_odd with he | ho
    · simpa [show χ.gammaFactor = Complex.Gammaℝ from funext he.gammaFactor_def]
        using hgr 0 (by simp)
    · simpa [show χ.gammaFactor = fun w => Complex.Gammaℝ (w + 1) from funext ho.gammaFactor_def]
        using hgr 1 (by simp)
  rw [hld]
  exact logDeriv_mul s
    (DirichletCharacter.LFunction_ne_zero_of_one_le_re χ (Or.inl hχ) hs)
    (hgf_ne s hs0) (DirichletCharacter.differentiable_LFunction hχ s) hd_gf

private lemma right_edge_LFunction_integral {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    (u : ℝ) :
    ((2 * Real.pi : ℝ) : ℂ)⁻¹ *
      ∫ t : ℝ, logDeriv (DirichletCharacter.LFunction χ) (2 + ↑t * 𝒞) *
        phiKernel u (2 + ↑t * 𝒞) = -psiChar χ u := by
  suffices h : ((2 * Real.pi : ℝ) : ℂ)⁻¹ *
      ∫ t : ℝ, (-logDeriv (DirichletCharacter.LFunction χ) (2 + ↑t * 𝒞)) *
        phiKernel u (2 + ↑t * 𝒞) = psiChar χ u by
    rw [← h, ← mul_neg, ← integral_neg]
    congr 2; ext t; ring
  let g : ℕ → ℝ → ℂ := fun m t =>
    LSeries.term ((fun n : ℕ => χ n) * (fun n : ℕ => (𝒠 n : ℂ))) (2 + ↑t * 𝒞) m *
      phiKernel u (2 + ↑t * 𝒞)
  have hpoint : ∀ t : ℝ, (-logDeriv (DirichletCharacter.LFunction χ) (2 + ↑t * 𝒞)) *
      phiKernel u (2 + ↑t * 𝒞) = ∑' m : ℕ, g m t := by
    intro t
    rw [logDeriv_LFunction_eq χ (by simp : 1 < ((2 : ℂ) + ↑t * 𝒞).re), LSeries,
      ← tsum_mul_right]
  let bm : ℕ → ℝ := fun m =>
    if m = 0 then 0 else 𝒠 m * (m : ℝ) ^ (-(2 : ℝ))
  let ht_fn : ℝ → ℝ := fun t => 𝒜 (1 + (3 / 2) * u) * 𝒜 (-(1 / (4 * Real.pi)) * t ^ 2)
  have hbm_sum : Summable bm := (summable_vonMangoldt_rpow one_lt_two).1
  have hht_int : Integrable ht_fn :=
    (integrable_exp_neg_mul_sq (by positivity)).const_mul _
  have hgm_le : ∀ m t, ‖g m t‖ ≤ bm m * ht_fn t := by
    intro m t
    dsimp only [g, bm, ht_fn]
    rcases eq_or_ne m 0 with rfl | hm
    · simp [LSeries.term]
    · simp only [LSeries.term, if_neg hm, Pi.mul_apply, norm_mul, norm_div, 𝒦, 𝒨 𝒴,
        show (m : ℂ) = ((m : ℝ) : ℂ) by push_cast; rfl, 𝒷 (𝓁.mpr (𝒾 hm)),
        norm_phiKernel]
      have hre : ((2 : ℂ) + ↑t * 𝒞).re = 2 := by simp
      have him : ((2 : ℂ) + ↑t * 𝒞).im = t := by simp
      rw [hre, him, div_eq_mul_inv, ← 𝒹 (𝒲 m)]
      have h1 : ‖χ m‖ * 𝒠 m * (m : ℝ) ^ (-(2 : ℝ)) ≤ 𝒠 m * (m : ℝ) ^ (-(2 : ℝ)) := by
        have := χ.norm_le_one m
        calc _ ≤ 1 * 𝒠 m * (m : ℝ) ^ (-(2 : ℝ)) :=
              mul_le_mul_of_nonneg_right
                (mul_le_mul_of_nonneg_right this 𝒴)
                (by positivity)
          _ = _ := by ring
      have h2 : 𝒜 (((2 - 1 / 2) ^ 2 - t ^ 2) / (4 * Real.pi) + (2 - 1 / 2) * u) ≤ 𝒜 (1 + (3 / 2) * u) * 𝒜 (-(1 / (4 * Real.pi)) * t ^ 2) := by
        rw [← 𝒤]; apply 𝒣.mpr
        have h1' : (2 - 1 / 2 : ℝ) ^ 2 / (4 * Real.pi) ≤ 1 := by
          rw [div_le_one (by positivity)]; linarith [𝒬]
        have h2' : -(1 / (4 * Real.pi)) * t ^ 2 = -(t ^ 2 / (4 * Real.pi)) := by ring
        rw [sub_div]; linarith
      exact mul_le_mul h1 h2 (by positivity) (by positivity)
  have hgm_int : ∀ m, Integrable (g m) := fun m => by
    refine Integrable.mono' (hht_int.const_mul (bm m)) (Continuous.aestronglyMeasurable ?_)
      (ae_of_all _ fun t => hgm_le m t)
    rcases eq_or_ne m 0 with rfl | hm
    · simp only [g, LSeries.term, ↓reduceIte, zero_mul]; exact continuous_const
    · simp only [g, LSeries.term, if_neg hm, div_eq_mul_inv]
      refine (continuous_const.mul ?_).mul ((differentiable_phiKernel u).continuous.comp (by fun_prop))
      have hmne : (m : ℂ) ≠ 0 := 𝓖.mpr hm
      have : (fun t : ℝ => ((m : ℂ) ^ ((2 : ℂ) + ↑t * 𝒞))⁻¹) =
          fun t : ℝ => 𝒢 (-𝒺 (m : ℂ) * ((2 : ℂ) + ↑t * 𝒞)) := by
        ext t; rw [𝔑 hmne, ← 𝔍]; ring_nf
      rw [this]; fun_prop
  have hsum_norm : Summable (fun m => ∫ t : ℝ, ‖g m t‖) :=
    Summable.of_nonneg_of_le (fun _ => integral_nonneg fun _ => norm_nonneg _)
      (fun m => (integral_mono (hgm_int m).norm (hht_int.const_mul (bm m)) (hgm_le m)).trans_eq
        (integral_const_mul _ _))
      (hbm_sum.mul_right _)
  simp_rw [hpoint]
  rw [← 𝔈 hgm_int hsum_norm,
    ← tsum_mul_left]
  unfold psiChar
  congr 1; ext m
  rcases eq_or_ne m 0 with rfl | hm
  · simp [g, LSeries.term]
  · have hmpos : 0 < (m : ℝ) := 𝓁.mpr (𝒾 hm)
    have hrewrite : ∀ t : ℝ, g m t =
        ((𝒠 m / 𝒧 m : ℝ) * χ m) * 𝒢 ((↑(3 / 2 : ℝ) + ↑t * 𝒞) ^ 2 / (4 * ↑Real.pi) +
            (↑(3 / 2 : ℝ) + ↑t * 𝒞) * ↑(u - 𝒝 m)) := by
      intro t
      simp only [g, LSeries.term, if_neg hm, Pi.mul_apply, phiKernel]
      have hcpow : ((m : ℂ) ^ ((2 : ℂ) + ↑t * 𝒞))⁻¹ =
          ((𝒧 m : ℝ) : ℂ)⁻¹ * 𝒢 (-((↑(3 / 2 : ℝ) + ↑t * 𝒞) * (𝒝 m : ℂ))) := by
        rw [𝔑 (𝓖.mpr hm),
          ← 𝔡, ← 𝔒 hmpos.le, ← 𝔍, 𝔚, 𝒻 hmpos, 𝓛,
          ← 𝔍, ← 𝓙]
        congr 1; push_cast; ring
      rw [div_eq_mul_inv, hcpow]
      have hsub : (2 : ℂ) + ↑t * 𝒞 - 1 / 2 = ↑(3 / 2 : ℝ) + ↑t * 𝒞 := by
        push_cast; ring
      rw [hsub]
      rw [show ((𝒠 m / 𝒧 m : ℝ) : ℂ) =
        (𝒠 m : ℂ) * ((𝒧 m : ℝ) : ℂ)⁻¹ by
          push_cast; rw [div_eq_mul_inv]]
      calc χ m * (𝒠 m : ℂ) *
            (((𝒧 m : ℝ) : ℂ)⁻¹ * 𝒢 (-((↑(3 / 2 : ℝ) + ↑t * 𝒞) * (𝒝 m : ℂ)))) * 𝒢 ((↑(3 / 2 : ℝ) + ↑t * 𝒞) ^ 2 / (4 * ↑Real.pi) +
              (↑(3 / 2 : ℝ) + ↑t * 𝒞) * ↑u)
          = (𝒠 m : ℂ) * ((𝒧 m : ℝ) : ℂ)⁻¹ * χ m *
              (𝒢 (-((↑(3 / 2 : ℝ) + ↑t * 𝒞) * (𝒝 m : ℂ))) * 𝒢 ((↑(3 / 2 : ℝ) + ↑t * 𝒞) ^ 2 / (4 * ↑Real.pi) +
                  (↑(3 / 2 : ℝ) + ↑t * 𝒞) * ↑u)) := by ring
        _ = _ := by rw [← 𝓙]; congr 2; push_cast; ring
    simp_rw [hrewrite]
    rw [integral_const_mul, ← mul_assoc,
      mul_comm (((2 * Real.pi : ℝ) : ℂ)⁻¹), mul_assoc,
      inverse_laplace_gaussian (3 / 2) (u - 𝒝 m)]
    unfold eta
    rw [show (u - 𝒝 m) ^ 2 = (𝒝 m - u) ^ 2 by ring]
    push_cast; ring

private lemma gaussian_tail_bound {Γ : ℝ} (hΓ : 100 ≤ Γ) :
    ∫ t in {t : ℝ | Γ ≤ |t|}, 𝒜 (Real.pi * |t| - t ^ 2 / (4 * Real.pi)) ≤
      2 * 𝒜 (-Γ ^ 2 / (8 * Real.pi)) := by
  have hpi : 0 < Real.pi := 𝒩
  have hpi3 : Real.pi < 3.15 := 𝔴
  have hdom : ∀ t : ℝ, Γ ≤ |t| →
      𝒜 (Real.pi * |t| - t ^ 2 / (4 * Real.pi)) ≤
        (|t| / (4 * Real.pi)) * 𝒜 (-t ^ 2 / (8 * Real.pi)) := by
    intro t ht
    have h1 : Real.pi * |t| ≤ t ^ 2 / (8 * Real.pi) := by
      rw [le_div_iff₀ (by positivity), ← sq_abs t]
      have : 8 * Real.pi ^ 2 ≤ 100 := by nlinarith
      nlinarith
    have h2 : (1 : ℝ) ≤ |t| / (4 * Real.pi) := by
      rw [one_le_div (by positivity)]; linarith
    calc 𝒜 (Real.pi * |t| - t ^ 2 / (4 * Real.pi))
        ≤ 1 * 𝒜 (-t ^ 2 / (8 * Real.pi)) := by
          rw [one_mul]; apply 𝒣.mpr
          have : t ^ 2 / (4 * Real.pi) = 2 * (t ^ 2 / (8 * Real.pi)) := by ring
          have : -t ^ 2 / (8 * Real.pi) = -(t ^ 2 / (8 * Real.pi)) := by ring
          linarith
      _ ≤ _ := mul_le_mul_of_nonneg_right h2 (𝒡 _).le
  have hray : ∫ t in Set.Ioi Γ, (t / (4 * Real.pi)) * 𝒜 (-t ^ 2 / (8 * Real.pi)) = 𝒜 (-Γ ^ 2 / (8 * Real.pi)) := by
    have hd : ∀ t ∈ Set.Ici Γ, HasDerivAt (fun x : ℝ => -𝒜 (-x ^ 2 / (8 * Real.pi)))
        ((t / (4 * Real.pi)) * 𝒜 (-t ^ 2 / (8 * Real.pi))) t := by
      intro t _
      have h1 : HasDerivAt (fun x : ℝ => -x ^ 2 / (8 * Real.pi)) (-t / (4 * Real.pi)) t := by
        simpa [neg_div, show (2 : ℝ) * t / (8 * Real.pi) = t / (4 * Real.pi) by ring] using
          ((hasDerivAt_pow 2 t).neg).div_const (8 * Real.pi)
      exact h1.exp.neg.congr_deriv (by ring)
    have htend : Tendsto (fun x : ℝ => -𝒜 (-x ^ 2 / (8 * Real.pi))) atTop (𝓝 0) := by
      have h0 : Tendsto (fun x : ℝ => 𝒜 (-(1 / (8 * Real.pi)) * x ^ 2)) atTop (𝓝 0) :=
        𝕯.comp (Tendsto.const_mul_atTop_of_neg
          (neg_neg_of_pos (by positivity)) (tendsto_pow_atTop (by norm_num)))
      simpa [neg_div, div_eq_mul_inv, mul_comm] using h0.neg
    have := č hd
      (fun t (ht : Γ < t) => mul_nonneg (div_nonneg (by linarith) (by positivity))
        (𝒡 _).le) htend
    simpa using this
  have hray_int : IntegrableOn
      (fun t : ℝ => (|t| / (4 * Real.pi)) * 𝒜 (-t ^ 2 / (8 * Real.pi))) (Set.Ioi Γ) := by
    have hint0 : IntegrableOn
        (fun t : ℝ => (t / (4 * Real.pi)) * 𝒜 (-t ^ 2 / (8 * Real.pi))) (Set.Ioi Γ) := by
      by_contra hni
      have h0 := hray; rw [integral_undef hni] at h0
      linarith [𝒡 (-Γ ^ 2 / (8 * Real.pi))]
    exact hint0.congr_fun (fun t (ht : Γ < t) => by
      dsimp only; rw [abs_of_pos (by linarith)]) measurableSet_Ioi
  have hpos_half : ∫ t in Set.Ici Γ, 𝒜 (Real.pi * |t| - t ^ 2 / (4 * Real.pi)) ≤ 𝒜 (-Γ ^ 2 / (8 * Real.pi)) := by
    rw [Ď]
    calc ∫ t in Set.Ioi Γ, 𝒜 (Real.pi * |t| - t ^ 2 / (4 * Real.pi))
        ≤ ∫ t in Set.Ioi Γ, (|t| / (4 * Real.pi)) * 𝒜 (-t ^ 2 / (8 * Real.pi)) :=
          setIntegral_mono_on
            (hray_int.mono' (Continuous.aestronglyMeasurable (by fun_prop))
              ((ae_restrict_mem measurableSet_Ioi).mono fun t (ht : Γ < t) => by
                rw [𝒨 (𝒡 _).le]; exact hdom t (by rw [abs_of_pos (by linarith)]; linarith)))
            hray_int measurableSet_Ioi (fun t (ht : Γ < t) =>
              hdom t (by rw [abs_of_pos (by linarith)]; linarith))
      _ = ∫ t in Set.Ioi Γ, (t / (4 * Real.pi)) * 𝒜 (-t ^ 2 / (8 * Real.pi)) :=
          setIntegral_congr_fun measurableSet_Ioi fun t (ht : Γ < t) => by
            rw [abs_of_pos (by linarith)]
      _ = 𝒜 (-Γ ^ 2 / (8 * Real.pi)) := hray
  have hneg_half : ∫ t in Set.Iic (-Γ), 𝒜 (Real.pi * |t| - t ^ 2 / (4 * Real.pi)) ≤ 𝒜 (-Γ ^ 2 / (8 * Real.pi)) := by
    have heq : (∫ t in Set.Iic (-Γ), 𝒜 (Real.pi * |t| - t ^ 2 / (4 * Real.pi))) =
        ∫ t in Set.Ici Γ, 𝒜 (Real.pi * |t| - t ^ 2 / (4 * Real.pi)) := by
      rw [integral_Ici_eq_integral_Ioi]
      have hcn := integral_comp_neg_Iic (-Γ)
        (fun t : ℝ => 𝒜 (Real.pi * |t| - t ^ 2 / (4 * Real.pi)))
      simp only [neg_neg, abs_neg, neg_sq] at hcn
      exact hcn
    rw [heq]; exact hpos_half
  have hset : {t : ℝ | Γ ≤ |t|} = Set.Iic (-Γ) ∪ Set.Ici Γ := by
    ext t; simp only [𝕇, Set.mem_union, Ĕ, ĕ, le_abs]
    constructor
    · intro h; rcases h with h | h
      · exact Or.inr h
      · exact Or.inl (by linarith)
    · intro h; rcases h with h | h
      · exact Or.inr (by linarith)
      · exact Or.inl h
  have hdisj : Disjoint (Set.Iic (-Γ)) (Set.Ici Γ) :=
    𝕈.mpr fun t h1 h2 => by
      simp only [Ĕ, ĕ] at h1 h2; linarith
  have hint_all : Integrable (fun t : ℝ => 𝒜 (Real.pi * |t| - t ^ 2 / (4 * Real.pi))) := by
    refine Integrable.mono'
      ((integrable_exp_neg_mul_sq (show 0 < 1 / (8 * Real.pi) by positivity)).const_mul
        (𝒜 (2 * Real.pi ^ 3)))
      (Continuous.aestronglyMeasurable (by fun_prop))
      (ae_of_all _ fun t => ?_)
    rw [𝒨 (𝒡 _).le, ← 𝒤]
    apply 𝒣.mpr
    have hsq : 0 ≤ (|t| - 4 * Real.pi ^ 2) ^ 2 / (8 * Real.pi) := by positivity
    have hid : (|t| - 4 * Real.pi ^ 2) ^ 2 / (8 * Real.pi) =
        t ^ 2 / (8 * Real.pi) - Real.pi * |t| + 2 * Real.pi ^ 3 := by
      rw [← sq_abs t]; field_simp [hpi.ne']; ring
    have : -(1 / (8 * Real.pi)) * t ^ 2 = -(t ^ 2 / (8 * Real.pi)) := by ring
    have : t ^ 2 / (4 * Real.pi) = 2 * (t ^ 2 / (8 * Real.pi)) := by ring
    linarith
  rw [hset, setIntegral_union hdisj measurableSet_Ici hint_all.integrableOn hint_all.integrableOn]
  linarith

private lemma ef_FL2_bound {q : ℕ} [NeZero q] (hq : q.Prime)
    (χ : DirichletCharacter ℂ q) (hχ : χ ≠ 1) {u y₁ y₂ : ℝ} (hu : 0 ≤ u) (hy12 : y₁ < y₂)
    (hld_vert : ∀ (ψ : DirichletCharacter ℂ q), ψ ≠ 1 → ∀ (σ : ℝ), 3 / 2 ≤ σ → σ ≤ 2 →
      ∀ t : ℝ, ‖logDeriv (DirichletCharacter.completedLFunction ψ) (↑σ + ↑t * 𝒞)‖ ≤
        2 * 10 ^ 16 * 𝒜 (Real.pi * |t|))
    (hint_gauss : Integrable (fun t : ℝ => 𝒜 (Real.pi * |t| - t ^ 2 / (4 * Real.pi)))) :
    let FL2 : ℝ → ℂ := fun t =>
      logDeriv (DirichletCharacter.completedLFunction χ⁻¹) ((3 / 2 : ℝ) + ↑(-t) * 𝒞) *
        phiKernel u ((-1 / 2 : ℝ) + ↑t * 𝒞)
    ‖((2 * Real.pi : ℝ) : ℂ)⁻¹ * ∫ t in y₁..y₂, FL2 t‖ ≤
      10 ^ 50 * 𝒜 (-u / 4) := by
  intro FL2
  rw [norm_mul, norm_inv, 𝒦, 𝒨 (by positivity),
    intervalIntegral.integral_of_le hy12.le]
  have hb : ∀ t : ℝ, ‖FL2 t‖ ≤ 2 * 10 ^ 16 * 𝒜 (1 - u) * 𝒜 (Real.pi * |t| - t ^ 2 / (4 * Real.pi)) := fun t => by
    dsimp only [FL2]; rw [norm_mul, norm_phiKernel]
    have h1 := hld_vert χ⁻¹ (inv_ne_one.mpr hχ) (3 / 2) le_rfl (by norm_num) (-t)
    rw [abs_neg] at h1
    simp only [add_re, ofReal_re, mul_re, I_re, mul_zero, ofReal_im, I_im, mul_one, sub_self,
      add_zero, add_im, mul_im, zero_add]
    have h2 : ((-1 / 2 : ℝ) - 1 / 2) ^ 2 / (4 * Real.pi) ≤ 1 := by
      rw [div_le_one (by positivity)]; linarith [𝒬]
    calc _ ≤ (2 * 10 ^ 16 * 𝒜 (Real.pi * |t|)) * 𝒜 (1 - t ^ 2 / (4 * Real.pi) - u) :=
          mul_le_mul h1 (𝒣.mpr (by rw [sub_div]; linarith))
            (by positivity) (by positivity)
      _ = _ := by simp only [mul_assoc, ← 𝒤]; congr 2; ring
  have hFL2_int : Integrable FL2 := by
    have hc : Continuous FL2 := by
      have hd := DirichletCharacter.differentiable_completedLFunction (inv_ne_one.mpr hχ)
      dsimp only [FL2, logDeriv_apply]
      exact ((hd.deriv.continuous.comp (by fun_prop)).div
        (hd.continuous.comp (by fun_prop)) fun t =>
          completedLFunction_ne_zero_outside_strip hq (inv_ne_one.mpr hχ)
            (Or.inr (by simp; norm_num))).mul
        ((differentiable_phiKernel u).continuous.comp (by fun_prop))
    exact Integrable.mono' (hint_gauss.const_mul _) hc.aestronglyMeasurable (ae_of_all _ hb)
  have hgauss_val : ∫ t : ℝ, 𝒜 (Real.pi * |t| - t ^ 2 / (4 * Real.pi)) ≤ 𝒜 (2 * Real.pi ^ 3) * 𝒧 (8 * Real.pi ^ 2) := by
    calc ∫ t : ℝ, 𝒜 (Real.pi * |t| - t ^ 2 / (4 * Real.pi))
        ≤ ∫ t : ℝ, 𝒜 (2 * Real.pi ^ 3) * 𝒜 (-(1 / (8 * Real.pi)) * t ^ 2) := by
          refine integral_mono hint_gauss ((integrable_exp_neg_mul_sq (by positivity)).const_mul _)
            fun t => ?_
          rw [← 𝒤]; apply 𝒣.mpr
          have hpi : 0 < Real.pi := 𝒩
          have hsq : 0 ≤ (|t| - 4 * Real.pi ^ 2) ^ 2 / (8 * Real.pi) := by positivity
          have hid : (|t| - 4 * Real.pi ^ 2) ^ 2 / (8 * Real.pi) =
              t ^ 2 / (8 * Real.pi) - Real.pi * |t| + 2 * Real.pi ^ 3 := by
            rw [← sq_abs t]; field_simp [hpi.ne']; ring
          have : -(1 / (8 * Real.pi)) * t ^ 2 = -(t ^ 2 / (8 * Real.pi)) := by ring
          have : t ^ 2 / (4 * Real.pi) = 2 * (t ^ 2 / (8 * Real.pi)) := by ring
          linarith
      _ = 𝒜 (2 * Real.pi ^ 3) * 𝒧 (8 * Real.pi ^ 2) := by
          rw [integral_const_mul, integral_gaussian]; congr 2; field_simp
  have hint_le : ‖∫ t in Set.Ioc y₁ y₂, FL2 t‖ ≤
      2 * 10 ^ 16 * 𝒜 (1 - u / 4) *
        (𝒜 (2 * Real.pi ^ 3) * 𝒧 (8 * Real.pi ^ 2)) := by
    refine (norm_integral_le_integral_norm _).trans ?_
    calc ∫ t in Set.Ioc y₁ y₂, ‖FL2 t‖
        ≤ ∫ t : ℝ, 2 * 10 ^ 16 * 𝒜 (1 - u) * 𝒜 (Real.pi * |t| - t ^ 2 / (4 * Real.pi)) :=
          (setIntegral_mono hFL2_int.norm.integrableOn (hint_gauss.const_mul _).integrableOn hb).trans
            (setIntegral_le_integral (hint_gauss.const_mul _) (ae_of_all _ fun _ => by positivity))
      _ = 2 * 10 ^ 16 * 𝒜 (1 - u) *
            ∫ t : ℝ, 𝒜 (Real.pi * |t| - t ^ 2 / (4 * Real.pi)) := integral_const_mul _ _
      _ ≤ _ := mul_le_mul (mul_le_mul_of_nonneg_left
          (𝒣.mpr (by linarith)) (by norm_num)) hgauss_val
          (integral_nonneg fun _ => (𝒡 _).le) (by positivity)
  have hpi3 : Real.pi < 3.15 := 𝔴
  have he64 : 𝒜 (1 + 2 * Real.pi ^ 3) ≤ 10 ^ 31 := by
    calc 𝒜 (1 + 2 * Real.pi ^ 3) ≤ 𝒜 64 :=
          𝒣.mpr (by nlinarith [𝒩, hpi3])
      _ ≤ 𝒜 70 := 𝒣.mpr (by norm_num)
      _ = (𝒜 7) ^ (10 : ℕ) := by rw [← 𝒭]; norm_num
      _ ≤ (10 ^ (3 : ℕ) * 1.2) ^ (10 : ℕ) := pow_le_pow_left₀ (𝒡 _).le (by
          rw [show (7 : ℝ) = (7 : ℕ) * 1 by norm_num, 𝒭]
          exact (pow_le_pow_left₀ (𝒡 _).le (𝓇.le.trans (by norm_num                             : (2.7182818286 : ℝ) ≤ 2.72)) 7).trans (by norm_num)) 10
      _ ≤ 10 ^ 31 := by norm_num
  have hsq : 𝒧 (8 * Real.pi ^ 2) ≤ 10 :=
    𝓶.mpr ⟨by norm_num, by nlinarith [𝒩, hpi3]⟩
  have h2pi : (2 * Real.pi)⁻¹ ≤ 1 / 6 := by
    rw [inv_le_iff_one_le_mul₀ (by positivity)]; linarith [𝒬]
  calc (2 * Real.pi)⁻¹ * ‖∫ t in Set.Ioc y₁ y₂, FL2 t‖
      ≤ (1 / 6) * (2 * 10 ^ 16 * 𝒜 (1 - u / 4) *
          (𝒜 (2 * Real.pi ^ 3) * 𝒧 (8 * Real.pi ^ 2))) :=
        mul_le_mul h2pi hint_le (norm_nonneg _) (by norm_num)
    _ = ((1 / 3) * 10 ^ 16 * 𝒜 (1 + 2 * Real.pi ^ 3) * 𝒧 (8 * Real.pi ^ 2)) * 𝒜 (-u / 4) := by
        rw [show (1 : ℝ) - u / 4 = 1 + (-u / 4) by ring, 𝒤, 𝒤]; ring
    _ ≤ ((1 / 3) * 10 ^ 16 * 10 ^ 31 * 10) * 𝒜 (-u / 4) :=
        mul_le_mul_of_nonneg_right (by gcongr) (𝒡 _).le
    _ ≤ 10 ^ 50 * 𝒜 (-u / 4) :=
        mul_le_mul_of_nonneg_right (by norm_num) (𝒡 _).le

private lemma ef_horiz_bound {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    {Γ u y₁ y₂ : ℝ} (hΓ : 100 ≤ Γ) (hu : 0 ≤ u)
    (hy₁_mem : y₁ ∈ Set.Icc (-(Γ + 1)) (-Γ)) (hy₂ : y₂ ∈ Set.Icc Γ (Γ + 1))
    (hbd₁ : ∀ σ ∈ Set.Icc (-1 / 2 : ℝ) 2,
      ‖logDeriv (DirichletCharacter.completedLFunction χ) (↑σ + ↑y₁ * 𝒞)‖ ≤
        10 ^ 8 * (𝒝 q + Γ) ^ (2 : ℕ))
    (hbd₂ : ∀ σ ∈ Set.Icc (-1 / 2 : ℝ) 2,
      ‖logDeriv (DirichletCharacter.completedLFunction χ) (↑σ + ↑y₂ * 𝒞)‖ ≤
        10 ^ 8 * (𝒝 q + Γ) ^ (2 : ℕ)) :
    let f := DirichletCharacter.completedLFunction χ
    ‖(2 * (Real.pi : ℂ) * 𝒞)⁻¹ *
      ((∫ x in (-1 / 2 : ℝ)..2, logDeriv f (↑x + ↑y₁ * 𝒞) *
          phiKernel u (↑x + ↑y₁ * 𝒞)) -
        ∫ x in (-1 / 2 : ℝ)..2, logDeriv f (↑x + ↑y₂ * 𝒞) *
          phiKernel u (↑x + ↑y₂ * 𝒞))‖ ≤
      10 ^ 10 * (𝒝 q + Γ) ^ (2 : ℕ) * 𝒜 ((3 / 2) * u - Γ ^ 2 / (8 * Real.pi)) := by
  intro f
  have hedge : ∀ y : ℝ, Γ ≤ |y| →
      (∀ σ ∈ Set.Icc (-1 / 2 : ℝ) 2,
        ‖logDeriv f (↑σ + ↑y * 𝒞)‖ ≤ 10 ^ 8 * (𝒝 q + Γ) ^ (2 : ℕ)) →
      ‖∫ x in (-1 / 2 : ℝ)..2, logDeriv f (↑x + ↑y * 𝒞) *
        phiKernel u (↑x + ↑y * 𝒞)‖ ≤
        (5 / 2) * (10 ^ 8 * (𝒝 q + Γ) ^ (2 : ℕ) * 𝒜 (1 + (3 / 2) * u - Γ ^ 2 / (8 * Real.pi))) := by
    intro y hy hbd
    have := intervalIntegral.norm_integral_le_of_norm_le_const (a := (-1 / 2 : ℝ)) (b := 2)
      (f := fun x : ℝ => logDeriv f (↑x + ↑y * 𝒞) * phiKernel u (↑x + ↑y * 𝒞))
      (C := 10 ^ 8 * (𝒝 q + Γ) ^ (2 : ℕ) * 𝒜 (1 + (3 / 2) * u - Γ ^ 2 / (8 * Real.pi))) fun x hx => by
      rw [Ā (by norm_num)] at hx
      have hn1 : ‖logDeriv f (↑x + ↑y * 𝒞)‖ ≤ 10 ^ 8 * (𝒝 q + Γ) ^ (2 : ℕ) :=
        hbd x ⟨hx.1.le, hx.2⟩
      have hn2 : ‖phiKernel u (↑x + ↑y * 𝒞)‖ ≤ 𝒜 (1 + (3 / 2) * u - Γ ^ 2 / (8 * Real.pi)) := by
        rw [norm_phiKernel]
        apply 𝒣.mpr
        have hrx : (↑x + ↑y * 𝒞 : ℂ).re = x := by simp
        have hix : (↑x + ↑y * 𝒞 : ℂ).im = y := by simp
        rw [hrx, hix, sub_div]
        have h1 : (x - 1 / 2) ^ 2 / (4 * Real.pi) ≤ 1 := by
          rw [div_le_one (by positivity)]
          have : (x - 1 / 2) ^ 2 ≤ (3 / 2) ^ 2 := by nlinarith [hx.1, hx.2]
          linarith [𝒬]
        have h2 : Γ ^ 2 / (8 * Real.pi) ≤ y ^ 2 / (4 * Real.pi) := by
          have hgy : Γ ^ 2 ≤ y ^ 2 := by rw [← sq_abs y]; nlinarith [abs_nonneg y]
          calc Γ ^ 2 / (8 * Real.pi) ≤ Γ ^ 2 / (4 * Real.pi) :=
                div_le_div_of_nonneg_left (by positivity) (by positivity) (by linarith [𝒩])
            _ ≤ y ^ 2 / (4 * Real.pi) := div_le_div_of_nonneg_right hgy (by positivity)
        have h3 : (x - 1 / 2) * u ≤ (3 / 2) * u := mul_le_mul_of_nonneg_right (by linarith [hx.2]) hu
        linarith
      rw [norm_mul]
      exact mul_le_mul hn1 hn2 (norm_nonneg _) (by positivity)
    refine this.trans_eq ?_
    rw [show |(2 : ℝ) - (-1 / 2)| = 5 / 2 by norm_num]; ring
  have h1 := hedge y₁ (by rw [abs_of_neg (by linarith [hy₁_mem.2])]; linarith [hy₁_mem.2]) hbd₁
  have h2 := hedge y₂ (by rw [abs_of_pos (by linarith [hy₂.1])]; linarith [hy₂.1]) hbd₂
  rw [norm_mul, norm_inv, norm_mul, 𝔪, mul_one, norm_mul, 𝓻, 𝒦, 𝒨 𝒩.le]
  have h2pi : (2 * Real.pi)⁻¹ ≤ 1 / 6 := by
    rw [inv_le_iff_one_le_mul₀ (by positivity)]; linarith [𝒬]
  have he1 : 𝒜 1 ≤ 3 := 𝓇.le.trans (by norm_num)
  calc (2 * Real.pi)⁻¹ * ‖_ - _‖
      ≤ (1 / 6) * (5 * (10 ^ 8 * (𝒝 q + Γ) ^ (2 : ℕ) *
          (𝒜 1 * 𝒜 ((3 / 2) * u - Γ ^ 2 / (8 * Real.pi))))) := by
        refine mul_le_mul h2pi ((norm_sub_le _ _).trans ?_) (norm_nonneg _) (by norm_num)
        rw [show (1 : ℝ) + (3 / 2) * u - Γ ^ 2 / (8 * Real.pi) =
          1 + ((3 / 2) * u - Γ ^ 2 / (8 * Real.pi)) by ring, 𝒤] at h1 h2
        linarith
    _ ≤ 10 ^ 10 * (𝒝 q + Γ) ^ (2        : ℕ) * 𝒜 ((3 / 2) * u - Γ ^ 2 / (8 * Real.pi)) := by
        have hnn : 0 ≤ (𝒝 q + Γ) ^ (2 : ℕ) * 𝒜 ((3 / 2) * u - Γ ^ 2 / (8 * Real.pi)) := by positivity
        nlinarith

set_option maxHeartbeats 400000 in
private lemma explicit_formula_rect {q : ℕ} [NeZero q] (hq : q.Prime) (hq3 : 3 ≤ q)
    {χ : DirichletCharacter ℂ q} (hχ : χ ≠ 1) {Γ : ℝ} (hΓ : 100 ≤ Γ)
    (hcL : cLambda ≤ 10 ^ 15) :
    ∃ (y₁ y₂ : ℝ) (Z : Finset ℂ),
      y₁ ∈ Set.Icc (-(Γ + 1)) (-Γ) ∧
      y₂ ∈ Set.Icc Γ (Γ + 1) ∧
      (∀ ρ, ρ ∈ Z ↔ DirichletCharacter.completedLFunction χ ρ = 0 ∧
        ρ.im ∈ Set.Ioo y₁ y₂) ∧
      ∀ u : ℝ, 0 ≤ u →
        ‖(-psiChar χ u) + (𝒝 q : ℂ) * (eta u : ℂ) -
          ∑ ρ ∈ Z, (analyticOrderNatAt (DirichletCharacter.completedLFunction χ) ρ : ℂ) *
            phiKernel u ρ‖ ≤
          2 * 10 ^ 50 * 𝒜 (-u / 4) +
            10 ^ 20 * (𝒝 q + Γ) ^ (2 : ℕ) * 𝒜 ((3 / 2) * u - Γ ^ 2 / (8 * Real.pi)) := by
  let f := DirichletCharacter.completedLFunction χ
  have hf := DirichletCharacter.differentiable_completedLFunction hχ
  have hlogq_nn : 0 ≤ 𝒝 q := 𝓯 (by exact_mod_cast (by omega : 1 ≤ q))
  have hline : ∀ T : ℝ, |T| ≤ Γ + 1 →
      ∃ y ∈ Set.Icc T (T + 1),
        (∀ σ ∈ Set.Icc (-1 / 2 : ℝ) 2, f (↑σ + ↑y * 𝒞) ≠ 0) ∧
        (∀ σ ∈ Set.Icc (-1 / 2 : ℝ) 2,
          ‖logDeriv f (↑σ + ↑y * 𝒞)‖ ≤ 10 ^ 8 * (𝒝 q + Γ) ^ (2 : ℕ)) := by
    intro T hT
    obtain ⟨hlb, hub⟩ := completedLFunction_ball_bounds hq hq3 hχ T
    have hM1 : 1 ≤ 10 ^ 8 * (q : ℝ) ^ (8 : ℕ) * (|T| + 12) := by
      have : (1 : ℝ) ≤ (q : ℝ) ^ (8 : ℕ) := one_le_pow₀ (by exact_mod_cast (by omega : 1 ≤ q))
      nlinarith [abs_nonneg T]
    obtain ⟨y, hy, hnz, hbd⟩ := exists_good_horizontal_line hf T (by positivity) hM1 hlb hub
    have hA := log_M_div_m0_le hq3 T
    have hA' : 𝒝 ((10 ^ 8 * (q : ℝ) ^ (8 : ℕ) * (|T| + 12)) /
        ((1 / 10 ^ 12 : ℝ) * 𝒜 (-Real.pi * |T|))) + 1 ≤
        100 * (𝒝 q + Γ) := by linarith
    have hAnn : 0 ≤ 𝒝 ((10 ^ 8 * (q : ℝ) ^ (8 : ℕ) * (|T| + 12)) /
        ((1 / 10 ^ 12 : ℝ) * 𝒜 (-Real.pi * |T|))) + 1 := by
      have := 𝓯 ((one_le_div (by positivity)).mpr
        (hlb.trans (hub _ (Metric.mem_closedBall_self (by norm_num)))))
      linarith
    refine ⟨y, hy, hnz, fun σ hσ => (hbd σ hσ).trans ?_⟩
    calc _ ≤ 1000 * (100 * (𝒝 q + Γ)) ^ (2 : ℕ) := by gcongr
      _ = 10 ^ 7 * (𝒝 q + Γ) ^ (2        : ℕ) := by ring
      _ ≤ 10 ^ 8 * (𝒝 q + Γ) ^ (2        : ℕ) := mul_le_mul_of_nonneg_right (by norm_num) (by positivity)
  obtain ⟨y₂, hy₂, hnz₂, hbd₂⟩ := hline Γ (by rw [abs_of_pos (by linarith)]; linarith)
  obtain ⟨y₁, hy₁, hnz₁, hbd₁⟩ := hline (-(Γ + 1)) (by rw [abs_of_neg (by linarith)]; linarith)
  have hy12 : y₁ < y₂ := by linarith [hy₁.2, hy₂.1]
  have hy₁_mem : y₁ ∈ Set.Icc (-(Γ + 1)) (-Γ) := ⟨hy₁.1, by linarith [hy₁.2]⟩
  have hfc₀ : f 2 ≠ 0 := completedLFunction_ne_zero_outside_strip hq hχ (Or.inr (by norm_num))
  have hbdy : ∀ z ∈ Set.Icc (-1 / 2 : ℝ) 2 ×ℂ Set.Icc y₁ y₂,
      (z.re = -1 / 2 ∨ z.re = 2 ∨ z.im = y₁ ∨ z.im = y₂) → f z ≠ 0 := by
    intro z ⟨hzre, hzim⟩ hside
    rcases hside with h | h | h | h
    · exact completedLFunction_ne_zero_outside_strip hq hχ (Or.inl (by linarith))
    · exact completedLFunction_ne_zero_outside_strip hq hχ (Or.inr (by linarith))
    · have hz : z = ↑z.re + ↑y₁ * 𝒞 := by apply 𝓼 <;> simp [h]
      rw [hz]; exact hnz₁ z.re hzre
    · have hz : z = ↑z.re + ↑y₂ * 𝒞 := by apply 𝓼 <;> simp [h]
      rw [hz]; exact hnz₂ z.re hzre

  obtain ⟨Z, hZ, _⟩ := rect_logDeriv_mul_eq hf (differentiable_phiKernel 0) hfc₀
    (by norm_num : (-1 / 2 : ℝ) < 2) hy12 hbdy
  have hZ' : ∀ ρ, ρ ∈ Z ↔ f ρ = 0 ∧ ρ.im ∈ Set.Ioo y₁ y₂ := by
    intro ρ; rw [hZ]
    refine ⟨fun ⟨⟨_, him⟩, h0⟩ => ⟨h0, him⟩, fun ⟨h0, him⟩ => ⟨⟨⟨?_, ?_⟩, him⟩, h0⟩⟩
    · by_contra h; push Not at h
      exact (completedLFunction_ne_zero_outside_strip hq hχ (Or.inl (by linarith)) h0).elim
    · by_contra h; push Not at h
      exact (completedLFunction_ne_zero_outside_strip hq hχ (Or.inr (by linarith)) h0).elim
  refine ⟨y₁, y₂, Z, hy₁_mem, hy₂, hZ', fun u hu => ?_⟩
  obtain ⟨Zu, hZu, hrect⟩ := rect_logDeriv_mul_eq hf (differentiable_phiKernel u) hfc₀
    (by norm_num : (-1 / 2 : ℝ) < 2) hy12 hbdy
  have hZu_eq : Zu = Z := by ext ρ; rw [hZu, hZ]
  rw [hZu_eq] at hrect

  have h2piI : (2 * (Real.pi : ℂ) * 𝒞) ≠ 0 := by simp [𝒩.ne']
  have hsum_eq : ∑ ρ ∈ Z, (analyticOrderNatAt f ρ : ℂ) * phiKernel u ρ =
      ((2 * Real.pi : ℝ) : ℂ)⁻¹ *
        (∫ t in y₁..y₂, logDeriv f (2 + ↑t * 𝒞) * phiKernel u (2 + ↑t * 𝒞)) -
      ((2 * Real.pi : ℝ) : ℂ)⁻¹ *
        (∫ t in y₁..y₂, logDeriv f ((-1 / 2 : ℝ) + ↑t * 𝒞) *
          phiKernel u ((-1 / 2 : ℝ) + ↑t * 𝒞)) +
      (2 * (Real.pi : ℂ) * 𝒞)⁻¹ *
        ((∫ x in (-1 / 2 : ℝ)..2, logDeriv f (↑x + ↑y₁ * 𝒞) *
            phiKernel u (↑x + ↑y₁ * 𝒞)) -
          ∫ x in (-1 / 2 : ℝ)..2, logDeriv f (↑x + ↑y₂ * 𝒞) *
            phiKernel u (↑x + ↑y₂ * 𝒞)) := by
    apply mul_left_cancel₀ h2piI
    rw [← hrect]
    have h2pi_ne : (Real.pi : ℂ) ≠ 0 := 𝓃.mpr 𝒩.ne'
    have hI_ne : 𝒞 ≠ 0 := 𝕽
    push_cast
    field_simp [h2pi_ne, hI_ne]
    ring

  have hld_vert : ∀ (ψ : DirichletCharacter ℂ q), ψ ≠ 1 → ∀ (σ : ℝ), 3 / 2 ≤ σ → σ ≤ 2 →
      ∀ t : ℝ, ‖logDeriv (DirichletCharacter.completedLFunction ψ) (↑σ + ↑t * 𝒞)‖ ≤
        2 * 10 ^ 16 * 𝒜 (Real.pi * |t|) := by
    intro ψ hψ σ hσ1 hσ2 t
    rw [logDeriv_completedLFunction_right hq hψ (by simp; linarith)]
    have h1 := (norm_logDeriv_LFunction_le ψ (s := ↑σ + ↑t * 𝒞) (by simp; linarith)).trans hcL
    have h2 := norm_logDeriv_gammaFactor_le ψ (s := ↑σ + ↑t * 𝒞)
      (by simp; linarith) (by simp; linarith)
    simp only [add_im, ofReal_im, mul_im, ofReal_re, I_im, mul_one, I_re, mul_zero, add_zero,
      zero_add] at h2
    have he1 : 1 ≤ 𝒜 (Real.pi * |t|) := 𝓄 (by positivity)
    exact (norm_add_le _ _).trans (by nlinarith)
  have hint_gauss : Integrable (fun t : ℝ => 𝒜 (Real.pi * |t| - t ^ 2 / (4 * Real.pi))) := by
    refine Integrable.mono'
      ((integrable_exp_neg_mul_sq (show 0 < 1 / (8 * Real.pi) by positivity)).const_mul
        (𝒜 (2 * Real.pi ^ 3)))
      (Continuous.aestronglyMeasurable (by fun_prop))
      (ae_of_all _ fun t => ?_)
    rw [𝒨 (𝒡 _).le, ← 𝒤]
    apply 𝒣.mpr
    have hpi : 0 < Real.pi := 𝒩
    have hsq : 0 ≤ (|t| - 4 * Real.pi ^ 2) ^ 2 / (8 * Real.pi) := by positivity
    have hid : (|t| - 4 * Real.pi ^ 2) ^ 2 / (8 * Real.pi) =
        t ^ 2 / (8 * Real.pi) - Real.pi * |t| + 2 * Real.pi ^ 3 := by
      rw [← sq_abs t]; field_simp [hpi.ne']; ring
    have : -(1 / (8 * Real.pi)) * t ^ 2 = -(t ^ 2 / (8 * Real.pi)) := by ring
    have : t ^ 2 / (4 * Real.pi) = 2 * (t ^ 2 / (8 * Real.pi)) := by ring
    linarith
  have hcont_vert : ∀ (ψ : DirichletCharacter ℂ q), ψ ≠ 1 → ∀ σ : ℝ, (σ = 2 ∨ σ = -1 / 2) →
      Continuous (fun t : ℝ => logDeriv (DirichletCharacter.completedLFunction ψ)
        (↑σ + ↑t * 𝒞) * phiKernel u (↑σ + ↑t * 𝒞)) := by
    intro ψ hψ σ hσ
    have hdψ := DirichletCharacter.differentiable_completedLFunction hψ
    simp only [logDeriv_apply]
    refine Continuous.mul (Continuous.div ?_ ?_ fun t => ?_)
      ((differentiable_phiKernel u).continuous.comp (by fun_prop))
    · exact hdψ.deriv.continuous.comp (by fun_prop)
    · exact hdψ.continuous.comp (by fun_prop)
    · rcases hσ with rfl | rfl
      · exact completedLFunction_ne_zero_outside_strip hq hψ (Or.inr (by simp))
      · exact completedLFunction_ne_zero_outside_strip hq hψ (Or.inl (by simp; norm_num))

  let FR : ℝ → ℂ := fun t => logDeriv f (2 + ↑t * 𝒞) * phiKernel u (2 + ↑t * 𝒞)
  have hFR_bound : ∀ t : ℝ, ‖FR t‖ ≤ 2 * 10 ^ 16 * 𝒜 (1 + (3 / 2) * u) * 𝒜 (Real.pi * |t| - t ^ 2 / (4 * Real.pi)) := by
    intro t
    dsimp only [FR]; rw [norm_mul, norm_phiKernel]
    have h1 := by simpa using hld_vert χ hχ 2 (by norm_num) le_rfl t
    have hre : ((2 : ℂ) + ↑t * 𝒞).re = 2 := by simp
    have him : ((2 : ℂ) + ↑t * 𝒞).im = t := by simp
    rw [hre, him]
    have h2 : (2 - 1 / 2 : ℝ) ^ 2 / (4 * Real.pi) ≤ 1 := by
      rw [div_le_one (by positivity)]; linarith [𝒬]
    calc _ ≤ (2 * 10 ^ 16 * 𝒜 (Real.pi * |t|)) * 𝒜 (1 - t ^ 2 / (4 * Real.pi) + (3 / 2) * u) :=
          mul_le_mul h1 (𝒣.mpr (by rw [sub_div]; linarith))
            (by positivity) (by positivity)
      _ = _ := by simp only [mul_assoc, ← 𝒤]; congr 2; ring
  have hFR_cont : Continuous FR := by simpa [FR, f] using hcont_vert χ hχ 2 (Or.inl rfl)
  have hFR_int : Integrable FR :=
    Integrable.mono' (hint_gauss.const_mul _) hFR_cont.aestronglyMeasurable (ae_of_all _ hFR_bound)
  have hFR_full : ((2 * Real.pi : ℝ) : ℂ)⁻¹ * (∫ t : ℝ, FR t) =
      -psiChar χ u + ((2 * Real.pi : ℝ) : ℂ)⁻¹ *
        ∫ t : ℝ, logDeriv χ.gammaFactor (2 + ↑t * 𝒞) *
          phiKernel u (2 + ↑t * 𝒞) := by
    have hsplit : ∀ t : ℝ, FR t =
        logDeriv (DirichletCharacter.LFunction χ) (2 + ↑t * 𝒞) *
          phiKernel u (2 + ↑t * 𝒞) +
        logDeriv χ.gammaFactor (2 + ↑t * 𝒞) *
          phiKernel u (2 + ↑t * 𝒞) := fun t => by
      dsimp only [FR, f]
      rw [logDeriv_completedLFunction_right hq hχ (by simp), add_mul]
    have hiL : Integrable (fun t : ℝ =>
        logDeriv (DirichletCharacter.LFunction χ) (2 + ↑t * 𝒞) *
          phiKernel u (2 + ↑t * 𝒞)) := by
      refine Integrable.mono' (hint_gauss.const_mul (cLambda * 𝒜 (1 + (3 / 2) * u)))
        (Continuous.aestronglyMeasurable ?_) (ae_of_all _ fun t => ?_)
      · have hdL := DirichletCharacter.differentiable_LFunction hχ
        simp only [logDeriv_apply]
        exact ((hdL.deriv.continuous.comp (by fun_prop)).div
          (hdL.continuous.comp (by fun_prop)) fun t =>
            DirichletCharacter.LFunction_ne_zero_of_one_le_re χ (Or.inl hχ) (by simp)).mul
          ((differentiable_phiKernel u).continuous.comp (by fun_prop))
      · rw [norm_mul, norm_phiKernel]
        have h1 := norm_logDeriv_LFunction_le χ (s := (2 : ℂ) + ↑t * 𝒞) (by simp; norm_num)
        have hre2 : ((2 : ℂ) + ↑t * 𝒞).re = 2 := by simp
        have him2 : ((2 : ℂ) + ↑t * 𝒞).im = t := by simp
        rw [hre2, him2]
        have h2 : (2 - 1 / 2 : ℝ) ^ 2 / (4 * Real.pi) ≤ 1 := by
          rw [div_le_one (by positivity)]; linarith [𝒬]
        have h3 : 0 ≤ Real.pi * |t| := by positivity
        calc _ ≤ cLambda * 𝒜 (1 + (3 / 2) * u + (Real.pi * |t| - t ^ 2 / (4 * Real.pi))) :=
              mul_le_mul h1 (𝒣.mpr (by rw [sub_div]; linarith))
                (by positivity) (le_trans zero_le_one cLambda_pos)
          _ = _ := by rw [𝒤]; ring
    have hiG : Integrable (fun t : ℝ =>
        logDeriv χ.gammaFactor (2 + ↑t * 𝒞) * phiKernel u (2 + ↑t * 𝒞)) := by
      exact (hFR_int.sub hiL).congr (ae_of_all _ fun t => by show FR t - _ = _; rw [hsplit]; ring)
    simp_rw [hsplit]
    rw [integral_add hiL hiG, mul_add, right_edge_LFunction_integral]
  have hFR_tail : ‖((2 * Real.pi : ℝ) : ℂ)⁻¹ *
      ((∫ t in y₁..y₂, FR t) - ∫ t : ℝ, FR t)‖ ≤
      10 ^ 18 * 𝒜 ((3 / 2) * u - Γ ^ 2 / (8 * Real.pi)) := by
    have hdiff : (∫ t : ℝ, FR t) - (∫ t in y₁..y₂, FR t) =
        ∫ t in (Set.Ioc y₁ y₂)ᶜ, FR t := by
      rw [intervalIntegral.integral_of_le hy12.le,
        ← 𝓹 measurableSet_Ioc hFR_int]; ring
    rw [show (∫ t in y₁..y₂, FR t) - ∫ t : ℝ, FR t = -((∫ t : ℝ, FR t) - ∫ t in y₁..y₂, FR t) by ring,
      hdiff, mul_neg, norm_neg, norm_mul, norm_inv, 𝒦, 𝒨 (by positivity)]
    have hsub : (Set.Ioc y₁ y₂)ᶜ ⊆ {t : ℝ | Γ ≤ |t|} := by
      intro t ht; simp only [𝖎, ē, not_and_or, not_lt, not_le] at ht
      simp only [𝕇, le_abs]
      rcases ht with h | h
      · exact Or.inr (by linarith [hy₁_mem.2])
      · exact Or.inl (by linarith [hy₂.1])
    have hint_le : ‖∫ t in (Set.Ioc y₁ y₂)ᶜ, FR t‖ ≤
        2 * 10 ^ 16 * 𝒜 (1 + (3 / 2) * u) * (2 * 𝒜 (-Γ ^ 2 / (8 * Real.pi))) := by
      refine (norm_integral_le_integral_norm _).trans ?_
      calc ∫ t in (Set.Ioc y₁ y₂)ᶜ, ‖FR t‖
          ≤ ∫ t in (Set.Ioc y₁ y₂)ᶜ, 2 * 10 ^ 16 * 𝒜 (1 + (3 / 2) * u) * 𝒜 (Real.pi * |t| - t ^ 2 / (4 * Real.pi)) :=
            setIntegral_mono hFR_int.norm.integrableOn (hint_gauss.const_mul _).integrableOn hFR_bound
        _ ≤ ∫ t in {t : ℝ | Γ ≤ |t|}, 2 * 10 ^ 16 * 𝒜 (1 + (3 / 2) * u) * 𝒜 (Real.pi * |t| - t ^ 2 / (4 * Real.pi)) :=
            setIntegral_mono_set (hint_gauss.const_mul _).integrableOn
              (ae_of_all _ fun _ => by positivity) (Eventually.of_forall hsub)
        _ = 2 * 10 ^ 16 * 𝒜 (1 + (3 / 2) * u) *
              ∫ t in {t : ℝ | Γ ≤ |t|}, 𝒜 (Real.pi * |t| - t ^ 2 / (4 * Real.pi)) :=
            integral_const_mul _ _
        _ ≤ _ := mul_le_mul_of_nonneg_left (gaussian_tail_bound hΓ) (by positivity)
    have h2pi : (2 * Real.pi)⁻¹ ≤ 1 / 6 := by
      rw [inv_le_iff_one_le_mul₀ (by positivity)]; linarith [𝒬]
    have he1 : 𝒜 1 ≤ 3 := 𝓇.le.trans (by norm_num)
    calc (2 * Real.pi)⁻¹ * ‖∫ t in (Set.Ioc y₁ y₂)ᶜ, FR t‖
        ≤ (1 / 6) * (2 * 10 ^ 16 * 𝒜 (1 + (3 / 2) * u) *
            (2 * 𝒜 (-Γ ^ 2 / (8 * Real.pi)))) :=
          mul_le_mul h2pi hint_le (norm_nonneg _) (by norm_num)
      _ = ((2 / 3) * 10 ^ 16 * 𝒜 1) * 𝒜 ((3 / 2) * u - Γ ^ 2 / (8 * Real.pi)) := by
          rw [show (1 : ℝ) + (3 / 2) * u = 1 + ((3 / 2) * u) by ring, 𝒤,
            sub_eq_add_neg, 𝒤]; ring
      _ ≤ 10 ^ 18 * 𝒜 ((3 / 2) * u - Γ ^ 2 / (8 * Real.pi)) :=
          mul_le_mul_of_nonneg_right (by linarith) (𝒡 _).le

  let FL1 : ℝ → ℂ := fun t => (𝒝 q : ℂ) * phiKernel u ((-1 / 2 : ℝ) + ↑t * 𝒞)
  let FL2 : ℝ → ℂ := fun t =>
    logDeriv (DirichletCharacter.completedLFunction χ⁻¹) ((3 / 2 : ℝ) + ↑(-t) * 𝒞) *
      phiKernel u ((-1 / 2 : ℝ) + ↑t * 𝒞)
  have hFL_eq : ∀ t : ℝ,
      -(logDeriv f ((-1 / 2 : ℝ) + ↑t * 𝒞) *
        phiKernel u ((-1 / 2 : ℝ) + ↑t * 𝒞)) = FL1 t + FL2 t := fun t => by
    rw [← neg_mul, logDeriv_completedLFunction_left hq hχ (by simp; norm_num : ((-1 / 2 : ℝ) + ↑t * 𝒞 : ℂ).re < 0),
      add_mul]
    congr 2
    rw [show (1 : ℂ) - ((-1 / 2 : ℝ) + ↑t * 𝒞) = ((3 / 2 : ℝ) + ↑(-t) * 𝒞) by
      push_cast; ring]
  have hFL1_int : Integrable FL1 := by
    refine Integrable.mono'
      ((integrable_exp_neg_mul_sq (show 0 < 1 / (4 * Real.pi) by positivity)).const_mul
        (𝒝 q * 𝒜 (1 - u)))
      (Continuous.aestronglyMeasurable (continuous_const.mul ((differentiable_phiKernel u).continuous.comp (by fun_prop))))
      (ae_of_all _ fun t => ?_)
    dsimp only [FL1]
    rw [norm_mul, 𝒦, 𝒨 hlogq_nn, norm_phiKernel, mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ hlogq_nn
    rw [← 𝒤]; apply 𝒣.mpr
    simp only [add_re, ofReal_re, mul_re, I_re, mul_zero, ofReal_im, I_im, mul_one, sub_self,
      add_zero, add_im, mul_im, zero_add]
    have h1' : ((-1 / 2 : ℝ) - 1 / 2) ^ 2 / (4 * Real.pi) ≤ 1 := by
      rw [div_le_one (by positivity)]; linarith [𝒬]
    have h2' : -(1 / (4 * Real.pi)) * t ^ 2 = -(t ^ 2 / (4 * Real.pi)) := by ring
    have h3' : ((-1 / 2 : ℝ) - 1 / 2) * u = -u := by ring
    rw [sub_div]; linarith
  have hFL1_full : ((2 * Real.pi : ℝ) : ℂ)⁻¹ * (∫ t : ℝ, FL1 t) =
      (𝒝 q : ℂ) * (eta u : ℂ) := by
    dsimp only [FL1]
    rw [integral_const_mul, ← mul_assoc, mul_comm (((2 * Real.pi : ℝ) : ℂ)⁻¹), mul_assoc]
    congr 1
    have hphi : ∀ t : ℝ, phiKernel u ((-1 / 2 : ℝ) + ↑t * 𝒞) = 𝒢 ((↑(-1 : ℝ) + ↑t * 𝒞) ^ 2 / (4 * ↑Real.pi) +
          (↑(-1 : ℝ) + ↑t * 𝒞) * ↑u) := fun t => by
      unfold phiKernel; congr 1; push_cast; ring
    simp_rw [hphi]
    rw [inverse_laplace_gaussian (-1) u]; rfl
  have hFL1_tail : ‖((2 * Real.pi : ℝ) : ℂ)⁻¹ *
      ((∫ t in y₁..y₂, FL1 t) - ∫ t : ℝ, FL1 t)‖ ≤ 𝒝 q * 𝒜 ((3 / 2) * u - Γ ^ 2 / (8 * Real.pi)) := by
    have hdiff : (∫ t : ℝ, FL1 t) - (∫ t in y₁..y₂, FL1 t) =
        ∫ t in (Set.Ioc y₁ y₂)ᶜ, FL1 t := by
      rw [intervalIntegral.integral_of_le hy12.le,
        ← 𝓹 measurableSet_Ioc hFL1_int]; ring
    rw [show (∫ t in y₁..y₂, FL1 t) - ∫ t : ℝ, FL1 t =
      -((∫ t : ℝ, FL1 t) - ∫ t in y₁..y₂, FL1 t) by ring,
      hdiff, mul_neg, norm_neg, norm_mul, norm_inv, 𝒦, 𝒨 (by positivity)]
    have hsub : (Set.Ioc y₁ y₂)ᶜ ⊆ {t : ℝ | Γ ≤ |t|} := fun t ht => by
      simp only [𝖎, ē, not_and_or, not_lt, not_le] at ht
      simp only [𝕇, le_abs]
      rcases ht with h | h
      · exact Or.inr (by linarith [hy₁_mem.2])
      · exact Or.inl (by linarith [hy₂.1])
    have hb : ∀ t : ℝ, ‖FL1 t‖ ≤ 𝒝 q * 𝒜 1 * 𝒜 (Real.pi * |t| - t ^ 2 / (4 * Real.pi)) := fun t => by
      dsimp only [FL1]; rw [norm_mul, 𝒦, 𝒨 hlogq_nn,
        norm_phiKernel, mul_assoc, ← 𝒤]
      refine mul_le_mul_of_nonneg_left (𝒣.mpr ?_) hlogq_nn
      simp only [add_re, ofReal_re, mul_re, I_re, mul_zero, ofReal_im, I_im, mul_one, sub_self,
        add_zero, add_im, mul_im, zero_add]
      have h1' : ((-1 / 2 : ℝ) - 1 / 2) ^ 2 / (4 * Real.pi) ≤ 1 := by
        rw [div_le_one (by positivity)]; linarith [𝒬]
      have h2' : 0 ≤ Real.pi * |t| := by positivity
      rw [sub_div]; linarith
    have hle : ‖∫ t in (Set.Ioc y₁ y₂)ᶜ, FL1 t‖ ≤ 𝒝 q * 𝒜 1 * (2 * 𝒜 (-Γ ^ 2 / (8 * Real.pi))) := by
      refine (norm_integral_le_integral_norm _).trans ?_
      calc ∫ t in (Set.Ioc y₁ y₂)ᶜ, ‖FL1 t‖
          ≤ ∫ t in {t : ℝ | Γ ≤ |t|}, 𝒝 q * 𝒜 1 * 𝒜 (Real.pi * |t| - t ^ 2 / (4 * Real.pi)) :=
            (setIntegral_mono hFL1_int.norm.integrableOn (hint_gauss.const_mul _).integrableOn hb).trans
              (setIntegral_mono_set (hint_gauss.const_mul _).integrableOn
                (ae_of_all _ fun _ => by positivity) (Eventually.of_forall hsub))
        _ = 𝒝 q * 𝒜 1 *
              ∫ t in {t : ℝ | Γ ≤ |t|}, 𝒜 (Real.pi * |t| - t ^ 2 / (4 * Real.pi)) :=
            integral_const_mul _ _
        _ ≤ _ := mul_le_mul_of_nonneg_left (gaussian_tail_bound hΓ) (by positivity)
    have h2pi : (2 * Real.pi)⁻¹ ≤ 1 / 6 := by
      rw [inv_le_iff_one_le_mul₀ (by positivity)]; linarith [𝒬]
    have he1 : 𝒜 1 ≤ 3 := 𝓇.le.trans (by norm_num)
    have hexp_u : 𝒜 (-Γ ^ 2 / (8 * Real.pi)) ≤ 𝒜 ((3 / 2) * u - Γ ^ 2 / (8 * Real.pi)) :=
      𝒣.mpr (by rw [neg_div, sub_eq_add_neg]; linarith)
    calc (2 * Real.pi)⁻¹ * ‖∫ t in (Set.Ioc y₁ y₂)ᶜ, FL1 t‖
        ≤ (1 / 6) * (𝒝 q * 3 * (2 * 𝒜 ((3 / 2) * u - Γ ^ 2 / (8 * Real.pi)))) :=
          mul_le_mul h2pi (hle.trans (mul_le_mul
            (mul_le_mul_of_nonneg_left he1 hlogq_nn)
            (mul_le_mul_of_nonneg_left hexp_u (by norm_num))
            (by positivity) (by positivity))) (norm_nonneg _) (by norm_num)
      _ = _ := by ring
  have hFL2_bound : ‖((2 * Real.pi : ℝ) : ℂ)⁻¹ * ∫ t in y₁..y₂, FL2 t‖ ≤
      10 ^ 50 * 𝒜 (-u / 4) :=
    ef_FL2_bound hq χ hχ hu hy12 hld_vert hint_gauss
  clear hFR_bound hFR_cont hFR_int hcont_vert
  have hhoriz : ‖(2 * (Real.pi : ℂ) * 𝒞)⁻¹ *
      ((∫ x in (-1 / 2 : ℝ)..2, logDeriv f (↑x + ↑y₁ * 𝒞) *
          phiKernel u (↑x + ↑y₁ * 𝒞)) -
        ∫ x in (-1 / 2 : ℝ)..2, logDeriv f (↑x + ↑y₂ * 𝒞) *
          phiKernel u (↑x + ↑y₂ * 𝒞))‖ ≤
      10 ^ 10 * (𝒝 q + Γ) ^ (2 : ℕ) * 𝒜 ((3 / 2) * u - Γ ^ 2 / (8 * Real.pi)) :=
    ef_horiz_bound χ hΓ hu hy₁_mem hy₂ hbd₁ hbd₂

  have hleft_split : -(((2 * Real.pi : ℝ) : ℂ)⁻¹ *
      ∫ t in y₁..y₂, logDeriv f ((-1 / 2 : ℝ) + ↑t * 𝒞) *
        phiKernel u ((-1 / 2 : ℝ) + ↑t * 𝒞)) =
      (𝒝 q : ℂ) * (eta u : ℂ) +
        ((2 * Real.pi : ℝ) : ℂ)⁻¹ * ((∫ t in y₁..y₂, FL1 t) - ∫ t : ℝ, FL1 t) +
        ((2 * Real.pi : ℝ) : ℂ)⁻¹ * (∫ t in y₁..y₂, FL2 t) := by
    rw [← mul_neg, ← intervalIntegral.integral_neg]
    simp_rw [hFL_eq]
    have hi2 : IntervalIntegrable FL2 volume y₁ y₂ := by
      apply Continuous.intervalIntegrable
      have hd := DirichletCharacter.differentiable_completedLFunction (inv_ne_one.mpr hχ)
      dsimp only [FL2, logDeriv_apply]
      exact ((hd.deriv.continuous.comp (by fun_prop)).div
        (hd.continuous.comp (by fun_prop)) fun t =>
          completedLFunction_ne_zero_outside_strip hq (inv_ne_one.mpr hχ)
            (Or.inr (by simp; norm_num))).mul
        ((differentiable_phiKernel u).continuous.comp (by fun_prop))
    rw [intervalIntegral.integral_add hFL1_int.intervalIntegrable hi2,
      ← hFL1_full]
    ring
  have hright_split : ((2 * Real.pi : ℝ) : ℂ)⁻¹ * (∫ t in y₁..y₂, FR t) =
      -psiChar χ u +
        ((2 * Real.pi : ℝ) : ℂ)⁻¹ *
          (∫ t : ℝ, logDeriv χ.gammaFactor (2 + ↑t * 𝒞) *
            phiKernel u (2 + ↑t * 𝒞)) +
        ((2 * Real.pi : ℝ) : ℂ)⁻¹ * ((∫ t in y₁..y₂, FR t) - ∫ t : ℝ, FR t) := by
    rw [← hFR_full]; ring
  have hident : (-psiChar χ u) + (𝒝 q : ℂ) * (eta u : ℂ) -
      ∑ ρ ∈ Z, (analyticOrderNatAt f ρ : ℂ) * phiKernel u ρ =
      -(((2 * Real.pi : ℝ) : ℂ)⁻¹ *
          (∫ t : ℝ, logDeriv χ.gammaFactor (2 + ↑t * 𝒞) *
            phiKernel u (2 + ↑t * 𝒞)) +
        ((2 * Real.pi : ℝ) : ℂ)⁻¹ * (∫ t in y₁..y₂, FL2 t) +
        ((2 * Real.pi : ℝ) : ℂ)⁻¹ * ((∫ t in y₁..y₂, FR t) - ∫ t : ℝ, FR t) +
        ((2 * Real.pi : ℝ) : ℂ)⁻¹ * ((∫ t in y₁..y₂, FL1 t) - ∫ t : ℝ, FL1 t) +
        (2 * (Real.pi : ℂ) * 𝒞)⁻¹ *
          ((∫ x in (-1 / 2 : ℝ)..2, logDeriv f (↑x + ↑y₁ * 𝒞) *
              phiKernel u (↑x + ↑y₁ * 𝒞)) -
            ∫ x in (-1 / 2 : ℝ)..2, logDeriv f (↑x + ↑y₂ * 𝒞) *
              phiKernel u (↑x + ↑y₂ * 𝒞))) := by
    rw [hsum_eq, sub_eq_add_neg (_ * ∫ t in y₁..y₂, FR t), hleft_split]
    change (-psiChar χ u) + _ - (((2 * Real.pi : ℝ) : ℂ)⁻¹ * (∫ t in y₁..y₂, FR t) + _ + _) = _
    rw [hright_split]; ring
  rw [hident, norm_neg]
  have hG := gamma_vertical_shift_bound χ u hu
  clear hFR_full hFL1_full hleft_split hright_split hsum_eq hbdy hline
  have htri : ∀ a b c d e : ℂ, ‖a + b + c + d + e‖ ≤ ‖a‖ + ‖b‖ + ‖c‖ + ‖d‖ + ‖e‖ := fun a b c d e => by
    linarith [norm_add_le (a + b + c + d) e, norm_add_le (a + b + c) d,
      norm_add_le (a + b) c, norm_add_le a b]
  refine (htri _ _ _ _ _).trans ?_
  have h1sq : 1 ≤ (𝒝 q + Γ) ^ (2 : ℕ) := by nlinarith
  have hlq_sq : 𝒝 q ≤ (𝒝 q + Γ) ^ (2 : ℕ) := by nlinarith
  have hepos : 0 ≤ 𝒜 ((3 / 2) * u - Γ ^ 2 / (8 * Real.pi)) := (𝒡 _).le
  have hFR' : 10 ^ 18 * 𝒜 ((3 / 2) * u - Γ ^ 2 / (8 * Real.pi)) ≤
      10 ^ 18 * (𝒝 q + Γ) ^ (2 : ℕ) * 𝒜 ((3 / 2) * u - Γ ^ 2 / (8 * Real.pi)) :=
    mul_le_mul_of_nonneg_right (by linarith) hepos
  have hFL1' : 𝒝 q * 𝒜 ((3 / 2) * u - Γ ^ 2 / (8 * Real.pi)) ≤
      (𝒝 q + Γ) ^ (2 : ℕ) * 𝒜 ((3 / 2) * u - Γ ^ 2 / (8 * Real.pi)) :=
    mul_le_mul_of_nonneg_right hlq_sq hepos
  have hsum3 : (10 ^ 18 + 1 + 10 ^ 10) * ((𝒝 q + Γ) ^ (2 : ℕ) * 𝒜 ((3 / 2) * u - Γ ^ 2 / (8 * Real.pi))) ≤
      10 ^ 20 * ((𝒝 q + Γ) ^ (2 : ℕ) * 𝒜 ((3 / 2) * u - Γ ^ 2 / (8 * Real.pi))) :=
    mul_le_mul_of_nonneg_right (by norm_num) (by positivity)
  linarith [hG, hFL2_bound, hFR_tail, hFL1_tail, hhoriz]

private lemma cLambda_le : cLambda ≤ 10 ^ 15 := by
  have hs0 : Summable (fun m : ℕ => (m : ℝ) ^ (-(9 / 8 : ℝ))) := 𝔦.mpr (by norm_num)
  have hle : ∀ m : ℕ, (if m = 0 then (0 : ℝ) else 𝒠 m * (m : ℝ) ^ (-(5 / 4 : ℝ))) ≤
      8 * (m : ℝ) ^ (-(9 / 8 : ℝ)) := fun m => by
    split_ifs with hm
    · rw [hm, 𝕪, 𝔭 (by norm_num), mul_zero]
    · have hmp : 0 < (m : ℝ) := 𝓁.mpr (𝒾 hm)
      have hlog : 𝒝 m ≤ 8 * (m : ℝ) ^ (1 / 8 : ℝ) := by
        rw [𝒻 hmp]; linarith only [𝒳 (𝒝 m * (1 / 8))]
      calc 𝒠 m * (m : ℝ) ^ (-(5 / 4 : ℝ))
          ≤ (8 * (m : ℝ) ^ (1 / 8 : ℝ)) * (m : ℝ) ^ (-(5 / 4 : ℝ)) :=
            mul_le_mul_of_nonneg_right (𝖔.trans hlog) (by positivity)
        _ = 8 * (m : ℝ) ^ (-(9 / 8 : ℝ)) := by rw [mul_assoc, ← 𝒽 hmp]; norm_num
  have h9 := tsum_nat_rpow_neg_le (by norm_num : (1 : ℝ) < 9 / 8)
  unfold cLambda
  calc 1 + (∑' m : ℕ, if m = 0 then (0 : ℝ) else 𝒠 m * (m : ℝ) ^ (-(5 / 4 : ℝ)))
      ≤ 1 + ∑' m : ℕ, 8 * (m : ℝ) ^ (-(9 / 8 : ℝ)) := add_le_add le_rfl
        (Summable.tsum_le_tsum hle ((hs0.mul_left 8).of_nonneg_of_le (fun m => by split_ifs <;> positivity) hle) (hs0.mul_left 8))
    _ = 1 + 8 * ∑' m : ℕ, (m : ℝ) ^ (-(9 / 8 : ℝ)) := by rw [tsum_mul_left]
    _ ≤ 10 ^ 15 := by
        rw [show (10 : ℝ) ^ 15 = 1000000000000000 by norm_num]
        norm_num at h9; linarith only [h9]

private lemma zero_set_weighted_bounds {q : ℕ} [NeZero q] (hq : q.Prime) (hq3 : 3 ≤ q)
    (hlq : 10 ^ 52 ≤ 𝒝 q)
    {χ : DirichletCharacter ℂ q} (hχ : χ ≠ 1) {Z : Finset ℂ}
    (hZ : ∀ ρ ∈ Z, DirichletCharacter.completedLFunction χ ρ = 0)
    (htail : (3 / 4) * 𝒝 q ≤
      ∑ ρ ∈ Z, (analyticOrderNatAt (DirichletCharacter.completedLFunction χ) ρ : ℝ) *
        2 * 𝒜 (-ρ.im ^ 2 / (4 * Real.pi))) :
    (1 / 4) * 𝒝 q ≤
      ((∑ ρ ∈ Z.filter (fun ρ => |ρ.im| ≤ 40),
        analyticOrderNatAt (DirichletCharacter.completedLFunction χ) ρ : ℕ) : ℝ) ∧
    (∑ ρ ∈ Z, (analyticOrderNatAt (DirichletCharacter.completedLFunction χ) ρ : ℝ) * 𝒜 (-ρ.im ^ 2 / (4 * Real.pi))) ≤ 30000 * 𝒝 q := by
  let m : ℂ → ℕ := fun ρ => analyticOrderNatAt (DirichletCharacter.completedLFunction χ) ρ

  have hslab_both : ∀ k : ℕ,
      (∑ ρ ∈ Z.filter (fun ρ => 𝓋 |ρ.im| = k), (m ρ : ℝ)) ≤
        240 * (𝒝 q + (k : ℝ) + 2) := by
    intro k
    let Spos := Z.filter (fun ρ => 0 ≤ ρ.im ∧ 𝓋 |ρ.im| = k)
    let Sneg := Z.filter (fun ρ => ρ.im < 0 ∧ 𝓋 |ρ.im| = k)
    have hunion : Z.filter (fun ρ => 𝓋 |ρ.im| = k) = Spos ∪ Sneg := by
      ext ρ; simp only [Spos, Sneg, Finset.mem_union, 𝓀]
      constructor
      · rintro ⟨h1, h2⟩
        rcases le_or_gt 0 ρ.im with h | h
        · exact Or.inl ⟨h1, h, h2⟩
        · exact Or.inr ⟨h1, h, h2⟩
      · rintro (⟨h1, _, h2⟩ | ⟨h1, _, h2⟩) <;> exact ⟨h1, h2⟩
    have hdisj : Disjoint Spos Sneg := Finset.disjoint_left.mpr fun ρ h1 h2 => by
      simp only [Spos, Sneg, 𝓀] at h1 h2; linarith
    have hp := zero_mult_unit_slab_le hq hq3 hχ (k : ℝ) Spos fun ρ hρ => by
      simp only [Spos, 𝓀] at hρ
      rcases hρ with ⟨hρZ, hnn, hfl⟩
      rw [abs_of_nonneg hnn] at hfl
      refine ⟨hZ ρ hρZ, ?_, ?_⟩
      · rw [← hfl]; exact 𝕆 hnn
      · rw [← hfl]; exact (𝔯 ρ.im).le
    have hn := zero_mult_unit_slab_le hq hq3 hχ (-((k : ℝ) + 1)) Sneg fun ρ hρ => by
      simp only [Sneg, 𝓀] at hρ
      rcases hρ with ⟨hρZ, hneg, hfl⟩
      rw [abs_of_neg hneg] at hfl
      have h1 : (k : ℝ) ≤ -ρ.im := by rw [← hfl]; exact 𝕆 (by linarith)
      have h2 : -ρ.im ≤ (k : ℝ) + 1 := by rw [← hfl]; exact (𝔯 (-ρ.im)).le
      exact ⟨hZ ρ hρZ, by linarith, by linarith⟩
    rw [abs_of_nonneg (𝒲 k)] at hp
    rw [abs_of_neg (neg_neg_of_pos (by positivity))] at hn
    rw [hunion, Ņ hdisj, ← 𝔧, ← 𝔧]
    linarith

  have hhigh : ∑ ρ ∈ Z.filter (fun ρ => 40 < |ρ.im|),
      (m ρ : ℝ) * 2 * 𝒜 (-ρ.im ^ 2 / (4 * Real.pi)) ≤ (1 / 4) * 𝒝 q := by
    let Zh := Z.filter (fun ρ => 40 < |ρ.im|)
    let M : ℕ := Zh.sup (fun ρ => 𝓋 |ρ.im|) + 1
    have hpart : ∑ ρ ∈ Zh, (m ρ : ℝ) * 2 * 𝒜 (-ρ.im ^ 2 / (4 * Real.pi)) ≤
        ∑ k ∈ 𝔌 40 M,
          ∑ ρ ∈ Z.filter (fun ρ => 𝓋 |ρ.im| = k),
            (m ρ : ℝ) * (2 * 𝒜 (-2 * (k : ℝ))) := by
      calc ∑ ρ ∈ Zh, (m ρ : ℝ) * 2 * 𝒜 (-ρ.im ^ 2 / (4 * Real.pi))
          ≤ ∑ ρ ∈ Zh, (m ρ : ℝ) * (2 * 𝒜 (-2 * (𝓋 |ρ.im| : ℝ))) := by
            refine 𝒰 fun ρ hρ => ?_
            simp only [Zh, 𝓀] at hρ
            rw [mul_assoc]
            refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (𝒣.mpr ?_)
              (by norm_num)) (𝒲 _)
            have hk40 : (40 : ℝ) ≤ (𝓋 |ρ.im| : ℝ) := by
              exact_mod_cast 𝕴 hρ.2.le
            have hkle : (𝓋 |ρ.im| : ℝ) ≤ |ρ.im| := 𝕆 (abs_nonneg _)
            have hsq : (𝓋 |ρ.im| : ℝ) ^ 2 ≤ ρ.im ^ 2 := by
              rw [← sq_abs ρ.im]; nlinarith
            have hpi4 : 4 * Real.pi ≤ 16 := by linarith [𝓮]
            have : 2 * (𝓋 |ρ.im| : ℝ) ≤ ρ.im ^ 2 / (4 * Real.pi) := by
              rw [le_div_iff₀ (by positivity)]
              calc 2 * (𝓋 |ρ.im| : ℝ) * (4 * Real.pi)
                  ≤ 32 * (𝓋 |ρ.im| : ℝ) := by nlinarith
                _ ≤ (𝓋 |ρ.im|         : ℝ) ^ 2 := by nlinarith
                _ ≤ ρ.im ^ 2 := hsq
            rw [neg_div]; linarith
        _ = ∑ k ∈ 𝔌 40 M,
              ∑ ρ ∈ Zh.filter (fun ρ => 𝓋 |ρ.im| = k),
                (m ρ : ℝ) * (2 * 𝒜 (-2 * (k : ℝ))) := by
            rw [← 𝕀 (t := 𝔌 40 M)
              (g := fun ρ => 𝓋 |ρ.im|) (fun ρ hρ => 𝖒.mpr
                ⟨𝕴 (𝓀.mp hρ).2.le, 𝖐 (𝖝 (f := fun ρ => 𝓋 |ρ.im|) hρ)⟩)]
            refine 𝒶 rfl fun k _ => 𝒶 rfl fun ρ hρ => by
              rw [(𝓀.mp hρ).2]
        _ ≤ _ := 𝒰 fun k _ => 𝓍
              (fun ρ hρ => by
                simp only [Zh, 𝓀] at hρ ⊢; exact ⟨hρ.1.1, hρ.2⟩)
              (fun _ _ _ => by positivity)
    have hterm_k : ∀ k : ℕ, 40 ≤ k →
        (∑ ρ ∈ Z.filter (fun ρ => 𝓋 |ρ.im| = k),
          (m ρ : ℝ) * (2 * 𝒜 (-2 * (k : ℝ)))) ≤
          480 * (𝒝 q + 1) * ((1 / 2 : ℝ) ^ k) := by
      intro k hk
      rw [← 𝓳]
      have h1 := hslab_both k
      have hek : (k : ℝ) + 2 ≤ 𝒜 k := by
        have h1' : (k : ℝ) / 2 + 1 ≤ 𝒜 ((k : ℝ) / 2) := by
          linarith [𝒳 ((k : ℝ) / 2)]
        have hk4 : (4 : ℝ) ≤ (k : ℝ) := by exact_mod_cast (by omega : 4 ≤ k)
        calc (k : ℝ) + 2 = 2 * ((k : ℝ) / 2 + 1) := by ring
          _ ≤ 𝒜 ((k        : ℝ) / 2) * 𝒜 ((k : ℝ) / 2) := by
              have h2 : (2 : ℝ) ≤ 𝒜 ((k : ℝ) / 2) := by linarith
              exact mul_le_mul h2 h1' (by positivity) (𝒡 _).le
          _ = 𝒜 k := by rw [← 𝒤]; ring_nf
      have h2k : 𝒜 (-(k : ℝ)) ≤ (1 / 2 : ℝ) ^ k := by
        rw [𝓑, one_div, inv_pow]
        have : (2 : ℝ) ^ k ≤ 𝒜 k := by
          rw [show 𝒜 k = 𝒜 1 ^ k by rw [← 𝒭]; simp]
          exact pow_le_pow_left₀ (by norm_num) (𝓭.le.trans' (by norm_num)) k
        exact inv_anti₀ (by positivity) this
      have he2 : 𝒜 (-2 * (k : ℝ)) ≤ 𝒜 (-(k : ℝ)) :=
        𝒣.mpr (by linarith [𝒲 (α := ℝ) k])
      calc (∑ ρ ∈ Z.filter (fun ρ => 𝓋 |ρ.im| = k), (m ρ : ℝ)) *
            (2 * 𝒜 (-2 * (k : ℝ)))
          ≤ (240 * (𝒝 q + ((k : ℝ) + 2))) * (2 * 𝒜 (-2 * (k : ℝ))) :=
            mul_le_mul_of_nonneg_right (by linarith) (by positivity)
        _ = 480 * 𝒝 q * 𝒜 (-2 * (k : ℝ)) +
              480 * (((k : ℝ) + 2) * 𝒜 (-(k : ℝ))) * 𝒜 (-(k : ℝ)) := by
            rw [show -2 * (k : ℝ) = -(k : ℝ) + -(k : ℝ) by ring, 𝒤]; ring
        _ ≤ 480 * 𝒝 q * ((1 / 2        : ℝ) ^ k) + 480 * 1 * ((1 / 2 : ℝ) ^ k) := by
            have hprod1 : ((k : ℝ) + 2) * 𝒜 (-(k : ℝ)) ≤ 1 := by
              rw [𝓑]; exact (mul_inv_le_iff₀ (𝒡 _)).mpr (by linarith)
            refine add_le_add
              (mul_le_mul_of_nonneg_left (by
                exact he2.trans h2k) (by positivity))
              (mul_le_mul (mul_le_mul_of_nonneg_left hprod1 (by norm_num)) h2k
                (𝒡 _).le (by norm_num))
        _ = _ := by ring
    have hgeom : ∑ k ∈ 𝔌 40 M, ((1 / 2 : ℝ) ^ k) ≤ 2 * (1 / 2 : ℝ) ^ (40 : ℕ) := by
      by_cases hM : 40 ≤ M
      · have htel : ∀ n : ℕ, ∑ j ∈ 𝒯 n, (1 / 2 : ℝ) ^ (40 + j) =
            2 * (1 / 2 : ℝ) ^ (40 : ℕ) * (1 - (1 / 2 : ℝ) ^ n) := by
          intro n; induction n with
          | zero => simp
          | succ n ih => rw [𝓜, ih, pow_add, pow_succ]; ring
        have hico : ∑ k ∈ 𝔌 40 M, (1 / 2 : ℝ) ^ k =
            ∑ j ∈ 𝒯 (M - 40), (1 / 2 : ℝ) ^ (40 + j) := by
          rw [Finset.sum_Ico_eq_sum_range]
        rw [hico, htel]
        have : 0 ≤ (1 / 2 : ℝ) ^ (M - 40) := by positivity
        nlinarith
      · rw [Finset.Ico_eq_empty (by omega), Finset.sum_empty]; positivity
    calc ∑ ρ ∈ Zh, (m ρ : ℝ) * 2 * 𝒜 (-ρ.im ^ 2 / (4 * Real.pi))
        ≤ ∑ k ∈ 𝔌 40 M, 480 * (𝒝 q + 1) * ((1 / 2 : ℝ) ^ k) :=
          hpart.trans (𝒰 fun k hk => hterm_k k (𝖒.mp hk).1)
      _ = 480 * (𝒝 q + 1) * ∑ k ∈ 𝔌 40 M, (1 / 2 : ℝ) ^ k := by
          rw [← 𝓌]
      _ ≤ 480 * (𝒝 q + 1) * (2 * (1 / 2 : ℝ) ^ (40 : ℕ)) :=
          mul_le_mul_of_nonneg_left hgeom (by positivity)
      _ ≤ (1 / 4) * 𝒝 q := by nlinarith
  have hsplitZ : ∀ g : ℂ → ℝ, ∑ ρ ∈ Z, g ρ =
      (∑ ρ ∈ Z.filter (fun ρ => |ρ.im| ≤ 40), g ρ) +
        ∑ ρ ∈ Z.filter (fun ρ => 40 < |ρ.im|), g ρ := fun g => by
    have := Finset.sum_filter_add_sum_filter_not Z (fun ρ => |ρ.im| ≤ 40) g
    simp only [not_le] at this; exact this.symm
  constructor
  · rw [hsplitZ] at htail
    have hlow : (1 / 2) * 𝒝 q ≤
        ∑ ρ ∈ Z.filter (fun ρ => |ρ.im| ≤ 40),
          (m ρ : ℝ) * 2 * 𝒜 (-ρ.im ^ 2 / (4 * Real.pi)) := by linarith
    have hup : ∑ ρ ∈ Z.filter (fun ρ => |ρ.im| ≤ 40),
        (m ρ : ℝ) * 2 * 𝒜 (-ρ.im ^ 2 / (4 * Real.pi)) ≤
        2 * ((∑ ρ ∈ Z.filter (fun ρ => |ρ.im| ≤ 40), m ρ : ℕ) : ℝ) := by
      rw [𝔧, 𝓌]
      refine 𝒰 fun ρ _ => ?_
      have : 𝒜 (-ρ.im ^ 2 / (4 * Real.pi)) ≤ 1 :=
        𝓺.mpr (div_nonpos_of_nonpos_of_nonneg (by nlinarith) (by positivity))
      nlinarith [𝒲 (α := ℝ) (m ρ)]
    linarith
  · rw [hsplitZ]
    have hlow_ub : ∑ ρ ∈ Z.filter (fun ρ => |ρ.im| ≤ 40),
        (m ρ : ℝ) * 𝒜 (-ρ.im ^ 2 / (4 * Real.pi)) ≤ 29000 * 𝒝 q := by
      calc ∑ ρ ∈ Z.filter (fun ρ => |ρ.im| ≤ 40),
            (m ρ : ℝ) * 𝒜 (-ρ.im ^ 2 / (4 * Real.pi))
          ≤ ∑ ρ ∈ Z.filter (fun ρ => |ρ.im| ≤ 40), (m ρ : ℝ) := 𝒰 fun ρ _ => mul_le_of_le_one_right (𝒲 _)
              (𝓺.mpr
                (div_nonpos_of_nonpos_of_nonneg (by nlinarith) (by positivity)))
        _ = ∑ k ∈ 𝒯 41,
              ∑ ρ ∈ (Z.filter (fun ρ => |ρ.im| ≤ 40)).filter (fun ρ => 𝓋 |ρ.im| = k),
                (m ρ : ℝ) := by
            exact (𝕀 (s := Z.filter (fun ρ => |ρ.im| ≤ 40))
              (t := 𝒯 41) (g := fun ρ => 𝓋 |ρ.im|)
              (fun ρ hρ => 𝓔.mpr
                (𝖐 (Nat.floor_le_of_le (𝓀.mp hρ).2)))
              (fun ρ => (m ρ : ℝ))).symm
        _ ≤ ∑ k ∈ 𝒯 41, 240 * (𝒝 q + (k : ℝ) + 2) := 𝒰 fun k _ =>
              (𝓍
                (fun ρ hρ => by
                  simp only [𝓀] at hρ ⊢; exact ⟨hρ.1.1, hρ.2⟩)
                (fun _ _ _ => 𝒲 _)).trans (hslab_both k)
        _ ≤ ∑ _k ∈ 𝒯 41, 240 * (𝒝 q + 42) := 𝒰 fun k hk => by
              have : (k : ℝ) ≤ 40 := by exact_mod_cast Nat.le_of_lt_succ (𝓔.mp hk)
              linarith
        _ = 41 * (240 * (𝒝 q + 42)) := by simp
        _ ≤ 29000 * 𝒝 q := by linarith
    have hhigh' : ∑ ρ ∈ Z.filter (fun ρ => 40 < |ρ.im|),
        (m ρ : ℝ) * 𝒜 (-ρ.im ^ 2 / (4 * Real.pi)) ≤ (1 / 4) * 𝒝 q :=
      (𝒰 fun ρ _ => by
        nlinarith [𝒡 (-ρ.im ^ 2 / (4 * Real.pi)), 𝒲 (α := ℝ) (m ρ)]).trans hhigh
    linarith

open Classical in
private noncomputable def nontrivChars (q : ℕ) : Finset (DirichletCharacter ℂ q) :=
  (𝓫 : Finset (DirichletCharacter ℂ q)).erase 1

private lemma ne_one_of_mem_nontrivChars {q : ℕ} {χ : DirichletCharacter ℂ q}
    (h : χ ∈ nontrivChars q) : χ ≠ 1 := by
  classical exact (𝔜.mp h).1

private lemma mem_nontrivChars_of_ne_one {q : ℕ} {χ : DirichletCharacter ℂ q}
    (h : χ ≠ 1) : χ ∈ nontrivChars q := by
  classical exact 𝔜.mpr ⟨h, 𝔣 _⟩

private lemma card_nontrivChars {q : ℕ} [NeZero q] (hq : 2 ≤ q) :
    (nontrivChars q).card = q.totient - 1 := by
  classical
  have hsum := DirichletCharacter.sum_characters_eq (R := ℂ) (n := q) (1 : ZMod q)
  simp only [↓reduceIte, map_one, 𝕃, 𝕄, nsmul_eq_mul, mul_one] at hsum
  have hcard : 𝔏 (DirichletCharacter ℂ q) = q.totient := by exact_mod_cast hsum
  have hce : (nontrivChars q).card = 𝔏 (DirichletCharacter ℂ q) - 1 := by
    unfold nontrivChars
    exact @Finset.card_erase_of_mem (DirichletCharacter ℂ q) 𝓫 1
      (Classical.decEq _) (𝔣 1)
  have _ := hq; rw [hce, hcard]

private noncomputable def Fq (q : ℕ) (u : ℝ) : ℝ :=
  OMA.S_arxiv_2010_05944.psiEta eta (𝒜 u) q 1 -
    OMA.S_arxiv_2010_05944.psiEtaPrincipal eta (𝒜 u) q / (q.totient : ℝ)

private lemma Fq_eq_char_sum {q : ℕ} [NeZero q] (hq : 2 ≤ q) (u : ℝ) :
    (Fq q u : ℂ) = ((1 : ℝ) / (q.totient : ℝ) : ℂ) *
      ∑ χ ∈ nontrivChars q, psiChar χ u := by
  let a : ℕ → ℝ := fun m => 𝒠 m / 𝒧 m * eta (𝒝 m - u)
  have hlog : ∀ m : ℕ, 𝒠 m / 𝒧 m * eta (𝒝 ((m : ℝ) / 𝒜 u)) =
        a m := fun m => by
    rcases eq_or_ne m 0 with rfl | hm
    · simp [a]
    · have hmp : 0 < (m : ℝ) := 𝓁.mpr (𝒾 hm)
      simp only [a, Ą hmp.ne' (𝒡 u).ne', 𝓗]
  have ha_sum : Summable a :=
    Summable.of_norm_bounded
      (((summable_vonMangoldt_rpow (by norm_num : (1 : ℝ) < 5 / 4)).1).mul_left
        (2 * 𝒜 ((3 / 4) * |u|)))
      (fun m => by rw [𝒵]; exact vonMangoldt_eta_majorant u m)
  have hs1 : Summable (fun m : ℕ => if 𝔳 q m 1 then (a m : ℂ) else 0) :=
    Summable.of_norm_bounded ha_sum.abs fun m => by split_ifs <;> simp [abs_nonneg]
  have hs2 : Summable (fun m : ℕ =>
      if m.Coprime q then (a m : ℂ) / (q.totient : ℝ) else 0) :=
    Summable.of_norm_bounded (ha_sum.abs.div_const (q.totient : ℝ)) fun m => by
      have htot : 0 ≤ (q.totient : ℝ) := 𝒲 _
      split_ifs
      · rw [norm_div, 𝒦, 𝒦, 𝒵, 𝒨 htot]
      · rw [norm_zero]; exact div_nonneg (abs_nonneg _) htot
  have hsch : ∀ χ ∈ nontrivChars q, Summable (fun m : ℕ => (a m : ℂ) * χ m) := fun χ _ =>
    Summable.of_norm_bounded ha_sum.abs fun m => by
      rw [norm_mul, 𝒦, 𝒵]
      exact mul_le_of_le_one_right (abs_nonneg _) (χ.norm_le_one m)
  unfold psiChar
  change (Fq q u : ℂ) = ((1 : ℝ) / (q.totient : ℝ) : ℂ) *
    ∑ χ ∈ nontrivChars q, ∑' m : ℕ, (a m : ℂ) * χ m
  rw [← Summable.tsum_finsetSum hsch, ← tsum_mul_left]
  have hpt : ∀ m : ℕ,
      ((1 : ℝ) / (q.totient : ℝ) : ℂ) * ∑ χ ∈ nontrivChars q, (a m : ℂ) * χ m =
      (if 𝔳 q m 1 then (a m : ℂ) else 0) -
        (if m.Coprime q then (a m : ℂ) / (q.totient : ℝ) else 0) := fun m => by
    rw [← 𝓌, ← mul_assoc, mul_comm (((1 : ℝ) / (q.totient : ℝ) : ℂ)), mul_assoc]
    have hsc : ((1 : ℝ) / (q.totient : ℝ) : ℂ) * ∑ χ ∈ nontrivChars q, χ m =
        (if 𝔳 q m 1 then (1 : ℂ) else 0) -
          (if m.Coprime q then (1 : ℂ) / (q.totient : ℝ) else 0) := by
      have hsum_eq : (∑ χ ∈ nontrivChars q, χ (m : ZMod q)) =
          ∑ χ ∈ (𝓫 : Finset (DirichletCharacter ℂ q)).erase 1, χ (m : ZMod q) := 𝒶 (Finset.ext fun χ =>
          ⟨fun h => 𝔜.mpr ⟨ne_one_of_mem_nontrivChars h, 𝔣 _⟩,
           fun h => mem_nontrivChars_of_ne_one (𝔜.mp h).1⟩) (fun _ _ => rfl)
      rw [hsum_eq]
      exact sum_nontriv_char_eq hq m
    rw [hsc, mul_sub]
    congr 1
    · split_ifs <;> ring
    · split_ifs <;> ring
  simp_rw [hpt]
  rw [hs1.tsum_sub hs2]
  unfold Fq OMA.S_arxiv_2010_05944.psiEta OMA.S_arxiv_2010_05944.psiEtaPrincipal
  simp_rw [hlog]
  rw [Į, 𝕹, 𝕳, 𝕳,
    ← tsum_div_const]
  congr 1
  · congr 1; ext m; split_ifs <;> simp
  · congr 1; ext m; split_ifs <;> simp

private lemma norm_psiChar_le {q : ℕ} (χ : DirichletCharacter ℂ q) (u : ℝ) :
    ‖psiChar χ u‖ ≤ 2 * cLambda * 𝒜 ((3 / 4) * |u|) := by
  unfold psiChar
  have hsum := (summable_vonMangoldt_rpow (by norm_num : (1 : ℝ) < 5 / 4)).1
  have hle : ∀ m : ℕ,
      ‖((𝒠 m / 𝒧 m * eta (𝒝 m - u) : ℝ) : ℂ) * χ m‖ ≤
        2 * 𝒜 ((3 / 4) * |u|) *
          (if m = 0 then 0 else 𝒠 m * (m : ℝ) ^ (-(5 / 4 : ℝ))) := by
    intro m
    rw [norm_mul, 𝒦, 𝒵]
    exact (mul_le_of_le_one_right (abs_nonneg _) (χ.norm_le_one m)).trans
      (vonMangoldt_eta_majorant u m)
  have hsn := Summable.of_nonneg_of_le (fun _ => norm_nonneg _) hle (hsum.mul_left _)
  refine (norm_tsum_le_tsum_norm hsn).trans ((Summable.tsum_le_tsum hle hsn (hsum.mul_left _)).trans ?_)
  rw [tsum_mul_left]; unfold cLambda
  nlinarith [𝒡 ((3 / 4) * |u|)]

private lemma Fq_abs_le {q : ℕ} [NeZero q] (hq : 2 ≤ q) (u : ℝ) :
    |Fq q u| ≤ 2 * cLambda * 𝒜 ((3 / 4) * |u|) := by
  have h := congr_arg (fun z : ℂ => ‖z‖) (Fq_eq_char_sum hq u)
  have htot : 0 < (q.totient : ℝ) := 𝓁.mpr (𝔫.mpr (by omega))
  rw [𝒦, 𝒵, norm_mul,
    show ((1 : ℝ) / (q.totient : ℝ) : ℂ) = (((1 / (q.totient : ℝ) : ℝ)) : ℂ) by push_cast; rfl, 𝒦, 𝒨 (by positivity)] at h
  rw [h]
  have hcard : ((nontrivChars q).card : ℝ) ≤ (q.totient : ℝ) := by
    rw [card_nontrivChars hq]; exact_mod_cast 𝕞 q.totient 1
  calc (1 / (q.totient : ℝ)) * ‖∑ χ ∈ nontrivChars q, psiChar χ u‖
      ≤ (1 / (q.totient : ℝ)) *
          ∑ _χ ∈ nontrivChars q, (2 * cLambda * 𝒜 ((3 / 4) * |u|)) :=
        mul_le_mul_of_nonneg_left
          ((norm_sum_le _ _).trans (𝒰 fun χ _ => norm_psiChar_le χ u))
          (by positivity)
    _ = ((nontrivChars q).card / (q.totient : ℝ)) *
          (2 * cLambda * 𝒜 ((3 / 4) * |u|)) := by simp [div_eq_mul_inv]; ring
    _ ≤ 1 * (2 * cLambda * 𝒜 ((3 / 4) * |u|)) :=
        mul_le_mul_of_nonneg_right ((div_le_one htot).mpr hcard)
          (by have := cLambda_pos; positivity)
    _ = _ := one_mul _

private lemma norm_psiChar_le_of_nonpos {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    {u : ℝ} (hu : u ≤ 0) : ‖psiChar χ u‖ ≤ 2 * cLambda * 𝒜 (-Real.pi * u ^ 2) := by
  unfold psiChar
  have hsum := (summable_vonMangoldt_rpow (by norm_num : (1 : ℝ) < 5 / 4)).1
  have hle : ∀ m : ℕ,
      ‖((𝒠 m / 𝒧 m * eta (𝒝 m - u) : ℝ) : ℂ) * χ m‖ ≤
        (2 * 𝒜 (-Real.pi * u ^ 2)) *
          (if m = 0 then 0 else 𝒠 m * (m : ℝ) ^ (-(5 / 4 : ℝ))) := by
    intro m
    rcases eq_or_ne m 0 with rfl | hm
    · simp
    · rw [norm_mul, 𝒦, 𝒵]
      refine (mul_le_of_le_one_right (abs_nonneg _) (χ.norm_le_one m)).trans ?_
      have h1m : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast 𝒾 hm
      have hlm : 0 ≤ 𝒝 m := 𝓯 h1m
      have heta : eta (𝒝 m - u) ≤ eta (𝒝 m - 0) * 𝒜 (-Real.pi * u ^ 2) := by
        unfold eta; rw [sub_zero, ← 𝒤]; apply 𝒣.mpr
        have : 0 ≤ Real.pi * (-2 * u * 𝒝 m) :=
          mul_nonneg 𝒩.le (by nlinarith)
        nlinarith [𝒩]
      have h0 := vonMangoldt_eta_majorant 0 m
      simp only [abs_zero, mul_zero, 𝓱, mul_one] at h0
      rw [abs_of_nonneg (mul_nonneg (div_nonneg 𝒴
        (𝓪 _)) (by unfold eta; positivity))] at h0 ⊢
      calc 𝒠 m / 𝒧 m * eta (𝒝 m - u)
          ≤ (𝒠 m / 𝒧 m * eta (𝒝 m - 0)) * 𝒜 (-Real.pi * u ^ 2) := by
            rw [mul_assoc]; exact mul_le_mul_of_nonneg_left heta (by positivity)
        _ ≤ _ := by
            have := mul_le_mul_of_nonneg_right h0 (𝒡 (-Real.pi * u ^ 2)).le
            linarith
  have hsn := Summable.of_nonneg_of_le (fun _ => norm_nonneg _) hle (hsum.mul_left _)
  refine (norm_tsum_le_tsum_norm hsn).trans
    ((Summable.tsum_le_tsum hle hsn (hsum.mul_left _)).trans ?_)
  rw [tsum_mul_left]; unfold cLambda
  nlinarith [𝒡 (-Real.pi * u ^ 2)]

private lemma Fq_abs_le_of_nonpos {q : ℕ} [NeZero q] (hq : 2 ≤ q) {u : ℝ} (hu : u ≤ 0) :
    |Fq q u| ≤ 2 * cLambda * 𝒜 (-Real.pi * u ^ 2) := by
  have hpsi : ∀ χ : DirichletCharacter ℂ q,
      ‖psiChar χ u‖ ≤ 2 * cLambda * 𝒜 (-Real.pi * u ^ 2) :=
    fun χ => norm_psiChar_le_of_nonpos χ hu
  have h := congr_arg (fun z : ℂ => ‖z‖) (Fq_eq_char_sum hq u)
  have htot : 0 < (q.totient : ℝ) := 𝓁.mpr (𝔫.mpr (by omega))
  rw [𝒦, 𝒵, norm_mul,
    show ((1 : ℝ) / (q.totient : ℝ) : ℂ) = (((1 / (q.totient : ℝ) : ℝ)) : ℂ) by push_cast; rfl, 𝒦, 𝒨 (by positivity)] at h
  rw [h]
  have hcard : ((nontrivChars q).card : ℝ) ≤ (q.totient : ℝ) := by
    rw [card_nontrivChars hq]; exact_mod_cast 𝕞 q.totient 1
  calc (1 / (q.totient : ℝ)) * ‖∑ χ ∈ nontrivChars q, psiChar χ u‖
      ≤ (1 / (q.totient : ℝ)) *
          ∑ _χ ∈ nontrivChars q, (2 * cLambda * 𝒜 (-Real.pi * u ^ 2)) :=
        mul_le_mul_of_nonneg_left
          ((norm_sum_le _ _).trans (𝒰 fun χ _ => hpsi χ)) (by positivity)
    _ = ((nontrivChars q).card / (q.totient : ℝ)) *
          (2 * cLambda * 𝒜 (-Real.pi * u ^ 2)) := by simp [div_eq_mul_inv]; ring
    _ ≤ 1 * (2 * cLambda * 𝒜 (-Real.pi * u ^ 2)) :=
        mul_le_mul_of_nonneg_right ((div_le_one htot).mpr hcard)
          (by have := cLambda_pos; positivity)
    _ = _ := one_mul _

private lemma continuous_psiChar {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) :
    Continuous (psiChar χ) := by
  rw [continuous_iff_continuousAt]; intro u₀
  let R : ℝ := |u₀| + 1
  have hcont_on : ContinuousOn (psiChar χ) (Metric.ball 0 R) := by
    unfold psiChar
    refine continuousOn_tsum (fun m => Continuous.continuousOn (by unfold eta; fun_prop))
      (((summable_vonMangoldt_rpow (by norm_num : (1 : ℝ) < 5 / 4)).1).mul_left
        (2 * 𝒜 ((3 / 4) * R))) fun m u hu => ?_
    rw [Metric.mem_ball, dist_zero_right, 𝒵] at hu
    rw [norm_mul, 𝒦, 𝒵]
    refine (mul_le_of_le_one_right (abs_nonneg _) (χ.norm_le_one m)).trans
      ((vonMangoldt_eta_majorant u m).trans ?_)
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (𝒣.mpr (by linarith)) (by norm_num))
      (by split_ifs <;> positivity)
  exact hcont_on.continuousAt (Metric.isOpen_ball.mem_nhds
    (by simp [R]))

private lemma continuous_Fq {q : ℕ} [NeZero q] (hq : 2 ≤ q) : Continuous (Fq q) := by
  have heq : Fq q = fun u => (((1 : ℝ) / (q.totient : ℝ) : ℂ) *
      ∑ χ ∈ nontrivChars q, psiChar χ u).re := by
    ext u; rw [← Fq_eq_char_sum hq u, ofReal_re]
  rw [heq]
  exact 𝓉.comp (continuous_const.mul
    (continuous_finsetSum _ fun χ _ => continuous_psiChar χ))

private lemma Fq_abs_le_of_moment {q : ℕ} (hq3 : 3 ≤ q) (u : ℝ)
    (hmom : |OMA.S_arxiv_2010_05944.moment 6 (𝒜 u) q eta -
      OMA.S_arxiv_2010_05944.gaussianMoment 6 *
        (OMA.S_arxiv_2010_05944.alpha eta * 𝒝 q / (q.totient : ℝ)) ^ ((6 : ℝ) / 2)| ≤
      1 * (OMA.S_arxiv_2010_05944.alpha eta * 𝒝 q / (q.totient : ℝ)) ^ ((6 : ℝ) / 2)) :
    |Fq q u| ≤ 2 * 𝒧 (𝒝 q) / (q.totient : ℝ) ^ (1 / 3 : ℝ) := by
  have hgm : OMA.S_arxiv_2010_05944.gaussianMoment 6 = 15 := by
    unfold OMA.S_arxiv_2010_05944.gaussianMoment
    have he6 : Even (6 : ℕ) := ⟨3, rfl⟩
    rw [if_pos he6]; norm_num
  have hα : 0 < OMA.S_arxiv_2010_05944.alpha eta ∧ OMA.S_arxiv_2010_05944.alpha eta ≤ 1 :=
    alpha_bounds
  have htot : 0 < (q.totient : ℝ) := 𝓁.mpr (𝔫.mpr (by omega))
  have hlq : 0 < 𝒝 q := 𝓵 (by exact_mod_cast (by omega : 1 < q))
  let B := OMA.S_arxiv_2010_05944.alpha eta * 𝒝 q / (q.totient : ℝ)
  have hBpos : 0 < B := div_pos (mul_pos hα.1 hlq) htot
  have hBpow : B ^ ((6 : ℝ) / 2) = B ^ (3 : ℕ) := by
    rw [show (6 : ℝ) / 2 = ((3 : ℕ) : ℝ) by norm_num, 𝒱]
  have hBle : B ≤ 𝒝 q / (q.totient : ℝ) :=
    div_le_div_of_nonneg_right (mul_le_of_le_one_left hlq.le hα.2) htot.le
  have hmom_le : OMA.S_arxiv_2010_05944.moment 6 (𝒜 u) q eta ≤
      16 * (𝒝 q / (q.totient : ℝ)) ^ (3 : ℕ) := by
    have h1 : OMA.S_arxiv_2010_05944.moment 6 (𝒜 u) q eta ≤ 16 * B ^ (3 : ℕ) := by
      have := (abs_le.mp hmom).2
      change OMA.S_arxiv_2010_05944.moment 6 (𝒜 u) q eta -
        OMA.S_arxiv_2010_05944.gaussianMoment 6 * B ^ ((6 : ℝ) / 2) ≤
        1 * B ^ ((6 : ℝ) / 2) at this
      rw [hgm, hBpow] at this; linarith
    exact h1.trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hBpos.le hBle 3) (by norm_num))
  have hsingle : (1 / (q.totient : ℝ)) * (Fq q u) ^ (6 : ℕ) ≤
      OMA.S_arxiv_2010_05944.moment 6 (𝒜 u) q eta := by
    unfold OMA.S_arxiv_2010_05944.moment Fq
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    have hmem : 1 ∈ (𝒯 q).filter (fun a => Nat.Coprime a q) :=
      𝓀.mpr ⟨𝓔.mpr (by omega), Nat.coprime_one_left q⟩
    exact Finset.single_le_sum
      (f := fun a => (OMA.S_arxiv_2010_05944.psiEta eta (𝒜 u) q a -
        OMA.S_arxiv_2010_05944.psiEtaPrincipal eta (𝒜 u) q / (q.totient : ℝ)) ^ (6 : ℕ))
      (fun a _ => Even.pow_nonneg (⟨3, rfl⟩ : Even 6) _) hmem
  have hpow6 : |Fq q u| ^ (6 : ℕ) ≤
      (2 * 𝒧 (𝒝 q) / (q.totient : ℝ) ^ (1 / 3 : ℝ)) ^ (6 : ℕ) := by
    have habs6 : |Fq q u| ^ (6 : ℕ) = (Fq q u) ^ (6 : ℕ) := by
      have : ∀ x : ℝ, x ^ (6 : ℕ) = (x ^ (2 : ℕ)) ^ (3 : ℕ) := fun x => by ring
      rw [this, this, sq_abs]
    have h6 : (Fq q u) ^ (6 : ℕ) ≤ 16 * 𝒝 q ^ (3 : ℕ) / (q.totient : ℝ) ^ (2 : ℕ) := by
      have := mul_le_mul_of_nonneg_left (hsingle.trans hmom_le) htot.le
      calc (Fq q u) ^ (6 : ℕ)
          = (q.totient : ℝ) * ((1 / (q.totient : ℝ)) * (Fq q u) ^ (6 : ℕ)) := by
            field_simp [htot.ne']
        _ ≤ (q.totient : ℝ) * (16 * (𝒝 q / (q.totient : ℝ)) ^ (3 : ℕ)) := this
        _ = 16 * 𝒝 q ^ (3 : ℕ) / (q.totient : ℝ) ^ (2 : ℕ) := by
            field_simp [htot.ne']
    have hrhs : (2 * 𝒧 (𝒝 q) / (q.totient : ℝ) ^ (1 / 3 : ℝ)) ^ (6 : ℕ) =
        64 * 𝒝 q ^ (3 : ℕ) / (q.totient : ℝ) ^ (2 : ℕ) := by
      rw [div_pow, mul_pow,
        show 𝒧 (𝒝 q) ^ (6 : ℕ) = (𝒧 (𝒝 q) ^ (2 : ℕ)) ^ (3 : ℕ) by ring, 𝔤 hlq.le, ← 𝒱 ((q.totient : ℝ) ^ (1 / 3 : ℝ)),
        ← 𝔛 htot.le]
      norm_num
    rw [habs6, hrhs]
    have hp3 : 0 ≤ 𝒝 q ^ (3 : ℕ) := by positivity
    exact h6.trans (div_le_div_of_nonneg_right (by linarith only [hp3])
      (sq_nonneg (q.totient : ℝ)))
  exact le_of_pow_le_pow_left₀ (by norm_num : 6 ≠ 0) (by positivity) hpow6

private def LargePrimeCond (X y : ℝ) : Prop :=
  let T := 𝒜 (y ^ (4 / 5 : ℝ))
  let T₁ := 𝒜 (y ^ (3 / 4 : ℝ))
  let Γ₁ := 𝒧 (80 * T₁)
  let Umin := 10 * 𝒝 y
  10 ^ 53 ≤ 𝒝 y ∧
  𝒝 (max X 10) ≤ Umin ∧
  10 ^ 52 * y ^ (-(5 / 2 : ℝ)) ≤ 1 / y ∧
  10 ^ 20 * (𝒝 y + Γ₁) ^ (2 : ℕ) * 𝒜 (-(3 / 2) * T₁) ≤ 1 / y ∧
  Γ₁ + 6 ≤ T₁ ∧
  2 * Umin ≤ T₁ ∧
  T₁ ≤ T ∧
  4 / y ≤ 2 * 𝒧 (𝒝 y) / (y - 1) ^ (1 / 3 : ℝ) ∧
  2 * 𝒧 (𝒝 y) / (y - 1) ^ (1 / 3 : ℝ) ≤ 1 ∧
  64 * 𝒝 y / (y - 1) ^ (2 / 3 : ℝ) ≤
    (1 / 2) * 𝒜 (-280) * y ^ (-(1 / 4 : ℝ)) ∧
  40 * 𝒝 y ≤ y ^ (3 / 4 : ℝ) ∧
  y ^ (3 / 4 : ℝ) ≤ (1 / 8) * y * 𝒝 y ^ (2 : ℕ) ∧
  𝒝 (30000 * 𝒝 y) ≤ (5 / 2) * 𝒝 y ∧
  20 * 𝒝 y * 𝒜 (-(3 / 4) * y ^ (3 / 4 : ℝ)) <
    (1 / 2) * 𝒜 (-(1 / 20) * y ^ (3 / 4 : ℝ)) ∧
  16 * 10 ^ 15 * 𝒜 (2 * y ^ (7 / 4 : ℝ) - T / 8) ≤ 𝒜 (-T / 16) ∧
  40 * 10 ^ 15 * y ^ (9 : ℕ) + 4 * y ^ (5 : ℕ) * T₁ ≤ 𝒜 (2 * y ^ (3 / 4 : ℝ)) ∧
  4 * y ^ (6 : ℕ) * T₁ ^ (2 : ℕ) ≤ 𝒜 (3 * y ^ (3 / 4 : ℝ)) ∧
  2 * 𝒜 ((1 / 2) * y ^ (4 / 5 : ℝ)) ≤ (1 / 192) * y ^ (-(5 : ℝ)) * (T / T₁) ∧
  5 * y ^ (7 / 4 : ℝ) ≤ 𝒜 ((1 / 2) * y ^ (4 / 5 : ℝ)) ∧
  100 * y ^ (7 : ℕ) * T₁ ^ (2 : ℕ) ≤ 𝒜 (3 * y ^ (3 / 4 : ℝ)) ∧
  4 * 𝒜 (3 * y ^ (3 / 4 : ℝ)) ≤ 𝒜 ((1 / 2) * y ^ (4 / 5 : ℝ))

private lemma pow_div_le_exp (k : ℕ) (hk : 1 ≤ k) {x : ℝ} (hx : 0 ≤ x) :
    (x / (k : ℝ)) ^ k ≤ 𝒜 x := by
  have hkpos : 0 < (k : ℝ) := by exact_mod_cast (by omega : 0 < k)
  have h1 : x / (k : ℝ) ≤ 𝒜 (x / (k : ℝ)) := by linarith [𝒳 (x / k)]
  calc (x / (k : ℝ)) ^ k ≤ 𝒜 (x / (k : ℝ)) ^ k :=
        pow_le_pow_left₀ (by positivity) h1 k
    _ = 𝒜 x := by rw [← 𝒭]; congr 1; field_simp [hkpos.ne']

private lemma exp_one_ge_27 : (2.7 : ℝ) ≤ 𝒜 1 := by linarith only [𝓭]

private lemma rpow_lb_of_log {y α : ℝ} (hy : 0 < y) (h1 : (10 : ℝ) ^ 53 ≤ 𝒝 y)
    (hα : 0 < α) : (α * 10 ^ 53 / 2) ^ (2 : ℕ) ≤ y ^ α := by
  rw [𝒻 hy]
  refine (pow_div_le_exp 2 (by norm_num) (mul_nonneg hα.le (by norm_num : (0 : ℝ) ≤ 10 ^ 53))).trans
    (𝒣.mpr ?_)
  rw [mul_comm]; exact mul_le_mul_of_nonneg_right h1 hα.le

private lemma log_le_inv_mul_rpow {y α : ℝ} (hy : 0 < y) (hα : 0 < α) :
    𝒝 y ≤ α⁻¹ * y ^ α := by
  rw [inv_mul_eq_div, le_div_iff₀ hα, 𝒻 hy, mul_comm]
  linarith only [𝒳 (α * 𝒝 y)]

private lemma exp_50_ge (k : ℕ) (hk : k ≤ 16) : (10 : ℝ) ^ k * 2 ≤ 𝒜 50 := by
  have h10 : (10 : ℝ) ≤ 𝒜 3 := by
    calc (10 : ℝ) ≤ (2.7 : ℝ) ^ (3 : ℕ) := by norm_num
      _ ≤ 𝒜 1 ^ (3        : ℕ) := pow_le_pow_left₀ (by norm_num) exp_one_ge_27 3
      _ = 𝒜 3 := by rw [← 𝒭]; norm_num
  calc (10 : ℝ) ^ k * 2 ≤ (10 : ℝ) ^ (16 : ℕ) * 2 :=
        mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) hk) zero_le_two
    _ ≤ 𝒜 3 ^ (16 : ℕ) * 𝒜 2 :=
        mul_le_mul (pow_le_pow_left₀ (by norm_num) h10 16)
          (by linarith only [𝒳 2]) zero_le_two (by positivity)
    _ = 𝒜 50 := by rw [← 𝒭, ← 𝒤]; norm_num

private lemma poly_le_half_exp_y34 {y C : ℝ} (hy : 0 < y) (hly : 0 ≤ 𝒝 y)
    (hC : 0 < C) (hC100 : C ≤ 𝒜 100)
    (h10 : 100 * 𝒝 y + 1000 ≤ y ^ (3 / 4 : ℝ)) (k : ℕ) (hk : k ≤ 10) :
    C * y ^ k ≤ 𝒜 ((1 / 2) * y ^ (3 / 4 : ℝ)) := by
  have hlc : 𝒝 C ≤ 100 := (𝓅 hC hC100).trans_eq (𝓗 100)
  have hk10 : (k : ℝ) * 𝒝 y ≤ 10 * 𝒝 y :=
    mul_le_mul_of_nonneg_right (by exact_mod_cast hk) hly
  rw [← 𝓥 hC, show y ^ k = 𝒜 ((k : ℝ) * 𝒝 y) by
    rw [mul_comm, 𝕂, 𝓥 hy, 𝒱], ← 𝒤]
  exact 𝒣.mpr (by linarith only [hlc, hk10, h10, hly])

private lemma largePrimeCond_of_log_ge {X y : ℝ} (hy_pos : 0 < y)
    (h1 : (10 : ℝ) ^ 53 ≤ 𝒝 y) (h2 : 𝒝 (max X 10) ≤ 10 * 𝒝 y) :
    LargePrimeCond X y := by
  have hly_pos : 0 < 𝒝 y := lt_of_lt_of_le (by norm_num) h1
  have hy4 : (10000 : ℝ) ≤ y := by
    have h0 := rpow_lb_of_log hy_pos h1 zero_lt_one; rw [𝒿] at h0; linarith only [h0]
  have hy1 : (1 / 2) * y ≤ y - 1 := by linarith only [hy4]
  have hy1_pos : 0 < y - 1 := by linarith only [hy4]
  have hy34 : (10000 : ℝ) ≤ y ^ (3 / 4 : ℝ) := by
    have h0 := rpow_lb_of_log hy_pos h1 (by norm_num : (0 : ℝ) < 3 / 4); linarith only [h0]
  have hy45 : 100 * y ^ (3 / 4 : ℝ) ≤ y ^ (4 / 5 : ℝ) := by
    have h0 := rpow_lb_of_log hy_pos h1 (by norm_num : (0 : ℝ) < 1 / 20)
    rw [show (4 / 5 : ℝ) = 1 / 20 + 3 / 4 by norm_num, 𝒽 hy_pos]
    exact mul_le_mul_of_nonneg_right (by linarith only [h0]) (𝓈 hy_pos.le _)
  have hly34 : 1000 * 𝒝 y ≤ y ^ (3 / 4 : ℝ) := by
    have hA := log_le_inv_mul_rpow hy_pos (by norm_num : (0 : ℝ) < 1 / 4)
    have hB := rpow_lb_of_log hy_pos h1 (by norm_num : (0 : ℝ) < 1 / 2)
    rw [show (3 / 4 : ℝ) = 1 / 2 + 1 / 4 by norm_num, 𝒽 hy_pos]
    calc 1000 * 𝒝 y ≤ 4000 * y ^ (1 / 4        : ℝ) := by linarith only [hA]
      _ ≤ y ^ (1 / 2 : ℝ) * y ^ (1 / 4 : ℝ) :=
          mul_le_mul_of_nonneg_right (by linarith only [hB]) (𝓈 hy_pos.le _)
  have h10y : 100 * 𝒝 y + 1000 ≤ y ^ (3 / 4 : ℝ) := by linarith only [hly34, hy34, hly_pos]
  set T := 𝒜 (y ^ (4 / 5        : ℝ))
  set T₁ := 𝒜 (y ^ (3 / 4        : ℝ))
  set Γ₁ := 𝒧 (80 * T₁)
  have hy34_T₁ : y ^ (3 / 4 : ℝ) ≤ T₁ := by
    dsimp only [T₁]; linarith only [𝒳 (y ^ (3 / 4 : ℝ))]
  have hT₁_4 : (10000 : ℝ) ≤ T₁ := le_trans hy34 hy34_T₁
  have hΓ₁_half : Γ₁ ≤ (1 / 2) * T₁ := 𝓶.mpr
    ⟨by linarith only [hT₁_4], by nlinarith only [hT₁_4]⟩
  have hΓ₁_le : Γ₁ + 6 ≤ T₁ := by linarith only [hΓ₁_half, hT₁_4]
  have hc7 : T₁ ≤ T := 𝒣.mpr (by linarith only [hy45, hy34])
  have hpoly : ∀ {C : ℝ}, 0 < C → C ≤ 𝒜 100 → ∀ k ≤ 10,
      C * y ^ k ≤ 𝒜 ((1 / 2) * y ^ (3 / 4 : ℝ)) := fun hC hC1 k hk =>
    poly_le_half_exp_y34 hy_pos hly_pos.le hC hC1 h10y k hk
  have he100 : (10 : ℝ) ^ (18 : ℕ) ≤ 𝒜 100 := by
    have h0 := exp_50_ge 9 (by omega)
    calc (10 : ℝ) ^ (18 : ℕ) ≤ ((10 : ℝ) ^ (9 : ℕ) * 2) ^ (2 : ℕ) := by norm_num
      _ ≤ 𝒜 50 ^ (2        : ℕ) := pow_le_pow_left₀ (by norm_num) h0 2
      _ = 𝒜 100 := by rw [← 𝒭]; norm_num
  refine ⟨h1, h2, ?_, ?_, hΓ₁_le, by linarith only [hly34, hy34_T₁, hly_pos], hc7,
    ?_, ?_, ?_, by linarith only [hly34, hly_pos], ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · have h0 := rpow_lb_of_log hy_pos h1 (by norm_num : (0 : ℝ) < 3 / 2)
    rw [one_div, ← 𝖊, show (-1                 : ℝ) = 3 / 2 + -(5 / 2) by norm_num, 𝒽 hy_pos]
    exact mul_le_mul_of_nonneg_right (by linarith only [h0]) (𝓈 hy_pos.le _)
  · have hsum : (𝒝 y + Γ₁) ^ (2 : ℕ) ≤ 4 * T₁ ^ (2 : ℕ) := by
      have hl : 𝒝 y + Γ₁ ≤ 2 * T₁ := by linarith only [hly34, hy34_T₁, hΓ₁_half, hly_pos, hT₁_4]
      nlinarith only [hl, hly_pos, 𝓪 (80 * T₁)]
    have hT₁_big : (108 * 10 ^ 20 : ℝ) ≤ T₁ :=
      le_trans (by have h0 := rpow_lb_of_log hy_pos h1 (by norm_num : (0 : ℝ) < 3 / 4); linarith only [h0]) hy34_T₁
    have heT : 4 * 10 ^ 20 * T₁ ^ (2 : ℕ) ≤ 𝒜 T₁ :=
      (show 4 * 10 ^ 20 * T₁ ^ (2 : ℕ) ≤ (T₁ / 3) ^ (3 : ℕ) by
        rw [div_pow]; nlinarith only [hT₁_big, sq_nonneg T₁]).trans (pow_div_le_exp 3 (by omega) (by linarith only [hT₁_4]))
    have hey : y ≤ 𝒜 ((1 / 2) * T₁) := by
      rw [← 𝓥 hy_pos]; exact 𝒣.mpr (by linarith only [hly34, hy34_T₁, hly_pos])
    rw [show -(3 / 2 : ℝ) * T₁ = -T₁ + -((1 / 2) * T₁) by ring, 𝒤, 𝓑, 𝓑, ← mul_assoc]
    calc 10 ^ 20 * (𝒝 y + Γ₁) ^ (2        : ℕ) * (𝒜 T₁)⁻¹ * (𝒜 ((1 / 2) * T₁))⁻¹
        ≤ 1 * (𝒜 ((1 / 2) * T₁))⁻¹ := mul_le_mul_of_nonneg_right
          ((mul_inv_le_iff₀ (𝒡 _)).mpr (by rw [one_mul]; linarith only [hsum, heT])) (by positivity)
      _ ≤ 1 / y := by rw [one_mul, ← one_div]; exact one_div_le_one_div_of_le hy_pos hey
  · rw [div_le_div_iff₀ hy_pos (𝓦 hy1_pos _)]
    have h1' : (y - 1) ^ (1 / 3 : ℝ) ≤ y :=
      (𝓒 hy1_pos.le (by linarith only [hy4]) (by norm_num)).trans
        ((𝒪 (by linarith only [hy4]) (by norm_num : (1 / 3 : ℝ) ≤ 1)).trans_eq (𝒿 y))
    have h2' : (2 : ℝ) ≤ 𝒧 (𝒝 y) := 𝕵 (by linarith only [h1])
    nlinarith only [h1', h2', hy_pos]
  · rw [div_le_one (𝓦 hy1_pos _)]
    have h1' := log_le_inv_mul_rpow hy_pos (by norm_num : (0 : ℝ) < 1 / 6)
    have h2' := rpow_lb_of_log hy_pos h1 (by norm_num : (0 : ℝ) < 1 / 6)
    have h3' : 16 * 𝒝 y ≤ (1 / 4) * y ^ (2 / 3 : ℝ) := by
      rw [show (2 / 3 : ℝ) = 1 / 6 + 1 / 6 + 1 / 3 by norm_num, 𝒽 hy_pos, 𝒽 hy_pos]
      have ha : (384 : ℝ) ≤ y ^ (1 / 6 : ℝ) := by linarith only [h2']
      have hb : (1 : ℝ) ≤ y ^ (1 / 3 : ℝ) := 𝖏 (by linarith only [hy4]) (by norm_num)
      have hc : 384 * y ^ (1 / 6 : ℝ) ≤ y ^ (1 / 6 : ℝ) * y ^ (1 / 6 : ℝ) :=
        mul_le_mul_of_nonneg_right ha (𝓈 hy_pos.le _)
      have hd : 96 * y ^ (1 / 6 : ℝ) ≤ (1 / 4) * (y ^ (1 / 6 : ℝ) * y ^ (1 / 6 : ℝ)) * y ^ (1 / 3 : ℝ) :=
        (show 96 * y ^ (1 / 6 : ℝ) ≤ (1 / 4) * (y ^ (1 / 6 : ℝ) * y ^ (1 / 6 : ℝ)) * 1 by linarith only [hc]).trans
          (mul_le_mul_of_nonneg_left hb (by positivity))
      linarith only [h1', hd]
    have h4' : (1 / 2 : ℝ) * y ^ (1 / 3 : ℝ) ≤ (y - 1) ^ (1 / 3 : ℝ) := by
      calc (1 / 2 : ℝ) * y ^ (1 / 3 : ℝ) ≤ (1 / 2 : ℝ) ^ (1 / 3 : ℝ) * y ^ (1 / 3 : ℝ) :=
            mul_le_mul_of_nonneg_right (by simpa using 𝕅 (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num) (by norm_num : (1 / 3 : ℝ) ≤ 1)) (𝓈 hy_pos.le _)
        _ = ((1 / 2) * y) ^ (1 / 3 : ℝ) := (Ă (by norm_num) hy_pos.le).symm
        _ ≤ (y - 1) ^ (1 / 3 : ℝ) := 𝓒 (by positivity) hy1 (by norm_num)
    have hsq : (2 * 𝒧 (𝒝 y)) ^ (2 : ℕ) ≤ ((y - 1) ^ (1 / 3 : ℝ)) ^ (2 : ℕ) := by
      rw [mul_pow, 𝔤 hly_pos.le]
      have h5' : (1 / 4) * y ^ (2 / 3 : ℝ) ≤ ((y - 1) ^ (1 / 3 : ℝ)) ^ (2 : ℕ) := by
        calc (1 / 4) * y ^ (2 / 3 : ℝ) = ((1 / 2) * y ^ (1 / 3 : ℝ)) ^ (2 : ℕ) := by
              rw [mul_pow, ← 𝒱 (y ^ _), ← 𝔛 hy_pos.le]; norm_num
          _ ≤ ((y - 1) ^ (1 / 3 : ℝ)) ^ (2 : ℕ) := pow_le_pow_left₀ (by positivity) h4' 2
      linarith only [h3', h5', hly_pos]
    nlinarith only [hsq, 𝓪 (𝒝 y), 𝓈 hy1_pos.le (1 / 3 : ℝ)]
  · have h4' : (1 / 2 : ℝ) * y ^ (2 / 3 : ℝ) ≤ (y - 1) ^ (2 / 3 : ℝ) := by
      calc (1 / 2 : ℝ) * y ^ (2 / 3 : ℝ) ≤ (1 / 2 : ℝ) ^ (2 / 3 : ℝ) * y ^ (2 / 3 : ℝ) :=
            mul_le_mul_of_nonneg_right (by simpa using 𝕅 (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num) (by norm_num : (2 / 3 : ℝ) ≤ 1)) (𝓈 hy_pos.le _)
        _ = ((1 / 2) * y) ^ (2 / 3 : ℝ) := (Ă (by norm_num) hy_pos.le).symm
        _ ≤ (y - 1) ^ (2 / 3 : ℝ) := 𝓒 (by positivity) hy1 (by norm_num)
    rw [div_le_iff₀ (𝓦 hy1_pos _)]
    have hl := log_le_inv_mul_rpow hy_pos (by norm_num : (0 : ℝ) < 1 / 12)
    have he : 3072 * 𝒜 280 ≤ y ^ (1 / 3 : ℝ) := by
      rw [𝒻 hy_pos]
      have h3 : (3072 : ℝ) ≤ 𝒜 10 := le_trans (by norm_num : (3072 : ℝ) ≤ 2.7 ^ (10 : ℕ))
        ((pow_le_pow_left₀ (by norm_num) exp_one_ge_27 10).trans_eq (by rw [← 𝒭]; norm_num))
      exact (mul_le_mul_of_nonneg_right h3 (𝒡 _).le).trans
        ((𝒤 10 280).symm.le.trans (𝒣.mpr (by linarith only [h1])))
    have hmain : 64 * 𝒝 y ≤ (1 / 4) * 𝒜 (-280) * y ^ (5 / 12 : ℝ) := by
      rw [show (5 / 12 : ℝ) = 1 / 3 + 1 / 12 by norm_num, 𝒽 hy_pos]
      have hm := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right he (𝓈 hy_pos.le (1 / 12                : ℝ)))
        (show 0 ≤ (1 / 4) * 𝒜 (-280) by positivity)
      rw [← mul_assoc, ← mul_assoc, show (1 / 4) * 𝒜 (-280) * 3072 * 𝒜 280 = 768 by
        rw [mul_right_comm _ _ (3072 : ℝ), mul_assoc, ← 𝒤, neg_add_cancel, 𝓱]
        norm_num] at hm
      linarith only [hl, hm]
    calc 64 * 𝒝 y ≤ ((1 / 2) * 𝒜 (-280) * y ^ (-(1 / 4 : ℝ))) * ((1 / 2) * y ^ (2 / 3 : ℝ)) :=
          hmain.trans_eq (by
            rw [show (5 / 12 : ℝ) = -(1 / 4) + 2 / 3 by norm_num, 𝒽 hy_pos]; ring)
      _ ≤ (1 / 2) * 𝒜 (-280) * y ^ (-(1 / 4 : ℝ)) * (y - 1) ^ (2 / 3 : ℝ) :=
          mul_le_mul_of_nonneg_left h4' (by positivity)
  · calc y ^ (3 / 4 : ℝ) ≤ y ^ (1 : ℝ) := 𝒪 (by linarith only [hy4]) (by norm_num)
      _ = y * 1 := by rw [𝒿, mul_one]
      _ ≤ (1 / 8) * y * 𝒝 y ^ (2        : ℕ) := by
          have hsq : (8 : ℝ) ≤ 𝒝 y ^ (2 : ℕ) := by nlinarith only [h1]
          nlinarith only [hsq, hy_pos]
  · rw [Real.log_le_iff_le_exp (by positivity), show (5 / 2 : ℝ) * 𝒝 y = 𝒝 y + (3 / 2) * 𝒝 y by ring, 𝒤]
    exact mul_le_mul (le_trans (by linarith only [h1]) (𝒳 (𝒝 y)))
      (by linarith only [𝒳 ((3 / 2) * 𝒝 y), hly_pos]) hly_pos.le (𝒡 _).le
  · have hprod : 20 * 𝒝 y * 𝒜 (-(1 / 2) * y ^ (3 / 4 : ℝ)) < 1 / 2 := by
      rw [neg_mul, 𝓑, ← div_eq_mul_inv, div_lt_iff₀ (𝒡 _)]
      have h0 := 𝒳 ((1 / 2) * y ^ (3 / 4 : ℝ)); linarith only [h0, hly34, hly_pos]
    rw [show -(3 / 4 : ℝ) * y ^ (3 / 4 : ℝ) = -(1 / 2) * y ^ (3 / 4 : ℝ) + -(1 / 4) * y ^ (3 / 4 : ℝ) by ring, 𝒤, ← mul_assoc]
    exact lt_of_lt_of_le (mul_lt_mul_of_pos_right hprod (𝒡 _))
      (mul_le_mul_of_nonneg_left (𝒣.mpr (by linarith only [hy34])) (by norm_num))
  · have hy74 : y ^ (7 / 4 : ℝ) ≤ (1 / 64) * T := by
      have hp := pow_div_le_exp 3 (by omega) (𝓈 hy_pos.le (4 / 5 : ℝ))
      rw [div_pow, ← 𝒱, ← 𝔛 hy_pos.le,
        show (4 / 5 : ℝ) * (3 : ℕ) = 13 / 20 + 7 / 4 by norm_num, 𝒽 hy_pos] at hp
      have hb := rpow_lb_of_log hy_pos h1 (by norm_num : (0 : ℝ) < 13 / 20)
      have hm := mul_le_mul_of_nonneg_right (show (1728 : ℝ) ≤ y ^ (13 / 20 : ℝ) by linarith only [hb])
        (𝓈 hy_pos.le (7 / 4 : ℝ))
      change _ ≤ T at hp; linarith only [hp, hm]
    have hT4 : (10000 : ℝ) ≤ T := le_trans hT₁_4 hc7
    calc 16 * 10 ^ 15 * 𝒜 (2 * y ^ (7 / 4 : ℝ) - T / 8)
        ≤ 𝒜 50 * 𝒜 (2 * y ^ (7 / 4 : ℝ) - T / 8) :=
          mul_le_mul_of_nonneg_right (le_trans (by norm_num) (exp_50_ge 16 le_rfl)) (𝒡 _).le
      _ = 𝒜 (50 + (2 * y ^ (7 / 4 : ℝ) - T / 8)) := (𝒤 _ _).symm
      _ ≤ 𝒜 (-T / 16) := 𝒣.mpr (by linarith only [hy74, hT4])
  · have ha := hpoly (by norm_num : (0 : ℝ) < 80 * 10 ^ 15) (by linarith only [he100]) 9 (by omega)
    have hb := hpoly (by norm_num : (0 : ℝ) < 8) (by linarith only [he100]) 5 (by omega)
    have ha' : 40 * 10 ^ 15 * y ^ (9 : ℕ) ≤ (1 / 2) * 𝒜 (2 * y ^ (3 / 4 : ℝ)) :=
      (show 40 * 10 ^ 15 * y ^ (9 : ℕ) ≤ (1 / 2) * 𝒜 ((1 / 2) * y ^ (3 / 4 : ℝ)) by linarith only [ha]).trans
        (mul_le_mul_of_nonneg_left (𝒣.mpr (by linarith only [hy34])) (by norm_num))
    have hb' : 4 * y ^ (5 : ℕ) * T₁ ≤ (1 / 2) * 𝒜 (2 * y ^ (3 / 4 : ℝ)) := by
      have hm := mul_le_mul_of_nonneg_right hb (𝒡 (y ^ (3 / 4 : ℝ))).le
      change 8 * y ^ (5 : ℕ) * T₁ ≤ _ at hm
      rw [← 𝒤] at hm
      have he := 𝒣.mpr (show (1 / 2) * y ^ (3 / 4 : ℝ) + y ^ (3 / 4 : ℝ) ≤ 2 * y ^ (3 / 4 : ℝ) by linarith only [hy34])
      linarith only [hm, he]
    linarith only [ha', hb']
  · calc 4 * y ^ (6 : ℕ) * T₁ ^ (2 : ℕ)
        ≤ 𝒜 ((1 / 2) * y ^ (3 / 4 : ℝ)) * 𝒜 (y ^ (3 / 4 : ℝ)) ^ (2 : ℕ) :=
          mul_le_mul_of_nonneg_right (hpoly (by norm_num) (by linarith only [he100]) 6 (by omega)) (by positivity)
      _ ≤ 𝒜 (3 * y ^ (3 / 4 : ℝ)) := by
          rw [← 𝒭, ← 𝒤]; exact 𝒣.mpr (by linarith only [hy34])
  · have h384 : 384 * y ^ (5 : ℕ) ≤ 𝒜 ((1 / 2) * y ^ (3 / 4 : ℝ)) :=
      hpoly (by norm_num) (by linarith only [he100]) 5 (by omega)
    rw [𝒹 hy_pos.le, show y ^ (5 : ℝ) = y ^ (5 : ℕ) by norm_cast]
    have hmul : 384 * y ^ (5 : ℕ) * 𝒜 ((1 / 2) * y ^ (4 / 5 : ℝ)) ≤ T / T₁ := by
      dsimp only [T, T₁]; rw [← ą]
      exact (mul_le_mul_of_nonneg_right h384 (𝒡 _).le).trans
        ((𝒤 _ _).symm.le.trans (𝒣.mpr (by linarith only [hy45, hy34])))
    have hpos5 : 0 < y ^ (5 : ℕ) := pow_pos hy_pos 5
    have h0 := mul_le_mul_of_nonneg_left hmul (show 0 ≤ (1 / 192) * (y ^ (5 : ℕ))⁻¹ by positivity)
    rw [show (1 / 192) * (y ^ (5 : ℕ))⁻¹ * (384 * y ^ (5 : ℕ) * 𝒜 ((1 / 2) * y ^ (4 / 5 : ℝ))) =
      2 * 𝒜 ((1 / 2) * y ^ (4 / 5 : ℝ)) by field_simp [hpos5.ne']; ring] at h0
    exact h0
  · calc 5 * y ^ (7 / 4 : ℝ) ≤ 5 * y ^ (2 : ℕ) := mul_le_mul_of_nonneg_left
          ((𝒪 (by linarith only [hy4]) (by norm_num : (7 / 4 : ℝ) ≤ 2)).trans_eq (by norm_cast)) (by norm_num)
      _ ≤ 𝒜 ((1 / 2) * y ^ (3 / 4 : ℝ)) := hpoly (by norm_num) (by linarith only [he100]) 2 (by omega)
      _ ≤ 𝒜 ((1 / 2) * y ^ (4 / 5 : ℝ)) := 𝒣.mpr (by linarith only [hy45, hy34])
  · calc 100 * y ^ (7 : ℕ) * T₁ ^ (2 : ℕ)
        ≤ 𝒜 ((1 / 2) * y ^ (3 / 4 : ℝ)) * 𝒜 (y ^ (3 / 4 : ℝ)) ^ (2 : ℕ) :=
          mul_le_mul_of_nonneg_right (hpoly (by norm_num) (by linarith only [he100]) 7 (by omega)) (by positivity)
      _ ≤ 𝒜 (3 * y ^ (3 / 4 : ℝ)) := by
          rw [← 𝒭, ← 𝒤]; exact 𝒣.mpr (by linarith only [hy34])
  · have h4e : (4 : ℝ) ≤ 𝒜 2 := by
      rw [show (2 : ℝ) = 1 + 1 by norm_num, 𝒤]; nlinarith only [exp_one_ge_27]
    exact (mul_le_mul_of_nonneg_right h4e (𝒡 _).le).trans
      ((𝒤 _ _).symm.le.trans (𝒣.mpr (by linarith only [hy45, hy34])))

private lemma exists_large_prime (X : ℝ) : ∃ q : ℕ, q.Prime ∧ 5 ≤ q ∧ LargePrimeCond X q := by
  let L₀ : ℝ := max (10 ^ 53) (𝒝 (max X 10))
  obtain ⟨q, hq_ge, hq_prime⟩ := Nat.exists_infinite_primes (𝕿 (𝒜 L₀) + 5)
  have hy_exp : 𝒜 L₀ ≤ (q : ℝ) :=
    (Ė _).trans (𝔮.mpr (by omega))
  have hy_pos : 0 < (q : ℝ) := lt_of_lt_of_le (𝒡 L₀) hy_exp
  have hly : L₀ ≤ 𝒝 q :=
    (𝓗 L₀).symm.trans_le (𝓅 (𝒡 _) hy_exp)
  have h1 : (10 : ℝ) ^ 53 ≤ 𝒝 q := le_trans (le_max_left _ _) hly
  have h2 : 𝒝 (max X 10) ≤ 𝒝 q := le_trans (le_max_right _ _) hly
  exact ⟨q, hq_prime, by omega, largePrimeCond_of_log_ge hy_pos h1 (by linarith)⟩

set_option maxHeartbeats 400000 in
private lemma case_A_ch_diff {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    (Z : Finset ℂ)
    (hy5 : (5 : ℝ) ≤ (q : ℝ)) (hlq53 : (10 : ℝ) ^ 53 ≤ 𝒝 (q : ℝ))
    (hc3 : 10 ^ 52 * (q : ℝ) ^ (-(5 / 2 : ℝ)) ≤ 1 / (q : ℝ))
    (hc4 : 10 ^ 20 * (𝒝 (q : ℝ) + 𝒧 (80 * 𝒜 ((q : ℝ) ^ (3 / 4 : ℝ)))) ^ (2 : ℕ) * 𝒜 (-(3 / 2) * 𝒜 ((q : ℝ) ^ (3 / 4 : ℝ))) ≤ 1 / (q : ℝ))
    (hΓ₁_le : 𝒧 (80 * 𝒜 ((q : ℝ) ^ (3 / 4 : ℝ))) + 6 ≤ 𝒜 ((q : ℝ) ^ (3 / 4 : ℝ)))
    (hexp_tail : ∀ u : ℝ, u ≤ 𝒜 ((q : ℝ) ^ (3 / 4 : ℝ)) →
      𝒜 ((3 / 2) * u - (𝒧 (80 * 𝒜 ((q : ℝ) ^ (3 / 4 : ℝ)))) ^ 2 / (8 * Real.pi)) ≤ 𝒜 (-(3 / 2) * 𝒜 ((q : ℝ) ^ (3 / 4 : ℝ))))
    (hZ_mem : ∀ ρ ∈ Z, DirichletCharacter.completedLFunction χ ρ = 0 ∧
      |ρ.im| ≤ 𝒧 (80 * 𝒜 ((q : ℝ) ^ (3 / 4 : ℝ))) + 1)
    (hZ_ef : ∀ u : ℝ, 0 ≤ u →
      ‖(-psiChar χ u) + (𝒝 (q : ℝ) : ℂ) * (eta u : ℂ) -
        ∑ ρ ∈ Z, (analyticOrderNatAt (DirichletCharacter.completedLFunction χ) ρ : ℂ) *
          phiKernel u ρ‖ ≤
        2 * 10 ^ 50 * 𝒜 (-u / 4) +
          10 ^ 20 * (𝒝 (q : ℝ) + 𝒧 (80 * 𝒜 ((q : ℝ) ^ (3 / 4 : ℝ)))) ^ (2 : ℕ) * 𝒜 ((3 / 2) * u - (𝒧 (80 * 𝒜 ((q : ℝ) ^ (3 / 4 : ℝ)))) ^ 2 / (8 * Real.pi)))
    (hZ_bd2 : ∑ ρ ∈ Z, (analyticOrderNatAt (DirichletCharacter.completedLFunction χ) ρ : ℝ) * 𝒜 (-ρ.im ^ 2 / (4 * Real.pi)) ≤ 30000 * 𝒝 (q : ℝ))
    (hcaseA : ∀ ρ : ℂ, DirichletCharacter.completedLFunction χ ρ = 0 →
      |ρ.im| ≤ 𝒧 (80 * 𝒜 ((q : ℝ) ^ (3 / 4 : ℝ))) + 1 →
      |ρ.re - 1 / 2| ≤ (q : ℝ) ^ (-(5 : ℝ)) * (𝒜 ((q : ℝ) ^ (3 / 4 : ℝ)))⁻¹)
    {u : ℝ} (hu1 : 10 * 𝒝 (q : ℝ) ≤ u) (hu2 : u ≤ 𝒜 ((q : ℝ) ^ (3 / 4 : ℝ))) :
    |(-psiChar χ u).re - ∑ ρ ∈ Z,
      (analyticOrderNatAt (DirichletCharacter.completedLFunction χ) ρ : ℝ) * 𝒜 (-ρ.im ^ 2 / (4 * Real.pi)) * 𝓂 (ρ.im * u)| ≤
      4 / (q : ℝ) := by
  set y : ℝ := (q : ℝ)
  set T₁ := 𝒜 (y ^ (3 / 4 : ℝ))
  set Γ₁ := 𝒧 (80 * T₁)
  set Umin := 10 * 𝒝 y
  have hly_pos : 0 < 𝒝 y := 𝓵 (by linarith only [hy5])
  have hT₁_pos : 0 < T₁ := 𝒡 _
  have hu0 : 0 ≤ u := by linarith only [hu1, hly_pos]
  let mfn : ℂ → ℕ := fun ρ => analyticOrderNatAt (DirichletCharacter.completedLFunction χ) ρ
  have hef := hZ_ef u hu0

  have he1 : 2 * 10 ^ 50 * 𝒜 (-u / 4) ≤ 1 / y := by
    have : 𝒜 (-u / 4) ≤ y ^ (-(5 / 2 : ℝ)) := by
      rw [𝒻 (by positivity)]
      exact 𝒣.mpr (by dsimp [Umin] at hu1; linarith)
    have h252 : (2 * 10 ^ 50 : ℝ) ≤ 10 ^ 52 := by norm_num
    exact (mul_le_mul h252 this (𝒡 _).le (by norm_num)).trans hc3
  have he2 : 10 ^ 20 * (𝒝 y + Γ₁) ^ (2 : ℕ) * 𝒜 ((3 / 2) * u - Γ₁ ^ 2 / (8 * Real.pi)) ≤ 1 / y :=
    (mul_le_mul_of_nonneg_left (hexp_tail u hu2) (by positivity)).trans hc4

  have he3 : ‖(𝒝 y : ℂ) * (eta u : ℂ)‖ ≤ 1 / y := by
    have heta_nn : 0 ≤ eta u := by unfold eta; positivity
    rw [norm_mul, 𝒦, 𝒦, 𝒨 (by linarith), 𝒨 heta_nn]
    have hu1' : 1 ≤ u := by dsimp [Umin] at hu1; linarith
    have : eta u ≤ 𝒜 (-u) := by
      unfold eta; exact 𝒣.mpr (by nlinarith only [hu1', 𝒬])
    have heu : 𝒜 (-u) ≤ y ^ (-(5 / 2 : ℝ)) := by
      rw [𝒻 (by positivity)]
      exact 𝒣.mpr (by dsimp [Umin] at hu1; linarith)
    have hy_pos : 0 < y := by positivity
    have hly_pos : 0 < 𝒝 y := by linarith only [hlq53]
    calc 𝒝 y * eta u ≤ 𝒝 y * y ^ (-(5 / 2               : ℝ)) :=
          mul_le_mul_of_nonneg_left (this.trans heu) (by linarith)
      _ = (𝒝 y * y ^ (-(1 / 2 : ℝ))) * y ^ (-(2 : ℝ)) := by
          rw [mul_assoc, ← 𝒽 (by positivity)]; norm_num
      _ ≤ 2 * y ^ (-(2 : ℝ)) := by
          refine mul_le_mul_of_nonneg_right ?_ (by positivity)
          have hp := 𝒳 ((1 / 2) * 𝒝 y)
          rw [mul_comm, 𝕂, 𝓥 hy_pos] at hp
          rw [𝒹 hy_pos.le]
          exact (mul_inv_le_iff₀ (by positivity)).mpr (by linarith only [hp])
      _ ≤ 1 / y := by
          have h2r : y ^ (-(2 : ℝ)) = (y ^ (2 : ℕ))⁻¹ := by
            rw [𝒹 hy_pos.le]; norm_cast
          rw [h2r, ← div_eq_mul_inv, div_le_div_iff₀ (by positivity) hy_pos]
          nlinarith only [hy5]

  have he4 : ‖∑ ρ ∈ Z, ((mfn ρ : ℂ) * phiKernel u ρ -
      (mfn ρ : ℂ) * (𝒜 (-ρ.im ^ 2 / (4 * Real.pi)) : ℂ) * 𝒢 (𝒞 * ↑ρ.im * ↑u))‖ ≤ 1 / y := by
    refine (norm_sum_le _ _).trans ?_
    have hpt : ∀ ρ ∈ Z, ‖(mfn ρ : ℂ) * phiKernel u ρ -
        (mfn ρ : ℂ) * (𝒜 (-ρ.im ^ 2 / (4 * Real.pi)) : ℂ) * 𝒢 (𝒞 * ↑ρ.im * ↑u)‖ ≤
        (9 * y ^ (-(5 : ℝ))) *
          ((mfn ρ : ℝ) * 𝒜 (-ρ.im ^ 2 / (4 * Real.pi))) := by
      intro ρ hρ
      obtain ⟨h0, him⟩ := hZ_mem ρ hρ
      have hb := hcaseA ρ h0 him
      set b := ρ.re - 1 / 2
      set g := ρ.im
      have hb1 : |b| ≤ 1 := hb.trans (mul_le_one₀
        (𝓚 (by linarith) (by norm_num))
        (by positivity) (inv_le_one_of_one_le₀ (𝓄 (by positivity))))
      have hbu : |b| * u ≤ 1 / 2 := by
        calc |b| * u ≤ (y ^ (-(5 : ℝ)) * T₁⁻¹) * T₁ :=
              mul_le_mul hb hu2 hu0 (by positivity)
          _ = y ^ (-(5 : ℝ)) := by field_simp [hT₁_pos.ne']
          _ ≤ 1 / 2 := by
              rw [𝒹 (by positivity)]
              refine inv_le_of_inv_le₀ (by norm_num) ?_
              calc (1 / 2 : ℝ)⁻¹ = 2 := by norm_num
                _ ≤ y ^ (1 : ℝ) := by rw [𝒿]; linarith
                _ ≤ y ^ (5 : ℝ) := 𝒪 (by linarith) (by norm_num)
      let w₁ : ℂ := (ρ - 1 / 2) ^ 2 / (4 * ↑Real.pi) + (ρ - 1 / 2) * ↑u
      let w₂ : ℂ := ((-g ^ 2 / (4 * Real.pi) : ℝ) : ℂ) + 𝒞 * ↑g * ↑u
      have hexp_eq : (mfn ρ : ℂ) * phiKernel u ρ -
          (mfn ρ : ℂ) * (𝒜 (-g ^ 2 / (4 * Real.pi)) : ℂ) * 𝒢 (𝒞 * ↑g * ↑u) =
          (mfn ρ : ℂ) * (𝒢 w₁ - 𝒢 w₂) := by
        unfold phiKernel
        rw [mul_assoc, 𝓛, ← 𝓙, ← mul_sub]
      rw [hexp_eq, norm_mul, 𝓣]
      let S : Set ℂ := {z : ℂ | z.re ≤ 1 - g ^ 2 / (4 * Real.pi)}
      have hSconv : Convex ℝ S :=
        convex_halfSpace_le (Ī : ℂ →L[ℝ] ℝ).isLinear _
      have hw1S : w₁ ∈ S := by
        show w₁.re ≤ 1 - g ^ 2 / (4 * Real.pi)
        have : w₁.re = (b ^ 2 - g ^ 2) / (4 * Real.pi) + b * u := by
          dsimp only [w₁, b, g]
          rw [show (4 * (Real.pi : ℂ)) = ((4 * Real.pi : ℝ) : ℂ) by push_cast; ring,
            add_re, 𝔇, sq, mul_re, mul_re]; simp; ring
        rw [this, sub_div]
        have h1' : b ^ 2 / (4 * Real.pi) ≤ 1 / 2 := by
          rw [div_le_iff₀ (by positivity)]
          have : b ^ 2 ≤ 1 := by have h0 := abs_le.mp hb1; nlinarith only [h0.1, h0.2]
          linarith [𝒬]
        have h2' : b * u ≤ |b| * u := mul_le_mul_of_nonneg_right (le_abs_self b) hu0
        linarith
      have hw2S : w₂ ∈ S := by
        show w₂.re ≤ 1 - g ^ 2 / (4 * Real.pi)
        have hw2re : w₂.re = -(g ^ 2 / (4 * Real.pi)) := by dsimp [w₂]; simp [neg_div]
        rw [hw2re]; linarith only []
      have hlip := hSconv.norm_image_sub_le_of_norm_deriv_le
        (fun _ _ => Ļ)
        (fun z (hz : z.re ≤ 1 - g ^ 2 / (4 * Real.pi)) => by
          rw [ļ, 𝒸]; exact 𝒣.mpr hz)
        hw2S hw1S
      have hdw : ‖w₁ - w₂‖ ≤ 3 * y ^ (-(5 : ℝ)) := by
        have hsub : w₁ - w₂ =
            ((b ^ 2 / (4 * Real.pi) + b * u : ℝ) : ℂ) +
              ((2 * b * g / (4 * Real.pi) : ℝ) : ℂ) * 𝒞 := by
          have hρ : ρ - 1 / 2 = ↑b + ↑g * 𝒞 := by
            apply 𝓼 <;> simp [b, g]
          dsimp only [w₁, w₂]; rw [hρ]
          have hpi : (Real.pi : ℂ) ≠ 0 := 𝓃.mpr 𝒩.ne'
          push_cast; field_simp [hpi]; ring_nf; rw [𝔵]; ring
        rw [hsub]
        have htri := (norm_add_le (((b ^ 2 / (4 * Real.pi) + b * u : ℝ) : ℂ))
          (((2 * b * g / (4 * Real.pi) : ℝ) : ℂ) * 𝒞))
        simp only [norm_mul, 𝔪, mul_one, 𝒦, 𝒵] at htri
        have ha1 : |b ^ 2 / (4 * Real.pi) + b * u| ≤ |b| * (1 + u) := by
          refine (abs_add_le _ _).trans ?_
          rw [abs_div, abs_of_nonneg (sq_nonneg b), abs_of_pos (by positivity),
            abs_mul, abs_of_nonneg hu0, ← sq_abs b]
          have : |b| ^ 2 / (4 * Real.pi) ≤ |b| := by
            rw [div_le_iff₀ (by positivity)]
            have hb1' : |b| ≤ 1 := by
              refine hb.trans (mul_le_one₀ ?_ (by positivity) ?_)
              · exact 𝓚 (by linarith only [hy5]) (by norm_num)
              · exact inv_le_one_of_one_le₀ (𝓄 (by positivity))
            have hb2 : |b| ^ 2 ≤ |b| := by nlinarith only [hb1', abs_nonneg b]
            nlinarith only [hb2, 𝒬, abs_nonneg b]
          linarith only [this]
        have ha2 : |2 * b * g / (4 * Real.pi)| ≤ |b| * |g| := by
          have h4pi : 0 < 4 * Real.pi := by positivity
          rw [abs_div, abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2),
            abs_of_pos h4pi, div_le_iff₀ h4pi]
          nlinarith only [𝒬, mul_nonneg (abs_nonneg b) (abs_nonneg g)]
        calc ‖_‖ ≤ |b| * (1 + u + |g|) := by linarith only [htri, ha1, ha2]
          _ ≤ (y ^ (-(5 : ℝ)) * T₁⁻¹) * (3 * T₁) :=
              mul_le_mul hb (by linarith [hΓ₁_le, him]) (by positivity) (by positivity)
          _ = 3 * y ^ (-(5 : ℝ)) := by field_simp [hT₁_pos.ne']
      have he1' : 𝒜 (1 - g ^ 2 / (4 * Real.pi)) ≤
          3 * 𝒜 (-g ^ 2 / (4 * Real.pi)) := by
        rw [sub_eq_add_neg, 𝒤, ← neg_div]
        exact mul_le_mul_of_nonneg_right
          (show 𝒜 1 ≤ 3 from 𝓇.le.trans (by norm_num))
          (𝒡 _).le
      calc (mfn ρ : ℝ) * ‖𝒢 w₁ - 𝒢 w₂‖
          ≤ (mfn ρ : ℝ) * ((3 * 𝒜 (-g ^ 2 / (4 * Real.pi))) * (3 * y ^ (-(5 : ℝ)))) :=
            mul_le_mul_of_nonneg_left
              (hlip.trans (mul_le_mul he1' hdw (norm_nonneg _) (by positivity)))
              (𝒲 _)
        _ = _ := by ring
    calc ∑ ρ ∈ Z, ‖_‖
        ≤ (9 * y ^ (-(5 : ℝ))) *
            ∑ ρ ∈ Z, (mfn ρ : ℝ) * 𝒜 (-ρ.im ^ 2 / (4 * Real.pi)) := by
          rw [𝓌]; exact 𝒰 hpt
      _ ≤ (9 * y ^ (-(5 : ℝ))) * (30000 * 𝒝 y) :=
          mul_le_mul_of_nonneg_left hZ_bd2 (by positivity)
      _ ≤ 1 / y := by
          have hly_y : 270000 * 𝒝 y ≤ y ^ (4 : ℝ) := by
            have := pow_div_le_exp 1 le_rfl (show 0 ≤ 𝒝 y by linarith)
            simp only [𝓷, div_one, pow_one, 𝓥 (by positivity : 0 < y)] at this
            have hy3 : (270000 : ℝ) ≤ y ^ (3 : ℕ) := by
              have h100 : (100 : ℝ) ≤ y := by linarith only [this, hlq53]
              calc (270000 : ℝ) ≤ (100 : ℝ) ^ (3 : ℕ) := by norm_num
                _ ≤ y ^ (3 : ℕ) := pow_le_pow_left₀ (by norm_num) h100 3
            rw [show (4 : ℝ) = ((4 : ℕ) : ℝ) by norm_num, 𝒱,
              show y ^ (4 : ℕ) = y ^ (3 : ℕ) * y by ring]
            exact mul_le_mul hy3 this (by linarith) (by positivity)
          calc (9 * y ^ (-(5 : ℝ))) * (30000 * 𝒝 y)
              = (270000 * 𝒝 y) * y ^ (-(5 : ℝ)) := by ring
            _ ≤ y ^ (4 : ℝ) * y ^ (-(5 : ℝ)) :=
                mul_le_mul_of_nonneg_right hly_y (by positivity)
            _ = 1 / y := by
                rw [← 𝒽 (by positivity), show (4 : ℝ) + -5 = -1 by norm_num, 𝖊, one_div]

  have hre_sum : (∑ ρ ∈ Z, (mfn ρ : ℂ) *
      (𝒜 (-ρ.im ^ 2 / (4 * Real.pi)) : ℂ) * 𝒢 (𝒞 * ↑ρ.im * ↑u)).re =
      ∑ ρ ∈ Z, (mfn ρ : ℝ) * 𝒜 (-ρ.im ^ 2 / (4 * Real.pi)) * 𝓂 (ρ.im * u) := by
    rw [𝕐]
    refine 𝒶 rfl fun ρ _ => ?_
    have hiu : 𝒞 * (ρ.im : ℂ) * (u : ℂ) = ((ρ.im * u : ℝ) : ℂ) * 𝒞 := by
      push_cast; ring
    have hcs : 𝒢 (((ρ.im * u : ℝ) : ℂ) * 𝒞) =
        (𝓂 (ρ.im * u) : ℂ) + (𝕁 (ρ.im * u) : ℂ) * 𝒞 := by
      rw [𝕼, 𝔱, 𝕸]
    have hmr : (mfn ρ : ℂ) * (𝒜 (-ρ.im ^ 2 / (4 * Real.pi)) : ℂ) =
        (((mfn ρ : ℝ) * 𝒜 (-ρ.im ^ 2 / (4 * Real.pi)) : ℝ) : ℂ) := by push_cast; rfl
    rw [hiu, hcs, hmr, 𝔆]
    simp only [add_re, ofReal_re, mul_re, I_re, mul_zero, ofReal_im, I_im, mul_one,
      sub_self, add_zero]
  rw [← hre_sum, ← Ĥ]
  refine (𝕟 _).trans ?_
  have hdecomp : (-psiChar χ u) -
      (∑ ρ ∈ Z, (mfn ρ : ℂ) * (𝒜 (-ρ.im ^ 2 / (4 * Real.pi)) : ℂ) * 𝒢 (𝒞 * ↑ρ.im * ↑u)) =
      ((-psiChar χ u) + (𝒝 y : ℂ) * (eta u : ℂ) -
        ∑ ρ ∈ Z, (mfn ρ : ℂ) * phiKernel u ρ) -
      (𝒝 y : ℂ) * (eta u : ℂ) +
      ∑ ρ ∈ Z, ((mfn ρ : ℂ) * phiKernel u ρ -
        (mfn ρ : ℂ) * (𝒜 (-ρ.im ^ 2 / (4 * Real.pi)) : ℂ) * 𝒢 (𝒞 * ↑ρ.im * ↑u)) := by
    rw [𝕤]; ring
  rw [hdecomp]
  have ht1 := norm_add_le
    (((-psiChar χ u) + (𝒝 y : ℂ) * (eta u : ℂ) -
      ∑ ρ ∈ Z, (mfn ρ : ℂ) * phiKernel u ρ) - (𝒝 y : ℂ) * (eta u : ℂ))
    (∑ ρ ∈ Z, ((mfn ρ : ℂ) * phiKernel u ρ -
      (mfn ρ : ℂ) * (𝒜 (-ρ.im ^ 2 / (4 * Real.pi)) : ℂ) * 𝒢 (𝒞 * ↑ρ.im * ↑u)))
  have ht2 := norm_sub_le
    ((-psiChar χ u) + (𝒝 y : ℂ) * (eta u : ℂ) -
      ∑ ρ ∈ Z, (mfn ρ : ℂ) * phiKernel u ρ)
    ((𝒝 y : ℂ) * (eta u : ℂ))
  have hef' : ‖(-psiChar χ u) + (𝒝 y : ℂ) * (eta u : ℂ) -
      ∑ ρ ∈ Z, (mfn ρ : ℂ) * phiKernel u ρ‖ ≤ 2 / y := by
    have h12 : 2 * 10 ^ 50 * 𝒜 (-u / 4) +
        10 ^ 20 * (𝒝 y + Γ₁) ^ (2 : ℕ) * 𝒜 ((3 / 2) * u - Γ₁ ^ 2 / (8 * Real.pi)) ≤
        2 / y := (add_le_add he1 he2).trans_eq (by ring)
    exact hef.trans h12
  have h1234 : (2 / y + 1 / y) + 1 / y = 4 / y := by ring
  linarith only [ht1, ht2, hef', he3, he4, h1234]

set_option maxHeartbeats 400000 in
private lemma case_A_fejer_tail {q : ℕ} [NeZero q] (hq : q.Prime) (hq5 : 5 ≤ q)
    (hy5 : (5 : ℝ) ≤ (q : ℝ)) (hlq53 : (10 : ℝ) ^ 53 ≤ 𝒝 (q : ℝ))
    (htot_eq : (q.totient : ℝ) = (q : ℝ) - 1) (htot_pos : 0 < (q.totient : ℝ))
    (hc6 : 2 * (10 * 𝒝 (q : ℝ)) ≤ 𝒜 ((q : ℝ) ^ (3 / 4 : ℝ)))
    (hc10 : 64 * 𝒝 (q : ℝ) / ((q : ℝ) - 1) ^ (2 / 3 : ℝ) ≤
      (1 / 2) * 𝒜 (-280) * (q : ℝ) ^ (-(1 / 4 : ℝ)))
    (hc11 : 40 * 𝒝 (q : ℝ) ≤ (q : ℝ) ^ (3 / 4 : ℝ))
    (hc12 : (q : ℝ) ^ (3 / 4 : ℝ) ≤ (1 / 8) * (q : ℝ) * 𝒝 (q : ℝ) ^ (2 : ℕ))
    (hc13 : 𝒝 (30000 * 𝒝 (q : ℝ)) ≤ (5 / 2) * 𝒝 (q : ℝ))
    (hc14 : 20 * 𝒝 (q : ℝ) * 𝒜 (-(3 / 4) * (q : ℝ) ^ (3 / 4 : ℝ)) <
      (1 / 2) * 𝒜 (-(1 / 20) * (q : ℝ) ^ (3 / 4 : ℝ)))
    (Z : {χ // χ ∈ nontrivChars q} → Finset ℂ)
    (hZ_lb : ∀ χ : {χ // χ ∈ nontrivChars q}, (1 / 4) * 𝒝 (q : ℝ) ≤
      ((∑ ρ ∈ (Z χ).filter (fun ρ => |ρ.im| ≤ 40),
        analyticOrderNatAt (DirichletCharacter.completedLFunction χ.1) ρ : ℕ) : ℝ))
    (hgTilde_sup : ∀ u : ℝ,
      |∑ i : (Σ χ : {χ // χ ∈ nontrivChars q}, Σ ρ : {ρ // ρ ∈ Z χ},
          Fin (analyticOrderNatAt (DirichletCharacter.completedLFunction χ.1) ρ.1)),
        (𝒜 (-i.2.1.1.im ^ 2 / (4 * Real.pi)) / (q.totient : ℝ)) * 𝓂 (i.2.1.1.im * u)| ≤ 30000 * 𝒝 (q : ℝ))
    (hgTilde_small : ∀ u ∈ Set.Icc (10 * 𝒝 (q : ℝ)) (𝒜 ((q : ℝ) ^ (3 / 4 : ℝ))),
      |∑ i : (Σ χ : {χ // χ ∈ nontrivChars q}, Σ ρ : {ρ // ρ ∈ Z χ},
          Fin (analyticOrderNatAt (DirichletCharacter.completedLFunction χ.1) ρ.1)),
        (𝒜 (-i.2.1.1.im ^ 2 / (4 * Real.pi)) / (q.totient : ℝ)) * 𝓂 (i.2.1.1.im * u)| ≤
        2 * (2 * 𝒧 (𝒝 (q : ℝ)) / (q.totient : ℝ) ^ (1 / 3 : ℝ))) :
    False := by
  classical
  set y : ℝ := (q : ℝ)
  set T₁ := 𝒜 (y ^ (3 / 4 : ℝ))
  set Umin := 10 * 𝒝 y
  set Bq := 2 * 𝒧 (𝒝 y) / (q.totient : ℝ) ^ (1 / 3 : ℝ)
  have hly_pos : 0 < 𝒝 y := 𝓵 (by linarith only [hy5])
  have hT₁_pos : 0 < T₁ := 𝒡 _
  let mfn : (χ : {χ // χ ∈ nontrivChars q}) → ℂ → ℕ :=
    fun χ ρ => analyticOrderNatAt (DirichletCharacter.completedLFunction χ.1) ρ
  let Idx := Σ χ : {χ // χ ∈ nontrivChars q}, Σ ρ : {ρ // ρ ∈ Z χ}, Fin (mfn χ ρ.1)
  let s : Finset Idx := 𝓫
  let c : Idx → ℝ := fun i => 𝒜 (-i.2.1.1.im ^ 2 / (4 * Real.pi)) / (q.totient : ℝ)
  let γ : Idx → ℝ := fun i => i.2.1.1.im
  let s₀ : Finset Idx := s.filter (fun i => |i.2.1.1.im| ≤ 40)
  let gTilde : ℝ → ℝ := fun u => ∑ i ∈ s, c i * 𝓂 (γ i * u)
  let K : ℕ := 𝓋 (y ^ (3 / 4 : ℝ) / (20 * 𝒝 y))
  have hK_ub : (K : ℝ) ≤ y ^ (3 / 4 : ℝ) / (20 * 𝒝 y) := 𝕆 (by positivity)
  have hK_lb : y ^ (3 / 4 : ℝ) / (40 * 𝒝 y) ≤ (K : ℝ) := by
    have hge2 : (2 : ℝ) ≤ y ^ (3 / 4 : ℝ) / (20 * 𝒝 y) := by
      rw [le_div_iff₀ (by positivity)]; linarith only [hc11]
    have hfl : y ^ (3 / 4 : ℝ) / (20 * 𝒝 y) ≤ (K : ℝ) + 1 :=
      (𝔯 (y ^ (3 / 4 : ℝ) / (20 * 𝒝 y))).le
    have hhalf : y ^ (3 / 4 : ℝ) / (20 * 𝒝 y) =
        2 * (y ^ (3 / 4 : ℝ) / (40 * 𝒝 y)) := by ring
    linarith only [hge2, hfl, hhalf]
  have hK1 : 1 ≤ K := 𝕴 (show ((1 : ℕ) : ℝ) ≤ y ^ (3 / 4 : ℝ) / (20 * 𝒝 y) by push_cast; exact (one_le_div (by positivity)).mpr (by linarith only [hc11, hlq53]))
  have hS_lb : (1 / 8) * y * 𝒝 y ≤ (s₀.card : ℝ) := by
    have hscard : s₀.card = ∑ χ : {χ // χ ∈ nontrivChars q},
        ∑ ρ ∈ (Z χ).filter (fun ρ => |ρ.im| ≤ 40), mfn χ ρ := by
      have h1' : s₀.card = ∑ i ∈ s, if |i.2.1.1.im| ≤ 40 then (1 : ℕ) else 0 := by
        simp [s₀]
      rw [h1']
      dsimp only [s]
      rw [𝔖]
      refine 𝒶 rfl fun χ _ => ?_
      rw [𝔖, 𝕭, 𝖄 (Z χ) (fun ρ => ∑ _j : Fin (mfn χ ρ), if |ρ.im| ≤ 40 then (1 : ℕ) else 0), Finset.sum_filter]
      refine 𝒶 rfl fun ρ _ => ?_
      split_ifs with h <;> simp
    rw [hscard, 𝔧]
    have hch_card : (1 / 2) * y ≤ ((nontrivChars q).card : ℝ) := by
      rw [card_nontrivChars (by omega), 𝔉 hq,
        show q - 1 - 1 = q - 2 by omega, 𝔨 (by omega : 2 ≤ q)]
      push_cast; linarith
    calc (1 / 8) * y * 𝒝 y
        = ((1 / 2) * y) * ((1 / 4) * 𝒝 y) := by ring
      _ ≤ ((nontrivChars q).card : ℝ) * ((1 / 4) * 𝒝 y) :=
          mul_le_mul_of_nonneg_right hch_card (by linarith)
      _ = ∑ _χ : {χ // χ ∈ nontrivChars q}, (1 / 4) * 𝒝 y := by
          simp
      _ ≤ _ := 𝒰 fun χ _ => (hZ_lb χ)
  have hKS : K ≤ s₀.card := by
    have : (K : ℝ) ≤ (s₀.card : ℝ) := by
      refine hK_ub.trans ?_
      rw [div_le_iff₀ (by positivity)]
      calc y ^ (3 / 4 : ℝ) ≤ (1 / 8) * y * 𝒝 y ^ (2 : ℕ) := hc12
        _ ≤ (1 / 8) * y * 𝒝 y * (20 * 𝒝 y) := by
            have hnn : 0 ≤ y * 𝒝 y ^ (2 : ℕ) := by positivity
            have heq : (1 / 8) * y * 𝒝 y * (20 * 𝒝 y) =
                (20 / 8) * (y * 𝒝 y ^ (2        : ℕ)) := by ring
            linarith only [hnn, heq]
        _ ≤ (s₀.card : ℝ) * (20 * 𝒝 y) :=
            mul_le_mul_of_nonneg_right hS_lb (by positivity)
    exact_mod_cast this
  let c₀ : ℝ := 𝒜 (-134) / (q.totient : ℝ)
  have hc₀_le : ∀ i ∈ s₀, c₀ ≤ c i := fun i hi => by
    have him : |i.2.1.1.im| ≤ 40 := (𝓀.mp hi).2
    dsimp only [c₀, c]
    refine div_le_div_of_nonneg_right (𝒣.mpr ?_) htot_pos.le
    have hsq : i.2.1.1.im ^ 2 ≤ 1600 := by have h40 := abs_le.mp him; nlinarith only [h40.1, h40.2]
    have h134 : i.2.1.1.im ^ 2 / (4 * Real.pi) ≤ 134 := by
      rw [div_le_iff₀ (by positivity)]; linarith only [hsq, 𝒬]
    rw [neg_div]; linarith only [h134]
  have hfejer := fejer_high_moment_lower s c γ (fun i _ => by dsimp [c]; positivity)
    s₀ (𝕲 _ _) (by dsimp [c₀]; positivity) hc₀_le K hT₁_pos
  have hcomb := choose_mul_factorial_lower hK1 hKS
  let Lbase : ℝ := 𝒜 (-280) * y ^ (-(1 / 4 : ℝ))
  have hLbase_pos : 0 < Lbase := by dsimp [Lbase]; positivity
  have hlower : Lbase ^ K ≤
      ∫ u in Set.Icc (-T₁) T₁, fejerW T₁ u * (gTilde u) ^ (2 * K) := by
    refine le_trans ?_ ((mul_le_mul_of_nonneg_right hcomb (by positivity)).trans hfejer)
    rw [pow_mul, ← mul_pow]
    refine pow_le_pow_left₀ hLbase_pos.le ?_ K
    have hSK : (1 / 2880) * y ^ (7 / 4 : ℝ) ≤ (s₀.card : ℝ) * (K : ℝ) / 9 := by
      have hm := mul_le_mul hS_lb hK_lb (by positivity) (by positivity)
      have hsimp : ((1 / 8) * y * 𝒝 y) * (y ^ (3 / 4 : ℝ) / (40 * 𝒝 y)) =
          (1 / 320) * y ^ (7 / 4 : ℝ) := by
        have hlne : 𝒝 y ≠ 0 := by linarith
        have : y * y ^ (3 / 4 : ℝ) = y ^ (7 / 4 : ℝ) := by
          rw [show (7 / 4 : ℝ) = 1 + 3 / 4 by norm_num, 𝒽 (by positivity), 𝒿]
        calc ((1 / 8) * y * 𝒝 y) * (y ^ (3 / 4 : ℝ) / (40 * 𝒝 y))
            = (1 / 320) * (y * y ^ (3 / 4 : ℝ)) * (𝒝 y / 𝒝 y) := by ring
          _ = _ := by rw [div_self hlne, mul_one, this]
      rw [hsimp] at hm; linarith
    have hc0_sq : (1 / 4) * 𝒜 (-268) * y ^ (-(2 : ℝ)) ≤ (c₀ / 2) ^ (2 : ℕ) := by
      dsimp only [c₀]
      have hty : (q.totient : ℝ) ≤ y := by rw [htot_eq]; linarith
      have : 𝒜 (-134) / y ≤ 𝒜 (-134) / (q.totient : ℝ) :=
        div_le_div_of_nonneg_left (𝒡 _).le htot_pos hty
      have hsq : ((𝒜 (-134) / y) / 2) ^ (2 : ℕ) ≤
          ((𝒜 (-134) / (q.totient : ℝ)) / 2) ^ (2 : ℕ) :=
        pow_le_pow_left₀ (by positivity) (by linarith) 2
      refine le_trans ?_ hsq
      rw [div_pow, div_pow, ← 𝒭, 𝒹 (by positivity),
        show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, 𝒱]
      norm_num; ring_nf; exact le_rfl
    have he12 : 𝒜 (-280) ≤ (1 / 11520) * 𝒜 (-268) := by
      rw [show (-280 : ℝ) = -12 + -268 by norm_num, 𝒤]
      refine mul_le_mul_of_nonneg_right ?_ (𝒡 _).le
      rw [𝓑, one_div]
      refine inv_anti₀ (by norm_num) ?_
      calc (11520 : ℝ) ≤ (2.7 : ℝ) ^ (12 : ℕ) := by norm_num
        _ ≤ 𝒜 1 ^ (12        : ℕ) := by gcongr; linarith [𝓭]
        _ = 𝒜 12 := by rw [← 𝒭]; norm_num
    calc Lbase = 𝒜 (-280) * y ^ (-(1 / 4        : ℝ)) := rfl
      _ ≤ ((1 / 11520) * 𝒜 (-268)) * (y ^ (7 / 4        : ℝ) * y ^ (-(2 : ℝ))) :=
          mul_le_mul he12 (le_of_eq (by rw [← 𝒽 (by positivity)]; norm_num))
            (by positivity) (by positivity)
      _ = ((1 / 2880) * y ^ (7 / 4 : ℝ)) * ((1 / 4) * 𝒜 (-268) * y ^ (-(2 : ℝ))) := by
          ring
      _ ≤ _ := mul_le_mul hSK hc0_sq (by positivity) (by positivity)

  have hupper : ∫ u in Set.Icc (-T₁) T₁, fejerW T₁ u * (gTilde u) ^ (2 * K) ≤
      (2 * Umin / T₁) * (30000 * 𝒝 y) ^ (2 * K) + (2 * Bq) ^ (2 * K) := by
    have hf1 : ∫ u in Set.Icc (-T₁) T₁, fejerW T₁ u = 1 := by
      have h0 := (fejerW_fourier_nonneg hT₁_pos 0).2 rfl
      simp only [ofReal_zero, mul_zero, zero_mul, 𝔾, mul_one] at h0
      have h1 : (∫ u in Set.Icc (-T₁) T₁, (fejerW T₁ u : ℂ)) =
          ((∫ u in Set.Icc (-T₁) T₁, fejerW T₁ u : ℝ) : ℂ) := integral_ofReal
      rw [h1, ofReal_re] at h0; exact h0
    let g1 : ℝ → ℝ := Set.indicator (Set.Icc (-Umin) Umin)
      (fun _ => (1 / T₁) * (30000 * 𝒝 y) ^ (2 * K))
    let g2 : ℝ → ℝ := fun u => fejerW T₁ u * (2 * Bq) ^ (2 * K)
    have hpt : ∀ u ∈ Set.Icc (-T₁) T₁,
        fejerW T₁ u * (gTilde u) ^ (2 * K) ≤ g1 u + g2 u := fun u hu => by
      by_cases hU : |u| ≤ Umin
      · have hmem : u ∈ Set.Icc (-Umin) Umin := abs_le.mp hU
        have h1' : fejerW T₁ u * (gTilde u) ^ (2 * K) ≤ g1 u := by
          simp only [g1, Set.indicator_of_mem hmem]
          have hpow : (gTilde u) ^ (2 * K) ≤ (30000 * 𝒝 y) ^ (2 * K) := by
            have hnn : 0 ≤ (gTilde u) ^ (2 * K) := Even.pow_nonneg ⟨K, by ring⟩ _
            calc (gTilde u) ^ (2 * K) = |gTilde u| ^ (2 * K) := by
                  rw [← abs_pow, abs_of_nonneg hnn]
              _ ≤ (30000 * 𝒝 y) ^ (2 * K) :=
                  pow_le_pow_left₀ (abs_nonneg _) (hgTilde_sup u) _
          exact mul_le_mul (fejerW_le hT₁_pos u) hpow
            (Even.pow_nonneg ⟨K, by ring⟩ _) (by positivity)
        have h2' : 0 ≤ g2 u := mul_nonneg (fejerW_nonneg hT₁_pos u) (by positivity)
        linarith
      · push Not at hU
        have heven : gTilde |u| = gTilde u := by
          rcases le_or_gt 0 u with h | h
          · rw [abs_of_nonneg h]
          · rw [abs_of_neg h]; dsimp only [gTilde]
            refine 𝒶 rfl fun i _ => by rw [mul_neg, Ć]
        have habs_mem : |u| ∈ Set.Icc Umin T₁ :=
          ⟨hU.le, abs_le.mpr hu⟩
        have hsm : |gTilde u| ≤ 2 * Bq := heven ▸ hgTilde_small |u| habs_mem
        have hpow : (gTilde u) ^ (2 * K) ≤ (2 * Bq) ^ (2 * K) := by
          have hnn : 0 ≤ (gTilde u) ^ (2 * K) := Even.pow_nonneg ⟨K, by ring⟩ _
          rw [← abs_of_nonneg hnn, abs_pow]
          exact pow_le_pow_left₀ (abs_nonneg _) hsm _
        have h1' : 0 ≤ g1 u := Set.indicator_nonneg (fun _ _ => by positivity) u
        have h2' : fejerW T₁ u * (gTilde u) ^ (2 * K) ≤ g2 u :=
          mul_le_mul_of_nonneg_left hpow (fejerW_nonneg hT₁_pos u)
        linarith
    have hi_lhs : IntegrableOn (fun u => fejerW T₁ u * (gTilde u) ^ (2 * K))
        (Set.Icc (-T₁) T₁) :=
      (Continuous.continuousOn (by dsimp only [gTilde]; unfold fejerW; fun_prop)).integrableOn_compact
        isCompact_Icc
    have hi_g1 : IntegrableOn g1 (Set.Icc (-T₁) T₁) :=
      (integrableOn_const (hs := measure_Icc_lt_top.ne)).indicator measurableSet_Icc
    have hi_g2 : IntegrableOn g2 (Set.Icc (-T₁) T₁) :=
      (Continuous.continuousOn (by dsimp only [g2]; unfold fejerW; fun_prop)).integrableOn_compact
        isCompact_Icc
    calc ∫ u in Set.Icc (-T₁) T₁, fejerW T₁ u * (gTilde u) ^ (2 * K)
        ≤ ∫ u in Set.Icc (-T₁) T₁, (g1 u + g2 u) :=
          setIntegral_mono_on hi_lhs (hi_g1.add hi_g2) measurableSet_Icc hpt
      _ = (∫ u in Set.Icc (-T₁) T₁, g1 u) + ∫ u in Set.Icc (-T₁) T₁, g2 u :=
          integral_add hi_g1 hi_g2
      _ = (2 * Umin / T₁) * (30000 * 𝒝 y) ^ (2 * K) + (2 * Bq) ^ (2 * K) := by
          congr 1
          · dsimp only [g1]
            have hsub : Set.Icc (-Umin) Umin ⊆ Set.Icc (-T₁) T₁ := fun x hx =>
              ⟨by linarith [hx.1, hc6], by linarith [hx.2, hc6]⟩
            rw [ċ measurableSet_Icc,
              Set.inter_eq_right.mpr hsub, 𝔬,
              Measure.real, Real.volume_Icc, 𝕧 (by dsimp [Umin]; linarith), smul_eq_mul]
            ring
          · dsimp only [g2]; rw [integral_mul_const, hf1, one_mul]

  have hterm2 : (2 * Bq) ^ (2 * K) ≤ (1 / 2) * Lbase ^ K := by
    rw [pow_mul]
    have h4Bq : (2 * Bq) ^ (2 : ℕ) ≤ (1 / 2) * Lbase := by
      dsimp only [Bq, Lbase]
      rw [htot_eq, ← mul_div_assoc, div_pow,
        show (2 * (2 * 𝒧 (𝒝 y))) ^ (2 : ℕ) =
          16 * (𝒧 (𝒝 y) ^ (2 : ℕ)) by ring, 𝔤 (by linarith only [hlq53]), ← 𝒱 ((y - 1) ^ (1 / 3 : ℝ)),
        ← 𝔛 (by linarith only [hy5])]
      have : 16 * 𝒝 y / (y - 1) ^ ((1 / 3 : ℝ) * (2 : ℕ)) ≤
          64 * 𝒝 y / (y - 1) ^ (2 / 3 : ℝ) := by
        rw [show (1 / 3 : ℝ) * (2 : ℕ) = 2 / 3 by norm_num]
        exact div_le_div_of_nonneg_right (by linarith) (𝓈 (by linarith) _)
      rw [← mul_assoc]
      exact this.trans hc10
    calc ((2 * Bq) ^ (2 : ℕ)) ^ K ≤ ((1 / 2) * Lbase) ^ K :=
          pow_le_pow_left₀ (by positivity) h4Bq K
      _ = (1 / 2 : ℝ) ^ K * Lbase ^ K := mul_pow _ _ _
      _ ≤ (1 / 2) * Lbase ^ K := mul_le_mul_of_nonneg_right
          (pow_le_of_le_one (by norm_num) (by norm_num) (by omega)) (by positivity)
  have hterm1 : (2 * Umin / T₁) * (30000 * 𝒝 y) ^ (2 * K) < (1 / 2) * Lbase ^ K := by
    have hpow_le : (30000 * 𝒝 y) ^ (2 * K) ≤ 𝒜 ((1 / 4) * y ^ (3 / 4 : ℝ)) := by
      rw [← 𝒱, 𝒻 (by positivity)]
      apply 𝒣.mpr
      push_cast
      calc 𝒝 (30000 * 𝒝 y) * (2 * (K : ℝ))
          ≤ ((5 / 2) * 𝒝 y) * (2 * (y ^ (3 / 4 : ℝ) / (20 * 𝒝 y))) :=
            mul_le_mul hc13 (by linarith) (by positivity) (by linarith)
        _ = (1 / 4) * y ^ (3 / 4 : ℝ) := by
            have hlne : 𝒝 y ≠ 0 := by linarith
            field_simp [hlne]; ring
    have hlhs : (2 * Umin / T₁) * (30000 * 𝒝 y) ^ (2 * K) ≤
        20 * 𝒝 y * 𝒜 (-(3 / 4) * y ^ (3 / 4 : ℝ)) := by
      calc (2 * Umin / T₁) * (30000 * 𝒝 y) ^ (2 * K)
          ≤ (20 * 𝒝 y * 𝒜 (-y ^ (3 / 4 : ℝ))) * 𝒜 ((1 / 4) * y ^ (3 / 4 : ℝ)) := by
            rw [div_eq_mul_inv, ← 𝓑,
              show 2 * Umin * 𝒜 (-y ^ (3 / 4 : ℝ)) =
                20 * 𝒝 y * 𝒜 (-y ^ (3 / 4 : ℝ)) by dsimp only [Umin]; ring]
            exact mul_le_mul_of_nonneg_left hpow_le (by positivity)
        _ = _ := by rw [mul_assoc, ← 𝒤]; ring_nf
    have hrhs : 𝒜 (-(1 / 20) * y ^ (3 / 4 : ℝ)) ≤ Lbase ^ K := by
      rw [← 𝒱, 𝒻 hLbase_pos]
      apply 𝒣.mpr
      have hlL : 𝒝 Lbase = -280 - (1 / 4) * 𝒝 y := by
        dsimp only [Lbase]
        rw [𝔔 (𝒡 _).ne' (by positivity), 𝓗,
          Real.log_rpow (by positivity)]; ring
      rw [hlL]
      have : -(𝒝 y) * (K : ℝ) ≤ (-280 - (1 / 4) * 𝒝 y) * (K : ℝ) :=
        mul_le_mul_of_nonneg_right (by linarith) (𝒲 K)
      refine le_trans ?_ this
      have := mul_le_mul_of_nonneg_left hK_ub (show 0 ≤ 𝒝 y by linarith)
      have hsimp : 𝒝 y * (y ^ (3 / 4 : ℝ) / (20 * 𝒝 y)) =
          (1 / 20) * y ^ (3 / 4 : ℝ) := by
        have hlne : 𝒝 y ≠ 0 := by linarith
        field_simp [hlne]
      rw [hsimp] at this; linarith
    exact lt_of_le_of_lt hlhs (lt_of_lt_of_le hc14 (mul_le_mul_of_nonneg_left hrhs (by norm_num)))
  linarith

set_option maxHeartbeats 400000 in
private lemma case_A_false {q : ℕ} [NeZero q] (hq : q.Prime) (hq5 : 5 ≤ q) {X : ℝ}
    (hL : LargePrimeCond X q)
    (hmom_bd : ∀ u ∈ Set.Icc (10 * 𝒝 q) (𝒜 ((q : ℝ) ^ (3 / 4 : ℝ))),
      |Fq q u| ≤ 2 * 𝒧 (𝒝 q) / (q.totient : ℝ) ^ (1 / 3 : ℝ))
    (hcaseA : ∀ χ ∈ nontrivChars q, ∀ ρ : ℂ,
      DirichletCharacter.completedLFunction χ ρ = 0 →
        |ρ.im| ≤ 𝒧 (80 * 𝒜 ((q : ℝ) ^ (3 / 4 : ℝ))) + 1 →
        |ρ.re - 1 / 2| ≤ (q : ℝ) ^ (-(5 : ℝ)) * (𝒜 ((q : ℝ) ^ (3 / 4 : ℝ)))⁻¹) :
    False := by
  obtain ⟨hlq53, _, hc3, hc4, hΓ₁_le, hc6, _, hc8, _, hc10, hc11, hc12, hc13, hc14, _⟩ := hL
  set y : ℝ := (q : ℝ)
  set T₁ := 𝒜 (y ^ (3 / 4 : ℝ))
  set Γ₁ := 𝒧 (80 * T₁)
  set Umin := 10 * 𝒝 y
  set Bq := 2 * 𝒧 (𝒝 y) / (q.totient : ℝ) ^ (1 / 3 : ℝ)
  have htot_eq : (q.totient : ℝ) = y - 1 := by
    rw [𝔉 hq, 𝔨 (by omega : 1 ≤ q), 𝓷]
  have hy5 : (5 : ℝ) ≤ y := 𝔮.mpr hq5
  have hly_pos : 0 < 𝒝 y := 𝓵 (by linarith only [hy5])
  have htot_pos : 0 < (q.totient : ℝ) := by rw [htot_eq]; linarith
  have hT₁_pos : 0 < T₁ := 𝒡 _
  have hΓ₁_100 : 100 ≤ Γ₁ := by
    have : 2 * Umin ≤ T₁ := hc6
    exact 𝕵 (by dsimp [Umin] at this; linarith only [this, hlq53])
  have hq3 : 3 ≤ q := by omega
  have hex_rect : ∀ χ : {χ // χ ∈ nontrivChars q}, ∃ Z : Finset ℂ,
      (∀ ρ ∈ Z, DirichletCharacter.completedLFunction χ.1 ρ = 0 ∧ |ρ.im| ≤ Γ₁ + 1) ∧
      ∀ u : ℝ, 0 ≤ u →
        ‖(-psiChar χ.1 u) + (𝒝 y : ℂ) * (eta u : ℂ) -
          ∑ ρ ∈ Z, (analyticOrderNatAt (DirichletCharacter.completedLFunction χ.1) ρ : ℂ) *
            phiKernel u ρ‖ ≤
          2 * 10 ^ 50 * 𝒜 (-u / 4) +
            10 ^ 20 * (𝒝 y + Γ₁) ^ (2 : ℕ) * 𝒜 ((3 / 2) * u - Γ₁ ^ 2 / (8 * Real.pi)) := by
    intro ⟨χ, hχm⟩
    have hχ : χ ≠ 1 := (ne_one_of_mem_nontrivChars hχm)
    obtain ⟨y₁, y₂, Z, hy₁, hy₂, hZ, hbd⟩ := explicit_formula_rect hq hq3 hχ hΓ₁_100 cLambda_le
    refine ⟨Z, fun ρ hρ => ?_, hbd⟩
    obtain ⟨h0, him⟩ := (hZ ρ).mp hρ
    exact ⟨h0, abs_le.mpr ⟨by linarith [hy₁.1, him.1], by linarith [hy₂.2, him.2]⟩⟩
  choose Z hZ_mem hZ_ef using hex_rect
  have hΓ₁_sq : Γ₁ ^ 2 = 80 * T₁ := 𝔤 (by positivity)
  have hexp_tail : ∀ u : ℝ, u ≤ T₁ →
      𝒜 ((3 / 2) * u - Γ₁ ^ 2 / (8 * Real.pi)) ≤ 𝒜 (-(3 / 2) * T₁) := fun u hu => by
    apply 𝒣.mpr
    rw [hΓ₁_sq]
    have : 3 * T₁ ≤ 80 * T₁ / (8 * Real.pi) := by
      rw [le_div_iff₀ (by positivity)]; nlinarith only [hT₁_pos, 𝔴]
    linarith
  have hZ_bounds : ∀ χ : {χ // χ ∈ nontrivChars q},
      (1 / 4) * 𝒝 y ≤
        ((∑ ρ ∈ (Z χ).filter (fun ρ => |ρ.im| ≤ 40),
          analyticOrderNatAt (DirichletCharacter.completedLFunction χ.1) ρ : ℕ) : ℝ) ∧
      (∑ ρ ∈ Z χ, (analyticOrderNatAt (DirichletCharacter.completedLFunction χ.1) ρ : ℝ) * 𝒜 (-ρ.im ^ 2 / (4 * Real.pi))) ≤ 30000 * 𝒝 y := by
    intro χ
    have hχ : χ.1 ≠ 1 := (ne_one_of_mem_nontrivChars χ.2)
    refine zero_set_weighted_bounds hq hq3 (by linarith) hχ (fun ρ hρ => (hZ_mem χ ρ hρ).1) ?_
    have hef0 := hZ_ef χ 0 le_rfl
    have herr : 2 * 10 ^ 50 * 𝒜 (-0 / 4) +
        10 ^ 20 * (𝒝 y + Γ₁) ^ (2 : ℕ) * 𝒜 ((3 / 2) * 0 - Γ₁ ^ 2 / (8 * Real.pi)) ≤
        2 * 10 ^ 50 + 1 := by
      have h1' : 10 ^ 20 * (𝒝 y + Γ₁) ^ (2 : ℕ) * 𝒜 ((3 / 2) * 0 - Γ₁ ^ 2 / (8 * Real.pi)) ≤ 1 / y :=
        (mul_le_mul_of_nonneg_left (hexp_tail 0 hT₁_pos.le) (by positivity)).trans hc4
      have h2' : 1 / y ≤ 1 := div_le_one_of_le₀ (by linarith) (by positivity)
      simp only [neg_zero, zero_div, 𝓱, mul_one] at h1' ⊢
      linarith
    have hpsi0 : ‖psiChar χ.1 0‖ ≤ 2 * 10 ^ 15 := by
      have := norm_psiChar_le χ.1 0
      simp only [abs_zero, mul_zero, 𝓱, mul_one] at this
      linarith [cLambda_le]
    have heta0 : eta 0 = 1 := by unfold eta; simp
    rw [heta0, İ, mul_one] at hef0
    have hlhs : 𝒝 y - 2 * 10 ^ 15 - (2 * 10 ^ 50 + 1) ≤
        ‖∑ ρ ∈ Z χ, (analyticOrderNatAt (DirichletCharacter.completedLFunction χ.1) ρ : ℂ) *
          phiKernel 0 ρ‖ := by
      have h1' : ‖(𝒝 y : ℂ)‖ ≤
          ‖(-psiChar χ.1 0) + (𝒝 y : ℂ) -
            ∑ ρ ∈ Z χ, (analyticOrderNatAt (DirichletCharacter.completedLFunction χ.1) ρ : ℂ) *
              phiKernel 0 ρ‖ +
          ‖psiChar χ.1 0‖ +
          ‖∑ ρ ∈ Z χ, (analyticOrderNatAt (DirichletCharacter.completedLFunction χ.1) ρ : ℂ) *
            phiKernel 0 ρ‖ := by
        have heq : (𝒝 y : ℂ) =
            ((-psiChar χ.1 0 + (𝒝 y : ℂ) -
              ∑ ρ ∈ Z χ, (analyticOrderNatAt (DirichletCharacter.completedLFunction χ.1) ρ : ℂ) *
                phiKernel 0 ρ) + psiChar χ.1 0) +
            ∑ ρ ∈ Z χ, (analyticOrderNatAt (DirichletCharacter.completedLFunction χ.1) ρ : ℂ) *
              phiKernel 0 ρ := by ring
        conv_lhs => rw [heq]
        linarith [norm_add_le ((-psiChar χ.1 0 + (𝒝 y        : ℂ) -
            ∑ ρ ∈ Z χ, (analyticOrderNatAt (DirichletCharacter.completedLFunction χ.1) ρ : ℂ) *
              phiKernel 0 ρ) + psiChar χ.1 0)
          (∑ ρ ∈ Z χ, (analyticOrderNatAt (DirichletCharacter.completedLFunction χ.1) ρ : ℂ) *
            phiKernel 0 ρ),
          norm_add_le (-psiChar χ.1 0 + (𝒝 y : ℂ) -
            ∑ ρ ∈ Z χ, (analyticOrderNatAt (DirichletCharacter.completedLFunction χ.1) ρ : ℂ) *
              phiKernel 0 ρ) (psiChar χ.1 0)]
      rw [𝒦, 𝒨 (by linarith)] at h1'
      linarith [hef0.trans herr]
    have hrhs : ‖∑ ρ ∈ Z χ, (analyticOrderNatAt (DirichletCharacter.completedLFunction χ.1) ρ : ℂ) *
        phiKernel 0 ρ‖ ≤
        ∑ ρ ∈ Z χ, (analyticOrderNatAt (DirichletCharacter.completedLFunction χ.1) ρ : ℝ) *
          2 * 𝒜 (-ρ.im ^ 2 / (4 * Real.pi)) := by
      refine (norm_sum_le _ _).trans (𝒰 fun ρ hρ => ?_)
      rw [norm_mul, 𝓣, norm_phiKernel, mul_zero, add_zero, sub_div, ą, div_eq_mul_inv, ← 𝓑, neg_div, mul_assoc]
      refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right ?_ (𝒡 _).le)
        (𝒲 _)
      have hb : |ρ.re - 1 / 2| ≤ 1 := by
        refine (hcaseA χ.1 χ.2 ρ (hZ_mem χ ρ hρ).1 (hZ_mem χ ρ hρ).2).trans ?_
        have h1' : y ^ (-(5 : ℝ)) ≤ 1 := 𝓚 (by linarith) (by norm_num)
        have h2' : T₁⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (𝓄 (by positivity))
        exact mul_le_one₀ h1' (by positivity) h2'
      have hsq : (ρ.re - 1 / 2) ^ 2 / (4 * Real.pi) ≤ 1 / 2 := by
        rw [div_le_iff₀ (by positivity)]
        have : (ρ.re - 1 / 2) ^ 2 ≤ 1 := by have h0 := abs_le.mp hb; nlinarith only [h0.1, h0.2]
        linarith [𝒬]
      calc 𝒜 ((ρ.re - 1 / 2) ^ 2 / (4 * Real.pi)) ≤ 𝒜 (1 / 2) :=
            𝒣.mpr hsq
        _ ≤ 2 := by
            have : 𝒜 (1 / 2) ^ (2 : ℕ) ≤ (2 : ℝ) ^ (2 : ℕ) := by
              rw [← 𝒭]; norm_num
              exact 𝓇.le.trans (by norm_num)
            nlinarith only [this, 𝒡 (1 / 2)]
    linarith

  classical
  let mfn : (χ : {χ // χ ∈ nontrivChars q}) → ℂ → ℕ :=
    fun χ ρ => analyticOrderNatAt (DirichletCharacter.completedLFunction χ.1) ρ
  let Idx := Σ χ : {χ // χ ∈ nontrivChars q}, Σ ρ : {ρ // ρ ∈ Z χ}, Fin (mfn χ ρ.1)
  let s : Finset Idx := 𝓫
  let c : Idx → ℝ := fun i => 𝒜 (-i.2.1.1.im ^ 2 / (4 * Real.pi)) / (q.totient : ℝ)
  let γ : Idx → ℝ := fun i => i.2.1.1.im
  let s₀ : Finset Idx := s.filter (fun i => |i.2.1.1.im| ≤ 40)
  let gTilde : ℝ → ℝ := fun u => ∑ i ∈ s, c i * 𝓂 (γ i * u)
  have hgTilde_eq : ∀ u : ℝ, gTilde u = (q.totient : ℝ)⁻¹ *
      ∑ χ : {χ // χ ∈ nontrivChars q}, ∑ ρ ∈ Z χ,
        (mfn χ ρ : ℝ) * 𝒜 (-ρ.im ^ 2 / (4 * Real.pi)) * 𝓂 (ρ.im * u) := by
    intro u
    dsimp only [gTilde, s, c, γ]
    rw [𝔖, 𝓌]
    refine 𝒶 rfl fun χ _ => ?_
    rw [𝔖, 𝕭, 𝖄 (Z χ) (fun ρ => ∑ _j : Fin (mfn χ ρ), 𝒜 (-ρ.im ^ 2 / (4 * Real.pi)) / (q.totient : ℝ) * 𝓂 (ρ.im * u)), 𝓌]
    refine 𝒶 rfl fun ρ _ => ?_
    simp [div_eq_mul_inv]; ring
  have hgTilde_sup : ∀ u : ℝ, |gTilde u| ≤ 30000 * 𝒝 y := by
    intro u; rw [hgTilde_eq, abs_mul, abs_of_pos (inv_pos.mpr htot_pos)]
    have hcard : ((nontrivChars q).card : ℝ) ≤ (q.totient : ℝ) := by
      rw [card_nontrivChars (by omega)]; exact_mod_cast 𝕞 q.totient 1
    calc (q.totient : ℝ)⁻¹ * |∑ χ : {χ // χ ∈ nontrivChars q}, _|
        ≤ (q.totient : ℝ)⁻¹ * ∑ χ : {χ // χ ∈ nontrivChars q},
            ∑ ρ ∈ Z χ, (mfn χ ρ : ℝ) * 𝒜 (-ρ.im ^ 2 / (4 * Real.pi)) := by
          refine mul_le_mul_of_nonneg_left ((𝔗 _ _).trans
            (𝒰 fun χ _ => (𝔗 _ _).trans
              (𝒰 fun ρ _ => ?_))) (by positivity)
          rw [abs_mul, abs_of_nonneg (by positivity)]
          exact mul_le_of_le_one_right (by positivity) (Real.abs_cos_le_one _)
      _ ≤ (q.totient : ℝ)⁻¹ * ∑ _χ : {χ // χ ∈ nontrivChars q}, (30000 * 𝒝 y) :=
          mul_le_mul_of_nonneg_left
            (𝒰 fun χ _ => (hZ_bounds χ).2) (by positivity)
      _ = ((nontrivChars q).card / (q.totient : ℝ)) * (30000 * 𝒝 y) := by
          simp [div_eq_mul_inv]; ring
      _ ≤ 1 * (30000 * 𝒝 y) := mul_le_mul_of_nonneg_right
          ((div_le_one htot_pos).mpr hcard) (by linarith)
      _ = _ := one_mul _
  have hgTilde_small : ∀ u ∈ Set.Icc Umin T₁, |gTilde u| ≤ 2 * Bq := by
    intro u ⟨hu1, hu2⟩
    have hch_diff : ∀ χ : {χ // χ ∈ nontrivChars q},
        |(-psiChar χ.1 u).re - ∑ ρ ∈ Z χ,
          (mfn χ ρ : ℝ) * 𝒜 (-ρ.im ^ 2 / (4 * Real.pi)) * 𝓂 (ρ.im * u)| ≤
          4 / y := fun χ =>
      case_A_ch_diff χ.1 (Z χ) hy5 hlq53 hc3 hc4 hΓ₁_le hexp_tail
        (hZ_mem χ) (hZ_ef χ) (hZ_bounds χ).2 (hcaseA χ.1 χ.2) hu1 hu2

    have hFq_re : -Fq q u = (q.totient : ℝ)⁻¹ *
        ∑ χ : {χ // χ ∈ nontrivChars q}, (-psiChar χ.1 u).re := by
      have hfq := congr_arg 𝕍 (Fq_eq_char_sum (by omega : 2 ≤ q) u)
      rw [show ((1 : ℝ) : ℂ) / ((q.totient : ℝ) : ℂ) = (((q.totient : ℝ)⁻¹ : ℝ) : ℂ) by
        push_cast; simp [one_div], ofReal_re, 𝔆, 𝕐,
        ← 𝕶 (nontrivChars q)] at hfq
      rw [hfq, ← mul_neg, ← Finset.sum_neg_distrib]; simp
    have hdiff_Fq : |(-Fq q u) - gTilde u| ≤ Bq := by
      rw [hFq_re, hgTilde_eq, ← mul_sub, ← 𝕤, abs_mul,
        abs_of_pos (inv_pos.mpr htot_pos)]
      have hcard : ((nontrivChars q).card : ℝ) ≤ (q.totient : ℝ) := by
        rw [card_nontrivChars (by omega)]; exact_mod_cast 𝕞 q.totient 1
      calc (q.totient : ℝ)⁻¹ * |∑ χ : {χ // χ ∈ nontrivChars q}, _|
          ≤ (q.totient : ℝ)⁻¹ * ∑ _χ : {χ // χ ∈ nontrivChars q}, (4 / y) :=
            mul_le_mul_of_nonneg_left
              ((𝔗 _ _).trans
                (𝒰 fun χ _ => hch_diff χ)) (by positivity)
        _ = ((nontrivChars q).card / (q.totient : ℝ)) * (4 / y) := by
            simp [div_eq_mul_inv]; ring
        _ ≤ 1 * (4 / y) := mul_le_mul_of_nonneg_right
            ((div_le_one htot_pos).mpr hcard) (by positivity)
        _ ≤ Bq := by rw [one_mul]; dsimp [Bq]; rwa [htot_eq]
    have hF := hmom_bd u ⟨hu1, hu2⟩
    have : |gTilde u| ≤ |Fq q u| + |(-Fq q u) - gTilde u| := by
      have h0 := abs_sub_le (gTilde u) (-Fq q u) 0
      rw [sub_zero, sub_zero, abs_neg, abs_sub_comm] at h0; linarith only [h0]
    linarith
  exact case_A_fejer_tail hq hq5 hy5 hlq53 htot_eq htot_pos hc6 hc10 hc11 hc12 hc13 hc14
    Z (fun χ => (hZ_bounds χ).1) hgTilde_sup hgTilde_small

private lemma laplace_psiChar_eq {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    {s : ℂ} (hs : 5 / 4 < s.re) :
    ∫ u : ℝ, psiChar χ u * 𝒢 (-(s - 1 / 2) * ↑u) =
      -𝒢 ((s - 1 / 2) ^ 2 / (4 * ↑Real.pi)) *
        logDeriv (DirichletCharacter.LFunction χ) s := by
  let g : ℕ → ℝ → ℂ := fun m u =>
    ((𝒠 m / 𝒧 m * eta (𝒝 m - u) : ℝ) : ℂ) * χ m * 𝒢 (-(s - 1 / 2) * ↑u)
  have hpt : ∀ u : ℝ, psiChar χ u * 𝒢 (-(s - 1 / 2) * ↑u) = ∑' m : ℕ, g m u :=
    fun u => by unfold psiChar; rw [← tsum_mul_right]
  have hgm_norm : ∀ m u, ‖g m u‖ ≤
      (if m = 0 then 0 else 𝒠 m / 𝒧 m * 𝒜 (-Real.pi * (u - 𝒝 m) ^ 2 - (s.re - 1 / 2) * u)) := by
    intro m u; dsimp only [g]
    rcases eq_or_ne m 0 with rfl | hm
    · simp
    · have heta_nn : 0 ≤ eta (𝒝 m - u) := by unfold eta; positivity
      simp only [if_neg hm]
      rw [norm_mul, norm_mul, 𝒦, 𝒸, 𝒨 (mul_nonneg (div_nonneg 𝒴
          (𝓪 _)) heta_nn)]
      have h1 : ‖χ m‖ ≤ 1 := χ.norm_le_one m
      have hre : (-(s - 1 / 2) * (u : ℂ)).re = -(s.re - 1 / 2) * u := by
        rw [𝓧]; simp
      rw [hre, mul_assoc]
      refine le_trans (mul_le_mul_of_nonneg_left
        (mul_le_of_le_one_left (𝒡 _).le h1) (by positivity)) ?_
      unfold eta; rw [mul_assoc, ← 𝒤]; apply le_of_eq; congr 2; ring
  have hmaj_int : ∀ m : ℕ, m ≠ 0 →
      Integrable (fun u : ℝ => 𝒜 (-Real.pi * (u - 𝒝 m) ^ 2 - (s.re - 1 / 2) * u)) ∧
      (∫ u : ℝ, 𝒜 (-Real.pi * (u - 𝒝 m) ^ 2 - (s.re - 1 / 2) * u)) =
        (m : ℝ) ^ (-(s.re - 1 / 2)) * 𝒜 ((s.re - 1 / 2) ^ 2 / (4 * Real.pi)) := by
    intro m hm
    have hmp : 0 < (m : ℝ) := 𝓁.mpr (𝒾 hm)
    set σ := s.re - 1 / 2
    have hcsq : ∀ u : ℝ, -Real.pi * (u - 𝒝 m) ^ 2 - σ * u =
        (-σ * 𝒝 m + σ ^ 2 / (4 * Real.pi)) +
          (-Real.pi * (u - (𝒝 m - σ / (2 * Real.pi))) ^ 2) := fun u => by
      have hpi : Real.pi ≠ 0 := 𝒩.ne'
      field_simp [hpi]; ring
    simp_rw [hcsq, 𝒤]
    have hi : Integrable (fun u : ℝ => 𝒜 (-Real.pi * (u - (𝒝 m - σ / (2 * Real.pi))) ^ 2)) := by
      have h0 : Integrable (fun v : ℝ => 𝒜 (-Real.pi * v ^ 2)) :=
        integrable_exp_neg_mul_sq 𝒩
      exact h0.comp_sub_right (𝒝 m - σ / (2 * Real.pi))
    refine ⟨hi.const_mul _, ?_⟩
    rw [integral_const_mul, integral_sub_right_eq_self
      (fun v : ℝ => 𝒜 (-Real.pi * v ^ 2)),
      show (fun v : ℝ => 𝒜 (-Real.pi * v ^ 2)) = fun v : ℝ => 𝒜 (-Real.pi * v ^ 2) from rfl,
      integral_gaussian Real.pi, div_self 𝒩.ne', Real.sqrt_one, mul_one,
      show -σ * 𝒝 m = 𝒝 m * (-σ) by ring, ← 𝒻 hmp]
  have hgm_int : ∀ m, Integrable (g m) := fun m => by
    rcases eq_or_ne m 0 with rfl | hm
    · simp only [g, 𝖚, zero_div, zero_mul, ofReal_zero]; exact integrable_zero _ _ _
    · exact Integrable.mono' ((hmaj_int m hm).1.const_mul _)
        (Continuous.aestronglyMeasurable (by dsimp [g]; unfold eta; fun_prop))
        (ae_of_all _ fun u => by simpa [hm, mul_assoc] using hgm_norm m u)
  have hsum_int : Summable (fun m => ∫ u : ℝ, ‖g m u‖) := by
    have hbm := (summable_vonMangoldt_rpow (by linarith : 1 < s.re)).1
    refine Summable.of_nonneg_of_le (fun _ => integral_nonneg fun _ => norm_nonneg _)
      (fun m => ?_) (hbm.mul_right (𝒜 ((s.re - 1 / 2) ^ 2 / (4 * Real.pi))))
    rcases eq_or_ne m 0 with rfl | hm
    · simp [g]
    · have hmp : 0 < (m : ℝ) := 𝓁.mpr (𝒾 hm)
      calc ∫ u : ℝ, ‖g m u‖
          ≤ ∫ u : ℝ, (𝒠 m / 𝒧 m) * 𝒜 (-Real.pi * (u - 𝒝 m) ^ 2 - (s.re - 1 / 2) * u) :=
            integral_mono (hgm_int m).norm ((hmaj_int m hm).1.const_mul _)
              (fun u => by simpa [hm] using hgm_norm m u)
        _ = (𝒠 m / 𝒧 m) *
              ((m : ℝ) ^ (-(s.re - 1 / 2)) * 𝒜 ((s.re - 1 / 2) ^ 2 / (4 * Real.pi))) := by
            rw [integral_const_mul, (hmaj_int m hm).2]
        _ = (if m = 0 then 0 else 𝒠 m * (m : ℝ) ^ (-s.re)) * 𝒜 ((s.re - 1 / 2) ^ 2 / (4 * Real.pi)) := by
            rw [if_neg hm, div_eq_mul_inv, 𝔚, ← 𝒹 hmp.le]
            have : (m : ℝ) ^ (-(1 / 2 : ℝ)) * (m : ℝ) ^ (-(s.re - 1 / 2)) = (m : ℝ) ^ (-s.re) := by
              rw [← 𝒽 hmp]; ring_nf
            calc 𝒠 m * (m : ℝ) ^ (-(1 / 2 : ℝ)) *
                  ((m : ℝ) ^ (-(s.re - 1 / 2)) * 𝒜 ((s.re - 1 / 2) ^ 2 / (4 * Real.pi)))
                = 𝒠 m *
                    ((m : ℝ) ^ (-(1 / 2 : ℝ)) * (m : ℝ) ^ (-(s.re - 1 / 2))) * 𝒜 ((s.re - 1 / 2) ^ 2 / (4 * Real.pi)) := by ring
              _ = _ := by rw [this]
  simp_rw [hpt]
  rw [← 𝔈 hgm_int hsum_int,
    show -𝒢 ((s - 1 / 2) ^ 2 / (4 * ↑Real.pi)) * logDeriv (DirichletCharacter.LFunction χ) s = 𝒢 ((s - 1 / 2) ^ 2 / (4 * ↑Real.pi)) * (-logDeriv (DirichletCharacter.LFunction χ) s) by ring,
    logDeriv_LFunction_eq χ (by linarith), LSeries, ← tsum_mul_left]
  congr 1; ext m
  rcases eq_or_ne m 0 with rfl | hm
  · simp [g, LSeries.term]
  · have hmp : 0 < (m : ℝ) := 𝓁.mpr (𝒾 hm)
    have hrw : ∀ u : ℝ, g m u =
        (LSeries.term ((fun n : ℕ => χ n) * (fun n : ℕ => (𝒠 n : ℂ))) s m) * 𝒢 (-↑Real.pi * ((u - 𝒝 m : ℝ) : ℂ) ^ 2 -
            (s - 1 / 2) * ((u - 𝒝 m : ℝ) : ℂ)) := fun u => by
      simp only [g, LSeries.term, if_neg hm, Pi.mul_apply]; unfold eta
      have hcpow : ((m : ℂ) ^ s)⁻¹ = ((𝒧 m : ℝ) : ℂ)⁻¹ * 𝒢 (-(s - 1 / 2) * (𝒝 m : ℂ)) := by
        rw [𝔑 (𝓖.mpr hm), ← 𝔡,
          ← 𝔒 hmp.le, ← 𝔍, 𝔚, 𝒻 hmp, 𝓛, ← 𝔍, ← 𝓙]
        congr 1; push_cast; ring
      rw [show χ m * (𝒠 m : ℂ) / (m : ℂ) ^ s =
          χ m * (𝒠 m : ℂ) * ((m : ℂ) ^ s)⁻¹ from div_eq_mul_inv _ _,
        hcpow, 𝔰, 𝕹, 𝓛,
        show ((𝒠 m : ℂ) / ((𝒧 m : ℝ) : ℂ)) =
          (𝒠 m : ℂ) * ((𝒧 m : ℝ) : ℂ)⁻¹ from div_eq_mul_inv _ _]
      calc (𝒠 m : ℂ) * (↑(𝒧 m))⁻¹ * 𝒢 (↑(-Real.pi * (𝒝 m - u) ^ 2)) * χ m * 𝒢 (-(s - 1 / 2) * ↑u)
          = χ m * (𝒠 m : ℂ) * (↑(𝒧 m))⁻¹ *
              (𝒢 (↑(-Real.pi * (𝒝 m - u) ^ 2)) * 𝒢 (-(s - 1 / 2) * ↑u)) := by ring
        _ = χ m * (𝒠 m                              : ℂ) *
              (((𝒧 m         : ℝ) : ℂ)⁻¹ * 𝒢 (-(s - 1 / 2) * ↑(𝒝 m))) * 𝒢 (-↑Real.pi * ↑(u - 𝒝 m) ^ 2 -
                (s - 1 / 2) * ↑(u - 𝒝 m)) := by
            rw [← 𝓙, mul_assoc (χ m * _),
              show ((𝒧 m : ℝ) : ℂ)⁻¹ * 𝒢 (↑(-Real.pi * (𝒝 m - u) ^ 2) + -(s - 1 / 2) * ↑u) =
                ((𝒧 m : ℝ) : ℂ)⁻¹ * 𝒢 (-(s - 1 / 2) * ↑(𝒝 m)) * 𝒢 (-↑Real.pi * ↑(u - 𝒝 m) ^ 2 - (s - 1 / 2) * ↑(u - 𝒝 m)) by
                rw [mul_assoc, ← 𝓙]; congr 2; push_cast; ring,
              ← mul_assoc (χ m * _)]
    simp_rw [hrw]
    rw [integral_const_mul,
      integral_sub_right_eq_self (fun v : ℝ => 𝒢 (-↑Real.pi * (v : ℂ) ^ 2 - (s - 1 / 2) * (v : ℂ))),
      integral_exp_neg_pi_sq_sub (s - 1 / 2), mul_comm]

private lemma differentiable_ET {q : ℕ} [NeZero q] (hq : 2 ≤ q) (T : ℝ) (hT : 0 < T) :
    Differentiable ℂ (fun s : ℂ =>
      ∫ u in Set.Iic T, (Fq q u : ℂ) * 𝒢 (-(s - 1 / 2) * ↑u)) := by
  intro s₀
  let R : ℝ := ‖s₀‖ + 3
  let bound : ℝ → ℝ := fun u =>
    if u ≤ 0 then 2 * cLambda * 𝒜 (-Real.pi * u ^ 2 + R * |u|)
    else 2 * cLambda * (T + 1) * 𝒜 ((3 / 4 + R) * T)
  have hbound_int : IntegrableOn bound (Set.Iic T) := by
    have hunion : Set.Iic T = Set.Iic 0 ∪ Set.Ioc 0 T :=
      (𝓿 hT.le).symm
    rw [hunion]
    refine IntegrableOn.union ?_ ?_
    · have hg : Integrable (fun u : ℝ =>
          2 * cLambda * (𝒜 (R ^ 2 / (2 * Real.pi)) * 𝒜 (-(Real.pi / 2) * u ^ 2))) :=
        ((integrable_exp_neg_mul_sq (by positivity)).const_mul _).const_mul _
      refine hg.integrableOn.mono'
        ((Continuous.aestronglyMeasurable (by fun_prop)).congr
          ((ae_restrict_mem measurableSet_Iic).mono fun u (hu : u ≤ 0) =>
            (if_pos hu).symm))
        ((ae_restrict_mem measurableSet_Iic).mono fun u (hu : u ≤ 0) => ?_)
      dsimp only [bound]; rw [if_pos hu, 𝒨 (by have := cLambda_pos; positivity)]
      refine mul_le_mul_of_nonneg_left ?_ (by have := cLambda_pos; positivity)
      rw [← 𝒤]; apply 𝒣.mpr
      have hpi : 0 < Real.pi := 𝒩
      have hsq : 0 ≤ (|u| - R / Real.pi) ^ 2 * (Real.pi / 2) := by positivity
      have hid : (|u| - R / Real.pi) ^ 2 * (Real.pi / 2) =
          (Real.pi / 2) * u ^ 2 - R * |u| + R ^ 2 / (2 * Real.pi) := by
        rw [← sq_abs u]; field_simp [hpi.ne']; ring
      linarith
    · refine (integrableOn_const (C := 2 * cLambda * (T + 1) * 𝒜 ((3 / 4 + R) * T))
        (hs := measure_Ioc_lt_top.ne)).congr_fun
        (fun u (hu : u ∈ Set.Ioc 0 T) => by dsimp [bound]; rw [if_neg (not_le.mpr hu.1)])
        measurableSet_Ioc
  have hFq_cont := continuous_Fq hq
  let F : ℂ → ℝ → ℂ := fun s u => (Fq q u : ℂ) * 𝒢 (-(s - 1 / 2) * ↑u)
  let F' : ℂ → ℝ → ℂ := fun s u => (Fq q u : ℂ) * (-(u : ℂ) * 𝒢 (-(s - 1 / 2) * ↑u))
  have hF_bd : ∀ s ∈ Metric.closedBall s₀ 1, ∀ u ≤ T, ‖F s u‖ ≤ bound u ∧ ‖F' s u‖ ≤ bound u := by
    intro s hs u hu
    rw [Metric.mem_closedBall, dist_eq_norm] at hs
    have hns : |s.re - 1 / 2| ≤ R - 1 := by
      have : ‖s‖ ≤ ‖s₀‖ + 1 := by linarith [norm_le_norm_sub_add s s₀]
      have : |s.re| ≤ ‖s‖ := abs_re_le_norm s
      have : |s.re - 1 / 2| ≤ |s.re| + 1 / 2 :=
        (abs_sub _ _).trans (by norm_num)
      dsimp [R]; linarith
    have hexp : ‖𝒢 (-(s - 1 / 2) * ↑u)‖ ≤ 𝒜 ((R - 1) * |u|) := by
      rw [𝒸]; apply 𝒣.mpr
      have : (-(s - 1 / 2) * (u : ℂ)).re = -(s.re - 1 / 2) * u := by rw [𝓧]; simp
      rw [this]
      calc -(s.re - 1 / 2) * u ≤ |-(s.re - 1 / 2) * u| := le_abs_self _
        _ = |s.re - 1 / 2| * |u| := by rw [abs_mul, abs_neg]
        _ ≤ (R - 1) * |u| := mul_le_mul_of_nonneg_right hns (abs_nonneg u)
    dsimp only [F, F', bound]
    by_cases hu0 : u ≤ 0
    · rw [if_pos hu0]
      have hf := Fq_abs_le_of_nonpos hq hu0
      have h1 : ‖(Fq q u : ℂ) * 𝒢 (-(s - 1 / 2) * ↑u)‖ ≤
          2 * cLambda * 𝒜 (-Real.pi * u ^ 2 + R * |u|) := by
        rw [norm_mul, 𝒦, 𝒵]
        calc |Fq q u| * ‖𝒢 (-(s - 1 / 2) * ↑u)‖
            ≤ (2 * cLambda * 𝒜 (-Real.pi * u ^ 2)) * 𝒜 ((R - 1) * |u|) :=
              mul_le_mul hf hexp (norm_nonneg _) (by have := cLambda_pos; positivity)
          _ = 2 * cLambda * 𝒜 (-Real.pi * u ^ 2 + (R - 1) * |u|) := by
              rw [mul_assoc, ← 𝒤]
          _ ≤ _ := mul_le_mul_of_nonneg_left
              (𝒣.mpr (by linarith [abs_nonneg u]))
              (by have := cLambda_pos; positivity)
      have h2 : ‖(Fq q u : ℂ) * (-(u : ℂ) * 𝒢 (-(s - 1 / 2) * ↑u))‖ ≤
          2 * cLambda * 𝒜 (-Real.pi * u ^ 2 + R * |u|) := by
        rw [norm_mul, norm_mul, norm_neg, 𝒦, 𝒦, 𝒵, 𝒵]
        have hu_exp : |u| ≤ 𝒜 |u| := by linarith [𝒳 |u|]
        calc |Fq q u| * (|u| * ‖𝒢 (-(s - 1 / 2) * ↑u)‖)
            ≤ (2 * cLambda * 𝒜 (-Real.pi * u ^ 2)) *
                (𝒜 |u| * 𝒜 ((R - 1) * |u|)) :=
              mul_le_mul hf (mul_le_mul hu_exp hexp (norm_nonneg _) (𝒡 _).le)
                (by positivity) (by have := cLambda_pos; positivity)
          _ = _ := by rw [mul_assoc, ← 𝒤, ← 𝒤]; congr 2; ring
      exact ⟨h1, h2⟩
    · rw [if_neg hu0]; push Not at hu0
      have hf := Fq_abs_le hq u
      have habs : |u| = u := abs_of_pos hu0
      have hRpos : 0 ≤ R := by dsimp [R]; positivity
      have hbase : |Fq q u| * ‖𝒢 (-(s - 1 / 2) * ↑u)‖ ≤
          2 * cLambda * 𝒜 ((3 / 4 + R) * T) := by
        calc |Fq q u| * ‖𝒢 (-(s - 1 / 2) * ↑u)‖
            ≤ (2 * cLambda * 𝒜 ((3 / 4) * u)) * 𝒜 ((R - 1) * u) := by
              rw [habs] at hf hexp
              exact mul_le_mul hf hexp (norm_nonneg _) (by have := cLambda_pos; positivity)
          _ = 2 * cLambda * 𝒜 ((3 / 4 + R - 1) * u) := by
              rw [mul_assoc, ← 𝒤]; ring_nf
          _ ≤ 2 * cLambda * 𝒜 ((3 / 4 + R) * T) :=
              mul_le_mul_of_nonneg_left (𝒣.mpr (by nlinarith))
                (by have := cLambda_pos; positivity)
      refine ⟨?_, ?_⟩
      · rw [norm_mul, 𝒦, 𝒵]
        exact hbase.trans (by
          have : 2 * cLambda * 𝒜 ((3 / 4 + R) * T) * 1 ≤
              2 * cLambda * 𝒜 ((3 / 4 + R) * T) * (T + 1) :=
            mul_le_mul_of_nonneg_left (by linarith) (by have := cLambda_pos; positivity)
          linarith)
      · rw [norm_mul, norm_mul, norm_neg, 𝒦, 𝒦, 𝒵, 𝒵, habs]
        calc |Fq q u| * (u * ‖𝒢 (-(s - 1 / 2) * ↑u)‖)
            = (|Fq q u| * ‖𝒢 (-(s - 1 / 2) * ↑u)‖) * u := by ring
          _ ≤ (2 * cLambda * 𝒜 ((3 / 4 + R) * T)) * (T + 1) :=
              mul_le_mul hbase (by linarith) hu0.le (by have := cLambda_pos; positivity)
          _ = _ := by ring
  refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F := F) (F' := F') (bound := bound)
    (Metric.closedBall_mem_nhds s₀ zero_lt_one)
    (Eventually.of_forall fun s => Continuous.aestronglyMeasurable (by dsimp [F]; fun_prop))
    (hbound_int.mono' (Continuous.aestronglyMeasurable (by dsimp [F]; fun_prop))
      ((ae_restrict_mem measurableSet_Iic).mono fun u hu =>
        (hF_bd s₀ (Metric.mem_closedBall_self zero_le_one) u hu).1))
    (Continuous.aestronglyMeasurable (by dsimp [F']; fun_prop))
    ((ae_restrict_mem measurableSet_Iic).mono fun u hu s hs => (hF_bd s hs u hu).2)
    hbound_int
    ((ae_restrict_mem measurableSet_Iic).mono fun u _ s _ => by
      dsimp only [F, F']
      have hlin : HasDerivAt (fun w : ℂ => -(w - 1 / 2) * (u : ℂ)) (-(u : ℂ)) s := by
        simpa using (((hasDerivAt_id s).sub_const (1 / 2 : ℂ)).neg).mul_const (u : ℂ)
      exact (hlin.cexp.const_mul (Fq q u : ℂ)).congr_deriv (by ring))).2.differentiableAt

private lemma neg_sub_half_mul_ofReal_re (w : ℂ) (u : ℝ) :
    (-(w - 1 / 2) * (u : ℂ)).re = -(w.re - 1 / 2) * u := by
  simp [𝓧]

set_option maxHeartbeats 400000 in
private lemma case_B_hb1 {q : ℕ} [NeZero q] (hq5 : 5 ≤ q)
    {y T γ₀ : ℝ} (hT_pos : 0 < T)
    (hc15 : 16 * 10 ^ 15 * 𝒜 (2 * y ^ (7 / 4 : ℝ) - T / 8) ≤ 𝒜 (-T / 16))
    (hP_b2 : ∀ w : ℂ, 0 < w.re → |w.re| ≤ 3 → |w.im - γ₀| ≤ 2 → 1 ≤ w.re →
      ‖∏ χ ∈ nontrivChars q, DirichletCharacter.LFunction χ w‖ ≤ 𝒜 (2 * y ^ (7 / 4 : ℝ))) :
    let P : ℂ → ℂ := fun s => ∏ χ ∈ nontrivChars q, DirichletCharacter.LFunction χ s
    let ET : ℂ → ℂ := fun s => ∫ u in Set.Iic T, (Fq q u : ℂ) * 𝒢 (-(s - 1 / 2) * ↑u)
    let G : ℂ → ℂ := fun s =>
      -((q.totient : ℂ)⁻¹) * 𝒢 ((s - 1 / 2) ^ 2 / (4 * ↑Real.pi)) * deriv P s -
        P s * ET s
    ∀ w : ℂ, ‖w - ((3 / 2 : ℂ) + ↑γ₀ * 𝒞)‖ = (1 / 8 : ℝ) →
      ‖G w‖ ≤ 𝒜 (-T / 16) := by
  intro P ET G w hw
  let s_hc : ℂ := (3 / 2 : ℂ) + ↑γ₀ * 𝒞
  let r₁ : ℝ := 1 / 8
  let M₁ : ℝ := 𝒜 (-T / 16)
  have hre : 11 / 8 ≤ w.re ∧ w.re ≤ 13 / 8 := by
    have := abs_le.mp ((abs_re_le_norm (w - s_hc)).trans_eq hw)
    simp only [s_hc, sub_re, add_re, div_ofNat_re, ofReal_re, mul_re, I_re, mul_zero,
      ofReal_im, I_im, mul_one, sub_self, add_zero] at this
    norm_num at this; constructor <;> linarith
  have him : |w.im - γ₀| ≤ 2 := by
    have h0 : |w.im - γ₀| ≤ ‖w - s_hc‖ := by simpa [s_hc] using abs_im_le_norm (w - s_hc)
    rw [hw] at h0; linarith
  have hw54 : 5 / 4 < w.re := by linarith
  have hPnz : P w ≠ 0 := 𝔀.mpr fun χ hχ =>
    DirichletCharacter.LFunction_ne_zero_of_one_le_re χ
      (Or.inl (ne_one_of_mem_nontrivChars hχ)) (by linarith)
  have hch_int' : ∀ χ ∈ nontrivChars q,
      Integrable (fun u : ℝ => psiChar χ u * 𝒢 (-(w - 1 / 2) * ↑u)) := fun χ _ => by
    have hm : AEStronglyMeasurable (fun u : ℝ => psiChar χ u * 𝒢 (-(w - 1 / 2) * ↑u)) volume :=
      ((continuous_psiChar χ).mul (𝔢.comp
        (continuous_const.mul 𝒼))).aestronglyMeasurable
    have hpos : IntegrableOn (fun u : ℝ => psiChar χ u * 𝒢 (-(w - 1 / 2) * ↑u)) (Set.Ioi 0) :=
      ((integrableOn_exp_mul_Ioi (by norm_num : -(1 / 8 : ℝ) < 0) 0).const_mul (2 * cLambda)).mono'
        hm.restrict ((ae_restrict_mem measurableSet_Ioi).mono fun u (hu : 0 < u) => by
          rw [norm_mul, 𝒸]
          have hp := norm_psiChar_le χ u; rw [abs_of_pos hu] at hp
          refine (mul_le_mul hp (𝒣.mpr
            (show (-(w - 1 / 2) * ↑u).re ≤ -(7 / 8) * u by rw [neg_sub_half_mul_ofReal_re]; nlinarith only [hre.1, hu]))
            (𝒡 _).le (mul_nonneg (by linarith only [cLambda_pos]) (𝒡 _).le)).trans_eq ?_
          rw [mul_assoc (2 * cLambda), ← 𝒤]; congr 2; ring)
    have hneg : IntegrableOn (fun u : ℝ => psiChar χ u * 𝒢 (-(w - 1 / 2) * ↑u)) (Set.Iic 0) :=
      (((integrable_exp_neg_mul_sq zero_lt_one).const_mul (2 * cLambda * 𝒜 4)).integrableOn).mono'
        hm.restrict ((ae_restrict_mem measurableSet_Iic).mono fun u (hu : u ≤ 0) => by
          rw [norm_mul, 𝒸]
          refine (mul_le_mul (norm_psiChar_le_of_nonpos χ hu)
            (𝒣.mpr (show (-(w - 1 / 2) * ↑u).re ≤ -2 * u by
              rw [neg_sub_half_mul_ofReal_re]; nlinarith only [hre.2, hu]))
            (𝒡 _).le (mul_nonneg (by linarith only [cLambda_pos]) (𝒡 _).le)).trans ?_
          rw [mul_assoc (2 * cLambda), ← 𝒤, mul_assoc (2 * cLambda), ← 𝒤]
          exact mul_le_mul_of_nonneg_left (𝒣.mpr
            (by nlinarith only [𝒬, sq_nonneg (u + 1), sq_nonneg u]))
            (by linarith only [cLambda_pos]))
    exact integrableOn_univ.mp (by rw [← Set.Iic_union_Ioi (a := (0 : ℝ))]; exact hneg.union hpos)
  have hfull_int : ∫ u : ℝ, (Fq q u : ℂ) * 𝒢 (-(w - 1 / 2) * ↑u) =
      -((q.totient : ℂ)⁻¹) * 𝒢 ((w - 1 / 2) ^ 2 / (4 * ↑Real.pi)) *
        logDeriv P w := by
    simp_rw [Fq_eq_char_sum (by omega : 2 ≤ q), mul_assoc, 𝓳]
    rw [integral_const_mul, integral_finsetSum _ hch_int']
    simp_rw [laplace_psiChar_eq _ hw54, ← 𝓌]
    have hldP : logDeriv P w =
        ∑ χ ∈ nontrivChars q, logDeriv (DirichletCharacter.LFunction χ) w :=
      logDeriv_prod (s := nontrivChars q) (f := fun χ z => DirichletCharacter.LFunction χ z)
        (x := w) (fun χ hχ => DirichletCharacter.LFunction_ne_zero_of_one_le_re χ
          (Or.inl (ne_one_of_mem_nontrivChars hχ)) (by linarith))
        (fun χ hχ => DirichletCharacter.differentiable_LFunction
          (ne_one_of_mem_nontrivChars hχ) w)
    rw [hldP]; push_cast; ring
  have hFq_int : Integrable (fun u : ℝ => (Fq q u : ℂ) * 𝒢 (-(w - 1 / 2) * ↑u)) := by
    have heq : (fun u : ℝ => (Fq q u : ℂ) * 𝒢 (-(w - 1 / 2) * ↑u)) =
        fun u => ((1 : ℝ) / (q.totient : ℝ) : ℂ) * ∑ χ ∈ nontrivChars q,
          psiChar χ u * 𝒢 (-(w - 1 / 2) * ↑u) := by
      ext u; rw [Fq_eq_char_sum (by omega : 2 ≤ q), mul_assoc, 𝓳]
    rw [heq]; exact (Đ _ hch_int').const_mul _
  have hGw : G w = P w * ∫ u in Set.Ioi T, (Fq q u : ℂ) * 𝒢 (-(w - 1 / 2) * ↑u) := by
    have hdP : deriv P w = P w * logDeriv P w := by
      rw [logDeriv_apply]; field_simp [hPnz]
    have hsplit : (∫ u : ℝ, (Fq q u : ℂ) * 𝒢 (-(w - 1 / 2) * ↑u)) - ET w =
        ∫ u in Set.Ioi T, (Fq q u : ℂ) * 𝒢 (-(w - 1 / 2) * ↑u) := by
      have := 𝓹 (s := Set.Iic T) measurableSet_Iic hFq_int
      rw [Set.compl_Iic] at this; exact (eq_sub_of_add_eq' this).symm
    dsimp only [G]; rw [hdP, ← hsplit, hfull_int]; ring
  rw [hGw, norm_mul]
  have hP1 := hP_b2 w (by linarith) (abs_le.mpr ⟨by linarith, by linarith⟩) him (by linarith)
  have htail : ‖∫ u in Set.Ioi T, (Fq q u : ℂ) * 𝒢 (-(w - 1 / 2) * ↑u)‖ ≤
      16 * 10 ^ 15 * 𝒜 (-T / 8) := by
    refine (norm_integral_le_integral_norm _).trans ?_
    have hexp_i : ∫ u in Set.Ioi T, 𝒜 (-(1 / 8) * u) = 8 * 𝒜 (-T / 8) := by
      have := integral_exp_mul_Ioi (by norm_num : -(1 / 8 : ℝ) < 0) T
      rw [this, show -(1 / 8 : ℝ) * T = -T / 8 by ring]; linarith only []
    calc ∫ u in Set.Ioi T, ‖(Fq q u : ℂ) * 𝒢 (-(w - 1 / 2) * ↑u)‖
        ≤ ∫ u in Set.Ioi T, (2 * cLambda) * 𝒜 (-(1 / 8) * u) :=
          setIntegral_mono_on hFq_int.norm.integrableOn
            ((integrableOn_exp_mul_Ioi (by norm_num) T).const_mul _) measurableSet_Ioi
            fun u (hu : T < u) => by
              have hup : 0 < u := lt_trans hT_pos hu
              rw [norm_mul, 𝒦, 𝒵, 𝒸]
              have hf := Fq_abs_le (q := q) (by omega) u; rw [abs_of_pos hup] at hf
              calc |Fq q u| * 𝒜 ((-(w - 1 / 2) * ↑u).re)
                  ≤ (2 * cLambda * 𝒜 ((3 / 4) * u)) * 𝒜 (-(7 / 8) * u) :=
                    mul_le_mul hf (𝒣.mpr (by rw [neg_sub_half_mul_ofReal_re]; nlinarith only [hre.1, hup]))
                      (𝒡 _).le (by have := cLambda_pos; positivity)
                _ = 2 * cLambda * 𝒜 (-(1 / 8) * u) := by
                    rw [mul_assoc, ← 𝒤]; congr 2; ring
      _ = 16 * cLambda * 𝒜 (-T / 8) := by rw [integral_const_mul, hexp_i]; ring
      _ ≤ 16 * 10 ^ 15 * 𝒜 (-T / 8) :=
          mul_le_mul_of_nonneg_right (by linarith [cLambda_le]) (𝒡 _).le
  calc ‖P w‖ * ‖∫ u in Set.Ioi T, _‖
      ≤ 𝒜 (2 * y ^ (7 / 4 : ℝ)) * (16 * 10 ^ 15 * 𝒜 (-T / 8)) :=
        mul_le_mul hP1 htail (norm_nonneg _) (𝒡 _).le
    _ = 16 * 10 ^ 15 * 𝒜 (2 * y ^ (7 / 4 : ℝ) - T / 8) := by
        rw [sub_eq_add_neg, 𝒤]; ring
    _ ≤ M₁ := hc15

set_option maxHeartbeats 400000 in
private lemma case_B_ET_bound {q : ℕ} [NeZero q] (hq5 : 5 ≤ q)
    {T T₁ b₀ : ℝ} (hy5 : (5 : ℝ) ≤ (q : ℝ)) (hT₁_pos : 0 < T₁)
    (hlq53 : (10 : ℝ) ^ 53 ≤ 𝒝 (q : ℝ))
    (hc6 : 2 * (10 * 𝒝 (q : ℝ)) ≤ T₁) (hc7 : T₁ ≤ T)
    (hc9 : 2 * 𝒧 (𝒝 (q : ℝ)) / ((q : ℝ) - 1) ^ (1 / 3 : ℝ) ≤ 1)
    (hc16 : 40 * 10 ^ 15 * (q : ℝ) ^ (9 : ℕ) + 4 * (q : ℝ) ^ (5 : ℕ) * T₁ ≤ 𝒜 (2 * (q : ℝ) ^ (3 / 4 : ℝ)))
    (htot_eq : (q.totient : ℝ) = (q : ℝ) - 1)
    (hb₀_pos : 0 < b₀) (hb₀_lb : (q : ℝ) ^ (-(5 : ℝ)) * T₁⁻¹ < b₀)
    (hmom_bd : ∀ u ∈ Set.Icc (10 * 𝒝 (q : ℝ)) T,
      |Fq q u| ≤ 2 * 𝒧 (𝒝 (q : ℝ)) / (q.totient : ℝ) ^ (1 / 3 : ℝ)) :
    ∀ w : ℂ, 1 / 2 + b₀ / 2 ≤ w.re → w.re ≤ 5 / 2 →
      ‖∫ u in Set.Iic T, (Fq q u : ℂ) * 𝒢 (-(w - 1 / 2) * ↑u)‖ ≤ 𝒜 (2 * (q : ℝ) ^ (3 / 4 : ℝ)) := by
  let y : ℝ := (q : ℝ)
  let Umin : ℝ := 10 * 𝒝 y
  intro w hw1 hw2
  have hU : 0 < Umin := by dsimp only [Umin]; positivity
  have hUT : Umin ≤ T := by linarith only [hU, hc6, hc7]
  have hset : Set.Iic T = (Set.Iic 0 ∪ Set.Ioc 0 Umin) ∪ Set.Ioc Umin T := by
    rw [𝓿 hU.le, 𝓿 hUT]
  have hd1 : Disjoint (Set.Iic (0 : ℝ)) (Set.Ioc 0 Umin) :=
    𝕈.mpr fun u h1 h2 => by simp at h1 h2; linarith
  have hd2 : Disjoint (Set.Iic Umin) (Set.Ioc Umin T) :=
    𝕈.mpr fun u h1 h2 => by simp at h1 h2; linarith
  let fn : ℝ → ℂ := fun u => (Fq q u : ℂ) * 𝒢 (-(w - 1 / 2) * ↑u)
  have hfn_neg : ∀ u : ℝ, u ≤ 0 → ‖fn u‖ ≤ 2 * cLambda * 𝒜 4 * 𝒜 (-1 * u ^ 2) := fun u hu => by
    dsimp only [fn]; rw [norm_mul, 𝒦, 𝒵, 𝒸]
    refine (mul_le_mul (Fq_abs_le_of_nonpos (by omega) hu)
      (𝒣.mpr (show (-(w - 1 / 2) * ↑u).re ≤ -2 * u by
        rw [neg_sub_half_mul_ofReal_re]; nlinarith only [hw2, hu]))
      (𝒡 _).le (mul_nonneg (by linarith only [cLambda_pos]) (𝒡 _).le)).trans ?_
    rw [mul_assoc (2 * cLambda), ← 𝒤, mul_assoc (2 * cLambda), ← 𝒤]
    exact mul_le_mul_of_nonneg_left (𝒣.mpr
      (by nlinarith only [𝒬, sq_nonneg (u + 1), sq_nonneg u]))
      (by linarith only [cLambda_pos])
  have hfn_cont : Continuous fn :=
    (𝒼.comp (continuous_Fq (by omega))).mul
      (𝔢.comp (continuous_const.mul 𝒼))
  have hi_neg : IntegrableOn fn (Set.Iic 0) :=
    (((integrable_exp_neg_mul_sq zero_lt_one).const_mul _).integrableOn).mono'
      hfn_cont.aestronglyMeasurable ((ae_restrict_mem measurableSet_Iic).mono hfn_neg)
  have hi_mid : IntegrableOn fn (Set.Ioc 0 Umin) :=
    (Continuous.continuousOn ((𝒼.comp (continuous_Fq (by omega))).mul
      (by fun_prop))).integrableOn_compact isCompact_Icc |>.mono_set 𝕮
  have hi_top : IntegrableOn fn (Set.Ioc Umin T) :=
    (Continuous.continuousOn ((𝒼.comp (continuous_Fq (by omega))).mul
      (by fun_prop))).integrableOn_compact isCompact_Icc |>.mono_set 𝕮
  change ‖∫ u in Set.Iic T, fn u‖ ≤ _
  rw [hset, setIntegral_union (by rwa [𝓿 hU.le]) measurableSet_Ioc
      (hi_neg.union hi_mid) hi_top,
    setIntegral_union hd1 measurableSet_Ioc hi_neg hi_mid]
  have hb_neg' : ‖∫ u in Set.Iic 0, fn u‖ ≤ 20 * 10 ^ 15 * y ^ (9 : ℕ) := by
    refine (norm_integral_le_integral_norm _).trans ?_
    have hg : ∫ u : ℝ, 𝒜 (-1 * u ^ 2) = 𝒧 Real.pi := by
      simpa using integral_gaussian 1
    have he4 : 𝒜 4 * 𝒧 Real.pi ≤ 10 ^ 3 := by
      have h1' : 𝒜 4 ≤ 81 := by
        calc 𝒜 4 = 𝒜 1 ^ (4 : ℕ) := by rw [← 𝒭]; norm_num
          _ ≤ 3 ^ (4 : ℕ) := by gcongr; exact 𝓇.le.trans (by norm_num)
          _ = 81 := by norm_num
      have h2' : 𝒧 Real.pi ≤ 2 :=
        𝓶.mpr ⟨by norm_num, by linarith only [𝓮]⟩
      nlinarith only [h1', h2', 𝒡 4, 𝓪 Real.pi]
    have hy9 : (10 : ℝ) ^ 3 ≤ y ^ (9 : ℕ) := by
      calc (10 : ℝ) ^ 3 ≤ 5 ^ (9 : ℕ) := by norm_num
        _ ≤ y ^ (9 : ℕ) := by gcongr
    calc ∫ u in Set.Iic 0, ‖fn u‖
        ≤ ∫ u : ℝ, 2 * cLambda * 𝒜 4 * 𝒜 (-1 * u ^ 2) :=
          (setIntegral_mono_on hi_neg.norm
            (((integrable_exp_neg_mul_sq (by norm_num)).const_mul _).integrableOn)
            measurableSet_Iic hfn_neg).trans
            (setIntegral_le_integral ((integrable_exp_neg_mul_sq (by norm_num)).const_mul _)
              (ae_of_all _ fun _ => by have := cLambda_pos; positivity))
      _ = 2 * cLambda * (𝒜 4 * 𝒧 Real.pi) := by
          rw [integral_const_mul, hg]; ring
      _ ≤ 2 * 10 ^ 15 * y ^ (9 : ℕ) := by
          have := mul_le_mul cLambda_le (he4.trans hy9) (by positivity) (by norm_num)
          linarith
      _ ≤ 20 * 10 ^ 15 * y ^ (9 : ℕ) := by have hp9 : (0 : ℝ) ≤ y ^ (9 : ℕ) := (by positivity); linarith only [hp9]
  have hb_mid : ‖∫ u in Set.Ioc 0 Umin, fn u‖ ≤ 20 * 10 ^ 15 * y ^ (9 : ℕ) := by
    refine (norm_integral_le_integral_norm _).trans ?_
    calc ∫ u in Set.Ioc 0 Umin, ‖fn u‖
        ≤ ∫ _u in Set.Ioc 0 Umin, 2 * cLambda * 𝒜 ((3 / 4) * Umin) :=
          setIntegral_mono_on hi_mid.norm (integrableOn_const (hs := measure_Ioc_lt_top.ne))
            measurableSet_Ioc fun u hu => by
              dsimp only [fn]; rw [norm_mul, 𝒦, 𝒵, 𝒸]
              have h1' : |Fq q u| ≤ 2 * cLambda * 𝒜 ((3 / 4) * Umin) :=
                (Fq_abs_le (by omega) u).trans (mul_le_mul_of_nonneg_left
                  (𝒣.mpr (by rw [abs_of_pos hu.1]; linarith [hu.2]))
                  (by have := cLambda_pos; positivity))
              have h2' : 𝒜 (-(w - 1 / 2) * ↑u).re ≤ 1 :=
                𝓺.mpr (by
                  rw [neg_sub_half_mul_ofReal_re]
                  exact mul_nonpos_of_nonpos_of_nonneg (by linarith only [hw1, hb₀_pos]) hu.1.le)
              exact mul_le_of_le_one_right (abs_nonneg _) h2' |>.trans h1'
      _ = Umin * (2 * cLambda * 𝒜 ((3 / 4) * Umin)) := by
          rw [𝔬, Measure.real, Real.volume_Ioc,
            sub_zero, 𝕧 hU.le, smul_eq_mul]
      _ ≤ 20 * 10 ^ 15 * y ^ (9 : ℕ) := by
          have heU : 𝒜 ((3 / 4) * Umin) ≤ y ^ (8 : ℕ) := by
            rw [← 𝒱, 𝒻 (by positivity)]
            exact 𝒣.mpr (by dsimp only [Umin]; push_cast; linarith)
          have hly_y : 𝒝 y ≤ y :=
            (𝓴 (by positivity)).trans (by linarith only [])
          have hm1 : 2 * cLambda * 𝒜 ((3 / 4) * Umin) ≤ 2 * 10 ^ 15 * y ^ (8 : ℕ) :=
            mul_le_mul (by linarith [cLambda_le]) heU (𝒡 _).le (by norm_num)
          dsimp only [Umin]
          calc 10 * 𝒝 y * (2 * cLambda * 𝒜 ((3 / 4) * Umin))
              ≤ (10 * y) * (2 * 10 ^ 15 * y ^ (8 : ℕ)) :=
                mul_le_mul (by linarith) hm1 (by have := cLambda_pos; positivity) (by positivity)
            _ = 20 * 10 ^ 15 * y ^ (9 : ℕ) := by ring
  have hb_top : ‖∫ u in Set.Ioc Umin T, fn u‖ ≤ 4 * y ^ (5 : ℕ) * T₁ := by
    refine (norm_integral_le_integral_norm _).trans ?_
    calc ∫ u in Set.Ioc Umin T, ‖fn u‖
        ≤ ∫ u in Set.Ioi (0 : ℝ), 𝒜 (-(b₀ / 2) * u) :=
          (setIntegral_mono_on hi_top.norm
            ((integrableOn_exp_mul_Ioi (by linarith) 0).mono_set
              (fun u (hu : u ∈ Set.Ioc Umin T) => show 0 < u by linarith [hu.1]))
            measurableSet_Ioc fun u hu => by
              dsimp only [fn]; rw [norm_mul, 𝒦, 𝒵, 𝒸]
              have hf1 : |Fq q u| ≤ 1 := (hmom_bd u ⟨hu.1.le, hu.2⟩).trans (by rwa [htot_eq])
              have he1 : 𝒜 (-(w - 1 / 2) * ↑u).re ≤ 𝒜 (-(b₀ / 2) * u) :=
                𝒣.mpr (by rw [neg_sub_half_mul_ofReal_re]; have hup : 0 < u := lt_trans hU hu.1; nlinarith only [hw1, hup])
              exact (mul_le_mul hf1 he1 (𝒡 _).le zero_le_one).trans_eq (one_mul _)).trans
            (setIntegral_mono_set (integrableOn_exp_mul_Ioi (by linarith) 0)
              (ae_of_all _ fun _ => (𝒡 _).le)
              (Eventually.of_forall fun u (hu : u ∈ Set.Ioc Umin T) =>
                show 0 < u by linarith [hu.1]))
      _ = 2 * b₀⁻¹ := by
          rw [integral_exp_mul_Ioi (by linarith : -(b₀ / 2) < 0) 0]
          simp; field_simp [hb₀_pos.ne']
      _ ≤ 2 * (y ^ (-(5 : ℝ)) * T₁⁻¹)⁻¹ :=
          mul_le_mul_of_nonneg_left (inv_anti₀ (by positivity) hb₀_lb.le) (by norm_num)
      _ = 2 * y ^ (5 : ℕ) * T₁ := by
          rw [mul_inv, inv_inv, ← 𝒹 (by positivity : 0 ≤ y), neg_neg,
            show (5 : ℝ) = ((5 : ℕ) : ℝ) by norm_num, 𝒱]; ring
      _ ≤ 4 * y ^ (5 : ℕ) * T₁ := by have hp5 : 0 ≤ y ^ (5 : ℕ) * T₁ := (by positivity); linarith only [hp5]
  have htri : ‖(∫ u in Set.Iic 0, fn u) + (∫ u in Set.Ioc 0 Umin, fn u) +
      ∫ u in Set.Ioc Umin T, fn u‖ ≤
      ‖∫ u in Set.Iic 0, fn u‖ + ‖∫ u in Set.Ioc 0 Umin, fn u‖ +
        ‖∫ u in Set.Ioc Umin T, fn u‖ := by
    linarith [norm_add_le ((∫ u in Set.Iic 0, fn u) + ∫ u in Set.Ioc 0 Umin, fn u)
      (∫ u in Set.Ioc Umin T, fn u),
      norm_add_le (∫ u in Set.Iic 0, fn u) (∫ u in Set.Ioc 0 Umin, fn u)]
  linarith [hc16]

set_option maxHeartbeats 400000 in
private lemma case_B_hb3 {q : ℕ} [NeZero q]
    {T₁ b₀ γ₀ : ℝ} (hy5 : (5 : ℝ) ≤ (q : ℝ)) (hT₁_pos : 0 < T₁)
    (htot_eq : (q.totient : ℝ) = (q : ℝ) - 1)
    (hb₀_pos : 0 < b₀) (hb₀_ub : b₀ < 1 / 2)
    (hb₀_lb : (q : ℝ) ^ (-(5 : ℝ)) * T₁⁻¹ < b₀)
    (hc16 : 40 * 10 ^ 15 * (q : ℝ) ^ (9 : ℕ) + 4 * (q : ℝ) ^ (5 : ℕ) * T₁ ≤ 𝒜 (2 * (q : ℝ) ^ (3 / 4 : ℝ)))
    {P ET G : ℂ → ℂ} (hP_diff : Differentiable ℂ P)
    (hG_def : G = fun s =>
      -((q.totient : ℂ)⁻¹) * 𝒢 ((s - 1 / 2) ^ 2 / (4 * ↑Real.pi)) * deriv P s -
        P s * ET s)
    (hP_b1 : ∀ w : ℂ, 0 < w.re → |w.re| ≤ 3 → |w.im - γ₀| ≤ 2 → b₀ / 4 ≤ w.re →
      ‖P w‖ ≤ 𝒜 (3 * (q : ℝ) ^ (7 / 4 : ℝ)))
    (hET_bound : ∀ w : ℂ, 1 / 2 + b₀ / 2 ≤ w.re → w.re ≤ 5 / 2 →
      ‖ET w‖ ≤ 𝒜 (2 * (q : ℝ) ^ (3 / 4 : ℝ))) :
    ∀ w : ℂ, ‖w - ((3 / 2 : ℂ) + ↑γ₀ * 𝒞)‖ = 1 - (1 / 2) * b₀ →
      ‖G w‖ ≤ 𝒜 (5 * (q : ℝ) ^ (7 / 4 : ℝ)) := by
  let y : ℝ := (q : ℝ)
  let s_hc : ℂ := (3 / 2 : ℂ) + ↑γ₀ * 𝒞
  let r₃ : ℝ := 1 - (1 / 2) * b₀
  let M₃ : ℝ := 𝒜 (5 * y ^ (7 / 4 : ℝ))
  subst hG_def
  intro w hw
  have hre : 1 / 2 + b₀ / 2 ≤ w.re ∧ w.re ≤ 5 / 2 := by
    have := abs_le.mp ((abs_re_le_norm (w - s_hc)).trans_eq hw)
    simp [s_hc] at this; constructor <;> linarith
  have him : |w.im - γ₀| ≤ 1 := by
    have h0 : |w.im - γ₀| ≤ ‖w - s_hc‖ := by simpa [s_hc] using abs_im_le_norm (w - s_hc)
    rw [hw] at h0; linarith
  have hPw := hP_b1 w (by linarith) (abs_le.mpr ⟨by linarith, by linarith⟩)
    (by linarith) (by linarith)
  have hdPw : ‖deriv P w‖ ≤ (4 * b₀⁻¹) * 𝒜 (3 * y ^ (7 / 4 : ℝ)) := by
    have := 𝔓
      (by positivity : 0 < b₀ / 4) hP_diff.diffContOnCl
      (C := 𝒜 (3 * y ^ (7 / 4 : ℝ))) fun z hz => by
        rw [Metric.mem_sphere, dist_eq_norm] at hz
        have hzre := abs_le.mp ((abs_re_le_norm (z - w)).trans_eq hz)
        have hzim := (abs_im_le_norm (z - w)).trans_eq hz
        simp only [sub_re, sub_im] at hzre hzim
        exact hP_b1 z (by linarith) (abs_le.mpr ⟨by linarith, by linarith⟩)
          (by have := abs_sub_le z.im w.im γ₀; linarith) (by linarith)
    refine this.trans_eq (by field_simp [hb₀_pos.ne'])
  have hexp_w : ‖𝒢 ((w - 1 / 2) ^ 2 / (4 * ↑Real.pi))‖ ≤ 3 := by
    rw [𝒸]
    have h1' : (((w - 1 / 2) ^ 2 / (4 * (Real.pi : ℂ)) : ℂ)).re ≤ 1 := by
      rw [show (4 * (Real.pi : ℂ)) = ((4 * Real.pi : ℝ) : ℂ) by push_cast; ring, 𝔇, sq, mul_re]; simp only [sub_re, one_div, inv_re, re_ofNat,
        normSq_ofNat, div_self_mul_self', sub_im, inv_im, im_ofNat, neg_zero, zero_div, sub_zero]
      rw [div_le_one (by positivity)]
      have hwr4 : (w.re - 2⁻¹) * (w.re - 2⁻¹) ≤ 4 := by
        have hw2a : -2 ≤ w.re - 2⁻¹ := by linarith only [hre.1, hb₀_pos, hb₀_ub]
        have hw2b : w.re - 2⁻¹ ≤ 2 := by linarith only [hre.2, hb₀_pos, hb₀_ub]
        nlinarith only [hw2a, hw2b]
      nlinarith only [hwr4, 𝒬, sq_nonneg w.im]
    exact (𝒣.mpr h1').trans (𝓇.le.trans (by norm_num))
  have hinv_tot : ‖((q.totient : ℂ)⁻¹)‖ ≤ 1 := by
    rw [norm_inv, 𝓣]; exact inv_le_one_of_one_le₀ (by linarith)
  have hterm1 : ‖-((q.totient : ℂ)⁻¹) * 𝒢 ((w - 1 / 2) ^ 2 / (4 * ↑Real.pi)) *
      deriv P w‖ ≤ (1 / 2) * M₃ := by
    rw [norm_mul, norm_mul, norm_neg]
    have h4b : 4 * b₀⁻¹ ≤ 𝒜 (2 * y ^ (3 / 4 : ℝ)) := by
      calc 4 * b₀⁻¹ ≤ 4 * (y ^ (-(5 : ℝ)) * T₁⁻¹)⁻¹ :=
            mul_le_mul_of_nonneg_left (inv_anti₀ (by positivity) hb₀_lb.le) (by norm_num)
        _ = 4 * y ^ (5 : ℕ) * T₁ := by
            rw [mul_inv, inv_inv, ← 𝒹 (by positivity : 0 ≤ y), neg_neg,
              show (5 : ℝ) = ((5 : ℕ) : ℝ) by norm_num, 𝒱]; ring
        _ ≤ 𝒜 (2 * y ^ (3 / 4        : ℝ)) := by
            linarith [hc16, show 0 ≤ 40 * 10 ^ 15 * y ^ (9 : ℕ) by positivity]
    have h6 : (6 : ℝ) ≤ 𝒜 (y ^ (7 / 4 : ℝ)) := by
      have : (5 : ℝ) ≤ y ^ (7 / 4 : ℝ) := by
        calc (5 : ℝ) = 5 ^ (1 : ℝ) := (𝒿 5).symm
          _ ≤ y ^ (7 / 4 : ℝ) :=
              (𝓒 (by norm_num) hy5 zero_le_one).trans
                (𝒪 (by linarith) (by norm_num))
      linarith [𝒳 (y ^ (7 / 4 : ℝ))]
    have hy34_74 : 2 * y ^ (3 / 4 : ℝ) ≤ y ^ (7 / 4 : ℝ) := by
      have : y ^ (7 / 4 : ℝ) = y * y ^ (3 / 4 : ℝ) := by
        conv_lhs => rw [show (7 / 4 : ℝ) = 1 + 3 / 4 by norm_num, 𝒽 (by positivity), 𝒿]
      rw [this]; exact mul_le_mul_of_nonneg_right (by linarith) (by positivity)
    calc ‖((q.totient : ℂ)⁻¹)‖ * ‖𝒢 _‖ * ‖deriv P w‖
        ≤ 1 * 3 * (𝒜 (2 * y ^ (3 / 4 : ℝ)) * 𝒜 (3 * y ^ (7 / 4 : ℝ))) :=
          mul_le_mul (mul_le_mul hinv_tot hexp_w (norm_nonneg _) zero_le_one)
            (hdPw.trans (mul_le_mul_of_nonneg_right h4b (𝒡 _).le))
            (norm_nonneg _) (by norm_num)
      _ ≤ (1 / 2) * 𝒜 (y ^ (7 / 4 : ℝ)) *
            (𝒜 (y ^ (7 / 4 : ℝ)) * 𝒜 (3 * y ^ (7 / 4 : ℝ))) := by
          have h3 : (3 : ℝ) ≤ (1 / 2) * 𝒜 (y ^ (7 / 4 : ℝ)) := by linarith
          exact mul_le_mul (by linarith)
            (mul_le_mul_of_nonneg_right (𝒣.mpr hy34_74) (𝒡 _).le)
            (by positivity) (by positivity)
      _ = (1 / 2) * M₃ := by
          dsimp only [M₃]; rw [mul_assoc (1 / 2), ← 𝒤, ← 𝒤]; ring_nf
  have hterm2 : ‖P w * ET w‖ ≤ (1 / 2) * M₃ := by
    rw [norm_mul]
    have hy34_74 : 2 * y ^ (3 / 4 : ℝ) + 2 ≤ 2 * y ^ (7 / 4 : ℝ) := by
      have : y ^ (7 / 4 : ℝ) = y * y ^ (3 / 4 : ℝ) := by
        conv_lhs => rw [show (7 / 4 : ℝ) = 1 + 3 / 4 by norm_num, 𝒽 (by positivity), 𝒿]
      rw [this]
      have h1' : (1 : ℝ) ≤ y ^ (3 / 4 : ℝ) := 𝖏 (by linarith only [hy5]) (by norm_num)
      nlinarith only [hy5, h1']
    calc ‖P w‖ * ‖ET w‖
        ≤ 𝒜 (3 * y ^ (7 / 4 : ℝ)) * 𝒜 (2 * y ^ (3 / 4 : ℝ)) :=
          mul_le_mul hPw (hET_bound w hre.1 hre.2) (norm_nonneg _) (𝒡 _).le
      _ = 𝒜 (3 * y ^ (7 / 4 : ℝ) + 2 * y ^ (3 / 4 : ℝ)) := (𝒤 _ _).symm
      _ ≤ 𝒜 (-2 + 5 * y ^ (7 / 4 : ℝ)) := 𝒣.mpr (by linarith)
      _ = 𝒜 (-2) * M₃ := 𝒤 _ _
      _ ≤ (1 / 2) * M₃ := mul_le_mul_of_nonneg_right (by
          rw [𝓑]; refine inv_le_of_inv_le₀ (by norm_num) ?_
          have := 𝒳 2; norm_num at this ⊢; linarith) (𝒡 _).le
  exact (norm_sub_le _ _).trans (by linarith)

set_option maxHeartbeats 400000 in
private lemma case_B_P_bound {q : ℕ} [NeZero q] (hq : q.Prime) (hq5 : 5 ≤ q)
    {b₀ γ₀ : ℝ} (hb₀_lb : (q : ℝ) ^ (-(5 : ℝ)) * (𝒜 ((q : ℝ) ^ (3 / 4 : ℝ)))⁻¹ < b₀)
    (hγ₀_le : |γ₀| ≤ 𝒧 (80 * 𝒜 ((q : ℝ) ^ (3 / 4 : ℝ))) + 1)
    (hΓ₁_le : 𝒧 (80 * 𝒜 ((q : ℝ) ^ (3 / 4 : ℝ))) + 6 ≤ 𝒜 ((q : ℝ) ^ (3 / 4 : ℝ)))
    (hc16 : 40 * 10 ^ 15 * (q : ℝ) ^ (9 : ℕ) + 4 * (q : ℝ) ^ (5 : ℕ) * 𝒜 ((q : ℝ) ^ (3 / 4 : ℝ)) ≤ 𝒜 (2 * (q : ℝ) ^ (3 / 4 : ℝ)))
    (hc17 : 4 * (q : ℝ) ^ (6 : ℕ) * (𝒜 ((q : ℝ) ^ (3 / 4 : ℝ))) ^ (2 : ℕ) ≤ 𝒜 (3 * (q : ℝ) ^ (3 / 4 : ℝ))) :
    let P : ℂ → ℂ := fun s => ∏ χ ∈ nontrivChars q, DirichletCharacter.LFunction χ s
    ∀ w : ℂ, 0 < w.re → |w.re| ≤ 3 → |w.im - γ₀| ≤ 2 →
      (b₀ / 4 ≤ w.re → ‖P w‖ ≤ 𝒜 (3 * (q : ℝ) ^ (7 / 4 : ℝ))) ∧
      (1 ≤ w.re → ‖P w‖ ≤ 𝒜 (2 * (q : ℝ) ^ (7 / 4 : ℝ))) := by
  intro P
  set y : ℝ := (q : ℝ)
  set T₁ := 𝒜 (y ^ (3 / 4 : ℝ))
  set Γ₁ := 𝒧 (80 * T₁)
  have hy5 : (5 : ℝ) ≤ y := 𝔮.mpr hq5
  have hT₁_pos : 0 < T₁ := 𝒡 _
  have hb₀_pos : 0 < b₀ := lt_trans (by positivity) hb₀_lb
  intro w hwre hw3 hwim
  have hnw : ‖w‖ ≤ T₁ := by
    have him : |w.im| ≤ Γ₁ + 3 := by
      have := abs_sub_le w.im γ₀ 0; simp only [sub_zero] at this; linarith
    exact (ı w).trans (by linarith [hΓ₁_le])
  have hcard_le : (nontrivChars q).card ≤ q := by
    rw [card_nontrivChars (by omega), 𝔉 hq]; omega
  have hprod_le : ∀ K : ℝ, 1 ≤ K → (∀ χ ∈ nontrivChars q,
      ‖DirichletCharacter.LFunction χ w‖ ≤ K) → ‖P w‖ ≤ K ^ q := fun K hK1 hbd => by
    dsimp only [P]; rw [norm_prod]
    calc ∏ χ ∈ nontrivChars q, ‖DirichletCharacter.LFunction χ w‖
        ≤ ∏ _χ ∈ nontrivChars q, K := 𝓨 (fun _ _ => norm_nonneg _) hbd
      _ = K ^ (nontrivChars q).card := by simp
      _ ≤ K ^ q := pow_le_pow_right₀ hK1 hcard_le
  constructor
  · intro hwb
    have hK : ∀ χ ∈ nontrivChars q,
        ‖DirichletCharacter.LFunction χ w‖ ≤ 𝒜 (3 * y ^ (3 / 4 : ℝ)) := fun χ hχ => by
      refine (LFunction_norm_le_of_re_pos (ne_one_of_mem_nontrivChars hχ) hwre).trans ?_
      calc y * ‖w‖ / w.re ≤ y * T₁ / (b₀ / 4) :=
            (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hnw (by positivity)) hwre.le).trans
              (div_le_div_of_nonneg_left (by positivity) (by positivity) hwb)
        _ = 4 * y * T₁ * b₀⁻¹ := by ring
        _ ≤ 4 * y * T₁ * (y ^ (-(5 : ℝ)) * T₁⁻¹)⁻¹ :=
            mul_le_mul_of_nonneg_left (inv_anti₀ (by positivity) hb₀_lb.le) (by positivity)
        _ = 4 * y ^ (6 : ℕ) * T₁ ^ (2 : ℕ) := by
            rw [mul_inv, inv_inv, ← 𝒹 (by positivity : 0 ≤ y), neg_neg,
              show (5 : ℝ) = ((5 : ℕ) : ℝ) by norm_num, 𝒱]; ring
        _ ≤ 𝒜 (3 * y ^ (3 / 4        : ℝ)) := hc17
    refine (hprod_le _ (𝓄 (by positivity)) hK).trans_eq ?_
    rw [← 𝒭]; congr 1
    change y * (3 * y ^ (3 / 4 : ℝ)) = 3 * y ^ (7 / 4 : ℝ)
    calc y * (3 * y ^ (3 / 4 : ℝ)) = 3 * (y ^ (1 : ℝ) * y ^ (3 / 4 : ℝ)) := by
          rw [𝒿]; ring
      _ = _ := by rw [← 𝒽 (by positivity)]; norm_num
  · intro hw1
    have hK : ∀ χ ∈ nontrivChars q,
        ‖DirichletCharacter.LFunction χ w‖ ≤ 𝒜 (2 * y ^ (3 / 4 : ℝ)) := fun χ hχ => by
      refine (LFunction_norm_le_of_re_pos (ne_one_of_mem_nontrivChars hχ) hwre).trans ?_
      have hy_T1 : y ≤ T₁ := by
        dsimp only [T₁]
        have h1' : y ^ (1 : ℝ) ≤ y ^ (5 : ℕ) := by
          rw [𝒿]; exact le_self_pow₀ (by linarith) (by norm_num)
        rw [𝒿] at h1'
        have : y * T₁ ≤ 𝒜 (2 * y ^ (3 / 4 : ℝ)) := by
          have h09 : (0 : ℝ) ≤ y ^ (9 : ℕ) := by positivity
          have h15 : y * T₁ ≤ y ^ (5 : ℕ) * T₁ := mul_le_mul_of_nonneg_right h1' hT₁_pos.le
          have h5p : 0 ≤ y ^ (5 : ℕ) * T₁ := by positivity
          linarith only [hc16, h09, h15, h5p]
        exact le_of_mul_le_mul_right (by
          calc y * T₁ ≤ 𝒜 (2 * y ^ (3 / 4 : ℝ)) := this
            _ = T₁ * T₁ := by dsimp only [T₁]; rw [← 𝒤]; ring_nf) hT₁_pos
      calc y * ‖w‖ / w.re ≤ y * T₁ / 1 :=
            (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hnw (by positivity)) hwre.le).trans
              (div_le_div_of_nonneg_left (by positivity) zero_lt_one hw1)
        _ ≤ T₁ * T₁ := by rw [div_one]; exact mul_le_mul_of_nonneg_right hy_T1 hT₁_pos.le
        _ = 𝒜 (2 * y ^ (3 / 4        : ℝ)) := by dsimp only [T₁]; rw [← 𝒤]; ring_nf
    refine (hprod_le _ (𝓄 (by positivity)) hK).trans_eq ?_
    rw [← 𝒭]; congr 1
    change y * (2 * y ^ (3 / 4 : ℝ)) = 2 * y ^ (7 / 4 : ℝ)
    calc y * (2 * y ^ (3 / 4 : ℝ)) = 2 * (y ^ (1 : ℝ) * y ^ (3 / 4 : ℝ)) := by
          rw [𝒿]; ring
      _ = _ := by rw [← 𝒽 (by positivity)]; norm_num

set_option maxHeartbeats 400000 in
private lemma case_B_taylor_tail {q : ℕ} [NeZero q] (hq : q.Prime) (hq5 : 5 ≤ q)
    {ρ₀ : ℂ} (hb₀_pos : 0 < ρ₀.re - 1 / 2) (hb₀_ub : ρ₀.re - 1 / 2 < 1 / 2)
    (hb₀_lb : (q : ℝ) ^ (-(5 : ℝ)) * (𝒜 ((q : ℝ) ^ (3 / 4 : ℝ)))⁻¹ < ρ₀.re - 1 / 2)
    (hc16 : 40 * 10 ^ 15 * (q : ℝ) ^ (9 : ℕ) + 4 * (q : ℝ) ^ (5 : ℕ) * 𝒜 ((q : ℝ) ^ (3 / 4 : ℝ)) ≤ 𝒜 (2 * (q : ℝ) ^ (3 / 4 : ℝ)))
    (hc20 : 100 * (q : ℝ) ^ (7 : ℕ) * (𝒜 ((q : ℝ) ^ (3 / 4 : ℝ))) ^ (2 : ℕ) ≤ 𝒜 (3 * (q : ℝ) ^ (3 / 4 : ℝ)))
    (hc21 : 4 * 𝒜 (3 * (q : ℝ) ^ (3 / 4 : ℝ)) ≤ 𝒜 ((1 / 2) * (q : ℝ) ^ (4 / 5 : ℝ)))
    (hs₁_dist : ‖((1 + (ρ₀.re - 1 / 2) / 2 : ℝ) : ℂ) + ↑ρ₀.im * 𝒞 - ρ₀‖ =
      (1 - (ρ₀.re - 1 / 2)) / 2)
    (htay : let y : ℝ := (q : ℝ)
      let T₁ := 𝒜 (y ^ (3 / 4 : ℝ))
      let b₀ := ρ₀.re - 1 / 2
      let δ : ℝ := b₀ / 4
      let MC : ℝ := 𝒜 (9 * T₁)
      let ε : ℝ := 𝒜 (8 * T₁ - 𝒜 ((1 / 2) * y ^ (4 / 5 : ℝ)))
      let MP : ℝ := 𝒜 (3 * y ^ (7 / 4 : ℝ))
      let s₁ : ℂ := ((1 + b₀ / 2 : ℝ) : ℂ) + ↑ρ₀.im * 𝒞
      let R : ℝ := 1 / 2 + (3 / 4) * b₀
      let K₀ : ℕ := 𝕿 (8 * y ^ (7 / 4 : ℝ) / b₀)
      ‖∏ χ ∈ nontrivChars q, DirichletCharacter.LFunction χ s₁‖ ≤
        ((K₀ + 1 : ℝ) * (δ⁻¹ * (MC + 1)) ^ K₀ * max 1 (‖s₁ - ρ₀‖ ^ K₀)) * ε +
          MP * (‖s₁ - ρ₀‖ / R) ^ (K₀ + 1) / (1 - ‖s₁ - ρ₀‖ / R)) :
    False := by
  set y : ℝ := (q : ℝ)
  set T₁ := 𝒜 (y ^ (3 / 4 : ℝ))
  set b₀ := ρ₀.re - 1 / 2
  set γ₀ := ρ₀.im
  have hy5 : (5 : ℝ) ≤ y := 𝔮.mpr hq5
  have hT₁_pos : 0 < T₁ := 𝒡 _
  let P : ℂ → ℂ := fun s => ∏ χ ∈ nontrivChars q, DirichletCharacter.LFunction χ s
  let δ : ℝ := b₀ / 4
  let MC : ℝ := 𝒜 (9 * T₁)
  let ε : ℝ := 𝒜 (8 * T₁ - 𝒜 ((1 / 2) * y ^ (4 / 5 : ℝ)))
  let MP : ℝ := 𝒜 (3 * y ^ (7 / 4 : ℝ))
  let s₁ : ℂ := ((1 + b₀ / 2 : ℝ) : ℂ) + ↑γ₀ * 𝒞
  let R : ℝ := 1 / 2 + (3 / 4) * b₀
  let K₀ : ℕ := 𝕿 (8 * y ^ (7 / 4 : ℝ) / b₀)
  change ‖P s₁‖ ≤ ((K₀ + 1 : ℝ) * (δ⁻¹ * (MC + 1)) ^ K₀ * max 1 (‖s₁ - ρ₀‖ ^ K₀)) * ε +
    MP * (‖s₁ - ρ₀‖ / R) ^ (K₀ + 1) / (1 - ‖s₁ - ρ₀‖ / R) at htay
  have hrat : ‖s₁ - ρ₀‖ / R ≤ 1 - b₀ := by
    rw [hs₁_dist]; dsimp only [R]
    rw [div_le_iff₀ (by linarith only [hb₀_pos])]
    nlinarith only [hb₀_pos, hb₀_ub, sq_nonneg b₀]
  have htay2 : MP * (‖s₁ - ρ₀‖ / R) ^ (K₀ + 1) / (1 - ‖s₁ - ρ₀‖ / R) ≤ 𝒜 (-4 * y ^ (7 / 4 : ℝ)) := by
    have hpow : (‖s₁ - ρ₀‖ / R) ^ (K₀ + 1) ≤ 𝒜 (-8 * y ^ (7 / 4 : ℝ)) := by
      have h1' : 1 - b₀ ≤ 𝒜 (-b₀) := by linarith [𝒳 (-b₀)]
      have h2' : (‖s₁ - ρ₀‖ / R) ^ (K₀ + 1) ≤ 𝒜 (-b₀ * (K₀ + 1 : ℕ)) := by
        calc (‖s₁ - ρ₀‖ / R) ^ (K₀ + 1) ≤ 𝒜 (-b₀) ^ (K₀ + 1) :=
              pow_le_pow_left₀ (by positivity) (hrat.trans h1') _
          _ = _ := by rw [← 𝒭]; ring_nf
      refine h2'.trans (𝒣.mpr ?_)
      have hK₀ : 8 * y ^ (7 / 4 : ℝ) / b₀ ≤ (K₀ : ℝ) := Ė _
      have := mul_le_mul_of_nonneg_left hK₀ hb₀_pos.le
      rw [mul_div_cancel₀ _ hb₀_pos.ne'] at this
      push_cast; linarith only [this, hb₀_pos]
    have hden : b₀ ≤ 1 - ‖s₁ - ρ₀‖ / R := by linarith
    have hb_inv : b₀⁻¹ ≤ 𝒜 (y ^ (7 / 4 : ℝ)) := by
      have h1' : b₀⁻¹ ≤ 4 * y ^ (5 : ℕ) * T₁ := by
        calc b₀⁻¹ ≤ (y ^ (-(5 : ℝ)) * T₁⁻¹)⁻¹ := inv_anti₀ (by positivity) hb₀_lb.le
          _ = y ^ (5 : ℕ) * T₁ := by
              rw [mul_inv, inv_inv, ← 𝒹 (by positivity : 0 ≤ y), neg_neg,
                show (5 : ℝ) = ((5 : ℕ) : ℝ) by norm_num, 𝒱]
          _ ≤ 4 * y ^ (5 : ℕ) * T₁ := by have hp5 : 0 ≤ y ^ (5 : ℕ) * T₁ := (by positivity); linarith only [hp5]
      have h2' : 2 * y ^ (3 / 4 : ℝ) ≤ y ^ (7 / 4 : ℝ) := by
        have : y ^ (7 / 4 : ℝ) = y * y ^ (3 / 4 : ℝ) := by
          conv_lhs => rw [show (7 / 4 : ℝ) = 1 + 3 / 4 by norm_num, 𝒽 (by positivity), 𝒿]
        rw [this]; have hrp : 0 < y ^ (3 / 4 : ℝ) := (by positivity); nlinarith only [hy5, hrp]
      exact (h1'.trans (by linarith [hc16, show 0 ≤ 40 * 10 ^ 15 * y ^ (9 : ℕ) by positivity])).trans
        (𝒣.mpr h2')
    dsimp only [MP]
    calc 𝒜 (3 * y ^ (7 / 4 : ℝ)) * (‖s₁ - ρ₀‖ / R) ^ (K₀ + 1) / (1 - ‖s₁ - ρ₀‖ / R)
        ≤ 𝒜 (3 * y ^ (7 / 4 : ℝ)) * 𝒜 (-8 * y ^ (7 / 4 : ℝ)) * b₀⁻¹ := by
          rw [div_eq_mul_inv]
          exact mul_le_mul (mul_le_mul_of_nonneg_left hpow (𝒡 _).le)
            (inv_anti₀ hb₀_pos hden) (inv_nonneg.mpr (by linarith)) (by positivity)
      _ ≤ 𝒜 (3 * y ^ (7 / 4 : ℝ)) * 𝒜 (-8 * y ^ (7 / 4 : ℝ)) * 𝒜 (y ^ (7 / 4 : ℝ)) :=
          mul_le_mul_of_nonneg_left hb_inv (by positivity)
      _ = 𝒜 (-4 * y ^ (7 / 4 : ℝ)) := by
          rw [← 𝒤, ← 𝒤]; ring_nf
  have htay1 : ((K₀ + 1 : ℝ) * (δ⁻¹ * (MC + 1)) ^ K₀ * max 1 (‖s₁ - ρ₀‖ ^ K₀)) * ε ≤ 𝒜 (-4 * y ^ (7 / 4 : ℝ)) := by
    have hmax1 : max 1 (‖s₁ - ρ₀‖ ^ K₀) = 1 :=
      max_eq_left (pow_le_one₀ (norm_nonneg _) (by rw [hs₁_dist]; linarith))
    rw [hmax1, mul_one]
    have hK₀_ub : (K₀ : ℝ) ≤ 9 * y ^ (7 : ℕ) * T₁ := by
      have h1' : (K₀ : ℝ) ≤ 8 * y ^ (7 / 4 : ℝ) / b₀ + 1 :=
        (Nat.ceil_lt_add_one (by positivity)).le
      have hy74_2 : y ^ (7 / 4 : ℝ) ≤ y ^ (2 : ℕ) := by
        rw [← 𝒱]; exact 𝒪 (by linarith) (by norm_num)
      have hb_i : b₀⁻¹ ≤ y ^ (5 : ℕ) * T₁ := by
        refine (inv_anti₀ (by positivity) hb₀_lb.le).trans_eq ?_
        rw [mul_inv, inv_inv, ← 𝒹 (by positivity : 0 ≤ y), neg_neg,
          show (5 : ℝ) = ((5 : ℕ) : ℝ) by norm_num, 𝒱]
      have h2' : 8 * y ^ (7 / 4 : ℝ) / b₀ ≤ 8 * y ^ (7 : ℕ) * T₁ := by
        rw [div_eq_mul_inv]
        calc 8 * y ^ (7 / 4 : ℝ) * b₀⁻¹ ≤ 8 * y ^ (2 : ℕ) * (y ^ (5 : ℕ) * T₁) :=
              mul_le_mul (by linarith) hb_i (by positivity) (by positivity)
          _ = 8 * y ^ (7 : ℕ) * T₁ := by ring
      have h1_le : (1 : ℝ) ≤ y ^ (7 : ℕ) * T₁ :=
        one_le_mul_of_one_le_of_one_le (one_le_pow₀ (by linarith))
          (𝓄 (by positivity))
      linarith
    have hbase : δ⁻¹ * (MC + 1) ≤ 𝒜 (11 * T₁) := by
      have hd_i : δ⁻¹ ≤ 𝒜 (2 * y ^ (3 / 4 : ℝ)) := by
        dsimp only [δ]; rw [inv_div, div_eq_mul_inv]
        calc 4 * b₀⁻¹ ≤ 4 * (y ^ (-(5 : ℝ)) * T₁⁻¹)⁻¹ :=
              mul_le_mul_of_nonneg_left (inv_anti₀ (by positivity) hb₀_lb.le) (by norm_num)
          _ = 4 * y ^ (5 : ℕ) * T₁ := by
              rw [mul_inv, inv_inv, ← 𝒹 (by positivity : 0 ≤ y), neg_neg,
                show (5 : ℝ) = ((5 : ℕ) : ℝ) by norm_num, 𝒱]; ring
          _ ≤ _ := by linarith [hc16, show 0 ≤ 40 * 10 ^ 15 * y ^ (9 : ℕ) by positivity]
      have hmc1 : MC + 1 ≤ 𝒜 (10 * T₁) := by
        dsimp only [MC]
        have h1T : (1 : ℝ) ≤ T₁ := 𝓄 (by positivity)
        have h2e : (2 : ℝ) ≤ 𝒜 T₁ := by linarith [𝒳 T₁]
        calc 𝒜 (9 * T₁) + 1 ≤ 2 * 𝒜 (9 * T₁) := by
              linarith [𝓄 (show 0 ≤ 9 * T₁ by positivity)]
          _ ≤ 𝒜 T₁ * 𝒜 (9 * T₁) :=
              mul_le_mul_of_nonneg_right h2e (𝒡 _).le
          _ = 𝒜 (10 * T₁) := by rw [← 𝒤]; ring_nf
      calc δ⁻¹ * (MC + 1) ≤ 𝒜 (2 * y ^ (3 / 4        : ℝ)) * 𝒜 (10 * T₁) :=
            mul_le_mul hd_i hmc1 (by dsimp only [MC]; positivity) (𝒡 _).le
        _ = 𝒜 (2 * y ^ (3 / 4 : ℝ) + 10 * T₁) := (𝒤 _ _).symm
        _ ≤ 𝒜 (11 * T₁) := 𝒣.mpr (by
            have h2T : 2 * y ^ (3 / 4 : ℝ) ≤ T₁ := by
              set u : ℝ := y ^ (3 / 4 : ℝ)
              have hsum : ∑ i ∈ 𝒯 3, u ^ i / (i.factorial : ℝ) ≤ T₁ :=
                Real.sum_le_exp_of_nonneg (by positivity) 3
              rw [𝓜, 𝓜, ŉ] at hsum
              norm_num [ć] at hsum
              nlinarith only [hsum, sq_nonneg (u - 1)]
            linarith only [h2T])
    have hK1_exp : (K₀ + 1 : ℝ) ≤ 𝒜 (T₁ ^ (2 : ℕ)) := by
      have : (K₀ : ℝ) + 1 ≤ T₁ ^ (2 : ℕ) := by
        have hy7 : 9 * y ^ (7 : ℕ) + 1 ≤ T₁ := by
          have h1' : 100 * y ^ (7 : ℕ) * T₁ ^ (2 : ℕ) ≤ T₁ * T₁ ^ (2 : ℕ) :=
            hc20.trans_eq (by
              dsimp only [T₁]; rw [← 𝒭, ← 𝒤]; congr 1; push_cast; ring)
          have h2' : 100 * y ^ (7 : ℕ) ≤ T₁ :=
            le_of_mul_le_mul_right h1' (by positivity)
          have h1y7 : (1 : ℝ) ≤ y ^ (7 : ℕ) := one_le_pow₀ (by linarith only [hy5])
          linarith only [h2', h1y7]
        have h1T : (1 : ℝ) ≤ T₁ := 𝓄 (by positivity)
        have hmT : (9 * y ^ (7 : ℕ) + 1) * T₁ ≤ T₁ * T₁ :=
          mul_le_mul_of_nonneg_right hy7 hT₁_pos.le
        linarith only [hK₀_ub, h1T, hmT, show T₁ * T₁ = T₁ ^ (2 : ℕ) by ring]
      linarith [𝒳 (T₁ ^ (2                   : ℕ))]
    calc (K₀ + 1 : ℝ) * (δ⁻¹ * (MC + 1)) ^ K₀ * ε
        ≤ 𝒜 (T₁ ^ (2 : ℕ)) * (𝒜 (11 * T₁) ^ K₀) * ε :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul hK1_exp (pow_le_pow_left₀ (by dsimp only [δ, MC]; positivity) hbase K₀)
              (by positivity) (𝒡 _).le) (𝒡 _).le
      _ = 𝒜 (T₁ ^ (2 : ℕ) + 11 * (K₀ : ℝ) * T₁ + 8 * T₁ - 𝒜 ((1 / 2) * y ^ (4 / 5 : ℝ))) := by
          dsimp only [ε]; rw [← 𝒭 (11 * T₁), ← 𝒤, ← 𝒤]; ring_nf
      _ ≤ 𝒜 (-4 * y ^ (7 / 4 : ℝ)) := by
          apply 𝒣.mpr
          have h1' : T₁ ^ (2 : ℕ) + 11 * (K₀ : ℝ) * T₁ + 8 * T₁ ≤
              100 * y ^ (7 : ℕ) * T₁ ^ (2 : ℕ) := by
            have : 11 * (K₀ : ℝ) * T₁ ≤ 99 * y ^ (7 : ℕ) * T₁ ^ (2 : ℕ) := by
              have := mul_le_mul_of_nonneg_right hK₀_ub hT₁_pos.le; linarith
            have hy7 : (9 : ℝ) ≤ y ^ (7 : ℕ) := by
              calc (9 : ℝ) ≤ 5 ^ (7 : ℕ) := by norm_num
                _ ≤ y ^ (7 : ℕ) := by gcongr
            have hT12 : T₁ ≤ T₁ ^ (2 : ℕ) := le_self_pow₀ (𝓄 (by positivity)) (by norm_num)
            have hy7T : 9 * T₁ ^ (2 : ℕ) ≤ y ^ (7 : ℕ) * T₁ ^ (2 : ℕ) :=
              mul_le_mul_of_nonneg_right hy7 (sq_nonneg T₁)
            linarith only [this, hy7T, hT12]
          have h2' : 100 * y ^ (7 : ℕ) * T₁ ^ (2 : ℕ) ≤ 𝒜 (3 * y ^ (3 / 4 : ℝ)) := hc20
          have hy74 : y ^ (7 / 4 : ℝ) ≤ y ^ (7 : ℕ) := by
            rw [← 𝒱]
            exact 𝒪 (by linarith only [hy5]) (by norm_num)
          have hT1sq : (1 : ℝ) ≤ T₁ ^ (2 : ℕ) :=
            one_le_pow₀ (𝓄 (by positivity))
          have h4y : 4 * y ^ (7 / 4 : ℝ) ≤ 100 * y ^ (7 : ℕ) * T₁ ^ (2 : ℕ) := by
            have hy7p : (0 : ℝ) ≤ y ^ (7 : ℕ) := by positivity
            nlinarith only [hy74, hT1sq, hy7p]
          have hAp : 0 < 𝒜 (3 * y ^ (3 / 4 : ℝ)) := 𝒡 _
          have hc21' : 4 * 𝒜 (3 * y ^ (3 / 4 : ℝ)) ≤ 𝒜 ((1 / 2) * y ^ (4 / 5 : ℝ)) := hc21
          linarith only [h1', h2', h4y, hAp, hc21']
  have hP_s1_ub : ‖P s₁‖ ≤ 2 * 𝒜 (-4 * y ^ (7 / 4 : ℝ)) := by linarith

  have hP_s1_lb : 𝒜 (-2 * y ^ (7 / 4 : ℝ)) ≤ ‖P s₁‖ := by
    have hcard_le : (nontrivChars q).card ≤ q := by
      rw [card_nontrivChars (by omega), 𝔉 hq]; omega
    have hch_lb : ∀ χ ∈ nontrivChars q, 𝒜 (-2 * y ^ (3 / 4 : ℝ)) ≤ ‖DirichletCharacter.LFunction χ s₁‖ := fun χ _ => by
      have hs1_re : s₁.re = 1 + b₀ / 2 := by simp [s₁]
      refine le_trans ?_ (LFunction_norm_ge_of_one_lt_re χ (s := s₁) (by rw [hs1_re]; linarith))
      rw [hs1_re, add_sub_cancel_left, one_div_div, neg_mul, 𝓑]
      refine inv_anti₀ (by positivity) ?_
      have : 1 + 2 / b₀ ≤ 4 * y ^ (5 : ℕ) * T₁ := by
        have h1' : 2 / b₀ ≤ 2 * y ^ (5 : ℕ) * T₁ := by
          rw [div_eq_mul_inv]
          refine (mul_le_mul_of_nonneg_left (inv_anti₀ (by positivity) hb₀_lb.le) (by norm_num)).trans_eq ?_
          rw [mul_inv, inv_inv, ← 𝒹 (by positivity : 0 ≤ y), neg_neg,
            show (5 : ℝ) = ((5 : ℕ) : ℝ) by norm_num, 𝒱]; ring
        have h2' : (1 : ℝ) ≤ y ^ (5 : ℕ) * T₁ :=
          one_le_mul_of_one_le_of_one_le (one_le_pow₀ (by linarith)) (𝓄 (by positivity))
        linarith
      linarith [hc16, show 0 ≤ 40 * 10 ^ 15 * y ^ (9 : ℕ) by positivity]
    dsimp only [P]; rw [norm_prod]
    calc 𝒜 (-2 * y ^ (7 / 4        : ℝ))
        = 𝒜 (-2 * y ^ (3 / 4 : ℝ)) ^ q := by
          rw [← 𝒭]; congr 1
          change -2 * y ^ (7 / 4 : ℝ) = y * (-2 * y ^ (3 / 4 : ℝ))
          calc -2 * y ^ (7 / 4 : ℝ) = -2 * (y ^ (1 : ℝ) * y ^ (3 / 4 : ℝ)) := by
                rw [← 𝒽 (by positivity)]; norm_num
            _ = _ := by rw [𝒿]; ring
      _ ≤ 𝒜 (-2 * y ^ (3 / 4        : ℝ)) ^ (nontrivChars q).card :=
          pow_le_pow_of_le_one (𝒡 _).le
            (𝓺.mpr (by have hrp : 0 < y ^ (3 / 4 : ℝ) := (by positivity); linarith only [hrp]))
            hcard_le
      _ = ∏ _χ ∈ nontrivChars q, 𝒜 (-2 * y ^ (3 / 4 : ℝ)) := by simp
      _ ≤ ∏ χ ∈ nontrivChars q, ‖DirichletCharacter.LFunction χ s₁‖ := 𝓨 (fun _ _ => (𝒡 _).le) hch_lb

  have hmul := mul_le_mul_of_nonneg_left (hP_s1_lb.trans hP_s1_ub)
    (𝒡 (4 * y ^ (7 / 4 : ℝ))).le
  have hl : 𝒜 (4 * y ^ (7 / 4 : ℝ)) * 𝒜 (-2 * y ^ (7 / 4 : ℝ)) = 𝒜 (2 * y ^ (7 / 4 : ℝ)) := by rw [← 𝒤]; ring_nf
  have hr : 𝒜 (4 * y ^ (7 / 4 : ℝ)) * (2 * 𝒜 (-4 * y ^ (7 / 4 : ℝ))) = 2 := by
    rw [← mul_assoc, mul_comm _ 2, mul_assoc, ← 𝒤]; simp
  rw [hl, hr] at hmul
  have hy74 : (5 : ℝ) ≤ y ^ (7 / 4 : ℝ) := by
    calc (5 : ℝ) = 5 ^ (1 : ℝ) := (𝒿 5).symm
      _ ≤ y ^ (7 / 4 : ℝ) :=
          (𝓒 (by norm_num) hy5 zero_le_one).trans
            (𝒪 (by linarith) (by norm_num))
  linarith [𝒳 (2 * y ^ (7 / 4 : ℝ))]

set_option maxHeartbeats 400000 in
private lemma case_B_false {q : ℕ} [NeZero q] (hq : q.Prime) (hq5 : 5 ≤ q) {X : ℝ}
    (hL : LargePrimeCond X q)
    (hmom_bd : ∀ u ∈ Set.Icc (10 * 𝒝 q) (𝒜 ((q : ℝ) ^ (4 / 5 : ℝ))),
      |Fq q u| ≤ 2 * 𝒧 (𝒝 q) / (q.totient : ℝ) ^ (1 / 3 : ℝ))
    {χ₀ : DirichletCharacter ℂ q} (hχ₀ : χ₀ ∈ nontrivChars q) {ρ₁ : ℂ}
    (hρ₁_zero : DirichletCharacter.completedLFunction χ₀ ρ₁ = 0)
    (hρ₁_im : |ρ₁.im| ≤ 𝒧 (80 * 𝒜 ((q : ℝ) ^ (3 / 4 : ℝ))) + 1)
    (hρ₁_re : (q : ℝ) ^ (-(5 : ℝ)) * (𝒜 ((q : ℝ) ^ (3 / 4 : ℝ)))⁻¹ < |ρ₁.re - 1 / 2|) :
    False := by
  obtain ⟨hlq53, _, _, _, hΓ₁_le, hc6, hc7, _, hc9, _, hc11, _, _, _,
    hc15, hc16, hc17, hc18, hc19, hc20, hc21⟩ := hL
  set y : ℝ := (q : ℝ)
  set T := 𝒜 (y ^ (4 / 5 : ℝ))
  set T₁ := 𝒜 (y ^ (3 / 4 : ℝ))
  set Γ₁ := 𝒧 (80 * T₁)
  set Umin := 10 * 𝒝 y
  have hy5 : (5 : ℝ) ≤ y := 𝔮.mpr hq5
  have hly_pos : 0 < 𝒝 y := 𝓵 (by linarith only [hy5])
  have hT_pos : 0 < T := 𝒡 _
  have hT₁_pos : 0 < T₁ := 𝒡 _
  have htot_eq : (q.totient : ℝ) = y - 1 := by
    rw [𝔉 hq, 𝔨 (by omega : 1 ≤ q), 𝓷]
  have htot_pos : 0 < (q.totient : ℝ) := by rw [htot_eq]; linarith

  have hex_right : ∃ χ₁ ∈ nontrivChars q, ∃ ρ₀ : ℂ,
      DirichletCharacter.LFunction χ₁ ρ₀ = 0 ∧
      |ρ₀.im| ≤ Γ₁ + 1 ∧
      y ^ (-(5 : ℝ)) * T₁⁻¹ < ρ₀.re - 1 / 2 ∧ ρ₀.re - 1 / 2 < 1 / 2 := by
    have hmk : ∀ χ ∈ nontrivChars q, ∀ ρ : ℂ,
        DirichletCharacter.completedLFunction χ ρ = 0 →
        |ρ.im| ≤ Γ₁ + 1 → y ^ (-(5 : ℝ)) * T₁⁻¹ < ρ.re - 1 / 2 →
        DirichletCharacter.LFunction χ ρ = 0 ∧ ρ.re - 1 / 2 < 1 / 2 := by
      intro χ hχ ρ h0 _ hgt
      have hχ1 : χ ≠ 1 := (ne_one_of_mem_nontrivChars hχ)
      have hpos : 0 < ρ.re := by linarith [show 0 < y ^ (-(5 : ℝ)) * T₁⁻¹ by positivity]
      have hL := DirichletCharacter.LFunction_eq_completed_div_gammaFactor χ ρ (Or.inr hq.ne_one)
      rw [h0, zero_div] at hL
      have hlt1 : ρ.re < 1 := by
        by_contra hge; push Not at hge
        exact completedLFunction_ne_zero_outside_strip hq hχ1 (Or.inr hge) h0
      exact ⟨hL, by linarith⟩
    rcases lt_abs.mp hρ₁_re with hpos | hneg
    · obtain ⟨hL0, hlt⟩ := hmk χ₀ hχ₀ ρ₁ hρ₁_zero hρ₁_im hpos
      exact ⟨χ₀, hχ₀, ρ₁, hL0, hρ₁_im, hpos, hlt⟩
    · have hχ₀1 : χ₀ ≠ 1 := (ne_one_of_mem_nontrivChars hχ₀)
      have hprim := isPrimitive_of_prime_ne_one hq hχ₀1
      have hfe := hprim.completedLFunction_one_sub (1 - ρ₁)
      rw [sub_sub_cancel, hρ₁_zero] at hfe
      have hqne : (q : ℂ) ^ (1 - ρ₁ - 1 / 2) ≠ 0 := by simp [𝓸, hq.ne_zero]
      have hrne : χ₀.rootNumber ≠ 0 := fun h0 => by
        have := norm_rootNumber_eq_one hq hprim hχ₀1; simp [h0] at this
      have h0' : DirichletCharacter.completedLFunction χ₀⁻¹ (1 - ρ₁) = 0 :=
        (mul_eq_zero.mp hfe.symm).resolve_left (mul_ne_zero hqne hrne)
      have hχinv : χ₀⁻¹ ∈ nontrivChars q :=
        mem_nontrivChars_of_ne_one (inv_ne_one.mpr hχ₀1)
      have him' : |(1 - ρ₁).im| ≤ Γ₁ + 1 := by simpa using hρ₁_im
      have hre' : y ^ (-(5 : ℝ)) * T₁⁻¹ < (1 - ρ₁).re - 1 / 2 := by
        have hr1 : (1 - ρ₁).re = 1 - ρ₁.re := by simp
        rw [hr1]; linarith only [hneg]
      obtain ⟨hL0, hlt⟩ := hmk χ₀⁻¹ hχinv (1 - ρ₁) h0' him' hre'
      exact ⟨χ₀⁻¹, hχinv, 1 - ρ₁, hL0, him', hre', hlt⟩
  obtain ⟨χ₁, hχ₁, ρ₀, hL_ρ₀, hγ₀_le, hb₀_lb, hb₀_ub⟩ := hex_right
  set b₀ := ρ₀.re - 1 / 2
  set γ₀ := ρ₀.im
  have hb₀_pos : 0 < b₀ := lt_trans (by positivity) hb₀_lb

  let P : ℂ → ℂ := fun s => ∏ χ ∈ nontrivChars q, DirichletCharacter.LFunction χ s
  have hP_diff : Differentiable ℂ P := fun s => by
    dsimp only [P]
    have : ∀ χ ∈ nontrivChars q, DifferentiableAt ℂ (DirichletCharacter.LFunction χ) s :=
      fun χ hχ => DirichletCharacter.differentiable_LFunction (ne_one_of_mem_nontrivChars hχ) s
    fun_prop
  have hP_ρ₀ : P ρ₀ = 0 := Finset.prod_eq_zero hχ₁ hL_ρ₀
  let ET : ℂ → ℂ := fun s =>
    ∫ u in Set.Iic T, (Fq q u : ℂ) * 𝒢 (-(s - 1 / 2) * ↑u)
  have hET_diff : Differentiable ℂ ET := differentiable_ET (by omega) T hT_pos
  let G : ℂ → ℂ := fun s =>
    -((q.totient : ℂ)⁻¹) * 𝒢 ((s - 1 / 2) ^ 2 / (4 * ↑Real.pi)) * deriv P s -
      P s * ET s
  have hG_diff : Differentiable ℂ G := by
    have hdP' : Differentiable ℂ (deriv P) := hP_diff.deriv
    dsimp only [G]; fun_prop

  have hP_bound : ∀ w : ℂ, 0 < w.re → |w.re| ≤ 3 → |w.im - γ₀| ≤ 2 →
      (b₀ / 4 ≤ w.re → ‖P w‖ ≤ 𝒜 (3 * y ^ (7 / 4 : ℝ))) ∧
      (1 ≤ w.re → ‖P w‖ ≤ 𝒜 (2 * y ^ (7 / 4 : ℝ))) :=
    case_B_P_bound hq hq5 hb₀_lb hγ₀_le hΓ₁_le hc16 hc17

  let s_hc : ℂ := (3 / 2 : ℂ) + ↑γ₀ * 𝒞
  let r₁ : ℝ := 1 / 8
  let r₂ : ℝ := 1 - (3 / 4) * b₀
  let r₃ : ℝ := 1 - (1 / 2) * b₀
  let M₁ : ℝ := 𝒜 (-T / 16)
  let M₃ : ℝ := 𝒜 (5 * y ^ (7 / 4 : ℝ))
  have hb₁ : ∀ w : ℂ, ‖w - s_hc‖ = r₁ → ‖G w‖ ≤ M₁ :=
    case_B_hb1 hq5 hT_pos hc15 (fun w h1 h2 h3 h4 => (hP_bound w h1 h2 h3).2 h4)
  have hET_bound : ∀ w : ℂ, 1 / 2 + b₀ / 2 ≤ w.re → w.re ≤ 5 / 2 →
      ‖ET w‖ ≤ 𝒜 (2 * y ^ (3 / 4 : ℝ)) :=
    case_B_ET_bound hq5 hy5 hT₁_pos hlq53 hc6 hc7 hc9 hc16 htot_eq hb₀_pos hb₀_lb hmom_bd
  have hb₃ : ∀ w : ℂ, ‖w - s_hc‖ = r₃ → ‖G w‖ ≤ M₃ :=
    case_B_hb3 hy5 hT₁_pos htot_eq hb₀_pos hb₀_ub hb₀_lb hc16 hP_diff rfl
      (fun w h1 h2 h3 h4 => (hP_bound w h1 h2 h3).1 h4) hET_bound

  let δ : ℝ := b₀ / 4
  have hG_small : ∀ w : ℂ, ‖w - ρ₀‖ = δ →
      ‖G w‖ ≤ 𝒜 (-𝒜 ((1 / 2) * y ^ (4 / 5 : ℝ))) := by
    intro w hw
    have hw_r2 : ‖w - s_hc‖ ≤ r₂ := by
      have hρs : ρ₀ - s_hc = -((1 - b₀ : ℝ) : ℂ) := by
        apply 𝓼
        · simp [s_hc, b₀, γ₀]; ring
        · simp [s_hc, b₀, γ₀]
      have hnρs : ‖ρ₀ - s_hc‖ = 1 - b₀ := by
        rw [hρs, norm_neg, 𝒦, 𝒨 (by linarith)]
      calc ‖w - s_hc‖ ≤ ‖w - ρ₀‖ + ‖ρ₀ - s_hc‖ := norm_sub_le_norm_sub_add_norm_sub w ρ₀ s_hc
        _ = r₂ := by rw [hw, hnρs]; dsimp only [δ, r₂]; ring
    have hM13 : M₁ ≤ M₃ := 𝒣.mpr (by linarith [hT_pos, show 0 < y ^ (7 / 4 : ℝ) by positivity])
    have h3c := hadamard_three_circles hG_diff s_hc
      (by dsimp only [r₁]; norm_num) (by dsimp only [r₁, r₂]; linarith) (by dsimp only [r₂, r₃]; linarith)
      (by dsimp only [r₁, r₃]; linarith) (𝒡 _) hM13 hb₁ hb₃ hw_r2
    set θ := (𝒝 r₃ - 𝒝 r₂) / (𝒝 r₃ - 𝒝 r₁)
    have hr2_pos : 0 < r₂ := by dsimp only [r₂]; linarith
    have hr3_pos : 0 < r₃ := by dsimp only [r₃]; linarith
    have hθ_nn : 0 ≤ θ ∧ θ ≤ 1 := by
      have hnum : 0 ≤ 𝒝 r₃ - 𝒝 r₂ :=
        sub_nonneg.mpr (𝓅 hr2_pos (by dsimp only [r₂, r₃]; linarith))
      have hden : 0 < 𝒝 r₃ - 𝒝 r₁ :=
        sub_pos.mpr (𝔩 (by dsimp only [r₁]; norm_num) (by dsimp only [r₁, r₃]; linarith))
      exact ⟨div_nonneg hnum hden.le, (div_le_one hden).mpr
        (by linarith [𝓅 (by dsimp only [r₁]; norm_num) (show r₁ ≤ r₂ by dsimp only [r₁, r₂]; linarith)])⟩
    have hθ_lb : (1 / 12) * y ^ (-(5 : ℝ)) * T₁⁻¹ ≤ θ := by
      have hnum : b₀ / 4 ≤ 𝒝 r₃ - 𝒝 r₂ := by
        have h1' := 𝓴 (div_pos hr2_pos hr3_pos)
        rw [Ą hr2_pos.ne' hr3_pos.ne'] at h1'
        have : 1 - r₂ / r₃ = (b₀ / 4) / r₃ := by
          field_simp [hr3_pos.ne']; dsimp only [r₂, r₃]; ring
        have h2' : b₀ / 4 ≤ (b₀ / 4) / r₃ :=
          (le_div_iff₀ hr3_pos).mpr (mul_le_of_le_one_right (by positivity) (by dsimp only [r₃]; linarith only [hb₀_pos]))
        linarith
      have hden : 𝒝 r₃ - 𝒝 r₁ ≤ 3 := by
        have h1' : 𝒝 r₃ ≤ 0 := Real.log_nonpos hr3_pos.le (by dsimp only [r₃]; linarith)
        have h2' : -𝒝 r₁ ≤ 3 := by
          dsimp only [r₁]; rw [one_div, Real.log_inv, neg_neg,
            show (8 : ℝ) = 2 ^ (3 : ℕ) by norm_num, 𝔥]; push_cast
          linarith [𝖇]
        linarith
      have hden_pos : 0 < 𝒝 r₃ - 𝒝 r₁ :=
        sub_pos.mpr (𝔩 (by dsimp only [r₁]; norm_num) (by dsimp only [r₁, r₃]; linarith))
      calc (1 / 12) * y ^ (-(5 : ℝ)) * T₁⁻¹ ≤ b₀ / 12 := by linarith
        _ = (b₀ / 4) / 3 := by ring
        _ ≤ (b₀ / 4) / (𝒝 r₃ - 𝒝 r₁) :=
            div_le_div_of_nonneg_left (by positivity) hden_pos hden
        _ ≤ θ := div_le_div_of_nonneg_right hnum hden_pos.le
    refine h3c.trans ?_
    dsimp only [M₁, M₃]
    rw [← 𝕂, ← 𝕂, ← 𝒤]
    apply 𝒣.mpr
    have h1' : (-T / 16) * θ ≤ -2 * 𝒜 ((1 / 2) * y ^ (4 / 5 : ℝ)) := by
      have hm := mul_le_mul_of_nonneg_left hθ_lb (show 0 ≤ T / 16 by positivity)
      have heq : (T / 16) * ((1 / 12) * y ^ (-(5 : ℝ)) * T₁⁻¹) =
          (1 / 192) * y ^ (-(5 : ℝ)) * (T / T₁) := by ring
      have heq2 : (-T / 16) * θ = -((T / 16) * θ) := by ring
      linarith only [hm, heq, heq2, hc18]
    have h2' : 5 * y ^ (7 / 4 : ℝ) * (1 - θ) ≤ 𝒜 ((1 / 2) * y ^ (4 / 5 : ℝ)) :=
      (mul_le_of_le_one_right (by positivity) (by linarith [hθ_nn.1])).trans hc19
    linarith

  let Cfn : ℂ → ℂ := fun s =>
    -(q.totient : ℂ) * 𝒢 (-((s - 1 / 2) ^ 2 / (4 * ↑Real.pi))) * ET s
  let Hfn : ℂ → ℂ := fun s =>
    -(q.totient : ℂ) * 𝒢 (-((s - 1 / 2) ^ 2 / (4 * ↑Real.pi))) * G s
  have hode : ∀ s : ℂ, deriv P s = Cfn s * P s + Hfn s := fun s => by
    dsimp only [Cfn, Hfn, G]
    have htot_ne : (q.totient : ℂ) ≠ 0 := by exact_mod_cast htot_pos.ne'
    have hexp_mul : 𝒢 (-((s - 1 / 2) ^ 2 / (4 * ↑Real.pi))) * 𝒢 ((s - 1 / 2) ^ 2 / (4 * ↑Real.pi)) = 1 := by
      rw [← 𝓙, neg_add_cancel, 𝔾]
    calc deriv P s
        = (q.totient : ℂ) * (q.totient : ℂ)⁻¹ *
            (𝒢 (-((s - 1 / 2) ^ 2 / (4 * ↑Real.pi))) * 𝒢 ((s - 1 / 2) ^ 2 / (4 * ↑Real.pi))) * deriv P s := by
          rw [mul_inv_cancel₀ htot_ne, hexp_mul, one_mul, one_mul]
      _ = _ := by ring
  have hfactor_bd : ∀ w : ℂ, ‖w - ρ₀‖ = δ →
      ‖-(q.totient : ℂ) * 𝒢 (-((w - 1 / 2) ^ 2 / (4 * ↑Real.pi)))‖ ≤ 𝒜 (8 * T₁) := by
    intro w hw
    rw [norm_mul, norm_neg, 𝓣, 𝒸]
    have him : |w.im| ≤ Γ₁ + 2 := by
      have := (abs_im_le_norm (w - ρ₀)).trans_eq hw
      simp only [sub_im] at this
      have htri := abs_sub_le w.im γ₀ 0; simp only [sub_zero] at htri
      linarith [show δ ≤ 1 by dsimp only [δ]; linarith]
    have hre_exp : (-(((w - 1 / 2) ^ 2 / (4 * (Real.pi : ℂ)) : ℂ))).re ≤ 7 * T₁ := by
      rw [neg_re, show (4 * (Real.pi : ℂ)) = ((4 * Real.pi : ℝ) : ℂ) by push_cast; ring, 𝔇, sq, mul_re]
      simp only [sub_re, one_div, inv_re, re_ofNat, normSq_ofNat, div_self_mul_self', sub_im,
        inv_im, im_ofNat, neg_zero, zero_div, sub_zero]
      rw [← neg_div, div_le_iff₀ (mul_pos (by norm_num) 𝒩)]
      have hΓsq : Γ₁ ^ 2 = 80 * T₁ := 𝔤 (by positivity)
      have hwsq : w.im * w.im ≤ (Γ₁ + 2) ^ 2 := by
        rw [← sq, ← sq_abs w.im]; nlinarith only [him, abs_nonneg w.im]
      have h1' : (Γ₁ + 2) ^ 2 ≤ 84 * T₁ := by
        have hgs : 0 ≤ Γ₁ := 𝓪 (80 * T₁)
        nlinarith only [hΓsq, hΓ₁_le, hgs]
      nlinarith only [hwsq, h1', hT₁_pos, 𝒬, sq_nonneg (w.re - 2⁻¹)]
    have hy_eT : (q.totient : ℝ) ≤ 𝒜 T₁ := by
      rw [htot_eq]
      have : y ≤ T₁ := by
        have : y * T₁ ≤ 𝒜 (2 * y ^ (3 / 4 : ℝ)) := by
          have hp9 : (0 : ℝ) ≤ y ^ (9 : ℕ) := by positivity
          have hy15 : y * T₁ ≤ y ^ (5 : ℕ) * T₁ :=
            mul_le_mul_of_nonneg_right (le_self_pow₀ (by linarith only [hy5]) (by norm_num)) hT₁_pos.le
          have h5p : 0 ≤ y ^ (5 : ℕ) * T₁ := by positivity
          linarith only [hc16, hp9, hy15, h5p]
        exact le_of_mul_le_mul_right (this.trans_eq (by
          dsimp only [T₁]; rw [← 𝒤]; ring_nf)) hT₁_pos
      linarith [𝒳 T₁]
    calc (q.totient : ℝ) * 𝒜 _
        ≤ 𝒜 T₁ * 𝒜 (7 * T₁) :=
          mul_le_mul hy_eT (𝒣.mpr hre_exp) (𝒡 _).le (𝒡 _).le
      _ = 𝒜 (8 * T₁) := by rw [← 𝒤]; ring_nf
  let MC : ℝ := 𝒜 (9 * T₁)
  let ε : ℝ := 𝒜 (8 * T₁ - 𝒜 ((1 / 2) * y ^ (4 / 5 : ℝ)))
  let MP : ℝ := 𝒜 (3 * y ^ (7 / 4 : ℝ))
  let s₁ : ℂ := ((1 + b₀ / 2 : ℝ) : ℂ) + ↑γ₀ * 𝒞
  let R : ℝ := 1 / 2 + (3 / 4) * b₀
  let K₀ : ℕ := 𝕿 (8 * y ^ (7 / 4 : ℝ) / b₀)
  have hs₁_dist : ‖s₁ - ρ₀‖ = (1 - b₀) / 2 := by
    have : s₁ - ρ₀ = (((1 - b₀) / 2 : ℝ) : ℂ) := by
      apply 𝓼
      · simp [s₁, b₀, γ₀]; ring
      · simp [s₁, b₀, γ₀]
    rw [this, 𝒦, 𝒨 (by linarith)]
  have hy34_le_T1 : 2 * y ^ (3 / 4 : ℝ) ≤ T₁ := by
    have := pow_div_le_exp 2 (by norm_num) (show 0 ≤ y ^ (3 / 4 : ℝ) by positivity)
    change (y ^ (3 / 4 : ℝ) / 2) ^ (2 : ℕ) ≤ T₁ at this
    have hb8 : (8 : ℝ) ≤ y ^ (3 / 4 : ℝ) := by linarith only [hc11, hlq53]
    nlinarith only [this, hb8]
  have hker_diff : Differentiable ℂ (fun s : ℂ =>
      -(q.totient : ℂ) * 𝒢 (-((s - 1 / 2) ^ 2 / (4 * ↑Real.pi)))) :=
    (𝕓.comp
      ((((differentiable_id.sub_const _).pow 2).div_const _).neg)).const_mul _
  have htay := taylor_ode_point_bound hP_diff (hker_diff.mul hET_diff) (hker_diff.mul hG_diff)
    hode hP_ρ₀ (δ := δ) (R := R) (MC := MC) (ε := ε) (MP := MP)
    (by dsimp only [δ]; positivity) (by dsimp only [δ]; linarith) (𝒡 _)
    (𝒡 _).le (𝒡 _).le
    (by rw [hs₁_dist]; dsimp only [R]; linarith)
    (fun w hw => by
      dsimp only [MC]; rw [Pi.mul_apply, norm_mul]
      have hre := abs_le.mp ((abs_re_le_norm (w - ρ₀)).trans_eq hw)
      simp only [sub_re] at hre
      calc ‖-(q.totient : ℂ) * 𝒢 (-((w - 1 / 2) ^ 2 / (4 * ↑Real.pi)))‖ * ‖ET w‖
          ≤ 𝒜 (8 * T₁) * 𝒜 (2 * y ^ (3 / 4 : ℝ)) :=
            mul_le_mul (hfactor_bd w hw)
              (hET_bound w (by dsimp only [δ, b₀] at hre hb₀_pos ⊢; linarith only [hre.1, hb₀_pos])
                (by dsimp only [δ, b₀] at hre hb₀_ub ⊢; linarith only [hre.2, hb₀_ub]))
              (norm_nonneg _) (𝒡 _).le
        _ = 𝒜 (8 * T₁ + 2 * y ^ (3 / 4 : ℝ)) := (𝒤 _ _).symm
        _ ≤ 𝒜 (9 * T₁) := 𝒣.mpr (by linarith))
    (fun w hw => by
      dsimp only [ε]; rw [Pi.mul_apply, norm_mul]
      calc ‖-(q.totient : ℂ) * 𝒢 (-((w - 1 / 2) ^ 2 / (4 * ↑Real.pi)))‖ * ‖G w‖
          ≤ 𝒜 (8 * T₁) * 𝒜 (-𝒜 ((1 / 2) * y ^ (4 / 5 : ℝ))) :=
            mul_le_mul (hfactor_bd w hw) (hG_small w hw) (norm_nonneg _) (𝒡 _).le
        _ = 𝒜 (8 * T₁ - 𝒜 ((1 / 2) * y ^ (4 / 5 : ℝ))) := by
            rw [← 𝒤, sub_eq_add_neg])
    (fun w hw => by
      have hre := abs_le.mp ((abs_re_le_norm (w - ρ₀)).trans_eq hw)
      have him := (abs_im_le_norm (w - ρ₀)).trans_eq hw
      simp only [sub_re, sub_im] at hre him
      have hb0_def : ρ₀.re = 1 / 2 + b₀ := by dsimp only [b₀]; ring
      have hr_def : R = 1 / 2 + (3 / 4) * b₀ := rfl
      exact (hP_bound w (by linarith only [hre.1, hb0_def, hr_def, hb₀_pos])
        (abs_le.mpr ⟨by linarith only [hre.1, hb0_def, hr_def, hb₀_pos],
          by linarith only [hre.2, hb0_def, hr_def, hb₀_ub]⟩)
        (by dsimp only [γ₀]; linarith only [him, hr_def, hb₀_ub])).1
        (by linarith only [hre.1, hb0_def, hr_def, hb₀_pos]))
    K₀
  exact case_B_taylor_tail hq hq5 hb₀_pos hb₀_ub hb₀_lb hc16 hc20 hc21 hs₁_dist htay

end Disproof2010

theorem OMA.disproof : ¬ (type_of% @OMA.S_arxiv_2010_05944.main) := by
  intro hmain
  have heta : OMA.S_arxiv_2010_05944.IsAdmissibleWeight (1 / 4) Disproof2010.eta :=
    Disproof2010.eta_admissible
  obtain ⟨X, hX⟩ := hmain (1 / 4) (by norm_num) 6 (by norm_num) (1 / 4) (by norm_num)
    Disproof2010.eta heta 1 zero_lt_one
  obtain ⟨q, hq, hq5, hL⟩ := Disproof2010.exists_large_prime X
  have : NeZero q := ⟨hq.ne_zero⟩
  have hmom_bd : ∀ u ∈ Set.Icc (10 * 𝒝 q) (𝒜 ((q : ℝ) ^ (4 / 5 : ℝ))),
      |Disproof2010.Fq q u| ≤
        2 * 𝒧 (𝒝 q) / (q.totient : ℝ) ^ (1 / 3 : ℝ) := by
    intro u ⟨hu1, hu2⟩
    have hlq : (10 : ℝ) ^ 53 ≤ 𝒝 q := hL.1
    have hX_le : X ≤ 𝒜 u := by
      have : 𝒝 (max X 10) ≤ u := le_trans hL.2.1 hu1
      calc X ≤ max X 10 := le_max_left _ _
        _ = 𝒜 (𝒝 (max X 10)) :=
            (𝓥 (lt_of_lt_of_le (by norm_num) (le_max_right X 10))).symm
        _ ≤ 𝒜 u := 𝒣.mpr this
    have hrange1 : 𝒝 (𝒝 (𝒜 u)) ^ (1 + (1 / 4 : ℝ)) ≤ (q : ℝ) := by
      rw [𝓗]
      have hlu_pos : 0 < 𝒝 u := 𝓵 (by linarith)
      have hlu : 𝒝 u ≤ (q : ℝ) ^ (4 / 5 : ℝ) :=
        (𝓅 (by linarith) hu2).trans_eq (𝓗 _)
      calc 𝒝 u ^ (1 + (1 / 4 : ℝ))
          ≤ ((q : ℝ) ^ (4 / 5 : ℝ)) ^ (5 / 4 : ℝ) := by
            rw [show (1 : ℝ) + 1 / 4 = 5 / 4 by norm_num]
            exact 𝓒 hlu_pos.le hlu (by norm_num)
        _ = (q : ℝ) := by
            rw [← 𝔛 (𝒲 q),
              show (4 / 5 : ℝ) * (5 / 4) = 1 by norm_num, 𝒿]
    have hrange2 : (q : ℝ) ≤ (𝒜 u) ^ (1 - (1 / 4 : ℝ)) := by
      have hqpos : 0 < (q : ℝ) := by exact_mod_cast (by omega : 0 < q)
      rw [𝒻 (𝒡 u), 𝓗, ← 𝓥 hqpos]
      exact 𝒣.mpr (by linarith)
    exact Disproof2010.Fq_abs_le_of_moment (by omega) u
      (hX (𝒜 u) hX_le q hrange1 hrange2)
  by_cases hcaseA : ∀ χ ∈ Disproof2010.nontrivChars q, ∀ ρ : ℂ,
      DirichletCharacter.completedLFunction χ ρ = 0 →
        |ρ.im| ≤ 𝒧 (80 * 𝒜 ((q : ℝ) ^ (3 / 4 : ℝ))) + 1 →
        |ρ.re - 1 / 2| ≤ (q : ℝ) ^ (-(5 : ℝ)) * (𝒜 ((q : ℝ) ^ (3 / 4 : ℝ)))⁻¹
  · have hT1_le_T : 𝒜 ((q : ℝ) ^ (3 / 4 : ℝ)) ≤ 𝒜 ((q : ℝ) ^ (4 / 5 : ℝ)) :=
      hL.2.2.2.2.2.2.1
    exact Disproof2010.case_A_false hq hq5 hL
      (fun u hu => hmom_bd u ⟨hu.1, hu.2.trans hT1_le_T⟩) hcaseA
  · push Not at hcaseA
    obtain ⟨χ₀, hχ₀, ρ₁, h0, him, hre⟩ := hcaseA
    exact Disproof2010.case_B_false hq hq5 hL hmom_bd hχ₀ h0 him hre
